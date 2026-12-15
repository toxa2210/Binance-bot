"""
Binance USDT-M Futures RSI scanner.

Public-data only. Prints every checked symbol to the terminal and sends detected signals to Telegram.
No exchange credentials or order endpoints are used.
"""
from __future__ import annotations

import hashlib
import hmac
import logging  
import math
import os
import time
import json
import threading
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from decimal import Decimal, ROUND_DOWN
from pathlib import Path
from typing import Any
from urllib.parse import urlencode
from urllib.parse import urlparse
from zoneinfo import ZoneInfo

import requests
from dotenv import load_dotenv
from trade_reporting import (
    TradeLedger,
    aggregate_income_records,
    build_exchange_csv_report,
    build_exchange_report_data,
    format_closed_trade_message,
    format_daily_exchange_report,
    format_hourly_exchange_report,
    format_open_trade_message,
)
from psar_strategy import PsarSetupStore, advance_psar_setup, calculate_parabolic_sar
from reversal_strategy import ReversalSetupStore, advance_reversal_setup

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
load_dotenv(os.path.join(BASE_DIR, ".env"))
DATA_DIR = Path(os.getenv("ROBOT_DATA_DIR", os.path.join(BASE_DIR, "data")))
REPORT_TIMEZONE = os.getenv("ROBOT_REPORT_TIMEZONE", "UTC").strip()
TRADE_LEDGER = TradeLedger(DATA_DIR / "trades.sqlite3")
PSAR_SETUPS = PsarSetupStore(DATA_DIR / "psar-setups.sqlite3")
REVERSAL_SETUPS = ReversalSetupStore(DATA_DIR / "reversal-setups.sqlite3")

FUTURES_BASE_URL = os.getenv("BINANCE_FUTURES_URL", "https://fapi.binance.com").strip().rstrip("/")
TELEGRAM_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "").strip()
TELEGRAM_CHAT_ID = os.getenv("TELEGRAM_REPORT_CHAT_ID", "").strip()
TELEGRAM_CONTROL_USER_ID = os.getenv("TELEGRAM_CONTROL_USER_ID", "").strip()
BLACKLIST_FILE = Path(os.getenv("ROBOT_BLACKLIST_FILE", str(Path(__file__).with_name("blacklist.txt"))))
API_KEY = os.getenv("BINANCE_API_KEY", "").strip()
API_SECRET = os.getenv("BINANCE_API_SECRET", "").strip()
ENABLE_LIVE_TRADING = True
TIMEFRAME = "15m"
MIN_VOLUME_USDT = 2_000_000.0
MAX_SYMBOLS = 500
RSI_PERIOD = 21
RSI_BUY = 25.0
RSI_SELL = 75.0
EMA_PERIOD = 200
EMA_TIMEFRAME = "1h"
PSAR_TIMEFRAME = "1m"
PSAR_START_STEP = float(os.getenv("ROBOT_PSAR_START_STEP", "0.02"))
PSAR_MAX_STEP = float(os.getenv("ROBOT_PSAR_MAX_STEP", "0.2"))
SIGNAL_STRATEGY = "rsi_psar"
MARK_LAST_MAX_DEVIATION_PERCENT = float(os.getenv("ROBOT_MARK_LAST_MAX_DEVIATION_PERCENT", "0.50"))
MAX_5M_MOVE_PERCENT = float(os.getenv("ROBOT_MAX_5M_MOVE_PERCENT", "1.0"))
VOLATILITY_COOLDOWN_SECONDS = int(os.getenv("ROBOT_VOLATILITY_COOLDOWN_SECONDS", "300"))
TP_ROI_PERCENT = Decimal("1.5")
SCAN_INTERVAL_SECONDS = 60
SYMBOL_COOLDOWN_SECONDS = int(os.getenv("ROBOT_SYMBOL_COOLDOWN_SECONDS", "3600"))
MAX_BALANCE_SPLITS = 10
MAX_OPEN_POSITIONS = 6
LEVERAGE = 2
BALANCE_USE = Decimal(os.getenv("ROBOT_BALANCE_USE", "0.98"))
TP_PCT_OF_BALANCE = Decimal(os.getenv("ROBOT_TP_PCT_OF_BALANCE", "0.01"))
SL_PCT_OF_BALANCE = Decimal(os.getenv("ROBOT_SL_PCT_OF_BALANCE", "0.9"))
POSITION_POLL_SECONDS = int(os.getenv("ROBOT_POSITION_POLL_SECONDS", "10"))
REQUEST_TIMEOUT_SECONDS = 12
TELEGRAM_CONNECT_TIMEOUT_SECONDS = 10
TELEGRAM_READ_TIMEOUT_SECONDS = 45
MAX_WORKERS = 4
TIME_SYNC_SAMPLES = 5
_SERVER_TIME_OFFSET_MS = 0
_MARK_PRICE_BY_SYMBOL: dict[str, float] = {}
_VOLATILITY_COOLDOWNS: dict[str, float] = {}
_SYMBOL_COOLDOWNS: dict[str, float] = {}
_TRACKED_OPEN_SYMBOLS: set[str] | None = None
_LAST_REPORT_CHECK = 0.0
_PENDING_CLOSED_TRADES: dict[str, tuple[dict[str, Any], int]] = {}
_TRADING_PAUSED = threading.Event()
_TRADING_STATE_LOCK = threading.Lock()
_TELEGRAM_CONTROL_THREAD: threading.Thread | None = None

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
log = logging.getLogger("binance_readonly_scanner")


class ScannerError(RuntimeError):
    pass


def start_symbol_cooldown(symbol: str) -> None:
    _SYMBOL_COOLDOWNS[symbol] = time.monotonic() + SYMBOL_COOLDOWN_SECONDS
    log.info("Для %s включена пауза торговли на %d сек", symbol, SYMBOL_COOLDOWN_SECONDS)


def is_symbol_in_cooldown(symbol: str) -> bool:
    expires_at = _SYMBOL_COOLDOWNS.get(symbol)
    if expires_at is None:
        return False
    if time.monotonic() >= expires_at:
        _SYMBOL_COOLDOWNS.pop(symbol, None)
        return False
    return True


def position_margin_budget(total_balance: Decimal, available_balance: Decimal) -> Decimal:
    if not 1 <= MAX_OPEN_POSITIONS <= MAX_BALANCE_SPLITS:
        raise ScannerError(f"Количество частей баланса должно быть от 1 до {MAX_BALANCE_SPLITS}")
    if total_balance <= 0 or available_balance <= 0:
        raise ScannerError("На Futures нет доступного баланса USDT")
    return min(total_balance / MAX_OPEN_POSITIONS, available_balance * BALANCE_USE)


def calculate_take_profit_price(
    entry_price: Decimal,
    position_amount: Decimal,
    leverage: int,
    roi_percent: Decimal,
    tick_size: Decimal,
) -> Decimal:
    if entry_price <= 0 or position_amount == 0 or leverage < 1 or tick_size <= 0:
        raise ScannerError("Невозможно рассчитать TP: неверные параметры позиции")
    if roi_percent <= 0:
        raise ScannerError("TP ROI должен быть больше 0%")
    price_change = roi_percent / Decimal("100") / Decimal(leverage)
    raw_target = entry_price * (
        Decimal("1") + price_change if position_amount > 0 else Decimal("1") - price_change
    )
    return round_to_step(raw_target, tick_size)


def validate_position_slot(positions: list[dict[str, Any]], symbol: str) -> None:
    open_symbols = {position["symbol"] for position in positions}
    if symbol in open_symbols:
        raise ScannerError(f"Позиция {symbol} уже открыта")
    if len(open_symbols) >= MAX_OPEN_POSITIONS:
        raise ScannerError(f"Достигнут лимит открытых позиций: {MAX_OPEN_POSITIONS}")


def prompt_text(label: str, default: str) -> str:
    answer = input(f"{label} [{default}]: ").strip()
    return answer or default


def prompt_int(label: str, default: int, minimum: int = 1) -> int:
    while True:
        answer = prompt_text(label, str(default))
        try:
            value = int(answer)
            if value < minimum:
                print(f"Введите целое число не меньше {minimum}")
                continue
            return value
        except ValueError:
            print("Введите целое число")


def prompt_float(label: str, default: float, minimum: float = 0.0) -> float:
    while True:
        answer = prompt_text(label, str(default))
        try:
            value = float(answer)
            if value < minimum:
                print(f"Введите число не меньше {minimum}")
                continue
            return value
        except ValueError:
            print("Введите число")


def parse_blacklist_lines(lines: list[str]) -> set[str]:
    symbols: set[str] = set()
    for line in lines:
        entries = line.split("#", 1)[0].split(",")
        for entry in entries:
            value = entry.strip().upper()
            if not value:
                continue
            symbol = value if value.endswith("USDT") else f"{value}USDT"
            symbols.add(symbol)
    return symbols


def load_blacklist_symbols() -> set[str]:
    try:
        return parse_blacklist_lines(BLACKLIST_FILE.read_text(encoding="utf-8").splitlines())
    except FileNotFoundError:
        log.info("Blacklist не найден (%s); сканирую без исключённых символов", BLACKLIST_FILE)
        return set()
    except OSError as exc:
        log.error("Не удалось прочитать blacklist %s: %s", BLACKLIST_FILE, exc.__class__.__name__)
        return set()


def position_margin_budget(total_balance: Decimal, available_balance: Decimal) -> Decimal:
    if not 1 <= MAX_OPEN_POSITIONS <= MAX_BALANCE_SPLITS:
        raise ScannerError(f"Количество частей баланса должно быть от 1 до {MAX_BALANCE_SPLITS}")
    if total_balance <= 0 or available_balance <= 0:
        raise ScannerError("На Futures нет доступного баланса USDT")
    return min(total_balance / MAX_OPEN_POSITIONS, available_balance * BALANCE_USE)


def calculate_take_profit_price(
    entry_price: Decimal,
    position_amount: Decimal,
    leverage: int,
    roi_percent: Decimal,
    tick_size: Decimal,
) -> Decimal:
    if entry_price <= 0 or position_amount == 0 or leverage < 1 or tick_size <= 0:
        raise ScannerError("Невозможно рассчитать TP: неверные параметры позиции")
    if roi_percent <= 0:
        raise ScannerError("TP ROI должен быть больше 0%")
    price_change = roi_percent / Decimal("100") / Decimal(leverage)
    raw_target = entry_price * (
        Decimal("1") + price_change
        if position_amount > 0
        else Decimal("1") - price_change
    )
    return round_to_step(raw_target, tick_size)


def validate_position_slot(positions: list[dict[str, Any]], symbol: str) -> None:
    open_symbols = {position["symbol"] for position in positions}
    if symbol in open_symbols:
        raise ScannerError(f"Позиция {symbol} уже открыта")
    if len(open_symbols) >= MAX_OPEN_POSITIONS:
        raise ScannerError(f"Достигнут лимит открытых позиций: {MAX_OPEN_POSITIONS}")


def prompt_text(label: str, default: str) -> str:
    answer = input(f"{label} [{default}]: ").strip()
    return answer or default


def prompt_int(label: str, default: int, minimum: int = 1) -> int:
    while True:
        answer = prompt_text(label, str(default))
        try:
            value = int(answer)
            if value < minimum:
                print(f"Введите целое число не меньше {minimum}")
                continue
            return value
        except ValueError:
            print("Введите целое число")


def prompt_float(label: str, default: float, minimum: float = 0.0) -> float:
    while True:
        answer = prompt_text(label, str(default))
        try:
            value = float(answer)
            if value < minimum:
                print(f"Введите число не меньше {minimum}")
                continue
            return value
        except ValueError:
            print("Введите число")


def market_is_supported(market: dict[str, Any]) -> bool:
    return (
        market.get("contractType") == "PERPETUAL"
        and market.get("quoteAsset") == "USDT"
        and market.get("marginAsset") == "USDT"
        and market.get("status") == "TRADING"
    )


def signal_from_rsi(
    value: float | None,
    buy_threshold: float = RSI_BUY,
    sell_threshold: float = RSI_SELL,
) -> str | None:
    if value is None:
        return None
    if value < buy_threshold:
        return "BUY"
    if value > sell_threshold:
        return "SELL"
    return None


def calculate_ema(closes: list[float], period: int = EMA_PERIOD) -> float | None:
    values = calculate_ema_series(closes, period)
    return values[-1] if values else None


def signal_from_rsi_ema(
    rsi: float | None,
    close: float,
    ema: float | None,
    buy_threshold: float = RSI_BUY,
    sell_threshold: float = RSI_SELL,
) -> str | None:
    if rsi is None or ema is None:
        return None
    if rsi < buy_threshold and close < ema:
        return "BUY"
    if rsi > sell_threshold and close > ema:
        return "SELL"
    return None


def strategy_title() -> str:
    if SIGNAL_STRATEGY == "rsi_ema":
        return f"RSI ({TIMEFRAME}) + EMA({EMA_PERIOD}) {EMA_TIMEFRAME}"
    if SIGNAL_STRATEGY == "rsi_ema_reversal":
        return f"RSI ({TIMEFRAME}) + EMA({EMA_PERIOD}) {EMA_TIMEFRAME} + разворот"
    if SIGNAL_STRATEGY == "rsi_psar":
        return f"RSI ({TIMEFRAME}) + EMA({EMA_PERIOD}) {EMA_TIMEFRAME} + PSAR ({PSAR_TIMEFRAME})"
    return f"RSI ({TIMEFRAME})"


def prompt_choice(label: str, options: set[str], default: str) -> str:
    while True:
        answer = prompt_text(label, default)
        if answer in options:
            return answer
        print("Выберите один из вариантов: " + ", ".join(sorted(options)))


def select_strategy() -> str:
    configured = {
        "rsi": "1",
        "rsi_ema": "2",
        "rsi_ema_reversal": "3",
        "rsi_psar": "4",
    }
    print("\nСтратегия:")
    print("  1 — только RSI")
    print("  2 — RSI + EMA")
    print("  3 — RSI + EMA + разворотная структура")
    print("  4 — RSI + EMA + разворот PSAR")
    choice = prompt_choice("Выберите стратегию", {"1", "2", "3", "4"}, configured.get(SIGNAL_STRATEGY, "4"))
    return {value: key for key, value in configured.items()}[choice]


def request_json(path: str, params: dict[str, Any] | None = None) -> Any:
    return _request_json("GET", path, params=params, signed=False)


def _request_json(
    method: str,
    path: str,
    params: dict[str, Any] | None = None,
    signed: bool = False,
) -> Any:
    try:
        return _request_json_once(method, path, params, signed)
    except ScannerError as exc:
        if not signed or "-1021" not in str(exc):
            raise

    log.warning("Время запроса Binance отклонено; повторно синхронизирую часы и запрос")
    sync_server_time_offset()
    return _request_json_once(method, path, params, signed)


def _request_json_once(
    method: str,
    path: str,
    params: dict[str, Any] | None = None,
    signed: bool = False,
) -> Any:
    request_params = dict(params or {})
    if signed:
        if not API_KEY or not API_SECRET:
            raise ScannerError("Для live-сделок укажите Binance API credentials в .env")
        request_params["timestamp"] = int(time.time() * 1000 + _SERVER_TIME_OFFSET_MS)
        request_params["recvWindow"] = 30_000
        query = urlencode(request_params)
        signature = hmac.new(API_SECRET.encode(), query.encode(), hashlib.sha256).hexdigest()
        request_params["signature"] = signature

    try:
        response = requests.request(
            method,
            f"{FUTURES_BASE_URL}{path}",
            params=request_params,
            headers={"X-MBX-APIKEY": API_KEY} if signed else None,
            timeout=REQUEST_TIMEOUT_SECONDS,
        )
        try:
            payload = response.json()
        except ValueError:
            payload = None
        if not response.ok:
            if isinstance(payload, dict):
                raise ScannerError(f"Binance API {payload.get('code', response.status_code)}: {payload.get('msg', 'ошибка API')}")
            response.raise_for_status()
        if payload is None:
            raise ScannerError("Binance вернул некорректный JSON")
        return payload
    except requests.RequestException as exc:
        details = str(exc).lower()
        if "name resolution" in details or "failed to resolve" in details or "getaddrinfo" in details:
            raise ScannerError("Не удаётся разрешить адрес Binance. Проверьте DNS, интернет или VPN") from None
        if "ssl" in details or "tls" in details or "connection reset" in details:
            raise ScannerError("HTTPS-соединение с Binance сброшено сетью") from None
        raise ScannerError(f"Сетевая ошибка: {exc.__class__.__name__}") from None


def get_account_balance() -> tuple[Decimal, Decimal]:
    balances = _request_json("GET", "/fapi/v2/balance", signed=True)
    usdt = next((item for item in balances if item.get("asset") == "USDT"), None)
    if not usdt:
        return Decimal("0"), Decimal("0")
    return Decimal(usdt.get("balance", "0")), Decimal(usdt.get("availableBalance", "0"))


def get_open_positions() -> list[dict[str, Any]]:
    positions = _request_json("GET", "/fapi/v2/positionRisk", signed=True)
    return [item for item in positions if Decimal(item.get("positionAmt", "0")) != 0]


def get_symbol_rules(symbol: str) -> tuple[Decimal, Decimal, Decimal, Decimal]:
    markets = load_markets()
    market = markets.get(symbol)
    if not market:
        raise ScannerError(f"Контракт {symbol} отсутствует в списке активных рынков")
    filters = {item["filterType"]: item for item in market.get("filters", [])}
    lot = filters.get("MARKET_LOT_SIZE") or filters.get("LOT_SIZE")
    price_filter = filters.get("PRICE_FILTER")
    if not lot or not price_filter:
        raise ScannerError(f"Не удалось загрузить фильтры размера/цены для {symbol}")
    min_notional = filters.get("MIN_NOTIONAL") or filters.get("NOTIONAL") or {}
    notional_value = min_notional.get("notional", min_notional.get("minNotional", "5"))
    return (
        Decimal(lot["stepSize"]),
        Decimal(price_filter["tickSize"]),
        Decimal(lot["minQty"]),
        Decimal(str(notional_value)),
    )


def round_to_step(value: Decimal, step: Decimal) -> Decimal:
    return (value / step).to_integral_value(rounding=ROUND_DOWN) * step


def format_decimal(value: Decimal) -> str:
    return format(value.normalize(), "f")


def send_telegram_text(text: str, chat_id: str | int | None = None) -> bool:
    target_chat_id = chat_id if chat_id is not None else TELEGRAM_CHAT_ID
    if not TELEGRAM_TOKEN or not target_chat_id:
        log.warning("Telegram не настроен: событие осталось только в терминале")
        return False
    try:
        response = requests.post(
            f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage",
            json={"chat_id": target_chat_id, "text": text},
            timeout=(TELEGRAM_CONNECT_TIMEOUT_SECONDS, TELEGRAM_READ_TIMEOUT_SECONDS),
        )
        response.raise_for_status()
        if not response.json().get("ok"):
            log.error("Telegram Bot API отклонил сообщение; проверьте права бота и ID канала")
            return False
        return True
    except requests.ReadTimeout:
        log.error("Telegram не подтвердил отправку; сообщение могло дойти, повтор не выполняю")
    except requests.RequestException as exc:
        log.error("Ошибка соединения с Telegram: %s", exc.__class__.__name__)
    except ValueError:
        log.error("Telegram вернул некорректный ответ")
    return False


def handle_telegram_update(update: dict[str, Any]) -> None:
    message = update.get("message")
    if not isinstance(message, dict):
        return
    sender = message.get("from") or {}
    chat = message.get("chat") or {}
    user_id = sender.get("id")
    chat_id = chat.get("id")
    text = str(message.get("text") or "").strip()
    if user_id is None or chat_id is None or not text.startswith("/"):
        return

    command = text.split(maxsplit=1)[0].split("@", 1)[0].lower()
    if command == "/id":
        send_telegram_text(f"Ваш Telegram user ID: {user_id}", chat_id)
        return

    if not TELEGRAM_CONTROL_USER_ID:
        send_telegram_text("Управление не настроено. Добавьте TELEGRAM_CONTROL_USER_ID в .env.", chat_id)
        return
    if str(user_id) != TELEGRAM_CONTROL_USER_ID:
        log.warning("Отклонена Telegram-команда от неавторизованного user ID")
        return

    if command in {"/help", "/commands"}:
        send_telegram_text(
            "Команды управления:\n"
            "/status — состояние бота и позиции\n"
            "/positions — открытые позиции\n"
            "/pause или /stop — запретить новые входы\n"
            "/resume или /start — разрешить новые входы",
            chat_id,
        )
    elif command in {"/pause", "/stop"}:
        with _TRADING_STATE_LOCK:
            _TRADING_PAUSED.set()
        send_telegram_text("⏸ Новые сделки приостановлены. Открытые позиции не закрываю.", chat_id)
    elif command in {"/resume", "/start"}:
        with _TRADING_STATE_LOCK:
            _TRADING_PAUSED.clear()
        send_telegram_text("▶️ Торговля возобновлена. Новые входы разрешены.", chat_id)
    elif command == "/status":
        status = "ПАУЗА: новые входы запрещены" if _TRADING_PAUSED.is_set() else "АКТИВЕН: новые входы разрешены"
        try:
            positions = get_open_positions()
            status += f"\nОткрытых позиций: {len(positions)}/{MAX_OPEN_POSITIONS}"
        except ScannerError:
            status += "\nНе удалось получить список позиций с Binance."
        status += f"\nСтратегия: {strategy_title()}\nRSI: {TIMEFRAME} ({RSI_PERIOD}, {RSI_BUY}/{RSI_SELL})"
        send_telegram_text(status, chat_id)
    elif command == "/positions":
        try:
            positions = get_open_positions()
        except ScannerError as exc:
            send_telegram_text(f"Не удалось загрузить позиции: {exc}", chat_id)
            return
        if not positions:
            send_telegram_text("Открытых позиций нет.", chat_id)
            return
        lines = ["Открытые позиции:"]
        for position in positions:
            amount = Decimal(str(position.get("positionAmt", "0")))
            direction = "LONG" if amount > 0 else "SHORT"
            unrealized = Decimal(str(position.get("unRealizedProfit", "0")))
            lines.append(
                f"{position['symbol']} · {direction} · qty {abs(amount)} · "
                f"вход {position.get('entryPrice', 'n/a')} · PnL {unrealized:+.2f} USDT"
            )
        send_telegram_text("\n".join(lines), chat_id)
    else:
        send_telegram_text("Неизвестная команда. Отправьте /help.", chat_id)


def telegram_control_loop() -> None:
    endpoint = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/getUpdates"
    params: dict[str, Any] = {"timeout": 0, "offset": -1, "allowed_updates": json.dumps(["message"])}
    try:
        response = requests.get(endpoint, params=params, timeout=(TELEGRAM_CONNECT_TIMEOUT_SECONDS, 5))
        payload = response.json()
        updates = payload.get("result", []) if payload.get("ok") else []
        if updates:
            offset = max(int(update["update_id"]) for update in updates) + 1
        else:
            offset = 0
    except (requests.RequestException, ValueError, TypeError, KeyError) as exc:
        log.warning("Не удалось подготовить Telegram polling: %s", exc.__class__.__name__)
        offset = 0

    while True:
        try:
            response = requests.get(
                endpoint,
                params={"timeout": 25, "offset": offset, "allowed_updates": json.dumps(["message"])},
                timeout=(TELEGRAM_CONNECT_TIMEOUT_SECONDS, 35),
            )
            response.raise_for_status()
            payload = response.json()
            if not payload.get("ok"):
                raise ScannerError("Telegram getUpdates вернул ошибку")
            for update in payload.get("result", []):
                offset = max(offset, int(update.get("update_id", 0)) + 1)
                handle_telegram_update(update)
        except (requests.RequestException, ValueError, ScannerError, TypeError) as exc:
            log.warning("Telegram control polling error: %s", exc.__class__.__name__)
            time.sleep(3)


def start_telegram_control() -> None:
    global _TELEGRAM_CONTROL_THREAD
    if not TELEGRAM_TOKEN:
        log.warning("Telegram bot token отсутствует; удалённое управление отключено")
        return
    if _TELEGRAM_CONTROL_THREAD is not None and _TELEGRAM_CONTROL_THREAD.is_alive():
        return
    _TELEGRAM_CONTROL_THREAD = threading.Thread(
        target=telegram_control_loop,
        name="telegram-control",
        daemon=True,
    )
    _TELEGRAM_CONTROL_THREAD.start()


def format_fill_commission(fills: list[dict[str, Any]]) -> str | None:
    totals: dict[str, Decimal] = {}
    for fill in fills:
        asset = str(fill.get("commissionAsset") or "").strip()
        if not asset or fill.get("commission") is None:
            continue
        totals[asset] = totals.get(asset, Decimal("0")) + abs(Decimal(str(fill["commission"])))
    if not totals:
        return None
    return ", ".join(f"{amount.normalize():f} {asset}" for asset, amount in sorted(totals.items()))


def fetch_trade_close_details(
    trade: dict[str, Any],
    closed_at_ms: int,
) -> tuple[Decimal, Decimal, Decimal, Decimal | None, str | None]:
    params = {
        "symbol": trade["symbol"],
        "startTime": int(trade["opened_at_ms"]),
        "endTime": closed_at_ms,
        "limit": 1000,
    }
    income_records = _request_json("GET", "/fapi/v1/income", params, signed=True)
    relevant_income = [
        record for record in income_records
        if record.get("incomeType") in {"REALIZED_PNL", "COMMISSION", "FUNDING_FEE"}
    ] if isinstance(income_records, list) else []
    if not any(record.get("incomeType") == "REALIZED_PNL" for record in relevant_income):
        raise ScannerError(f"Binance пока не вернул realized PnL для {trade['symbol']}")
    totals = aggregate_income_records(relevant_income)
    user_trades = _request_json("GET", "/fapi/v1/userTrades", params, signed=True)
    close_is_buyer = trade["side"] == "SHORT"
    close_fills = [
        fill for fill in user_trades
        if bool(fill.get("buyer")) == close_is_buyer
        and int(fill.get("time", 0)) >= int(trade["opened_at_ms"])
    ] if isinstance(user_trades, list) else []
    closing_commission = format_fill_commission(close_fills)
    close_quantity = sum((Decimal(str(fill["qty"])) for fill in close_fills), Decimal("0"))
    exit_price = None
    if close_quantity > 0:
        quote_total = sum(
            (
                Decimal(
                    str(
                        fill.get("quoteQty")
                        or Decimal(str(fill["qty"])) * Decimal(str(fill["price"]))
                    )
                )
                for fill in close_fills
            ),
            Decimal("0"),
        )
        exit_price = quote_total / close_quantity
    return (
        totals["realized_pnl"],
        totals["commission"],
        totals["funding"],
        exit_price,
        closing_commission,
    )


def close_ledger_trade(trade: dict[str, Any], closed_at_ms: int) -> bool:
    try:
        realized_pnl, commission, funding, exit_price, closing_commission = fetch_trade_close_details(
            trade,
            closed_at_ms,
        )
    except ScannerError as exc:
        log.error("Не удалось загрузить итог PnL %s; повторю позже: %s", trade["symbol"], exc)
        return False
    TRADE_LEDGER.close_trade(
        int(trade["id"]),
        closed_at_ms,
        exit_price,
        realized_pnl,
        commission,
        funding,
        closing_commission,
    )
    net_pnl = realized_pnl - commission + funding
    send_telegram_text(format_closed_trade_message(
        trade["symbol"],
        trade["side"],
        Decimal(str(trade["entry_price"])),
        exit_price,
        closed_at_ms,
        net_pnl,
        REPORT_TIMEZONE,
    ))
    return True


def report_periods(now: datetime | None = None) -> list[tuple[str, datetime, datetime, str]]:
    zone = ZoneInfo(REPORT_TIMEZONE)
    current = (now or datetime.now(zone)).astimezone(zone)
    current_hour = current.replace(minute=0, second=0, microsecond=0)
    previous_hour = current_hour - timedelta(hours=1)
    periods = [
        (
            f"hour:{previous_hour.isoformat()}",
            previous_hour,
            current_hour,
            f"Почасовой отчет {previous_hour.strftime('%Y-%m-%d %H:%M')} - {current_hour.strftime('%H:%M %Z')}",
        )
    ]
    if current.hour == 0:
        previous_day = current.replace(hour=0, minute=0, second=0, microsecond=0) - timedelta(days=1)
        day_end = previous_day + timedelta(days=1)
        periods.append((
            f"day:{previous_day.date().isoformat()}",
            previous_day,
            day_end,
            f"Итог дня {previous_day.date().isoformat()}",
        ))
    return periods


def send_due_reports(now: datetime | None = None) -> None:
    global _LAST_REPORT_CHECK
    current_monotonic = time.monotonic()
    if current_monotonic - _LAST_REPORT_CHECK < 30:
        return
    _LAST_REPORT_CHECK = current_monotonic

    for report_key, period_start, period_end, title in report_periods(now):
        if TRADE_LEDGER.report_was_sent(report_key):
            continue
        start_ms = int(period_start.astimezone(timezone.utc).timestamp() * 1000)
        end_ms = int(period_end.astimezone(timezone.utc).timestamp() * 1000)
        try:
            report_data = fetch_exchange_report_data(start_ms, end_ms)
        except ScannerError as exc:
            log.error("Не удалось получить биржевую отчетность за %s: %s", report_key, exc)
            continue
        report_text = (
            format_daily_exchange_report(title, report_data)
            if report_key.startswith("day:")
            else format_hourly_exchange_report(title, report_data)
        )
        if report_key.startswith("day:"):
            csv_content = build_exchange_csv_report(report_data)
            report_dir = DATA_DIR / "reports"
            report_dir.mkdir(parents=True, exist_ok=True)
            csv_path = report_dir / f"trades-{period_start.date().isoformat()}.csv"
            csv_path.write_text(csv_content, encoding="utf-8-sig")
        if send_telegram_text(report_text):
            TRADE_LEDGER.mark_report_sent(report_key, int(time.time() * 1000))


def fetch_exchange_report_data(start_ms: int, end_ms: int) -> dict[str, Any]:
    income_records = fetch_binance_time_range(
        "/fapi/v1/income", {}, start_ms, end_ms, "tranId"
    )

    realized_symbols = sorted({
        str(record["symbol"])
        for record in income_records
        if record.get("incomeType") == "REALIZED_PNL" and record.get("symbol")
    })
    fills: list[dict[str, Any]] = []
    for symbol in realized_symbols:
        symbol_fills = fetch_binance_time_range(
            "/fapi/v1/userTrades", {"symbol": symbol}, start_ms, end_ms, "id"
        )
        fills.extend(symbol_fills)
    return build_exchange_report_data(income_records, fills)


def fetch_binance_time_range(
    path: str,
    base_params: dict[str, Any],
    start_ms: int,
    end_ms: int,
    identity_key: str,
    limit: int = 1000,
) -> list[dict[str, Any]]:
    payload = _request_json(
        "GET",
        path,
        {**base_params, "startTime": start_ms, "endTime": end_ms, "limit": limit},
        signed=True,
    )
    if not isinstance(payload, list):
        raise ScannerError(f"Binance вернул некорректный ответ для {path}")
    if len(payload) < limit:
        return payload
    if end_ms - start_ms <= 1:
        raise ScannerError(f"Слишком много записей в одном миллисекундном окне {path}")

    midpoint = (start_ms + end_ms) // 2
    first_half = fetch_binance_time_range(path, base_params, start_ms, midpoint, identity_key, limit)
    second_half = fetch_binance_time_range(path, base_params, midpoint + 1, end_ms, identity_key, limit)
    unique_records: dict[str, dict[str, Any]] = {}
    for record in (*first_half, *second_half):
        identity = record.get(identity_key)
        if identity is None:
            identity = repr(sorted(record.items()))
        unique_records[str(identity)] = record
    return list(unique_records.values())


def reconcile_closed_trade(symbol: str, closed_at_ms: int) -> bool:
    trade = TRADE_LEDGER.get_open_trade(symbol)
    if trade is None:
        return True
    if not close_ledger_trade(trade, closed_at_ms):
        _PENDING_CLOSED_TRADES[symbol] = (trade, closed_at_ms)
        return False
    _PENDING_CLOSED_TRADES.pop(symbol, None)
    return True


def retry_pending_trade_closures() -> None:
    for symbol, (trade, closed_at_ms) in list(_PENDING_CLOSED_TRADES.items()):
        if close_ledger_trade(trade, closed_at_ms):
            _PENDING_CLOSED_TRADES.pop(symbol, None)


def cancel_algo_orders(symbol: str, algo_ids: list[int]) -> None:
    for algo_id in algo_ids:
        try:
            _request_json(
                "DELETE",
                "/fapi/v1/algoOrder",
                {"symbol": symbol, "algoId": algo_id},
                signed=True,
            )
        except ScannerError as exc:
            if any(code in str(exc) for code in ("-2011", "-2013")):
                log.info("Algo order %s для %s уже исполнен или удалён", algo_id, symbol)
                continue
            raise


def close_position_market(symbol: str, position_amount: Decimal, quantity_step: Decimal) -> None:
    side = "SELL" if position_amount > 0 else "BUY"
    close_quantity = round_to_step(abs(position_amount), quantity_step)
    if close_quantity <= 0:
        raise ScannerError(f"Не удалось округлить аварийное закрытие позиции {symbol}")
    entry_order = _request_json(
        "POST",
        "/fapi/v1/order",
        {
            "symbol": symbol,
            "side": side,
            "type": "MARKET",
            "quantity": format_decimal(close_quantity),
            "reduceOnly": "true",
        },
        signed=True,
    )


def set_isolated_and_leverage(symbol: str) -> None:
    try:
        _request_json(
            "POST", "/fapi/v1/marginType",
            {"symbol": symbol, "marginType": "ISOLATED"}, signed=True,
        )
    except ScannerError as exc:
        if "-4046" not in str(exc):
            raise
    _request_json("POST", "/fapi/v1/leverage", {"symbol": symbol, "leverage": LEVERAGE}, signed=True)


def submit_entry_and_brackets(signal: dict[str, Any]) -> dict[str, Any]:
    if _TRADING_PAUSED.is_set():
        raise ScannerError("Торговля приостановлена через Telegram")
    if not ENABLE_LIVE_TRADING:
        raise ScannerError("Live-сделки отключены; установите ROBOT_ENABLE_LIVE_TRADING=true только после явного подтверждения")
    if urlparse(FUTURES_BASE_URL).hostname != urlparse("https://fapi.binance.com").hostname:
        raise ScannerError("Блокировка безопасности: URL Binance Futures не является production API")
    if not API_KEY or not API_SECRET:
        raise ScannerError("Укажите Binance Futures API keys в .env")

    symbol = signal["symbol"]
    existing_positions = get_open_positions()
    validate_position_slot(existing_positions, symbol)

    total_balance, available_balance = get_account_balance()
    position_budget = position_margin_budget(total_balance, available_balance)

    step_size, tick_size, min_quantity, min_notional = get_symbol_rules(symbol)
    price = Decimal(str(signal["price"]))
    quantity = round_to_step(position_budget * LEVERAGE / price, step_size)
    if quantity < min_quantity or quantity * price < min_notional:
        raise ScannerError(
            f"Размер позиции не проходит MARKET_LOT_SIZE/MIN_NOTIONAL: "
            f"qty={quantity}, marginBudget={position_budget}, minQty={min_quantity}, "
            f"notional={quantity * price}, minNotional={min_notional}"
        )

    if _TRADING_PAUSED.is_set():
        raise ScannerError("Торговля приостановлена через Telegram")
    set_isolated_and_leverage(symbol)
    entry_side = "BUY" if signal["signal"] == "BUY" else "SELL"
    opened_at_ms = int(time.time() * 1000)
    with _TRADING_STATE_LOCK:
        if _TRADING_PAUSED.is_set():
            raise ScannerError("Торговля приостановлена через Telegram")
        entry_order = _request_json(
            "POST",
            "/fapi/v1/order",
            {"symbol": symbol, "side": entry_side, "type": "MARKET", "quantity": format_decimal(quantity)},
            signed=True,
        )
    log.info("Входной market-ордер отправлен: %s %s qty=%s leverage=%dx", symbol, entry_side, quantity, LEVERAGE)

    entry_order_id = entry_order.get("orderId") if isinstance(entry_order, dict) else None
    opening_commission: str | None = None
    if entry_order_id is not None:
        try:
            opening_fills = _request_json(
                "GET",
                "/fapi/v1/userTrades",
                {"symbol": symbol, "orderId": entry_order_id},
                signed=True,
            )
            opening_commission = format_fill_commission(opening_fills if isinstance(opening_fills, list) else [])
        except ScannerError as exc:
            log.warning("Не удалось получить комиссию открытия %s order=%s: %s", symbol, entry_order_id, exc)

    position: dict[str, Any] | None = None
    for _ in range(10):
        position = next((item for item in get_open_positions() if item["symbol"] == symbol), None)
        if position:
            break
        time.sleep(0.5)
    if not position:
        raise ScannerError(f"Ордер отправлен, но позиция {symbol} не появилась в positionRisk")

    actual_amount = Decimal(position["positionAmt"])
    entry_price = Decimal(position["entryPrice"])
    if actual_amount == 0:
        raise ScannerError(f"Позиция {symbol} имеет нулевой размер")

    is_long = actual_amount > 0
    tp_price = calculate_take_profit_price(
        entry_price,
        actual_amount,
        LEVERAGE,
        TP_ROI_PERCENT,
        tick_size,
    )
    close_side = "SELL" if is_long else "BUY"
    bracket_algo_ids: list[int] = []

    try:
        order = _request_json(
            "POST",
            "/fapi/v1/algoOrder",
            {
                "algoType": "CONDITIONAL",
                "symbol": symbol,
                "side": close_side,
                "type": "TAKE_PROFIT_MARKET",
                "triggerPrice": format_decimal(tp_price),
                "closePosition": "true",
                "workingType": "MARK_PRICE",
            },
            signed=True,
        )
        bracket_algo_ids.append(int(order["algoId"]))
    except Exception:
        log.exception("Не удалось установить TP для %s; отменяю свой условный ордер и закрываю позицию", symbol)
        try:
            cancel_algo_orders(symbol, bracket_algo_ids)
        finally:
            close_position_market(symbol, actual_amount, step_size)
        raise

    return {
        "symbol": symbol,
        "side": "LONG" if is_long else "SHORT",
        "entry": entry_price,
        "qty": abs(actual_amount),
        "take_profit": tp_price,
        "stop_loss": None,
        "bracket_algo_ids": bracket_algo_ids,
        "leverage": LEVERAGE,
        "opened_at_ms": opened_at_ms,
        "commission_open": opening_commission,
        "margin": abs(actual_amount) * entry_price / Decimal(LEVERAGE),
    }


def wait_for_position_close(
    symbol: str,
    side: str,
    bracket_algo_ids: list[int] | None = None,
) -> None:
    log.info("Жду закрытия позиции %s %s; повторное сканирование пока остановлено", symbol, side)
    while True:
        try:
            send_due_reports()
            retry_pending_trade_closures()
            position = next((item for item in get_open_positions() if item["symbol"] == symbol), None)
            if position is None:
                if bracket_algo_ids:
                    cancel_algo_orders(symbol, bracket_algo_ids)
                    log.info("Позиция %s закрыта; очищены собственные условные ордера", symbol)
                else:
                    log.info("Ранее открытая позиция %s закрыта; пользовательские ордера не менял", symbol)
                reconcile_closed_trade(symbol, int(time.time() * 1000))
                start_symbol_cooldown(symbol)
                return
            amount = Decimal(position["positionAmt"])
            unrealized = Decimal(position.get("unRealizedProfit", "0"))
            log.info("Позиция %s ещё открыта: amount=%s unrealizedPnL=%s", symbol, amount, unrealized)
            time.sleep(POSITION_POLL_SECONDS)
        except KeyboardInterrupt:
            raise
        except Exception as exc:
            log.error("Не удалось проверить позицию %s: %s", symbol, exc)
            time.sleep(POSITION_POLL_SECONDS)


def run_cycle() -> bool:
    """Returns True if it waited for an open position to close."""
    global _TRACKED_OPEN_SYMBOLS
    send_due_reports()
    retry_pending_trade_closures()
    if ENABLE_LIVE_TRADING:
        existing_positions = get_open_positions()
        open_symbols = {item["symbol"] for item in existing_positions}
        if _TRACKED_OPEN_SYMBOLS is None:
            persisted_symbols = {trade["symbol"] for trade in TRADE_LEDGER.open_trades()}
            for symbol in persisted_symbols - open_symbols:
                reconcile_closed_trade(symbol, int(time.time() * 1000))
                start_symbol_cooldown(symbol)
            _TRACKED_OPEN_SYMBOLS = open_symbols
        else:
            closed_symbols = _TRACKED_OPEN_SYMBOLS - open_symbols
            for symbol in closed_symbols:
                reconcile_closed_trade(symbol, int(time.time() * 1000))
                start_symbol_cooldown(symbol)
        _TRACKED_OPEN_SYMBOLS = open_symbols

        if existing_positions:
            log.info(
                "Открытых позиций: %d/%d (%s)",
                len(existing_positions),
                MAX_OPEN_POSITIONS,
                ", ".join(sorted(open_symbols)),
            )
        if len(existing_positions) >= MAX_OPEN_POSITIONS:
            log.info("Лимит открытых позиций достигнут; проверю их снова через %d сек", POSITION_POLL_SECONDS)
            time.sleep(POSITION_POLL_SECONDS)
            return True

    else:
        existing_positions = []
        open_symbols = set()

    if _TRADING_PAUSED.is_set():
        log.info("Telegram-пауза активна; новые входы не сканирую")
        return False

    results = scan_once(
        stop_on_first_signal=ENABLE_LIVE_TRADING,
        excluded_symbols=open_symbols,
    )
    signals = [item for item in results if item.get("state") == "signal"]
    errors = sum(item.get("state") == "error" for item in results)
    log.info("Проверка завершена: пар=%d, сигналов=%d, ошибок=%d", len(results), len(signals), errors)

    if not signals:
        log.info("Сигналов нет")

    if not ENABLE_LIVE_TRADING or not signals:
        return False

    signal = signals[0]
    log.info("Для последовательного режима выбрана одна сделка: %s %s", signal["symbol"], signal["signal"])
    try:
        trade = submit_entry_and_brackets(signal)
    except Exception:
        log.exception("Не удалось открыть live-сделку %s", signal["symbol"])
        return False

    if _TRACKED_OPEN_SYMBOLS is None:
        _TRACKED_OPEN_SYMBOLS = set()
    _TRACKED_OPEN_SYMBOLS.add(trade["symbol"])
    TRADE_LEDGER.record_open_trade(
        symbol=trade["symbol"],
        side=trade["side"],
        quantity=trade["qty"],
        entry_price=trade["entry"],
        opened_at_ms=trade["opened_at_ms"],
        commission_open=trade["commission_open"],
    )
    send_telegram_text(format_open_trade_message(
        trade["symbol"],
        trade["side"],
        Decimal(str(trade["margin"])),
        Decimal(str(trade["entry"])),
        int(trade["opened_at_ms"]),
        REPORT_TIMEZONE,
    ))

    log.info(
        "Позиция открыта: %(symbol)s %(side)s entry=%(entry)s qty=%(qty)s "
        "leverage=%(leverage)sx TP=%(take_profit)s SL=ручной",
        trade,
    )
    return False


def load_markets() -> dict[str, dict[str, Any]]:
    log.info("Запрашиваю список фьючерсных контрактов: %s/fapi/v1/exchangeInfo", FUTURES_BASE_URL)
    payload = request_json("/fapi/v1/exchangeInfo")
    markets = {
        item["symbol"]: item
        for item in payload.get("symbols", [])
        if market_is_supported(item)
    }
    if not markets:
        raise ScannerError("В ответе Binance не найдено активных USDT perpetual контрактов")
    log.info("Активных USDT perpetual контрактов: %d", len(markets))
    return markets


def load_tickers() -> dict[str, dict[str, Any]]:
    log.info("Запрашиваю суточные тикеры")
    payload = request_json("/fapi/v1/ticker/24hr")
    return {
        item["symbol"]: item
        for item in payload
        if isinstance(item, dict) and "symbol" in item
    }


def load_mark_prices() -> dict[str, float]:
    payload = request_json("/fapi/v1/premiumIndex")
    records = payload if isinstance(payload, list) else [payload]
    prices: dict[str, float] = {}
    for record in records:
        if not isinstance(record, dict) or not record.get("symbol"):
            continue
        try:
            mark_price = float(record["markPrice"])
        except (KeyError, TypeError, ValueError):
            continue
        if math.isfinite(mark_price) and mark_price > 0:
            prices[str(record["symbol"])] = mark_price
    if not prices:
        raise ScannerError("Binance не вернул mark price; блокирую scan по фильтру риска")
    return prices


def mark_last_deviation_percent(mark_price: float, last_price: float) -> float | None:
    if not math.isfinite(mark_price) or not math.isfinite(last_price) or mark_price <= 0 or last_price <= 0:
        return None
    return abs(mark_price - last_price) / last_price * 100


def mark_last_filter_reason(
    deviation_percent: float | None,
    max_deviation_percent: float = MARK_LAST_MAX_DEVIATION_PERCENT,
) -> str | None:
    if deviation_percent is None or deviation_percent >= max_deviation_percent:
        return "mark_last_deviation"
    return None


def recent_volatility_percent(candles: list[dict[str, Any]]) -> float | None:
    recent = candles[-5:]
    if len(recent) < 2:
        return None
    closes = [float(candle["close"]) for candle in recent]
    highs = [float(candle["high"]) for candle in recent]
    lows = [float(candle["low"]) for candle in recent]
    if any(not math.isfinite(value) or value <= 0 for value in (*closes, *highs, *lows)):
        return None

    five_minute_range = (max(highs) - min(lows)) / closes[-1] * 100
    one_minute_jumps = [
        abs(current - previous) / previous * 100
        for previous, current in zip(closes, closes[1:])
    ]
    return max(five_minute_range, *one_minute_jumps)


def market_risk_filter_reason(symbol: str, ticker: dict[str, Any]) -> str | None:
    mark_price = _MARK_PRICE_BY_SYMBOL.get(symbol)
    try:
        last_price = float(ticker.get("lastPrice") or 0)
    except (TypeError, ValueError):
        last_price = 0.0
    if mark_price is None:
        return "mark_price_unavailable"

    deviation = mark_last_deviation_percent(mark_price, last_price)
    reason = mark_last_filter_reason(deviation)
    if reason:
        return reason

    current_monotonic = time.monotonic()
    cooldown_expires = _VOLATILITY_COOLDOWNS.get(symbol)
    if cooldown_expires is not None:
        if current_monotonic < cooldown_expires:
            return "volatility_cooldown"
        _VOLATILITY_COOLDOWNS.pop(symbol, None)

    payload = request_json(
        "/fapi/v1/klines",
        {"symbol": symbol, "interval": "1m", "limit": 6},
    )
    if not isinstance(payload, list) or len(payload) < 6:
        return "volatility_data_unavailable"
    volatility = recent_volatility_percent(_closed_candles(payload))
    if volatility is None:
        return "volatility_data_unavailable"
    if volatility >= MAX_5M_MOVE_PERCENT:
        _VOLATILITY_COOLDOWNS[symbol] = current_monotonic + VOLATILITY_COOLDOWN_SECONDS
        return "high_volatility"
    return None


def calculate_rsi(closes: list[float], period: int = RSI_PERIOD) -> float | None:
    if period < 1 or len(closes) < period + 1:
        return None

    changes = [current - previous for previous, current in zip(closes, closes[1:])]
    initial = changes[:period]
    average_gain = sum(max(change, 0.0) for change in initial) / period
    average_loss = sum(max(-change, 0.0) for change in initial) / period

    for change in changes[period:]:
        average_gain = (average_gain * (period - 1) + max(change, 0.0)) / period
        average_loss = (average_loss * (period - 1) + max(-change, 0.0)) / period

    if average_loss == 0:
        return 100.0 if average_gain > 0 else 50.0
    relative_strength = average_gain / average_loss
    return 100.0 - 100.0 / (1.0 + relative_strength)


def calculate_rsi_series(closes: list[float], period: int) -> list[float | None]:
    return [calculate_rsi(closes[:index + 1], period) for index in range(len(closes))]


def calculate_ema_series(values: list[float], period: int) -> list[float | None]:
    result: list[float | None] = [None] * len(values)
    if period < 1 or len(values) < period:
        return result

    current = sum(values[:period]) / period
    result[period - 1] = current
    multiplier = 2 / (period + 1)
    for index in range(period, len(values)):
        current = (values[index] - current) * multiplier + current
        result[index] = current
    return result


def timeframe_milliseconds(timeframe: str) -> int:
    units = {"m": 60_000, "h": 3_600_000, "d": 86_400_000, "w": 604_800_000}
    try:
        amount = int(timeframe[:-1])
        unit = timeframe[-1]
        return amount * units[unit]
    except (ValueError, KeyError, IndexError):
        raise ScannerError(f"Неподдерживаемый таймфрейм: {timeframe}") from None


def align_indicator_values(
    candles: list[dict[str, Any]],
    source_candles: list[dict[str, Any]],
    values: list[float | None],
    source_timeframe: str,
) -> list[float | None]:
    source_close_times = [
        int(candle["open_time"]) + timeframe_milliseconds(source_timeframe)
        for candle in source_candles
    ]
    source_index = 0
    current_value: float | None = None
    aligned: list[float | None] = []
    for candle in candles:
        candle_time = int(candle["open_time"])
        while source_index < len(source_close_times) and source_close_times[source_index] <= candle_time:
            current_value = values[source_index]
            source_index += 1
        aligned.append(current_value)
    return aligned


def _closed_candles(payload: list[list[Any]]) -> list[dict[str, Any]]:
    return [
        {
            "open_time": int(candle[0]),
            "high": float(candle[2]),
            "low": float(candle[3]),
            "close": float(candle[4]),
        }
        for candle in payload[:-1]
    ]


def inspect_psar_symbol(
    symbol: str,
    ticker: dict[str, Any],
    volume: float,
) -> dict[str, Any]:
    rsi_payload = request_json(
        "/fapi/v1/klines",
        {"symbol": symbol, "interval": TIMEFRAME, "limit": RSI_PERIOD + 16},
    )
    if not isinstance(rsi_payload, list) or len(rsi_payload) < RSI_PERIOD + 2:
        return {"symbol": symbol, "state": "not_enough_candles", "volume": volume}
    rsi_candles = _closed_candles(rsi_payload)
    rsi_values = calculate_rsi_series([candle["close"] for candle in rsi_candles], RSI_PERIOD)

    ema_payload = request_json(
        "/fapi/v1/klines",
        {"symbol": symbol, "interval": EMA_TIMEFRAME, "limit": EMA_PERIOD + 16},
    )
    if not isinstance(ema_payload, list) or len(ema_payload) < EMA_PERIOD + 1:
        return {"symbol": symbol, "state": "not_enough_ema_candles", "volume": volume}
    ema_candles = _closed_candles(ema_payload)
    ema_values = calculate_ema_series([candle["close"] for candle in ema_candles], EMA_PERIOD)

    psar_limit = max(100, min(1500, SCAN_INTERVAL_SECONDS // max(1, timeframe_milliseconds(PSAR_TIMEFRAME) // 1000) + 5))
    psar_payload = request_json(
        "/fapi/v1/klines",
        {"symbol": symbol, "interval": PSAR_TIMEFRAME, "limit": psar_limit},
    )
    if not isinstance(psar_payload, list) or len(psar_payload) < 3:
        return {"symbol": symbol, "state": "not_enough_psar_candles", "volume": volume}
    psar_candles = _closed_candles(psar_payload)
    psar_values = calculate_parabolic_sar(psar_candles, PSAR_START_STEP, maximum_step=PSAR_MAX_STEP)
    aligned_rsi = align_indicator_values(psar_candles, rsi_candles, rsi_values, TIMEFRAME)
    aligned_ema = align_indicator_values(psar_candles, ema_candles, ema_values, EMA_TIMEFRAME)

    state, signal = advance_psar_setup(
        PSAR_SETUPS.load(symbol),
        psar_candles,
        aligned_rsi,
        aligned_ema,
        psar_values,
        buy_threshold=RSI_BUY,
        sell_threshold=RSI_SELL,
        long_cancel_rsi=30.0,
        short_cancel_rsi=70.0,
        start_step=PSAR_START_STEP,
        maximum_step=PSAR_MAX_STEP,
    )
    if signal:
        PSAR_SETUPS.delete(symbol)
    elif state.get("active"):
        PSAR_SETUPS.save(symbol, state)
    else:
        PSAR_SETUPS.delete(symbol)

    return {
        "symbol": symbol,
        "state": "signal" if signal else "watching_psar" if state.get("active") else "checked",
        "price": float(ticker.get("lastPrice") or 0),
        "change_percent": float(ticker.get("priceChangePercent") or 0),
        "volume": volume,
        "rsi": aligned_rsi[-1],
        "ema": aligned_ema[-1],
        "signal": signal["signal"] if signal else None,
    }


def inspect_rsi_ema_symbol(
    symbol: str,
    ticker: dict[str, Any],
    volume: float,
) -> dict[str, Any]:
    rsi_payload = request_json(
        "/fapi/v1/klines",
        {"symbol": symbol, "interval": TIMEFRAME, "limit": RSI_PERIOD + 16},
    )
    if not isinstance(rsi_payload, list) or len(rsi_payload) < RSI_PERIOD + 2:
        return {"symbol": symbol, "state": "not_enough_candles", "volume": volume}
    rsi_candles = _closed_candles(rsi_payload)
    rsi_value = calculate_rsi([candle["close"] for candle in rsi_candles], RSI_PERIOD)

    ema_payload = request_json(
        "/fapi/v1/klines",
        {"symbol": symbol, "interval": EMA_TIMEFRAME, "limit": EMA_PERIOD + 16},
    )
    if not isinstance(ema_payload, list) or len(ema_payload) <= EMA_PERIOD:
        return {"symbol": symbol, "state": "not_enough_ema_candles", "volume": volume}
    ema_closes = [float(candle[4]) for candle in ema_payload[:-1]]
    ema_value = calculate_ema(ema_closes, EMA_PERIOD)
    close_ema_timeframe = ema_closes[-1]
    signal = signal_from_rsi_ema(rsi_value, close_ema_timeframe, ema_value)
    return {
        "symbol": symbol,
        "state": "signal" if signal else "checked",
        "price": float(ticker.get("lastPrice") or 0),
        "change_percent": float(ticker.get("priceChangePercent") or 0),
        "volume": volume,
        "rsi": rsi_value,
        "ema": ema_value,
        "signal": signal,
    }


def inspect_reversal_symbol(
    symbol: str,
    ticker: dict[str, Any],
    volume: float,
) -> dict[str, Any]:
    candles_payload = request_json(
        "/fapi/v1/klines",
        {"symbol": symbol, "interval": TIMEFRAME, "limit": max(RSI_PERIOD + 80, 100)},
    )
    if not isinstance(candles_payload, list) or len(candles_payload) < RSI_PERIOD + 2:
        return {"symbol": symbol, "state": "not_enough_candles", "volume": volume}
    candles = _closed_candles(candles_payload)
    rsi_values = calculate_rsi_series([candle["close"] for candle in candles], RSI_PERIOD)

    ema_payload = request_json(
        "/fapi/v1/klines",
        {"symbol": symbol, "interval": EMA_TIMEFRAME, "limit": EMA_PERIOD + 16},
    )
    if not isinstance(ema_payload, list) or len(ema_payload) <= EMA_PERIOD:
        return {"symbol": symbol, "state": "not_enough_ema_candles", "volume": volume}
    ema_candles = _closed_candles(ema_payload)
    ema_values = calculate_ema_series([candle["close"] for candle in ema_candles], EMA_PERIOD)
    aligned_ema = align_indicator_values(candles, ema_candles, ema_values, EMA_TIMEFRAME)

    state, signal = advance_reversal_setup(
        REVERSAL_SETUPS.load(symbol),
        candles,
        rsi_values,
        aligned_ema,
        buy_threshold=RSI_BUY,
        sell_threshold=RSI_SELL,
        interval_ms=timeframe_milliseconds(TIMEFRAME),
    )
    if state.get("active") or state.get("armed") is False:
        REVERSAL_SETUPS.save(symbol, state)
    else:
        REVERSAL_SETUPS.delete(symbol)

    return {
        "symbol": symbol,
        "state": "signal" if signal else "watching_reversal" if state.get("active") else "checked",
        "price": float(ticker.get("lastPrice") or 0),
        "change_percent": float(ticker.get("priceChangePercent") or 0),
        "volume": volume,
        "rsi": rsi_values[-1],
        "ema": aligned_ema[-1],
        "signal": signal["signal"] if signal else None,
        "stop_price": signal.get("stop_price") if signal else None,
    }


def inspect_symbol(symbol: str, ticker: dict[str, Any]) -> dict[str, Any]:
    try:
        volume = float(ticker.get("quoteVolume") or 0)
    except (TypeError, ValueError):
        volume = 0.0

    watching = (
        SIGNAL_STRATEGY == "rsi_psar" and symbol in PSAR_SETUPS.pending_symbols()
    ) or (
        SIGNAL_STRATEGY == "rsi_ema_reversal" and symbol in REVERSAL_SETUPS.pending_symbols()
    )
    if not math.isfinite(volume) or (volume < MIN_VOLUME_USDT and not watching):
        return {"symbol": symbol, "state": "low_volume", "volume": volume}

    risk_reason = market_risk_filter_reason(symbol, ticker)
    if risk_reason:
        return {
            "symbol": symbol,
            "state": "risk_filtered",
            "risk_reason": risk_reason,
            "volume": volume,
        }

    if SIGNAL_STRATEGY == "rsi_psar":
        return inspect_psar_symbol(symbol, ticker, volume)
    if SIGNAL_STRATEGY == "rsi_ema":
        return inspect_rsi_ema_symbol(symbol, ticker, volume)
    if SIGNAL_STRATEGY == "rsi_ema_reversal":
        return inspect_reversal_symbol(symbol, ticker, volume)

    payload = request_json(
        "/fapi/v1/klines",
        {"symbol": symbol, "interval": TIMEFRAME, "limit": RSI_PERIOD + 16},
    )
    if not isinstance(payload, list) or len(payload) < RSI_PERIOD + 2:
        return {"symbol": symbol, "state": "not_enough_candles", "volume": volume}

    candles = payload[:-1]
    closes = [float(candle[4]) for candle in candles]
    rsi_value = calculate_rsi(closes)
    signal = signal_from_rsi(rsi_value)
    return {
        "symbol": symbol,
        "state": "signal" if signal else "checked",
        "price": float(ticker.get("lastPrice") or 0),
        "change_percent": float(ticker.get("priceChangePercent") or 0),
        "volume": volume,
        "rsi": rsi_value,
        "signal": signal,
    }


def scan_once(
    stop_on_first_signal: bool = False,
    excluded_symbols: set[str] | None = None,
) -> list[dict[str, Any]]:
    global _MARK_PRICE_BY_SYMBOL
    markets = load_markets()
    tickers = load_tickers()
    try:
        _MARK_PRICE_BY_SYMBOL = load_mark_prices()
    except ScannerError as exc:
        log.error("Фильтр mark/last недоступен; scan отменён без сигналов: %s", exc)
        return []
    blacklisted_symbols = load_blacklist_symbols()
    pending_symbols: set[str] = set()
    if SIGNAL_STRATEGY == "rsi_psar":
        pending_symbols = set(PSAR_SETUPS.pending_symbols())
    elif SIGNAL_STRATEGY == "rsi_ema_reversal":
        pending_symbols = set(REVERSAL_SETUPS.pending_symbols())
    eligible = [
        (symbol, ticker)
        for symbol, ticker in tickers.items()
        if symbol in markets
        and symbol not in (excluded_symbols or set())
        and symbol not in blacklisted_symbols
        and not is_symbol_in_cooldown(symbol)
    ]
    pending_candidates = [pair for pair in eligible if pair[0] in pending_symbols]
    new_candidates = [pair for pair in eligible if pair[0] not in pending_symbols]
    new_candidates.sort(key=lambda pair: float(pair[1].get("quoteVolume") or 0), reverse=True)
    candidates = pending_candidates + new_candidates[:MAX_SYMBOLS]
    log.info("Проверяю %d наиболее ликвидных пар; порог объёма %.0f USDT", len(candidates), MIN_VOLUME_USDT)

    results: list[dict[str, Any]] = []
    futures: dict[Any, str] = {}
    executor = ThreadPoolExecutor(max_workers=MAX_WORKERS, thread_name_prefix="market-scan")
    try:
        for symbol, ticker in candidates:
            futures[executor.submit(inspect_symbol, symbol, ticker)] = symbol

        for completed, future in enumerate(as_completed(futures), start=1):
            symbol = futures[future]
            if future.cancelled():
                continue
            try:
                result = future.result()
            except Exception as exc:
                result = {"symbol": symbol, "state": "error", "error": f"{exc.__class__.__name__}: {exc}"}

            results.append(result)
            if result["state"] == "low_volume":
                log.info("[%d/%d] %s пропуск: оборот 24ч %.0f USDT ниже порога", completed, len(candidates), symbol, result["volume"])
            elif result["state"] == "risk_filtered":
                log.info("[%d/%d] %s временно исключена риск-фильтром: %s", completed, len(candidates), symbol, result["risk_reason"])
            elif result["state"] == "signal":
                log.info("[%d/%d] %s сигнал %s RSI=%.2f оборот=%.0f USDT", completed, len(candidates), symbol, result["signal"], result["rsi"], result["volume"])
            elif result["state"] == "watching_psar":
                log.info("[%d/%d] %s под наблюдением: жду разворот PSAR; RSI=%.2f", completed, len(candidates), symbol, result["rsi"])
            elif result["state"] == "watching_reversal":
                log.info("[%d/%d] %s под наблюдением: жду разворотную структуру; RSI=%.2f", completed, len(candidates), symbol, result["rsi"])
            elif result["state"] == "error":
                log.error("[%d/%d] %s ошибка: %s", completed, len(candidates), symbol, result["error"])
            else:
                log.info("[%d/%d] %s проверена; RSI=%s", completed, len(candidates), symbol, result.get("rsi", "недостаточно свечей"))

            if (
                stop_on_first_signal
                and result["state"] == "signal"
                and result["volume"] > MIN_VOLUME_USDT
            ):
                log.info("Найден первый подходящий сигнал %s; прекращаю ожидание остальных пар", symbol)
                break
    finally:
        found_signal = bool(
            results
            and results[-1].get("state") == "signal"
            and results[-1].get("volume", 0) > MIN_VOLUME_USDT
        )
        executor.shutdown(wait=not found_signal, cancel_futures=found_signal)

    results.sort(key=lambda item: item["symbol"])
    return results


def main() -> int:
    global TIMEFRAME, MIN_VOLUME_USDT, MAX_SYMBOLS, RSI_PERIOD, RSI_BUY, RSI_SELL, SIGNAL_STRATEGY
    global SCAN_INTERVAL_SECONDS, ENABLE_LIVE_TRADING, MAX_OPEN_POSITIONS, TP_ROI_PERCENT
    global EMA_PERIOD, EMA_TIMEFRAME, PSAR_TIMEFRAME

    non_interactive = True
    if non_interactive:
        SIGNAL_STRATEGY = "rsi_psar"
        TIMEFRAME = "15m"
        MIN_VOLUME_USDT = 2_000_000.0
        MAX_SYMBOLS = 500
        RSI_PERIOD = 21
        RSI_BUY = 25.0
        RSI_SELL = 75.0
        EMA_PERIOD = 200
        EMA_TIMEFRAME = "1h"
        PSAR_TIMEFRAME = "1m"
        SCAN_INTERVAL_SECONDS = 60
        MAX_OPEN_POSITIONS = 6
        TP_ROI_PERCENT = Decimal("1.5")
        ENABLE_LIVE_TRADING = True
    else:
        SIGNAL_STRATEGY = select_strategy()
        if SIGNAL_STRATEGY in {"rsi_ema", "rsi_ema_reversal", "rsi_psar"}:
            EMA_PERIOD = prompt_int("EMA период", EMA_PERIOD, minimum=2)
            EMA_TIMEFRAME = prompt_text("Таймфрейм EMA", EMA_TIMEFRAME)
        if SIGNAL_STRATEGY == "rsi_psar":
            PSAR_TIMEFRAME = prompt_text("Таймфрейм PSAR", PSAR_TIMEFRAME)

        timeframe = prompt_text("Таймфрейм (5m, 15m, 30m, 1h, 4h)", TIMEFRAME)
        allowed_timeframes = {"5m", "15m", "30m", "1h", "4h"}
        if timeframe not in allowed_timeframes:
            print("Недопустимый таймфрейм, используется 15m")
            timeframe = "15m"

        coin_limit = prompt_int("Сколько монет проверять", min(MAX_SYMBOLS, 500), minimum=1)
        if coin_limit > 500:
            print("Максимум поиска ограничен 500 монетами")
            coin_limit = 500

        minimum_volume = prompt_float("Минимальный оборот 24ч, USDT", MIN_VOLUME_USDT, minimum=0.0)
        rsi_period = prompt_int("RSI период", RSI_PERIOD, minimum=2)
        buy_threshold = prompt_float("BUY RSI ниже", RSI_BUY, minimum=0.0)
        sell_threshold = prompt_float("SELL RSI выше", RSI_SELL, minimum=0.0)
        scan_interval = prompt_int("Интервал после завершения scan, сек", SCAN_INTERVAL_SECONDS, minimum=1)
        balance_splits = prompt_int(
            f"На сколько частей разделить баланс (1-{MAX_BALANCE_SPLITS})",
            MAX_OPEN_POSITIONS,
            minimum=1,
        )
        if balance_splits > MAX_BALANCE_SPLITS:
            print(f"Максимум частей ограничен {MAX_BALANCE_SPLITS}")
            balance_splits = MAX_BALANCE_SPLITS
        tp_roi_percent = Decimal(str(prompt_float("Take-profit ROI, % от маржи сделки", float(TP_ROI_PERCENT), minimum=0.01)))

        print("Режим торговли: 1 — только чтение, 2 — live сделки")
        mode_answer = prompt_text("Выберите режим", "1")
        live_trading = False
        if mode_answer == "2":
            confirmation = prompt_text("Для live ввведите РЕАЛЬНЫЕ СДЕЛКИ", "ОТМЕНА")
            live_trading = confirmation == "РЕАЛЬНЫЕ СДЕЛКИ"
            if not live_trading:
                print("Live-сделки отменены; запуск продолжается только в режиме чтения")

        TIMEFRAME = timeframe
        MAX_SYMBOLS = coin_limit
        MIN_VOLUME_USDT = minimum_volume
        RSI_PERIOD = rsi_period
        RSI_BUY = buy_threshold
        RSI_SELL = sell_threshold
        SCAN_INTERVAL_SECONDS = scan_interval
        MAX_OPEN_POSITIONS = balance_splits
        TP_ROI_PERCENT = tp_roi_percent
        ENABLE_LIVE_TRADING = live_trading

    if MAX_SYMBOLS < 1 or SCAN_INTERVAL_SECONDS < 1 or RSI_PERIOD < 1:
        log.error("Лимит монет, интервал сканирования и RSI должны быть положительными")
        return 2
    if not 1 <= MAX_OPEN_POSITIONS <= MAX_BALANCE_SPLITS:
        log.error("Число частей баланса должно быть от 1 до %d", MAX_BALANCE_SPLITS)
        return 2
    if TP_ROI_PERCENT <= 0:
        log.error("Take-profit ROI должен быть больше 0%%")
        return 2
    if RSI_BUY >= RSI_SELL:
        log.error("BUY RSI должен быть меньше SELL RSI")
        return 2
    if MARK_LAST_MAX_DEVIATION_PERCENT <= 0 or MAX_5M_MOVE_PERCENT <= 0 or VOLATILITY_COOLDOWN_SECONDS < 1:
        log.error("Пороги mark/last, волатильности и cooldown должны быть положительными")
        return 2
    if SIGNAL_STRATEGY not in {"rsi", "rsi_ema", "rsi_ema_reversal", "rsi_psar"}:
        log.error("Неизвестный вариант ROBOT_SIGNAL_STRATEGY; выберите RSI, RSI+EMA, разворот или PSAR")
        return 2
    if ENABLE_LIVE_TRADING and not os.getenv("BINANCE_FUTURES_URL"):
        log.error("Для live-сделок требуется BINANCE_FUTURES_URL в .env")
        return 2
    if ENABLE_LIVE_TRADING and (not API_KEY or not API_SECRET):
        log.error("Для live-сделок укажите BINANCE_API_KEY и BINANCE_API_SECRET в .env")
        return 2

    if ENABLE_LIVE_TRADING:
        offset_ms = sync_server_time_offset()
        log.info("Синхронизация времени Binance выполнена: смещение %+.0f мс", offset_ms)

    start_telegram_control()

    mode = "LIVE trading enabled" if ENABLE_LIVE_TRADING else "read-only scanner"
    log.info(
        f"Старт Binance Futures: режим=%s; стратегия=%s; частей баланса=%d; лимит сделок=%d; TP ROI=%.2f%%; монет=%d; timeframe=%s; плечо=%dx; max mark/last=%.2f%%; max 5m move=%.2f%%",
        mode,
        strategy_title(),
        MAX_OPEN_POSITIONS,
        MAX_OPEN_POSITIONS,
        TP_ROI_PERCENT,
        MAX_SYMBOLS,
        TIMEFRAME,
        LEVERAGE,
        MARK_LAST_MAX_DEVIATION_PERCENT,
        MAX_5M_MOVE_PERCENT,
    )
    if not ENABLE_LIVE_TRADING:
        log.info("Сделки отключены. Сигналы будут видны в терминале и Telegram")
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        log.warning("Telegram не настроен: сигналы будут видны только в терминале")

    while True:
        waited_for_position = False
        try:
            waited_for_position = run_cycle()
        except KeyboardInterrupt:
            log.info("Сканер остановлен пользователем")
            return 0
        except Exception as exc:
            log.error("Ошибка сканирования: %s", exc)

        if waited_for_position:
            continue
        log.info("Следующая проверка через %d сек", SCAN_INTERVAL_SECONDS)
        try:
            time.sleep(SCAN_INTERVAL_SECONDS)
        except KeyboardInterrupt:
            log.info("Сканер остановлен пользователем")
            return 0


def sync_server_time_offset() -> int:
    global _SERVER_TIME_OFFSET_MS
    samples: list[tuple[float, int]] = []
    for _ in range(TIME_SYNC_SAMPLES):
        monotonic_start = time.monotonic()
        local_end_ms = time.time() * 1000
        try:
            server_ms = int(request_json("/fapi/v1/time")["serverTime"])
        except Exception as exc:
            log.debug("Замер времени Binance не удался: %s", exc.__class__.__name__)
            continue
        monotonic_end = time.monotonic()
        round_trip_seconds = monotonic_end - monotonic_start
        samples.append((round_trip_seconds, int(server_ms - local_end_ms)))

    if not samples:
        raise ScannerError("Не удалось синхронизировать время с Binance; проверьте соединение и часы Windows")

    round_trip_seconds, _SERVER_TIME_OFFSET_MS = min(samples, key=lambda sample: sample[0])
    log.info(
        "Смещение времени Binance: %+.0f мс; лучший RTT %.0f мс (%d/%d замеров)",
        _SERVER_TIME_OFFSET_MS,
        round_trip_seconds * 1000,
        len(samples),
        TIME_SYNC_SAMPLES,
    )
    return _SERVER_TIME_OFFSET_MS


if __name__ == "__main__":
    raise SystemExit(main())
