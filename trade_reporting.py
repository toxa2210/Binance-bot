from __future__ import annotations

import csv
import io
import sqlite3
from contextlib import closing
from datetime import datetime, timezone
from decimal import Decimal
from pathlib import Path
from typing import Any

TRADE_CSV_FIELDS = (
    "symbol",
    "order_id",
    "side",
    "quantity",
    "entry_price",
    "exit_price",
    "opened_at_ms",
    "closed_at_ms",
    "commission_open",
    "commission_close",
    "realized_pnl",
    "commission",
    "funding",
    "net_pnl",
)
EXCHANGE_CSV_FIELDS = (
    "symbol",
    "order_id",
    "side",
    "quantity",
    "exit_price",
    "closed_at_ms",
    "realized_pnl",
    "commission",
    "net_pnl_before_funding",
)


def summarize_trades(trades: list[dict[str, Any]]) -> dict[str, Any]:
    net_values = [Decimal(str(trade["net_pnl"])) for trade in trades]
    return {
        "count": len(net_values),
        "wins": sum(value > 0 for value in net_values),
        "losses": sum(value < 0 for value in net_values),
        "net_pnl": sum(net_values, Decimal("0")),
    }


def format_trade_commission(event: str, symbol: str, side: str, commission: str | None) -> str:
    event_name = "открытия" if event.upper() == "OPEN" else "закрытия"
    action = "Открыта" if event.upper() == "OPEN" else "Закрыта"
    fee_text = commission if commission is not None else "пока не получена от Binance"
    return f"{action} позиция {symbol} {side}. Комиссия {event_name}: {fee_text}."


def format_open_trade_message(
    symbol: str,
    side: str,
    margin: Decimal,
    entry_price: Decimal,
    opened_at_ms: int,
    timezone_name: str = "UTC",
) -> str:
    opened_at = format_trade_time(opened_at_ms, timezone_name)
    return "\n".join((
        "🟢 ПОЗИЦИЯ ОТКРЫТА",
        f"{symbol} · {side}",
        f"Внесено: {margin:.2f} USDT",
        f"Вход: {entry_price} USDT",
        f"Время: {opened_at}",
    ))


def format_closed_trade_message(
    symbol: str,
    side: str,
    entry_price: Decimal,
    exit_price: Decimal | None,
    closed_at_ms: int,
    net_pnl: Decimal,
    timezone_name: str = "UTC",
) -> str:
    closed_at = format_trade_time(closed_at_ms, timezone_name)
    outcome = "Прибыль" if net_pnl >= 0 else "Убыток"
    exit_text = f"{exit_price} USDT" if exit_price is not None else "нет данных"
    return "\n".join((
        "✅ ПОЗИЦИЯ ЗАКРЫТА" if net_pnl >= 0 else "🔴 ПОЗИЦИЯ ЗАКРЫТА",
        f"{symbol} · {side}",
        f"Вход: {entry_price} → выход: {exit_text}",
        f"{outcome}: {net_pnl:+.2f} USDT",
        f"Время: {closed_at}",
    ))


def format_hourly_exchange_report(
    title: str,
    report_data: dict[str, Any],
) -> str:
    trades = report_data["trades"]
    income = report_data["income"]
    lines = [title, f"Сделок: {len(trades)} · итог: {income['net_pnl']:+.2f} USDT"]
    if not trades:
        lines.append("Закрытых сделок не было.")
        return "\n".join(lines)

    lines.append("")
    for trade in trades:
        pnl = trade["net_pnl_before_funding"]
        outcome = "Прибыль" if pnl >= 0 else "Убыток"
        lines.append(f"{trade['symbol']} | {trade['side']} | {outcome} {pnl:+.2f} USDT")
    return "\n".join(lines)


def format_daily_exchange_report(title: str, report_data: dict[str, Any]) -> str:
    trades = report_data["trades"]
    net_values = [trade["net_pnl_before_funding"] for trade in trades]
    wins = sum(value > 0 for value in net_values)
    losses = sum(value < 0 for value in net_values)
    income = report_data["income"]
    return "\n".join((
        f"📊 {title}",
        "━━━━━━━━━━━━━━━━",
        f"Заработано: {income['net_pnl']:+.2f} USDT",
        f"Закрыто сделок: {len(trades)}",
        f"Прибыльных: {wins} · убыточных: {losses}",
    ))


def aggregate_income_records(records: list[dict[str, Any]]) -> dict[str, Decimal]:
    totals = {
        "realized_pnl": Decimal("0"),
        "commission": Decimal("0"),
        "funding": Decimal("0"),
    }
    for record in records:
        income = Decimal(str(record.get("income", "0")))
        income_type = record.get("incomeType")
        if income_type == "REALIZED_PNL":
            totals["realized_pnl"] += income
        elif income_type == "COMMISSION":
            totals["commission"] += abs(income)
        elif income_type == "FUNDING_FEE":
            totals["funding"] += income
    totals["net_pnl"] = totals["realized_pnl"] - totals["commission"] + totals["funding"]
    return totals


def build_exchange_report_data(
    income_records: list[dict[str, Any]],
    user_trades: list[dict[str, Any]],
) -> dict[str, Any]:
    income_totals = aggregate_income_records(income_records)
    grouped_trades: dict[tuple[str, str], dict[str, Any]] = {}
    for fill in user_trades:
        realized = Decimal(str(fill.get("realizedPnl", "0")))
        if realized == 0:
            continue
        symbol = str(fill.get("symbol", ""))
        order_id = str(fill.get("orderId", ""))
        key = (symbol, order_id)
        row = grouped_trades.setdefault(key, {
            "symbol": symbol,
            "order_id": order_id,
            "side": "SHORT" if bool(fill.get("buyer")) else "LONG",
            "quantity": Decimal("0"),
            "quote_quantity": Decimal("0"),
            "realized_pnl": Decimal("0"),
            "commission": Decimal("0"),
            "closed_at_ms": int(fill.get("time", 0)),
        })
        quantity = Decimal(str(fill.get("qty", "0")))
        quote_quantity = Decimal(str(fill.get("quoteQty") or quantity * Decimal(str(fill.get("price", "0")))))
        row["quantity"] += quantity
        row["quote_quantity"] += quote_quantity
        row["realized_pnl"] += realized
        row["commission"] += abs(Decimal(str(fill.get("commission", "0"))))
        row["closed_at_ms"] = max(row["closed_at_ms"], int(fill.get("time", 0)))

    trades = []
    for row in grouped_trades.values():
        quantity = row["quantity"]
        exit_price = row["quote_quantity"] / quantity if quantity else Decimal("0")
        trades.append({
            "symbol": row["symbol"],
            "order_id": row["order_id"],
            "side": row["side"],
            "quantity": row["quantity"],
            "exit_price": exit_price,
            "closed_at_ms": row["closed_at_ms"],
            "realized_pnl": row["realized_pnl"],
            "commission": row["commission"],
            "net_pnl_before_funding": row["realized_pnl"] - row["commission"],
        })
    trades.sort(key=lambda trade: (trade["closed_at_ms"], trade["symbol"], trade["order_id"]))
    return {"trades": trades, "income": income_totals}


def format_trade_report(title: str, trades: list[dict[str, Any]], timezone_name: str = "UTC") -> str:
    summary = summarize_trades(trades)
    lines = [
        title,
        f"Закрытых сделок: {summary['count']} | прибыльных: {summary['wins']} | убыточных: {summary['losses']}",
        f"Чистый PnL: {summary['net_pnl']:+f} USDT",
    ]
    if not trades:
        lines.append("За период закрытых сделок не было.")
        return "\n".join(lines)

    lines.append("Сделки:")
    for trade in trades:
        opened_at = format_trade_time(int(trade["opened_at_ms"]), timezone_name)
        closed_at = format_trade_time(int(trade["closed_at_ms"]), timezone_name)
        opening_fee = trade.get("commission_open") or "не получена"
        closing_fee = trade.get("commission_close") or "не получена"
        lines.append(
            f"{trade['symbol']} {trade['side']} qty={trade['quantity']} | "
            f"вход {trade['entry_price']} -> выход {trade['exit_price'] or 'н/д'} | "
            f"PnL {trade['realized_pnl']} комиссия входа {opening_fee}, "
            f"выхода {closing_fee} (всего {trade['commission']}) "
            f"funding {trade['funding']} net {trade['net_pnl']} USDT | "
            f"{opened_at} - {closed_at}"
        )
    return "\n".join(lines)


def format_exchange_report(
    title: str,
    report_data: dict[str, Any],
    timezone_name: str = "UTC",
) -> str:
    trades = report_data["trades"]
    income = report_data["income"]
    summary = summarize_trades([
        {"net_pnl": income["net_pnl"]}
    ])
    lines = [
        title,
        f"Закрытых ордеров: {len(trades)} | прибыльных: "
        f"{sum(trade['net_pnl_before_funding'] > 0 for trade in trades)} | "
        f"убыточных: {sum(trade['net_pnl_before_funding'] < 0 for trade in trades)}",
        f"Realized PnL: {income['realized_pnl']:+f} USDT | комиссии: {income['commission']:.4f} USDT",
        f"Funding: {income['funding']:+f} USDT | чистый результат: {summary['net_pnl']:+f} USDT",
    ]
    if not trades:
        lines.append("За период закрывающих исполнений не найдено.")
        return "\n".join(lines)

    lines.append("Закрывающие исполнения:")
    for trade in trades:
        closed_at = format_trade_time(int(trade["closed_at_ms"]), timezone_name)
        lines.append(
            f"{trade['symbol']} {trade['side']} order={trade['order_id']} "
            f"qty={trade['quantity']} exit≈{trade['exit_price']} | "
            f"realized={trade['realized_pnl']} commission={trade['commission']} "
            f"net без funding={trade['net_pnl_before_funding']} USDT | {closed_at}"
        )
    return "\n".join(lines)


def build_csv_report(trades: list[dict[str, Any]]) -> str:
    output = io.StringIO(newline="")
    writer = csv.DictWriter(output, fieldnames=TRADE_CSV_FIELDS, extrasaction="ignore")
    writer.writeheader()
    writer.writerows(trades)
    return output.getvalue()


def build_exchange_csv_report(report_data: dict[str, Any]) -> str:
    output = io.StringIO(newline="")
    writer = csv.DictWriter(output, fieldnames=EXCHANGE_CSV_FIELDS, extrasaction="ignore")
    writer.writeheader()
    writer.writerows(report_data["trades"])
    writer.writerow({
        "symbol": "TOTAL",
        "realized_pnl": str(report_data["income"]["realized_pnl"]),
        "commission": str(report_data["income"]["commission"]),
        "net_pnl_before_funding": str(report_data["income"]["net_pnl"]),
    })
    return output.getvalue()


def format_trade_time(timestamp_ms: int, timezone_name: str = "UTC") -> str:
    from zoneinfo import ZoneInfo

    moment = datetime.fromtimestamp(timestamp_ms / 1000, tz=timezone.utc)
    return moment.astimezone(ZoneInfo(timezone_name)).isoformat(timespec="seconds")


class TradeLedger:
    def __init__(self, path: str | Path):
        self.path = Path(path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self._initialize()

    def _connect(self) -> sqlite3.Connection:
        connection = sqlite3.connect(self.path, timeout=30)
        connection.row_factory = sqlite3.Row
        return connection

    def _initialize(self) -> None:
        with closing(self._connect()) as connection, connection:
            connection.execute(
                """CREATE TABLE IF NOT EXISTS trades (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    symbol TEXT NOT NULL,
                    side TEXT NOT NULL,
                    quantity TEXT NOT NULL,
                    entry_price TEXT NOT NULL,
                    exit_price TEXT,
                    opened_at_ms INTEGER NOT NULL,
                    closed_at_ms INTEGER,
                    commission_open TEXT,
                    commission_close TEXT,
                    realized_pnl TEXT,
                    commission TEXT,
                    funding TEXT,
                    net_pnl TEXT
                )"""
            )
            columns = {
                row[1] for row in connection.execute("PRAGMA table_info(trades)").fetchall()
            }
            for column in ("commission_open", "commission_close"):
                if column not in columns:
                    connection.execute(f"ALTER TABLE trades ADD COLUMN {column} TEXT")
            connection.execute(
                "CREATE INDEX IF NOT EXISTS idx_trades_closed_at ON trades(closed_at_ms)"
            )
            connection.execute(
                """CREATE TABLE IF NOT EXISTS reports (
                    report_key TEXT PRIMARY KEY,
                    sent_at_ms INTEGER NOT NULL
                )"""
            )

    def record_open_trade(
        self,
        symbol: str,
        side: str,
        quantity: Decimal,
        entry_price: Decimal,
        opened_at_ms: int,
        commission_open: str | None = None,
    ) -> int:
        with closing(self._connect()) as connection, connection:
            cursor = connection.execute(
                     """INSERT INTO trades
                         (symbol, side, quantity, entry_price, opened_at_ms, commission_open)
                         VALUES (?, ?, ?, ?, ?, ?)""",
                     (symbol, side, str(quantity), str(entry_price), opened_at_ms, commission_open),
            )
            return int(cursor.lastrowid)

    def get_open_trade(self, symbol: str) -> dict[str, Any] | None:
        with closing(self._connect()) as connection, connection:
            row = connection.execute(
                "SELECT * FROM trades WHERE symbol = ? AND closed_at_ms IS NULL ORDER BY id DESC LIMIT 1",
                (symbol,),
            ).fetchone()
        return dict(row) if row else None

    def open_trades(self) -> list[dict[str, Any]]:
        with closing(self._connect()) as connection, connection:
            rows = connection.execute(
                "SELECT * FROM trades WHERE closed_at_ms IS NULL ORDER BY id"
            ).fetchall()
        return [dict(row) for row in rows]

    def close_trade(
        self,
        trade_id: int,
        closed_at_ms: int,
        exit_price: Decimal | None,
        realized_pnl: Decimal,
        commission: Decimal,
        funding: Decimal,
        commission_close: str | None = None,
    ) -> None:
        net_pnl = realized_pnl - commission + funding
        with closing(self._connect()) as connection, connection:
            connection.execute(
                     """UPDATE trades SET exit_price = ?, closed_at_ms = ?, realized_pnl = ?,
                         commission = ?, commission_close = ?, funding = ?, net_pnl = ?
                         WHERE id = ? AND closed_at_ms IS NULL""",
                (
                    str(exit_price) if exit_price is not None else None,
                    closed_at_ms,
                    str(realized_pnl),
                    str(commission),
                    commission_close,
                    str(funding),
                    str(net_pnl),
                    trade_id,
                ),
            )

    def closed_trades(self, start_ms: int, end_ms: int) -> list[dict[str, Any]]:
        with closing(self._connect()) as connection, connection:
            rows = connection.execute(
                     """SELECT symbol, side, quantity, entry_price, exit_price, opened_at_ms,
                         closed_at_ms, commission_open, commission_close, realized_pnl,
                         commission, funding, net_pnl
                   FROM trades WHERE closed_at_ms >= ? AND closed_at_ms < ?
                   ORDER BY closed_at_ms, id""",
                (start_ms, end_ms),
            ).fetchall()
        return [dict(row) for row in rows]

    def report_was_sent(self, report_key: str) -> bool:
        with closing(self._connect()) as connection, connection:
            row = connection.execute(
                "SELECT 1 FROM reports WHERE report_key = ?", (report_key,)
            ).fetchone()
        return row is not None

    def mark_report_sent(self, report_key: str, sent_at_ms: int) -> None:
        with self._connect() as connection:
            connection.execute(
                "INSERT OR IGNORE INTO reports (report_key, sent_at_ms) VALUES (?, ?)",
                (report_key, sent_at_ms),
            )
