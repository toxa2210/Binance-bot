from __future__ import annotations

import json
import sqlite3
from contextlib import closing
from pathlib import Path
from typing import Any


MAX_SETUP_BARS = 48


class PsarSetupStore:
    def __init__(self, path: Path) -> None:
        self.path = Path(path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        with closing(sqlite3.connect(self.path)) as connection, connection:
            connection.execute(
                "CREATE TABLE IF NOT EXISTS psar_setups ("
                "symbol TEXT PRIMARY KEY, state_json TEXT NOT NULL, updated_at_ms INTEGER NOT NULL)"
            )

    def load(self, symbol: str) -> dict[str, Any] | None:
        with closing(sqlite3.connect(self.path)) as connection:
            row = connection.execute(
                "SELECT state_json FROM psar_setups WHERE symbol = ?", (symbol,)
            ).fetchone()
        return json.loads(row[0]) if row else None

    def save(self, symbol: str, state: dict[str, Any]) -> None:
        with closing(sqlite3.connect(self.path)) as connection, connection:
            connection.execute(
                "INSERT INTO psar_setups (symbol, state_json, updated_at_ms) VALUES (?, ?, ?) "
                "ON CONFLICT(symbol) DO UPDATE SET state_json = excluded.state_json, "
                "updated_at_ms = excluded.updated_at_ms",
                (symbol, json.dumps(state), int(state.get("last_processed_time") or 0)),
            )

    def delete(self, symbol: str) -> None:
        with closing(sqlite3.connect(self.path)) as connection, connection:
            connection.execute("DELETE FROM psar_setups WHERE symbol = ?", (symbol,))

    def pending_symbols(self) -> list[str]:
        with closing(sqlite3.connect(self.path)) as connection:
            rows = connection.execute("SELECT symbol, state_json FROM psar_setups ORDER BY symbol").fetchall()
        return [symbol for symbol, raw_state in rows if json.loads(raw_state).get("active")]


def calculate_parabolic_sar(
    candles: list[dict[str, Any]],
    start_step: float = 0.02,
    acceleration_step: float | None = None,
    maximum_step: float = 0.2,
) -> list[float | None]:
    """Parabolic SAR for a list of {high, low, close} candles."""
    if not candles:
        return []
    if acceleration_step is None:
        acceleration_step = start_step
    start_step = max(0.0001, float(start_step))
    acceleration_step = max(0.0001, float(acceleration_step))
    maximum_step = max(start_step, float(maximum_step))

    values: list[float | None] = [None] * len(candles)
    if len(candles) == 1:
        values[0] = float(candles[0]["low"])
        return values

    first = candles[0]
    second = candles[1]
    is_long = float(second["close"]) >= float(first["close"])
    extreme = float(second["high"] if is_long else second["low"])
    sar = float(second["low"] if is_long else second["high"])
    af = start_step
    values[0] = float(first["low"] if is_long else first["high"])
    values[1] = sar

    for index in range(2, len(candles)):
        candle = candles[index]
        high = float(candle["high"])
        low = float(candle["low"])
        previous = candles[index - 1]

        sar = sar + af * (extreme - sar)
        if is_long:
            sar = min(sar, float(previous["low"]), float(candles[index - 2]["low"]))
            if low < sar:
                is_long = False
                sar = extreme
                extreme = high
                af = start_step
            else:
                if high > extreme:
                    extreme = high
                    af = min(maximum_step, af + acceleration_step)
        else:
            sar = max(sar, float(previous["high"]), float(candles[index - 2]["high"]))
            if high > sar:
                is_long = True
                sar = extreme
                extreme = low
                af = start_step
            else:
                if low < extreme:
                    extreme = low
                    af = min(maximum_step, af + acceleration_step)
        values[index] = sar
    return values


def _new_state() -> dict[str, Any]:
    return {"active": False, "direction": None, "bars_elapsed": 0, "last_processed_time": None}


def advance_psar_setup(
    state: dict[str, Any] | None,
    candles: list[dict[str, Any]],
    rsi_values: list[float | None],
    ema_values: list[float | None],
    psar_values: list[float | None],
    buy_threshold: float = 20.0,
    sell_threshold: float = 80.0,
    long_cancel_rsi: float = 30.0,
    short_cancel_rsi: float = 70.0,
    start_step: float = 0.02,
    maximum_step: float = 0.2,
    max_setup_bars: int = MAX_SETUP_BARS,
) -> tuple[dict[str, Any], dict[str, Any] | None]:
    if not (len(candles) == len(rsi_values) == len(ema_values) == len(psar_values)):
        raise ValueError("Свечи, RSI, EMA и PSAR должны иметь одинаковую длину")
    if not candles:
        return state or _new_state(), None

    current = dict(state or _new_state())
    times = [int(candle["open_time"]) for candle in candles]
    last = current.get("last_processed_time")
    if last is None:
        start_index = 0
    elif last in times:
        start_index = times.index(last) + 1
    else:
        start_index = next((i for i, timestamp in enumerate(times) if timestamp > last), len(candles))

    signal = None
    for index in range(start_index, len(candles)):
        candle = candles[index]
        open_time = int(candle["open_time"])
        close = float(candle["close"])
        rsi = rsi_values[index]
        ema = ema_values[index]
        sar = psar_values[index]
        previous_sar = psar_values[index - 1] if index > 0 else None
        current["last_processed_time"] = open_time

        if not current.get("active"):
            if rsi is not None and ema is not None and sar is not None:
                if rsi <= buy_threshold and close < float(ema):
                    if sar < close:
                        signal = {"signal": "BUY", "setup_open_time": open_time}
                        current.update(_new_state() | {"last_processed_time": open_time})
                    else:
                        current.update({"active": True, "direction": "LONG", "bars_elapsed": 0,
                                        "setup_open_time": open_time})
                    continue
                if rsi >= sell_threshold and close > float(ema):
                    if sar > close:
                        signal = {"signal": "SELL", "setup_open_time": open_time}
                        current.update(_new_state() | {"last_processed_time": open_time})
                    else:
                        current.update({"active": True, "direction": "SHORT", "bars_elapsed": 0,
                                        "setup_open_time": open_time})
                    continue
            continue

        if open_time > int(current.get("setup_open_time", open_time)):
            current["bars_elapsed"] = int(current.get("bars_elapsed", 0)) + 1
        if current["direction"] == "LONG" and rsi is not None and rsi > long_cancel_rsi:
            current.update(_new_state() | {"last_processed_time": open_time})
            continue
        if current["direction"] == "SHORT" and rsi is not None and rsi < short_cancel_rsi:
            current.update(_new_state() | {"last_processed_time": open_time})
            continue

        if sar is None:
            continue

        if current["direction"] == "LONG":
            # LONG подтверждается только когда предыдущая зона была красной,
            # а последняя закрытая свеча ушла под SAR.
            if previous_sar is not None and previous_sar > float(candles[index - 1]["close"]) and sar < close:
                signal = {"signal": "BUY", "setup_open_time": current["setup_open_time"]}
                current.update(_new_state() | {"last_processed_time": open_time})
        else:
            # SHORT подтверждается при переходе SAR из зелёной зоны над свечи.
            if previous_sar is not None and previous_sar < float(candles[index - 1]["close"]) and sar > close:
                signal = {"signal": "SELL", "setup_open_time": current["setup_open_time"]}
                current.update(_new_state() | {"last_processed_time": open_time})

    if signal:
        current_rsi = rsi_values[-1]
        current_close = float(candles[-1]["close"])
        current_sar = psar_values[-1]
        if signal["signal"] == "BUY":
            still_valid = (
                current_rsi is not None
                and current_rsi <= long_cancel_rsi
                and current_sar is not None
                and current_sar < current_close
            )
        else:
            still_valid = (
                current_rsi is not None
                and current_rsi >= short_cancel_rsi
                and current_sar is not None
                and current_sar > current_close
            )
        if not still_valid:
            signal = None

    return current, signal
