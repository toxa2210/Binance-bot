from __future__ import annotations

import json
import sqlite3
from contextlib import closing
from pathlib import Path
from typing import Any


M15_INTERVAL_MS = 15 * 60 * 1000
SWING_SIDE_BARS = 3
MAX_SETUP_BARS = 48


class ReversalSetupStore:
    def __init__(self, path: Path) -> None:
        self.path = Path(path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        with closing(sqlite3.connect(self.path)) as connection, connection:
            connection.execute(
                "CREATE TABLE IF NOT EXISTS reversal_setups ("
                "symbol TEXT PRIMARY KEY, state_json TEXT NOT NULL, updated_at_ms INTEGER NOT NULL)"
            )

    def load(self, symbol: str) -> dict[str, Any] | None:
        with closing(sqlite3.connect(self.path)) as connection:
            row = connection.execute(
                "SELECT state_json FROM reversal_setups WHERE symbol = ?", (symbol,)
            ).fetchone()
        return json.loads(row[0]) if row else None

    def save(self, symbol: str, state: dict[str, Any]) -> None:
        with closing(sqlite3.connect(self.path)) as connection, connection:
            connection.execute(
                "INSERT INTO reversal_setups (symbol, state_json, updated_at_ms) VALUES (?, ?, ?) "
                "ON CONFLICT(symbol) DO UPDATE SET state_json = excluded.state_json, "
                "updated_at_ms = excluded.updated_at_ms",
                (symbol, json.dumps(state), int(state.get("last_processed_time") or 0)),
            )

    def delete(self, symbol: str) -> None:
        with closing(sqlite3.connect(self.path)) as connection, connection:
            connection.execute("DELETE FROM reversal_setups WHERE symbol = ?", (symbol,))

    def pending_symbols(self) -> list[str]:
        with closing(sqlite3.connect(self.path)) as connection:
            rows = connection.execute("SELECT symbol, state_json FROM reversal_setups ORDER BY symbol").fetchall()
        return [
            symbol
            for symbol, raw_state in rows
            if json.loads(raw_state).get("active") or not json.loads(raw_state).get("armed", True)
        ]


def _new_state() -> dict[str, Any]:
    return {"active": False, "armed": True, "last_processed_time": None}


def _pivot_at(candles: list[dict[str, Any]], index: int) -> tuple[str | None, float | None]:
    center = index - SWING_SIDE_BARS
    if center < SWING_SIDE_BARS:
        return None, None
    window = candles[center - SWING_SIDE_BARS:center + SWING_SIDE_BARS + 1]
    center_candle = window[SWING_SIDE_BARS]
    lows = [float(candle["low"]) for candle in window]
    highs = [float(candle["high"]) for candle in window]
    center_low = lows[SWING_SIDE_BARS]
    center_high = highs[SWING_SIDE_BARS]
    is_low = all(center_low < value for offset, value in enumerate(lows) if offset != SWING_SIDE_BARS)
    is_high = all(center_high > value for offset, value in enumerate(highs) if offset != SWING_SIDE_BARS)
    if is_low == is_high:
        return None, None
    return ("low", center_low) if is_low else ("high", center_high)


def _start_setup(state: dict[str, Any], direction: str, open_time: int) -> None:
    state.update({
        "active": True,
        "armed": True,
        "direction": direction,
        "stage": "wait_first_low" if direction == "LONG" else "wait_first_high",
        "setup_open_time": open_time,
        "bars_elapsed": 0,
        "first_pivot": None,
        "middle_pivot": None,
        "higher_pivot": None,
    })


def _reset_after_extreme(state: dict[str, Any], pivot_price: float) -> None:
    if state["direction"] == "LONG":
        state.update({"stage": "wait_intermediate_high", "first_pivot": pivot_price,
                      "middle_pivot": None, "higher_pivot": None})
    else:
        state.update({"stage": "wait_intermediate_low", "first_pivot": pivot_price,
                      "middle_pivot": None, "higher_pivot": None})


def _apply_pivot(state: dict[str, Any], pivot_type: str, pivot_price: float) -> None:
    stage = state["stage"]
    if stage == "wait_first_low" and pivot_type == "low":
        state.update({"stage": "wait_intermediate_high", "first_pivot": pivot_price})
    elif stage == "wait_intermediate_high":
        if pivot_type == "low" and pivot_price <= state["first_pivot"]:
            state["first_pivot"] = pivot_price
        elif pivot_type == "high":
            state.update({"stage": "wait_higher_low", "middle_pivot": pivot_price})
    elif stage == "wait_higher_low" and pivot_type == "low":
        if pivot_price > state["first_pivot"]:
            state.update({"stage": "wait_break", "higher_pivot": pivot_price})
        else:
            _reset_after_extreme(state, pivot_price)
    elif stage == "wait_break" and state["direction"] == "LONG" \
            and pivot_type == "low" and pivot_price <= state["higher_pivot"]:
        _reset_after_extreme(state, pivot_price)
    elif stage == "wait_first_high" and pivot_type == "high":
        state.update({"stage": "wait_intermediate_low", "first_pivot": pivot_price})
    elif stage == "wait_intermediate_low":
        if pivot_type == "high" and pivot_price >= state["first_pivot"]:
            state["first_pivot"] = pivot_price
        elif pivot_type == "low":
            state.update({"stage": "wait_lower_high", "middle_pivot": pivot_price})
    elif stage == "wait_lower_high" and pivot_type == "high":
        if pivot_price < state["first_pivot"]:
            state.update({"stage": "wait_break", "higher_pivot": pivot_price})
        else:
            _reset_after_extreme(state, pivot_price)
    elif stage == "wait_break" and state["direction"] == "SHORT" \
            and pivot_type == "high" and pivot_price >= state["higher_pivot"]:
        _reset_after_extreme(state, pivot_price)


def advance_reversal_setup(
    state: dict[str, Any] | None,
    candles: list[dict[str, Any]],
    rsi_values: list[float | None],
    ema_values: list[float | None],
    buy_threshold: float = 20.0,
    sell_threshold: float = 80.0,
    max_setup_bars: int = MAX_SETUP_BARS,
    interval_ms: int = M15_INTERVAL_MS,
) -> tuple[dict[str, Any], dict[str, Any] | None]:
    if len(candles) != len(rsi_values) or len(candles) != len(ema_values):
        raise ValueError("Свечи, RSI и EMA должны иметь одинаковую длину")
    if not candles:
        return state or _new_state(), None

    current_state = dict(state or _new_state())
    if current_state.get("active"):
        required_fields = {"setup_open_time", "direction", "stage", "bars_elapsed"}
        missing_fields = required_fields.difference(current_state)
        if missing_fields:
            current_state.update({"active": False, "armed": False, "stage": None})
        else:
            try:
                int(current_state["setup_open_time"])
                int(current_state["bars_elapsed"])
            except (TypeError, ValueError):
                current_state.update({"active": False, "armed": False, "stage": None})

    candle_times = [int(candle["open_time"]) for candle in candles]
    last_processed = current_state.get("last_processed_time")
    if last_processed is None:
        start_index = len(candles) - 1
    elif last_processed in candle_times:
        start_index = candle_times.index(last_processed) + 1
    else:
        start_index = next((index for index, timestamp in enumerate(candle_times) if timestamp > last_processed), len(candles))
        latest_time = candle_times[-1]
        if current_state.get("active") and latest_time - int(last_processed) >= max_setup_bars * interval_ms:
            current_state.update({"active": False, "armed": False, "stage": None})
            current_state["last_processed_time"] = latest_time
            return current_state, None

    signal = None
    for index in range(start_index, len(candles)):
        candle = candles[index]
        open_time = int(candle["open_time"])
        rsi = rsi_values[index]
        ema = ema_values[index]
        close = float(candle["close"])
        current_state["last_processed_time"] = open_time

        if not current_state.get("active"):
            if not current_state.get("armed", True):
                if rsi is not None and buy_threshold < rsi < sell_threshold:
                    current_state = _new_state() | {"last_processed_time": open_time}
                continue
            if rsi is None or ema is None:
                continue
            if rsi <= buy_threshold and close < float(ema):
                _start_setup(current_state, "LONG", open_time)
                continue
            if rsi >= sell_threshold and close > float(ema):
                _start_setup(current_state, "SHORT", open_time)
                continue
            continue

        setup_time = int(current_state["setup_open_time"])
        if open_time > setup_time:
            current_state["bars_elapsed"] = int(current_state.get("bars_elapsed", 0)) + 1
        if int(current_state.get("bars_elapsed", 0)) >= max_setup_bars:
            current_state.update({"active": False, "armed": False, "stage": None})
            current_state["last_processed_time"] = open_time
            continue

        pivot_type, pivot_price = _pivot_at(candles, index)
        pivot_index = index - SWING_SIDE_BARS
        if pivot_type is not None and int(candles[pivot_index]["open_time"]) > setup_time:
            _apply_pivot(current_state, pivot_type, float(pivot_price))

        if current_state["stage"] == "wait_break":
            if current_state["direction"] == "LONG" and close > float(current_state["middle_pivot"]):
                signal = {
                    "signal": "BUY",
                    "stop_price": float(current_state["higher_pivot"]),
                    "break_level": float(current_state["middle_pivot"]),
                    "setup_open_time": setup_time,
                }
            elif current_state["direction"] == "SHORT" and close < float(current_state["middle_pivot"]):
                signal = {
                    "signal": "SELL",
                    "stop_price": float(current_state["higher_pivot"]),
                    "break_level": float(current_state["middle_pivot"]),
                    "setup_open_time": setup_time,
                }
            if signal:
                current_state.update({"active": False, "armed": False, "stage": None})
                break

    return current_state, signal