"""Compare two equal proof windows, optionally using explicit local usage logs."""

import argparse
import json
import math
import sqlite3
import time
from collections import Counter
from datetime import datetime
from pathlib import Path

from pace import HOME, clock


def load_events(path, cutoff):
    """Read only account percentages and cumulative token counts from event messages."""
    readings = []
    tokens = []
    with path.open("rb") as stream:
        for line in stream:
            if b'"token_count"' not in line or b'"event_msg"' not in line:
                continue
            try:
                event = json.loads(line)
            except ValueError:
                if not line.endswith(b"\n"):  # A session may still be writing its last line.
                    continue
                raise
            data = event.get("payload", {})
            if event.get("type") != "event_msg" or data.get("type") != "token_count":
                continue
            t = datetime.fromisoformat(event["timestamp"]).timestamp()
            if t > cutoff:
                continue
            limits = data.get("rate_limits") or {}
            if limits.get("limit_id") == "codex":
                for key in ("primary", "secondary"):
                    period = limits.get(key) or {}
                    if (
                        period.get("window_minutes") == 10080
                        and period.get("resets_at")
                        and period.get("used_percent") is not None
                    ):
                        readings.append((t, period["used_percent"], period["resets_at"]))
            usage = (data.get("info") or {}).get("total_token_usage")
            if usage:
                cached = usage.get("cached_input_tokens", 0)
                tokens.append((t, usage["input_tokens"] - cached, cached, usage["output_tokens"]))
    return sorted(readings), sorted(tokens)


def token_delta(samples, start, end):
    """Subtract cumulative readings without double-counting repeated usage events."""
    initial = next((x for x in reversed(samples) if x[0] <= start), None)
    if initial is None:
        return None
    last = initial
    for row in samples:
        if start < row[0] <= end:
            if any(x < y for x, y in zip(row[1:], last[1:])):
                return None
            last = row
    return tuple(x - y for x, y in zip(last[1:], initial[1:]))


def account_summary(readings, start, stop, complete):
    first = next((r for r in reversed(readings) if r[0] <= start), None)
    last = next((r for r in reversed(readings) if r[0] <= stop), None)
    if not first or start - first[0] > 1800 or stop - last[0] > 1800 or first[0] == last[0]:
        return [
            "Weekly usage unavailable. Both boundaries need a reading in the preceding 30 minutes."
        ]
    lines = [
        (
            f"Account readings were {first[1]:g}% at {clock(first[0])} and "
            f"{last[1]:g}% at {clock(last[0])}."
        )
    ]
    if last[1] < first[1] or any(
        abs(r[2] - first[2]) > 60 for r in readings if start < r[0] <= stop
    ):
        return lines + ["A quota reset or counter change prevents a direct comparison."]
    points = last[1] - first[1]
    lines.append(f"The account used {points:g} percentage points of its weekly allowance.")
    if complete:
        weekly = points * 604800 / (last[0] - first[0])
        lines.append(
            f"At the same rate, seven days of activity would require about {weekly:.0f}% "
            "of the weekly allowance across all tasks and devices."
        )
    return lines


def report(db, start, duration, now, logs=()):
    if not math.isfinite(duration) or duration <= 0 or start >= now:
        raise ValueError("Choose a past start and a positive duration.")
    end = start + duration
    stop = min(end, now)
    complete = stop == end
    labels = [("Previous", start - duration, start), ("Observed", start, stop)]
    counts = []
    for _, a, b in labels:
        rows = db.execute(
            "SELECT author FROM work WHERE result='done' AND ended > ? AND ended <= ?", (a, b)
        )
        counts.append(Counter(row[0] for row in rows))
    before, after = counts
    lines = ["# Proof activity", "", f"Observation from {clock(start)} through {clock(stop)}."]
    if not complete:
        lines.append(f"Still measuring until {clock(end)}. The previous window is shown in full.")
    lines += ["", "Author | Previous | Observed", "---|---:|---:"]
    for author in sorted(before.keys() | after.keys()):
        lines.append(f"{author} | {before[author]} | {after[author]}")
    lines.append(f"Total | {sum(before.values())} | {sum(after.values())}")
    if not logs:
        return "\n".join(lines)
    readings = []
    lines += [
        "",
        "Window | Session | Uncached input | Cached input | Output",
        "---|---|---:|---:|---:",
    ]
    for n, path in enumerate(logs, 1):
        rates, samples = load_events(path, stop)
        readings.extend(rates)
        for name, a, b in labels:
            delta = token_delta(samples, a, b)
            values = [f"{v:,}" for v in delta] if delta is not None else ["unknown"] * 3
            lines.append(f"{name} | {n} | " + " | ".join(values))
    lines += [
        "",
        "Session counters measure activity. Account percentages include unrelated work.",
        "",
    ]
    lines += account_summary(sorted(readings), start, stop, complete)
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--start",
        required=True,
        type=datetime.fromisoformat,
        help="ISO date and time with UTC offset",
    )
    parser.add_argument("--hours", type=float, default=24)
    parser.add_argument(
        "--session",
        action="append",
        type=Path,
        default=[],
        help="Optional local JSONL usage log, once per session",
    )
    args = parser.parse_args()
    if args.start.utcoffset() is None:
        parser.error("Include the UTC offset in --start.")
    paths = [p.resolve() for p in args.session]
    if len(paths) != len(set(paths)):
        parser.error("Specify each session only once.")
    with sqlite3.connect((HOME / "ledger.db").as_uri() + "?mode=ro", uri=True) as db:
        print(report(db, args.start.timestamp(), args.hours * 3600, time.time(), paths))


if __name__ == "__main__":
    main()
