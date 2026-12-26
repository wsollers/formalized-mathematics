import json
import sqlite3
import tempfile
import unittest
from pathlib import Path

from measure import account_summary, load_events, report, token_delta
from pace import clock


class Measurements(unittest.TestCase):
    def test_proof_windows(self):
        with sqlite3.connect(":memory:") as db:
            db.execute("CREATE TABLE work(author, result, ended)")
            db.executemany(
                "INSERT INTO work VALUES (?, ?, ?)",
                [
                    ("A", "done", 0),
                    ("A", "done", 100),
                    ("A", "deferred", 120),
                    ("B", "done", 130),
                    ("B", "done", 200),
                    ("A", "done", 201),
                ],
            )
            self.assertIn("Total | 1 | 2", report(db, 100, 100, 300))
            partial = report(db, 100, 100, 150)
            self.assertIn("Total | 1 | 1", partial)
            self.assertIn("Still measuring", partial)
            self.assertNotIn("Account", partial)

    def test_account_windows(self):
        samples = [(100, 0, 600000), (86500, 9, 600000)]
        self.assertIn("63%", account_summary(samples, 100, 86500, True)[-1])
        self.assertNotIn("63%", account_summary(samples, 100, 86500, False)[-1])
        self.assertIn("unavailable", account_summary(samples, 100, 90000, True)[-1])
        changed = samples + [(86501, 12, 700000)]
        self.assertIn("reset", account_summary(changed, 100, 86501, True)[-1])

    def test_optional_log(self):
        payload = {
            "type": "token_count",
            "rate_limits": {
                "limit_id": "codex",
                "secondary": {
                    "window_minutes": 10080,
                    "resets_at": 110000,
                    "used_percent": 0,
                },
            },
            "info": {
                "total_token_usage": {
                    "input_tokens": 110,
                    "cached_input_tokens": 90,
                    "output_tokens": 40,
                }
            },
        }
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "usage.jsonl"
            event = {"timestamp": clock(100), "type": "event_msg", "payload": payload}
            path.write_text(json.dumps(event) + '\n{"unfinished":', encoding="utf8")
            self.assertEqual(load_events(path, 110), ([(100, 0, 110000)], [(100, 20, 90, 40)]))
            self.assertEqual(load_events(path, 99), ([], []))

    def test_session_deltas(self):
        samples = [(10, 30, 120, 55), (11, 30, 120, 55), (20, 60, 240, 65)]
        self.assertEqual(token_delta(samples, 10, 20), (30, 120, 10))
        self.assertIsNone(token_delta(samples, 0, 20))
        self.assertIsNone(token_delta(samples + [(21, 0, 0, 0)], 10, 21))


if __name__ == "__main__":
    unittest.main()
