"""Local proof timer. Only the ignored .lake/proof-pace directory stores timer state."""

import argparse
import json
import math
import re
import sqlite3
import subprocess
import sys
import time
from collections import Counter
from datetime import UTC, datetime
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
HOME = TOOLS.parents[1] / ".lake" / "proof-pace"
CLONES = {"Lebl": "lebl-dev", "Zorich": "zorich2-dev", "Tao": "tao-dev"}
BOOKS = {
    "Lebl": [
        "BasicAnalysis1",
        "BasicAnalysis2",
        "GuideToCultivatingComplexAnalysis",
        "TastyBitsOfSeveralComplexVariables",
    ],
    "Zorich": ["MathematicalAnalysis1", "MathematicalAnalysis2"],
    "Tao": ["Analysis2"],
}


def settings():
    local = HOME / "settings.json"
    path = local if local.exists() else TOOLS / "settings.json"
    cfg = json.loads(path.read_text(encoding="utf-8-sig"))
    for key in ("wait_minutes", "defer_after_minutes", "batch_proofs"):
        n = cfg[key]
        if type(n) not in (float, int) or not math.isfinite(n) or n < 0:
            raise ValueError(key)
    if type(cfg["batch_proofs"]) != int or cfg["batch_proofs"] < 1 or type(cfg["paused"]) != bool:
        raise ValueError("Invalid batch size or pause setting")
    return cfg


def git(path, *args):
    if not (Path(path) / ".git").exists():
        raise ValueError(f"Missing independent checkout at {path}")
    return subprocess.check_output(["git", "-C", str(path), *args], encoding="utf-8").rstrip("\n")


def check_imports(text, book, path):
    for line in text.splitlines():
        m = re.match(r"^\s*(?:(?:public|private|protected|meta)\s+)*import\s+(.+)", line)
        if not m:
            continue
        for module in m[1].split("--")[0].split():
            if module.startswith("/-"):
                break
            if module in ("all", "meta", "public", "private") or module.split(".")[0] in (
                "Mathlib",
                "Lean",
                "Init",
                "Std",
                "Batteries",
                "Aesop",
                "Qq",
                "ProofWidgets",
                "Plausible",
            ):
                continue
            if module != book and not module.startswith(book + "."):
                raise ValueError(f"{path} imports {module} outside {book}")


def check_added_names(patch, book, path):
    author = book.split(".")[0]
    labels = set(BOOKS[author]) | ({"Analysis1"} if author == "Tao" else set())
    names = "|".join(sorted(labels))
    for line in patch.splitlines():
        if not line.startswith("+") or line.startswith("+++"):
            continue
        code = line[1:].split("--", 1)[0]
        if code.lstrip().startswith("/-"):
            continue
        for name in re.findall(r"\b(" + names + r")(?=\.|\s|$)", code):
            if author + "." + name != book:
                raise ValueError(f"{path} names another volume: {name}")
        for other in set(BOOKS) - {author}:
            if re.search(r"\b" + other + r"\.", code):
                raise ValueError(f"{path} references another author: {other}")


def check_revision(before, after, book, path):
    """Grandfather only identical legacy imports and references in the same declaration."""

    def legacy(source):
        counts = Counter()
        owner = "<file>"
        declaration = re.compile(
            r"^(?:(?:private|noncomputable|protected)\s+)*(?:def|abbrev|theorem|lemma|instance|example|structure|class|inductive)\s+([^\s(:]+)"
        )
        lines = source.splitlines()
        for index, line in enumerate(lines):
            code = line.split("--", 1)[0].strip()
            if not code or code.startswith("/-"):
                continue
            decl = declaration.match(code)
            if decl:
                owner = decl[1]
            # A scoped namespace opening belongs to the following declaration.
            token_owner = owner
            if re.fullmatch(r"open\s+.+\s+in", code) and index + 1 < len(lines):
                target = declaration.match(lines[index + 1].lstrip())
                if target:
                    token_owner = ("scoped open", target[1], code)
            try:
                check_imports(line, book, path)
            except ValueError:
                counts[("import", code)] += 1
                continue
            for token in re.findall(r"[\w']+(?:\.[\w']+)*", code):
                try:
                    check_added_names("+" + token, book, path)
                except ValueError:
                    counts[(token_owner, token)] += 1
        return counts

    added = legacy(after) - legacy(before)
    if added:
        raise ValueError(f"{path} has a new textbook dependency: {list(added)}")


def check_commit(author, sha):
    root = HOME.parent / CLONES[author]
    if not re.fullmatch(r"[0-9a-f]{7,40}", sha):
        raise ValueError("Supply the proof commit SHA")
    sha = git(root, "rev-parse", "--verify", sha + "^{commit}")
    if sha != git(root, "rev-parse", "HEAD"):
        raise ValueError("Commit must be the author's current HEAD")
    if len(git(root, "rev-list", "--parents", "-1", sha).split()) != 2:
        raise ValueError("Expected a single-parent proof commit")
    paths = git(
        root, "diff-tree", "--no-commit-id", "--name-only", "--no-renames", "-r", sha
    ).splitlines()
    books = [
        b
        for b in BOOKS[author]
        if all(
            p.startswith(author + "/" + b + "/") or p == author + "/" + b + ".lean" for p in paths
        )
    ]
    if len(books) != 1 or not any(p.endswith(".lean") for p in paths):
        raise ValueError("Expected Lean changes in one assigned book only")
    for p in paths:
        if p.endswith(".lean"):
            before = (
                git(root, "show", sha + "^:" + p)
                if git(root, "ls-tree", "--name-only", sha + "^", "--", p)
                else ""
            )
            after = (
                git(root, "show", sha + ":" + p)
                if git(root, "ls-tree", "--name-only", sha, "--", p)
                else ""
            )
            check_revision(before, after, author + "." + books[0], p)
    return sha


def connect():
    HOME.mkdir(parents=True, exist_ok=True)
    db = sqlite3.connect(HOME / "ledger.db", timeout=30)
    db.row_factory = sqlite3.Row
    db.execute("""CREATE TABLE IF NOT EXISTS work(
      author TEXT, record TEXT, started REAL, ended REAL, result TEXT, details TEXT, batch TEXT)""")
    db.execute("CREATE UNIQUE INDEX IF NOT EXISTS active ON work(author) WHERE ended IS NULL")
    db.execute("CREATE UNIQUE INDEX IF NOT EXISTS completed ON work(details) WHERE result='done'")
    return db


def last(db, author):
    return db.execute(
        "SELECT rowid,* FROM work WHERE author=? ORDER BY rowid DESC LIMIT 1", (author,)
    ).fetchone()


def seconds(db, cfg, author, now):
    period = cfg["wait_minutes"] * 60
    previous = db.execute(
        "SELECT max(ended) FROM work WHERE author=? AND result='done'", (author,)
    ).fetchone()[0]
    newest = db.execute("SELECT max(started) FROM work").fetchone()[0]
    due = max((previous or 0) + period, (newest or 0) + period / len(CLONES))
    if newest is not None and not last(db, author):
        first = db.execute("SELECT min(started) FROM work").fetchone()[0]
        due = max(due, first + list(CLONES).index(author) * period / len(CLONES))
    return max(0, math.ceil(due - now))


def clock(ts):
    return datetime.fromtimestamp(ts, UTC).astimezone().isoformat(timespec="seconds")


def run(db, mode, author=None, item=None):
    with db:
        db.execute("BEGIN IMMEDIATE")
        cfg = settings()
        now = time.time()
        count = db.execute(
            "SELECT count(*) FROM work WHERE result='done' AND batch IS NULL"
        ).fetchone()[0]
        if mode == "status":
            print(clock(now), cfg, "unpublished proofs", count)
            for who in CLONES:
                row = last(db, who)
                if row and row["ended"] is None:
                    print(who, "working on", row["record"], "since", clock(row["started"]))
                else:
                    print(
                        who,
                        "paused"
                        if cfg["paused"]
                        else "earliest start " + clock(now + seconds(db, cfg, who, now)),
                    )
            for row in db.execute(
                "SELECT * FROM work WHERE batch IS NULL ORDER BY started DESC LIMIT 25"
            ):
                if row["ended"]:
                    print(
                        row["author"],
                        row["record"],
                        row["result"],
                        row["details"],
                        clock(row["ended"]),
                    )
            return 0
        if not author or not item:
            raise ValueError("Supply author and record, commit or deferral reason")
        row = last(db, author)
        active = row and row["ended"] is None
        if mode in ("start", "wait"):
            if active:
                raise ValueError(
                    f"Already working on {row['record']}. Review this attempt before continuing."
                )
            reserved = db.execute("SELECT count(*) FROM work WHERE ended IS NULL").fetchone()[0]
            if cfg["paused"] or count + reserved >= cfg["batch_proofs"]:
                print(
                    "PAUSED"
                    if cfg["paused"]
                    else ("BATCH READY" if count >= cfg["batch_proofs"] else "BATCH RESERVED")
                )
                return -1
            wait = seconds(db, cfg, author, now)
            if wait:
                if mode == "start":
                    print("WAIT", wait, "seconds. Earliest start", clock(now + wait))
                return wait
            db.execute("INSERT INTO work(author,record,started) VALUES(?,?,?)", (author, item, now))
            print(
                "START",
                author,
                item,
                clock(now),
                "defer unsuccessful work after",
                cfg["defer_after_minutes"],
                "minutes",
            )
            return 0
        if not active:
            raise ValueError("No active attempt")
        if mode == "finish":
            item = check_commit(author, item)
        end = time.time()
        result = "done" if mode == "finish" else "deferred"
        db.execute(
            "UPDATE work SET ended=?,result=?,details=? WHERE rowid=?",
            (end, result, item, row["rowid"]),
        )
        print(
            author,
            row["record"],
            result,
            clock(end),
            "next eligible",
            clock(end + seconds(db, cfg, author, end)),
        )
        return 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["status", "start", "wait", "finish", "defer"])
    parser.add_argument("author", choices=CLONES, nargs="?")
    parser.add_argument("item", nargs="?")
    args = parser.parse_args()
    db = connect()
    while True:
        delay = run(db, args.mode, args.author, args.item)
        if not delay:
            break
        if delay < 0 or args.mode != "wait":
            raise SystemExit(2)
        time.sleep(min(10, delay))
