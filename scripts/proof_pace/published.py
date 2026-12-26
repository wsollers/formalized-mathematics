"""Confirm all pending proofs reached origin/main before allowing the next batch."""

import argparse
import re
import subprocess
from collections import Counter

from pace import CLONES, HOME, connect, git

ROOT = HOME.parent / "batch-dev"


def patch_id(repo, sha):
    if not re.fullmatch("[0-9a-f]{40}", sha):
        raise ValueError("Expected full SHA")
    diff = subprocess.check_output(
        [
            "git",
            "-C",
            str(repo),
            "show",
            "--no-ext-diff",
            "--no-renames",
            "--format=",
            "--binary",
            sha,
        ]
    )
    pid = subprocess.check_output(["git", "patch-id", "--stable"], input=diff).split()
    if not pid:
        raise ValueError(f"No patch for {sha}")
    return pid[0]


def confirm(db, sha, apply=False):
    if not re.fullmatch("[0-9a-f]{40}", sha):
        raise ValueError("Supply full pushed SHA")
    subprocess.run(
        ["git", "-C", str(ROOT), "merge-base", "--is-ancestor", sha, "origin/main"], check=True
    )
    with db:
        db.execute("BEGIN IMMEDIATE")
        if db.execute("SELECT count(*) FROM work WHERE ended IS NULL").fetchone()[0]:
            raise ValueError("A proof is still active")
        rows = db.execute(
            "SELECT rowid,* FROM work WHERE result='done' AND batch IS NULL"
        ).fetchall()
        if not rows:
            raise ValueError("No unpublished proofs")
        incoming = git(
            ROOT, "rev-list", "--first-parent", "--no-merges", f"--max-count={len(rows)}", sha
        ).splitlines()
        expected = Counter(patch_id(HOME.parent / CLONES[r["author"]], r["details"]) for r in rows)
        if expected != Counter(patch_id(ROOT, commit) for commit in incoming):
            raise ValueError(
                "Published changes differ. Review commit mapping before clearing the batch."
            )
        print("Verified", len(rows), "published patches at", sha)
        if apply:
            db.executemany(
                "UPDATE work SET batch=? WHERE rowid=? AND batch IS NULL",
                [(sha, r["rowid"]) for r in rows],
            )
            print("Publication registered. All cooldowns are preserved.")
        else:
            print("Dry run. Use --apply to register the verified publication.")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("sha")
    p.add_argument("--apply", action="store_true")
    args = p.parse_args()
    confirm(connect(), args.sha, args.apply)
