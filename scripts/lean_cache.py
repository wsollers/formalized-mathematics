"""Import Lake's content-addressed book outputs from trusted main builds."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import zipfile


ROOT = Path(__file__).resolve().parents[1]
REPO = "wsollers/formalized-mathematics"


def prefix():
    digest = hashlib.sha256()
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.lean"):
        digest.update((ROOT / name).read_bytes() + b"\0")
    return f"lake-v1-{platform.system()}-{platform.machine()}-{digest.hexdigest()}-"


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPO}/actions/{path}"]))


def select(artifacts, runs, authors, key, ci):
    """Prefer the newest matching shard per author, or one best overlap on CI."""
    trusted = {run["id"]: run["head_sha"] for run in runs
               if run["event"] == "push" and run["head_branch"] == "main"
               and (run["head_repository"] or {}).get("full_name") == REPO
               and str(run["id"]) != os.environ.get("GITHUB_RUN_ID")}
    matches = []
    for artifact in artifacts:
        run = artifact["workflow_run"]
        if (artifact["expired"] or not artifact["name"].startswith(key)
                or not run or run["id"] not in trusted or trusted[run["id"]] != run["head_sha"]):
            continue
        overlap = authors.intersection(artifact["name"][len(key):].split())
        if overlap:
            matches.append((run["id"], len(overlap), artifact["id"], overlap, artifact))
    # Shard membership can change between pushes. Bound CI downloads to one
    # archive rather than pulling every previous shard for a rebalanced matrix.
    for _, _, _, overlap, artifact in sorted(matches, reverse=True):
        if overlap & authors:
            yield artifact
            authors = authors - overlap
            if ci or not authors:
                return
    if authors and not ci:
        sys.exit("No compatible main artifact for: " + ", ".join(sorted(authors)))


def restore(artifact):
    ident = str(artifact["id"])
    print(f"Lake artifact {ident} from {artifact['workflow_run']['head_sha']}: "
          f"{artifact['name']}", flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        archive = Path(tmp) / "books.zip"
        with archive.open("wb") as out:
            subprocess.run(["gh", "api", f"repos/{REPO}/actions/artifacts/{ident}/zip"],
                           stdout=out, check=True)
        digest = hashlib.sha256()
        with archive.open("rb") as src:
            for block in iter(lambda: src.read(1024 * 1024), b""):
                digest.update(block)
        if "sha256:" + digest.hexdigest() != artifact["digest"]:
            sys.exit(f"Archive digest mismatch for artifact {ident}")
        stage = Path(tmp) / "stage"
        with zipfile.ZipFile(archive) as files:
            files.extractall(stage)
        subprocess.run(["lake", "cache", "unstage", str(stage)], cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("prefix")
    fetch = commands.add_parser("restore")
    fetch.add_argument("--ci", action="store_true")
    fetch.add_argument("authors", nargs="+")
    args = parser.parse_args()
    if args.command == "prefix":
        print(prefix())
        return
    for author in args.authors:
        if not author.isidentifier() or not (ROOT / f"{author}.lean").is_file():
            parser.error(f"Unknown author: {author}")
    runs = api("workflows/lean.yml/runs?event=push&branch=main&per_page=20")["workflow_runs"]
    artifacts = api("artifacts?per_page=100")["artifacts"]
    selected = list(select(artifacts, runs, set(args.authors), prefix(), args.ci))
    if not selected:
        print("No previous compatible book artifact; CI will build from source.")
    for artifact in selected:
        restore(artifact)


if __name__ == "__main__":
    main()
