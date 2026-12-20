"""Check author import trees and coverage before partitioning the default build."""
import argparse
import json
from pathlib import Path
import re
import sys
import tomllib

from check_coverage import lean_code


ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+([\w.]+)", re.MULTILINE)
DECL = re.compile(
    r"^\s*(?:(?:noncomputable|protected)\s+)?"
    r"(?:abbrev|theorem|lemma|def|structure|inductive|class)\s+([^\s({:]+)", re.MULTILINE
)


def check_book(book, code):
    for filename in ("manifest.json", "issues.json"):
        if not (book / "coverage" / filename).is_file():
            yield f"{book}: missing coverage/{filename}"
            return
    records = json.loads((book / "coverage/manifest.json").read_bytes())
    issues = json.loads((book / "coverage/issues.json").read_bytes())["open"]
    ids = {item["id"] for item in records}
    if len(ids) != len(records):
        yield f"{book}: duplicate source IDs"
    open_ids = {item["id"] for item in records if item["status"] == "open"}
    if sorted(open_ids) != sorted(issue["id"] for issue in issues):
        yield f"{book}: open records and issue IDs disagree"
    resolved = ids - open_ids
    for issue in issues:
        for key in ("counterexample", "correction", "partial", "refutation"):
            if key in issue and issue[key] not in resolved:
                yield f"{book.name}/{issue['id']}: unresolved {key} {issue[key]}"
    names = {}
    for item in records:
        path = book / item["file"]
        label = f"{book.name}/{item['id']}"
        if path not in code:
            yield f"{label}: missing module {path}"
            continue
        if missing := set(item["dependencies"]) - ids:
            yield f"{label}: unknown dependencies {sorted(missing)}"
        if item["status"] == "open":
            continue
        if item["status"] not in {"implemented", "referenced"}:
            yield f"{label}: unknown status {item['status']}"
        if path not in names:
            names[path] = set(DECL.findall(code[path]))
        for key in ("declaration", "alias"):
            if item[key] not in names[path]:
                yield f"{label}: missing {key} {item[key]} in {path.name}"


def check_build(root, counts=None):
    config = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))
    targets = set(config["defaultTargets"])
    libraries = {lib["name"] for lib in config["lean_lib"]}
    authors = {p.stem for p in root.glob("*.lean") if (root / p.stem).is_dir()}
    draft_file = root / "scripts/draft-authors.txt"
    drafts = set(draft_file.read_text(encoding="utf-8").split()) if draft_file.exists() else set()
    for author in sorted(drafts & targets):
        yield f"{author}: draft author in default targets"
    for author in sorted((authors | libraries | targets) - drafts):
        if author not in targets or author not in libraries:
            yield f"{author}: missing library or default target"
        entry = root / f"{author}.lean"
        if not entry.is_file():
            yield f"{author}: missing author module"
            continue
        files = [entry, *(root / author).rglob("*.lean")]
        code = {p: lean_code(p.read_text(encoding="utf-8-sig")) for p in files}
        modules = {".".join(p.relative_to(root).with_suffix("").parts): p for p in files}
        pending = [author]
        seen = set()
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            if name not in modules:
                yield f"{name}: missing Lean file"
                continue
            for imported in IMPORT.findall(code[modules[name]]):
                if imported.split(".")[0] in drafts:
                    yield f"{name}: imports draft module {imported}"
                if imported.startswith(author + "."):
                    pending.append(imported)
        for name in sorted(modules.keys() - seen):
            yield f"{name}: unreachable from {author}.lean"
        if author in {"Lebl", "Trench", "Hunter", "Zorich"}:
            for path, source in code.items():
                if match := re.search(r"\b(sorry|admit|sorryAx|axiom)\b", source):
                    yield f"{path}: unexpected {match[0]}"
            for book in sorted((root / author).iterdir()):
                if book.is_dir() and (book.with_suffix(".lean") in code or
                                      (book / "coverage").is_dir()):
                    yield from check_book(book, code)
        print(f"{author}  {len(modules)} modules")
        if counts is not None:
            counts[author] = len(modules)


def build_groups(counts, limit=6):
    """Balance the CI jobs by source module count, keeping each author intact."""
    groups = [[] for _ in range(min(len(counts), limit))]
    for author in sorted(counts, key=counts.get, reverse=True):
        group = min(groups, key=lambda names: sum(counts[name] for name in names))
        group.append(author)
    return [" ".join(group) for group in groups]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--github-output", type=Path)
    args = parser.parse_args()
    counts = {}
    errors = list(check_build(ROOT, counts))
    for error in errors:
        print(error, file=sys.stderr)
    if not errors and args.github_output:
        with args.github_output.open("a", encoding="utf-8") as output:
            print("targets=" + json.dumps(build_groups(counts)), file=output)
    sys.exit(bool(errors))
