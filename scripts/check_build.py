"""Check author import trees and coverage before partitioning the default build."""
import argparse
import json
from pathlib import Path
import re
import sys

from check_coverage import lean_code


ROOT = Path(__file__).resolve().parents[1]
HEADER = re.compile(
    r"\A\s*(?:module\s+)?(?:prelude\s+)?"
    r"(?:(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?[\w.]+\s*)*")
IMPORT = re.compile(r"\bimport\s+(?:all\s+)?([\w.]+)")
DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|protected)\s+)?"
    r"(?:abbrev|theorem|lemma|def|structure|inductive|class|instance)\s+([^\s({:]+)",
    re.MULTILINE
)

LEDGER_AUTHORS = {
    "Copson", "Hunter", "Kinsey", "Laures", "Lebl", "OSearcoid", "Trench", "Vasudeva",
    "Wilansky", "Zorich",
}

# A second volume may build on its own first volume. Otherwise each book stands alone.
FIRST_VOLUMES = {
    "Lebl.BasicAnalysis2": "Lebl.BasicAnalysis1",
    "Tao.Analysis2": "Tao.Analysis1",
    "Zorich.MathematicalAnalysis2": "Zorich.MathematicalAnalysis1",
}
# Imports still to be removed, one "importer imported" pair per line. Never add to it.
PENDING_IMPORTS = "scripts/cross_book_imports.txt"


def imports(source):
    return IMPORT.findall(HEADER.match(source)[0])


def book_of(module):
    return ".".join(module.split(".")[:2])


def crosses_books(importer, imported, authors):
    author = imported.split(".")[0]
    if author not in authors:
        return False
    if "." not in importer:
        return author != importer
    book = book_of(importer)
    return book_of(imported) not in {book, FIRST_VOLUMES.get(book)}


def confirmed_errata(book):
    """IDs written up in errata.tex whose objection is closed with a verdict."""
    try:
        written = (book / "errata.tex").read_text(encoding="utf-8")
        objections = (book / "OBJECTION.md").read_text(encoding="utf-8")
    except FileNotFoundError:
        return set()
    confirmed = set()
    for section in re.split(r"^## ", objections, flags=re.MULTILINE)[1:]:
        name = section.split(":", 1)[0]
        verdict = re.search(r"^- Verdict: (.+)", section, re.MULTILINE)
        if (re.search(r"^- Status: closed$", section, re.MULTILINE) and verdict
                and not verdict[1].startswith("our misreading")):
            confirmed.add(name)
    return confirmed & set(re.findall(r"^\\erratum\{([^}]+)\}", written, re.MULTILINE))


def check_book(book, code):
    for filename in ("manifest.json", "issues.json"):
        if not (book / "coverage" / filename).is_file():
            yield f"{book}: missing coverage/{filename}"
            return
    records = json.loads((book / "coverage/manifest.json").read_bytes())
    ledger = json.loads((book / "coverage/issues.json").read_bytes())
    issues = ledger["open"]
    corrected = ledger.get("corrected", [])
    ids = {item["id"] for item in records}
    if len(ids) != len(records):
        yield f"{book}: duplicate source IDs"
    open_ids = {item["id"] for item in records if item["status"] == "open"}
    if sorted(open_ids) != sorted(issue["id"] for issue in issues):
        yield f"{book}: open records and issue IDs disagree"
    corrected_ids = {item["id"] for item in records if item["status"] == "corrected"}
    if sorted(corrected_ids) != sorted(issue["id"] for issue in corrected):
        yield f"{book}: corrected records and issue IDs disagree"
    resolved = ids - open_ids - corrected_ids
    for issue in issues + corrected:
        for key in ("counterexample", "correction", "partial", "refutation"):
            if key in issue and issue[key] not in resolved:
                yield f"{book.name}/{issue['id']}: unresolved {key} {issue[key]}"
        # A repair that is stated but not yet proved.
        if "proposed" in issue and issue["proposed"] not in open_ids:
            yield f"{book.name}/{issue['id']}: proposed {issue['proposed']} is not open"
    errata = {item["id"]: item.get("errata") for item in records}
    confirmed = confirmed_errata(book) if corrected or any(errata.values()) else set()
    # An added condition also needs a confirmed entry behind it.
    for item in records:
        if (item["status"] == "implemented" and item.get("errata")
                and item["errata"] not in confirmed):
            yield f"{book.name}/{item['id']}: unconfirmed errata {item['errata']}"
    for issue in corrected:
        label = f"{book.name}/{issue['id']}"
        if "correction" not in issue:
            yield f"{label}: corrected without a proved correction"
        if issue.get("errata") not in confirmed:
            yield f"{label}: unconfirmed errata {issue.get('errata')}"
        if issue.get("errata") != errata.get(issue["id"]):
            yield f"{label}: manifest and issue errata disagree"
    names = {}
    for item in records:
        label = f"{book.name}/{item['id']}"
        path = book / item["file"] if item["file"] else None
        # An open item need not have a module yet.
        if path not in code and (path or item["status"] != "open"):
            yield f"{label}: missing module {path}"
            continue
        if missing := set(item["dependencies"]) - ids:
            yield f"{label}: unknown dependencies {sorted(missing)}"
        if item["status"] in {"open", "corrected"}:
            continue
        if item["status"] not in {"implemented", "referenced"}:
            yield f"{label}: unknown status {item['status']}"
        if path not in names:
            # A name directly before .{u} keeps the dot.
            names[path] = {name.rstrip(".") for name in DECL.findall(code[path])}
            # Ledgers may qualify a name by the namespace surrounding it.
            names[path] |= {"." + name.split(".")[-1] for name in names[path]}
        for key in ("declaration", "alias"):
            name = item[key]
            if name not in names[path] and not (
                    name and "." in name and "." + name.split(".")[-1] in names[path]):
                yield f"{label}: missing {key} {item[key]} in {path.name}"


def check_build(root, counts=None):
    # Match the root modules discovered by lakefile.lean. Also catch a new
    # directory whose author forgot to add the aggregate module.
    authors = {p.stem for p in root.glob("*.lean") if p.name != "lakefile.lean"}
    for directory in root.iterdir():
        if directory.name.startswith(".") or directory.name in {"scripts", "build"}:
            continue
        if directory.name not in authors and directory.is_dir() and any(directory.rglob("*.lean")):
            yield f"{directory.name}: missing author module {directory.name}.lean"
    if not authors:
        yield "no author modules found"
    listed = root / PENDING_IMPORTS
    pending_imports = {tuple(line.split()) for line in listed.read_text().splitlines()
                       } if listed.is_file() else set()
    crossing = set()
    for author in sorted(authors):
        # CI passes these names as space-separated Lake arguments.
        if not author.isidentifier():
            yield f"{author}: expected a single author identifier"
            continue
        entry = root / f"{author}.lean"
        files = [entry, *(root / author).rglob("*.lean")]
        code = {p: lean_code(p.read_text(encoding="utf-8-sig")) for p in files}
        modules = {".".join(p.relative_to(root).with_suffix("").parts): p for p in files}
        crossing |= {(name, imported) for name, path in modules.items()
                     for imported in imports(code[path])
                     if crosses_books(name, imported, authors)}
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
            for imported in imports(code[modules[name]]):
                if imported.startswith(author + "."):
                    pending.append(imported)
        for name in sorted(modules.keys() - seen):
            yield f"{name}: unreachable from {author}.lean"
        if author in LEDGER_AUTHORS:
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
    for name, imported in sorted(crossing - pending_imports):
        yield f"{name}: imports {imported} from another book"
    for entry in sorted(pending_imports - crossing):
        yield f"{PENDING_IMPORTS}: remove the line {' '.join(entry)}"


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
