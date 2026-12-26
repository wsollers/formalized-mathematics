"""List direct dependencies on textbook modules outside each assigned book."""

import sys
from pathlib import Path

from pace import BOOKS, HOME, check_imports

base = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HOME.parents[1]
HOME.mkdir(parents=True, exist_ok=True)
out = [
    "# Existing textbook imports",
    "",
    "Each entry gives the importing file, line, and external textbook module.",
    "",
]
total = 0
for author, books in BOOKS.items():
    for book in books:
        root = base / author / book
        issues = []
        for path in sorted(root.rglob("*.lean")) + [root.with_suffix(".lean")]:
            for line_no, line in enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1):
                if "import" not in line:
                    continue
                try:
                    check_imports(line, author + "." + book, path)
                except ValueError as e:
                    issues.append(
                        "- "
                        + path.relative_to(base).as_posix()
                        + ":"
                        + str(line_no)
                        + "  "
                        + str(e).split(" imports ")[1].split(" outside ")[0]
                    )
        total += len(issues)
        print(author, book, len(issues))
        out += ["## " + author + " " + book + " (" + str(len(issues)) + ")", "", *issues, ""]
print("Total", total)
(HOME / "imports.md").write_text("\n".join(out), encoding="utf8")
