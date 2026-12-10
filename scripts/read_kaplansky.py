"""Read SRC-000402 through Librarian; keep returned book text outside Git."""
import argparse
import asyncio
import json
from pathlib import Path
import sqlite3
import sys

SOURCE_SHA256 = "ed6b85f0e33430dd1d68644a4020fff532a00290f6efd4f7d033499851155bd1"


async def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--librarian", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    destination = args.output.resolve()
    if destination.is_relative_to(root):
        parser.error("Book text must be stored outside the repository")
    sys.path.insert(0, str(args.librarian / "src"))
    from librarian import config, mcp_server

    cfg = config.load(args.librarian / "config/local.toml")
    state = mcp_server.State(cfg)
    state.con = sqlite3.connect(
        cfg.db_path.resolve().as_uri() + "?mode=ro", uri=True, check_same_thread=False
    )
    state.ready.set()
    operations = {}
    mcp_server.build({"state": state}, operations)
    try:
        books = await operations["list_books"](filter="Kaplansky")
        book = next(b for b in books["books"] if b["sha256"] == SOURCE_SHA256)
        contents = await operations["contents"](book=SOURCE_SHA256)
        pages = []
        for page in range(1, book["pdf_pages"] + 1):
            result = await operations["read_page"](book=SOURCE_SHA256, pdf_page=page)
            if "error" in result:
                raise RuntimeError(result)
            pages.append(result)
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(json.dumps({"source_id": "SRC-000402", "book": book,
                                          "contents": contents, "pages": pages},
                                         ensure_ascii=False, indent=2), encoding="utf-8")
        print(f"Read {len(pages)} pages through Librarian into {destination}")
    finally:
        state.con.close()


if __name__ == "__main__":
    asyncio.run(main())
