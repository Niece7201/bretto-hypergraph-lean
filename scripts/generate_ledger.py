#!/usr/bin/env python3
"""Generate docs/ledger.csv from docs/TAGS.md and tracked open gaps.

Usage:
  python3 scripts/generate_ledger.py          # write docs/ledger.csv
  python3 scripts/generate_ledger.py --check  # exit 1 if docs/ledger.csv is stale
"""

from __future__ import annotations

import csv
import io
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TAGS_MD = ROOT / "docs" / "TAGS.md"
LEDGER_CSV = ROOT / "docs" / "ledger.csv"

FIELDNAMES = [
    "ref",
    "chapter",
    "kind",
    "page",
    "status",
    "fidelity",
    "lean_decl",
    "erratum_id",
    "notes",
]

# Explicitly tracked open mathematical gaps from docs/GAPS.md §21
OPEN_GAP_ROWS = [
    {
        "ref": "B4.6-gap-1-faces",
        "chapter": "4",
        "kind": "definition",
        "page": "78-81",
        "status": "open_gap",
        "fidelity": "open",
        "lean_decl": "",
        "erratum_id": "",
        "notes": "GAPS §21 step 1: define topological faces of HasIncidencePlanarEmbedding as connected components of the complement in R^2",
    },
    {
        "ref": "B4.6-gap-2-rotation-system",
        "chapter": "4",
        "kind": "theorem",
        "page": "78-81",
        "status": "open_gap",
        "fidelity": "open",
        "lean_decl": "",
        "erratum_id": "",
        "notes": "GAPS §21 step 2: extract a Hypermap rotation system from HasIncidencePlanarEmbedding with face bijection",
    },
    {
        "ref": "B4.6-gap-3-thm4.14-equiv",
        "chapter": "4",
        "kind": "theorem",
        "page": "80-81",
        "status": "open_gap",
        "fidelity": "open",
        "lean_decl": "",
        "erratum_id": "",
        "notes": "GAPS §21 step 3: prove Theorem 4.14(i)<->(ii)<->(iii) and Lemma 4.4 for topological curve-embedding faces",
    },
    {
        "ref": "B4.6-gap-4-euler-topological",
        "chapter": "4",
        "kind": "proposition",
        "page": "80",
        "status": "open_gap",
        "fidelity": "open",
        "lean_decl": "",
        "erratum_id": "E14",
        "notes": "GAPS §21 step 4: instantiate Proposition 4.13 (E14-corrected n - m + f = 1 + c) for topological faces, removing c <= f",
    },
]


def infer_chapter(tag: str) -> str:
    m = re.match(r"^B(\d+)\.", tag)
    return m.group(1) if m else ""


def infer_kind(tag: str, status: str) -> str:
    lower = tag.lower()
    if status == "defined":
        return "definition"
    for token, kind in [
        ("-thm", "theorem"),
        ("-prop", "proposition"),
        ("-cor", "corollary"),
        ("-lemma", "lemma"),
        ("-remark", "remark"),
        ("-def", "definition"),
        ("-ex", "example"),
    ]:
        if token in lower:
            return kind
    return "result"


def extract_errata(note: str) -> str:
    found = sorted(set(re.findall(r"\bE\d+\b", note)), key=lambda s: int(s[1:]))
    return ";".join(found)


def parse_tags_md(text: str) -> list[dict[str, str]]:
    rows: list[dict[str, str]] = []
    for line in text.splitlines():
        if not line.startswith("| B"):
            continue
        # Split Markdown table cells while respecting escaped \|
        parts = re.split(r"(?<!\\)\|", line.strip().strip("|"))
        if len(parts) < 6:
            continue
        tag = parts[0].strip()
        decl = parts[1].strip().strip("`")
        page = parts[2].strip()
        if page == "—":
            page = ""
        status = parts[3].strip()
        fidelity = parts[4].strip()
        note = parts[5].strip().replace("\\|", "|")
        rows.append(
            {
                "ref": tag,
                "chapter": infer_chapter(tag),
                "kind": infer_kind(tag, status),
                "page": page,
                "status": status,
                "fidelity": fidelity,
                "lean_decl": decl,
                "erratum_id": extract_errata(note),
                "notes": note,
            }
        )
    return rows


def render_csv(rows: list[dict[str, str]]) -> str:
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=FIELDNAMES, lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return buf.getvalue()


def main() -> int:
    if not TAGS_MD.exists():
        print(f"error: {TAGS_MD} not found", file=sys.stderr)
        return 1

    rows = parse_tags_md(TAGS_MD.read_text(encoding="utf-8")) + OPEN_GAP_ROWS
    rendered = render_csv(rows)

    if "--check" in sys.argv:
        if not LEDGER_CSV.exists():
            print(f"error: {LEDGER_CSV} is missing; run python3 scripts/generate_ledger.py", file=sys.stderr)
            return 1
        existing = LEDGER_CSV.read_text(encoding="utf-8")
        if existing != rendered:
            print(f"error: {LEDGER_CSV} is out of sync with {TAGS_MD}; run python3 scripts/generate_ledger.py", file=sys.stderr)
            return 1
        print(f"ledger check passed ({len(rows)} rows)")
        return 0

    LEDGER_CSV.write_text(rendered, encoding="utf-8")
    print(f"wrote {LEDGER_CSV.relative_to(ROOT)} ({len(rows)} rows)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
