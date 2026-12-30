#!/usr/bin/env python3
"""Static source checks for the Bretto Lean development.

Checks, over all `.lean` files (comments and string literals stripped):
  * no sorry/admit/native_decide/custom axiom/unsafe/implemented_by/extern/
    partial/Lean.ofReduceBool/Lean.trustCompiler;
  * every `Bretto/.../*.lean` file is imported by `Bretto.lean`;
  * imports in `Bretto/` and `Bretto.lean` stay within Bretto/Mathlib/Lean
    (so no reference library such as PaperLib, TauCeti or Stacks leaks in);
  * `lakefile.toml` does not mention those reference libraries.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
FORBIDDEN_WORDS = re.compile(
    r"\b(sorry|sorryAx|admit|native_decide|unsafe|implemented_by|extern|partial|axiom)\b"
)
FORBIDDEN_NAMES = re.compile(r"Lean\.(ofReduceBool|trustCompiler)")
ALLOWED_IMPORT_PREFIXES = ("Bretto", "Mathlib", "Lean")

def strip_comments_and_strings(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_string:
            if c == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if c == '"':
                in_string = False
                out.append(" ")
            else:
                out.append("\n" if c == "\n" else " ")
            i += 1
            continue
        if depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
                continue
            if c == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if c == "\n" else " ")
            i += 1
            continue
        if c == "-" and nxt == "-":
            # line comment
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if c == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
            continue
        if c == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue
        out.append(c)
        i += 1
    return "".join(out)

def main() -> int:
    failures = []
    lean_files = sorted((ROOT / "Bretto").rglob("*.lean"))
    top = ROOT / "Bretto.lean"
    top_imports = set()
    if top.exists():
        for line in top.read_text().splitlines():
            if line.startswith("import "):
                top_imports.add(line.split(None, 1)[1].strip())
    else:
        failures.append("Bretto.lean is missing")

    checked = 0
    for f in lean_files:
        rel = f.relative_to(ROOT)
        module = str(rel.with_suffix("")).replace("/", ".")
        if module not in top_imports:
            failures.append(f"{rel}: module {module} is not imported by Bretto.lean")
        raw = f.read_text()
        clean = strip_comments_and_strings(raw)
        for lineno, line in enumerate(clean.splitlines(), 1):
            m = FORBIDDEN_WORDS.search(line)
            if m:
                failures.append(f"{rel}:{lineno}: forbidden token `{m.group(1)}`")
            m2 = FORBIDDEN_NAMES.search(line)
            if m2:
                failures.append(f"{rel}:{lineno}: forbidden name `Lean.{m2.group(1)}`")
        # imports in all lean sources
        for lineno, line in enumerate(raw.splitlines(), 1):
            stripped = line.strip()
            if stripped.startswith("import "):
                mod = stripped.split(None, 1)[1].strip()
                if not mod.split(".")[0] in ALLOWED_IMPORT_PREFIXES:
                    failures.append(f"{rel}:{lineno}: disallowed import `{mod}`")
        checked += 1

    # top-level Bretto.lean scanner too
    if top.exists():
        raw = top.read_text()
        clean = strip_comments_and_strings(raw)
        for lineno, line in enumerate(clean.splitlines(), 1):
            m = FORBIDDEN_WORDS.search(line)
            if m:
                failures.append(f"Bretto.lean:{lineno}: forbidden token `{m.group(1)}`")
            m2 = FORBIDDEN_NAMES.search(line)
            if m2:
                failures.append(f"Bretto.lean:{lineno}: forbidden name `Lean.{m2.group(1)}`")
        for lineno, line in enumerate(raw.splitlines(), 1):
            s = line.strip()
            if s.startswith("import "):
                mod = s.split(None, 1)[1].strip()
                if mod.split(".")[0] not in ALLOWED_IMPORT_PREFIXES:
                    failures.append(f"Bretto.lean:{lineno}: disallowed import `{mod}`")

    lakefile = ROOT / "lakefile.toml"
    if lakefile.exists():
        lf = lakefile.read_text()
        for banned in ("PaperLib", "TauCeti", "Stacks"):
            if banned.lower() in lf.lower():
                failures.append(f"lakefile.toml mentions forbidden reference library `{banned}`")

    if failures:
        for fail in failures:
            print("error: " + fail, file=sys.stderr)
        return 1
    print(f"source-check: {checked} Bretto Lean files clean; imports complete and restricted to Bretto/Mathlib/Lean")
    return 0

if __name__ == "__main__":
    sys.exit(main())
