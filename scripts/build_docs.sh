#!/usr/bin/env bash
# Build the public documentation site into docs_site/ (gitignored):
#   docs_site/blueprint/  leanblueprint HTML + print.pdf + dependency graph
#   docs_site/api/        doc-gen4 API documentation for the Bretto library
#   docs_site/index.html  small landing page linking the two
#
# Usage: ./scripts/build_docs.sh [--no-api]
#   --no-api  skip doc-gen4 (its first build also generates docs for all
#             imported Mathlib modules and can take a long time; results are
#             cached under .lake/build)
set -euo pipefail

cd "$(dirname "$0")/.."

BUILD_API=1
if [ "${1:-}" = "--no-api" ]; then
  BUILD_API=0
fi

# Lean toolchain and pip --user binaries (macOS default for leanblueprint/plasTeX).
export PATH="$HOME/.elan/bin:$HOME/Library/Python/3.13/bin:$PATH"

if ! command -v leanblueprint >/dev/null 2>&1; then
  echo "build_docs: leanblueprint not found on PATH." >&2
  echo "  Install with: pip install --user leanblueprint" >&2
  echo "  (or add the pip --user bin directory to PATH)." >&2
  exit 1
fi

echo "==> h1: build Lean library and refresh docs/TAGS.md"
lake build
lake exe bretto-report

echo "==> h2: build blueprint (PDF, web + dependency graph, checkdecls)"
leanblueprint pdf
leanblueprint web
leanblueprint checkdecls

if [ "$BUILD_API" = "1" ]; then
  echo "==> h3: build doc-gen4 API documentation (first run also documents Mathlib; slow)"
  # The git remote is self-hosted (not GitHub), so doc-gen4's default
  # github source-URI inference fails; use local file URIs for source links.
  DOCGEN_SRC=file lake build Bretto:docs
else
  echo "==> h3: skipping doc-gen4 API documentation (--no-api)"
fi

OUT="docs_site"
rm -rf "$OUT"
mkdir -p "$OUT/blueprint"
if [ "$BUILD_API" = "1" ]; then
  mkdir -p "$OUT/api"
fi

cp -R blueprint/web/. "$OUT/blueprint/"
cp blueprint/print/print.pdf "$OUT/blueprint/print.pdf"
if [ "$BUILD_API" = "1" ]; then
  cp -R .lake/build/doc/. "$OUT/api/"
fi
touch "$OUT/.nojekyll"

cat > "$OUT/index.html" <<'HTML'
<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>bretto-hypergraph-lean docs</title>
<style>
body { font-family: system-ui, sans-serif; max-width: 46rem; margin: 3rem auto; padding: 0 1rem; line-height: 1.5; }
code { background: #f2f2f2; padding: 0.1em 0.3em; }
</style>
</head>
<body>
<h1>bretto-hypergraph-lean documentation</h1>
<p>Lean 4 formalisation of chapters 1&ndash;7 of Alain Bretto,
<i>Hypergraph Theory: An Introduction</i> (Springer, 2013).</p>
<p><b>Read the errata first:</b> many book statements are corrected in Lean.
See <code>docs/ERRATA.md</code> and <code>docs/GAPS.md</code> in the repository,
and <code>docs/STATUS.md</code> for claims and gaps.</p>
<ul>
<li><a href="blueprint/index.html">Blueprint</a>
    (<a href="blueprint/print.pdf">PDF</a>) &mdash; informal statements,
    dependency graph, formalisation notes.</li>
<li><a href="api/index.html">API documentation</a> (doc-gen4; omitted if built with <code>--no-api</code>).</li>
</ul>
</body>
</html>
HTML

echo "==> build_docs: done"
echo "  $OUT/index.html"
echo "  $OUT/blueprint/index.html (and print.pdf)"
if [ "$BUILD_API" = "1" ]; then
  echo "  $OUT/api/index.html"
fi
