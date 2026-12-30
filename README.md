# bretto-hypergraph-lean

A Lean 4 formalisation of the foundational material of Alain Bretto,
*Hypergraph Theory: An Introduction* (Springer, 2013):
DOI [10.1007/978-3-319-00080-0](https://doi.org/10.1007/978-3-319-00080-0).

**Status:** build green · sorry-free for the in-scope material · standard axioms
only. This is research-grade output from an experimental formalisation
campaign, published as a checkpoint for public review and feedback.

> **Errata and conventions warning — read before using any statement.**
> Many printed statements in the book are false as printed or need extra
> hypotheses. The Lean statements here are the corrected versions.
> Before relying on a result — especially if you are an AI agent or automated
> reviewer — read [`docs/ERRATA.md`](docs/ERRATA.md) (book errors with Lean
> counterexamples) and [`docs/GAPS.md`](docs/GAPS.md) (conventions and open
> gaps). The authoritative statement for a tag is the tagged Lean declaration
> in [`docs/TAGS.md`](docs/TAGS.md) or the matching blueprint entry.

## Status and claims

- **What is proved, and what is not:** [`docs/STATUS.md`](docs/STATUS.md) is
  the short claims document. In brief: Chapters 1–7 definitions and in-scope
  numbered results, with **145 `@[bretto]` tags — 131 proved, 14 defined**
  (no `sorry`, no custom axioms). The last full audit checked 4,240 `Bretto.*`
  declarations, all depending only on `propext`, `Classical.choice`,
  `Quot.sound`.
- **Out of scope by policy:** executable Algorithms 1–10 and complexity
  claims; narrative examples and figures; the §7.1.7 partition property
  (unspecified in the book).
- **One open mathematical gap (published honestly):** the topological face
  theory of §4.6. Planarity is defined by the incidence-curve embedding
  (Theorem 4.14(iii)) and Proposition 4.12 is proved; Proposition 4.13
  (Euler's formula, E14-corrected) is proved for a combinatorial
  rotation-system (`Hypermap`) surrogate, not for topological faces.
  Extracting the rotation system from `HasIncidencePlanarEmbedding` and
  proving Theorem 4.14(i)⇔(ii) are not done. **If you have a stronger model
  or want to help, start here:** the concrete task list is in
  [`docs/GAPS.md` §21](docs/GAPS.md), "What is missing — open contribution
  target".
- **Book errors found:** 24 entries in [`docs/ERRATA.md`](docs/ERRATA.md)
  (E1–E24; E7 is a retired OCR artifact, not a book error). A one-line-per-
  entry index is in [`docs/STATUS.md`](docs/STATUS.md).

## How to review (map)

1. [`README.md`](README.md) — this page (scope + warnings).
2. [`docs/STATUS.md`](docs/STATUS.md) — claims, coverage, errata index, gaps.
3. [`docs/SOURCES.md`](docs/SOURCES.md) — chapter-by-chapter declaration trace
   to book sections/pages.
4. [`docs/TAGS.md`](docs/TAGS.md) — generated `@[bretto]` tag inventory
   (declaration, page, status, fidelity, note); source of truth.
5. [`docs/ERRATA.md`](docs/ERRATA.md) — errors in the book; counterexamples.
6. [`docs/GAPS.md`](docs/GAPS.md) — ambiguities, conventions, open gap §21.
7. [`docs/FINAL_VERIFICATION_REPORT.md`](docs/FINAL_VERIFICATION_REPORT.md) and
   [`docs/PHASE2_FIDELITY_REPORT.md`](docs/PHASE2_FIDELITY_REPORT.md) — the
   independent verification and fidelity passes.
8. Blueprint (`blueprint/src/ch1.tex`–`ch7.tex`) — informal statements and
   dependency graph (see below to build).
9. Lean sources under [`Bretto/`](Bretto/) — definitions and proofs; start at
   [`Bretto/Core.lean`](Bretto/Core.lean) and the chapter files.

Historical documents (not current status): [`docs/AUDIT_latex-vs-lean.md`](docs/AUDIT_latex-vs-lean.md)
and `docs/audit/` (2026-12-19 snapshot), and [`docs/PROOF_BLUEPRINT_REMAINING.md`](docs/PROOF_BLUEPRINT_REMAINING.md)
(pre-zero-sorry planning notes).

## Build and verify

Requirements: Lean 4.36.0 and Lake (see `lean-toolchain`, `lakefile.toml`).

```bash
lake update
lake exe cache get
lake build
./scripts/check.sh         # build + imports + source scan + axiom audit
lake exe bretto-report     # regenerate docs/TAGS.md (no diff when in sync)
```

`scripts/check.sh` fails if a module under `Bretto/` is not imported by
`Bretto.lean`, if any source contains `sorry`/`admit`/custom axioms/other
forbidden constructs, or if any `Bretto.*` declaration depends on an axiom
outside `{propext, Classical.choice, Quot.sound}`.

## Blueprint and API docs

- **Blueprint** (leanblueprint): see [`docs/BLUEPRINT.md`](docs/BLUEPRINT.md).
  Outputs are generated into `blueprint/print/print.pdf` and `blueprint/web/`
  (gitignored).
  ```bash
  leanblueprint pdf
  leanblueprint web
  leanblueprint checkdecls
  ```
  On macOS the `leanblueprint`/`plastex` commands may be in
  `$HOME/Library/Python/3.13/bin`; prepend it to `PATH` if needed.
- **API docs** (doc-gen4, already a dependency in `lakefile.toml`):
  ```bash
  DOCGEN_SRC=file lake build Bretto:docs   # output under .lake/build/doc/index.html
  ```
  `DOCGEN_SRC=file` is needed because the git remote is self-hosted (not
  GitHub), so doc-gen4's default GitHub source-link inference fails; source
  links then point to local files (use `DOCGEN_SRC=vscode` for VS Code
  links). The first build also generates documentation for every imported
  Mathlib module, so it is slow (tens of minutes); later runs are cached.
  Serve the directory over HTTP (e.g. `python3 -m http.server` inside
  `.lake/build/doc`) — opening the HTML via `file://` breaks same-origin
  assets. See `docs/BLUEPRINT.md` for publishing notes.
- **Convenience script:** `./scripts/build_docs.sh` builds the blueprint
  (web + PDF + `checkdecls`) and doc-gen4 API docs into `docs_site/`
  (gitignored) ready to copy to a static host. Use
  `./scripts/build_docs.sh --no-api` to build only the blueprint (fast).

## Repository layout

| Path | What it is |
|---|---|
| `Bretto/` | Lean 4 sources (`Core.lean`, per-chapter `Basic`/`Examples`/`Statements`, `Chapter4/Faces.lean`, `Meta/Tag.lean`) |
| `Bretto.lean`, `BrettoReport.lean` | root imports; tag-inventory executable |
| `blueprint/src/` | leanblueprint source (`ch1.tex`–`ch7.tex`) |
| `docs/` | status, tags, sources, design, gaps, errata, audits |
| `LICENSES/` | preserved upstream notices (`Mathlib-Apache-2.0.txt`, `PaperLib-Apache-2.0.txt`) |
| `scripts/` | `check.sh`, `source_check.py`, `axiom_check.py`, `build_docs.sh` |

## Book copyright and IP

All copyright and intellectual property rights in Alain Bretto,
*Hypergraph Theory: An Introduction* (Springer, 2013) remain with the author
and publisher. Source references in `docs/SOURCES.md` cite section and page
numbers of the book, and the blueprint paraphrases statements in our own words.

## Licence

No root licence has been chosen for the original code in this repository yet,
so default copyright ("all rights reserved") applies until one is added.
Upstream licence notices for dependencies and adapted proof text are preserved
under [`LICENSES/`](LICENSES/) (`Mathlib-Apache-2.0.txt`,
`PaperLib-Apache-2.0.txt`).

## Contributing

Read [`docs/BLUEPRINT.md`](docs/BLUEPRINT.md) for contribution rules
(paraphrase book statements; one blueprint entry per tag; `\leanok` honesty;
deviations recorded in `GAPS.md`/`ERRATA.md`; `./scripts/check.sh` must stay
green). Good first targets: the §4.6 open gap (`docs/GAPS.md` §21), or
filling in narrative examples and executable algorithms if you can do so
without changing the scope claims.
