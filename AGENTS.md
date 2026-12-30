# Agent and Contributor Guide (`bretto-hypergraph-lean`)

This repository is a Lean 4 formalisation of Alain Bretto, *Hypergraph Theory: An Introduction* (Springer, 2013), Chapters 1–7.

## Ground truth — read before editing

1. `docs/STATUS.md` — what is claimed and what is explicitly not claimed.
2. `docs/ledger.csv` & `docs/TAGS.md` — machine-readable inventory of all `@[bretto]` tags and tracked open gaps (`open_gap`).
3. `docs/ERRATA.md` — known book errors (E1–E24) with Lean counterexamples.
4. `docs/GAPS.md` — representation conventions and the one open mathematical gap (§21, topological face theory of §4.6).
5. `docs/DESIGN.md` — core carrier (`MultiHypergraph V ι` in `Bretto/Core.lean`) and upstream attribution rules.

## Hard invariants

- **No `sorry`, `admit`, `unsafe`, `native_decide`, or custom `axiom`** anywhere under `Bretto/`.
- **Standard axioms only:** every `Bretto.*` declaration must depend only on `{propext, Classical.choice, Quot.sound}`.
- **Clean build & gates:** before opening a PR, run:
  ```bash
  lake --wfail build
  ./scripts/check.sh
  lake exe bretto-report
  python3 scripts/generate_ledger.py --check
  ```
- **Never weaken a statement to make a proof pass.** If a printed statement in the book is false as stated:
  1. Do not silently alter or weaken the statement without recording it.
  2. Formalise a concrete counterexample in `Bretto/Chapter*/Examples.lean`.
  3. Document the error in `docs/ERRATA.md` and mark the corrected theorem with `fidelity := corrected` (or `strengthenedHyp`) in its `@[bretto]` tag.
  4. Never credit a corrected theorem as proof of the false printed statement.
- **Keep `lakefile.toml` Mathlib-only** unless a maintainer explicitly approves a new dependency. If proof ideas or text are adapted from an upstream Apache-2.0 / MIT project (such as Mathlib or PaperLib), preserve the upstream licence notice under `LICENSES/` and cite the source commit in the file docstring.
- **No copyrighted book prose/scans:** cite book section and page numbers in `docs/SOURCES.md` and paraphrase statements in our own words in `blueprint/src/`.

## Issue & PR workflow

- Pick an unclaimed `status:ready` Issue (or file one using `.github/ISSUE_TEMPLATE/work-unit.md`).
- Comment on the Issue with your branch name and scope before starting work to avoid duplicate effort.
- Keep each PR focused on one independently reviewable outcome and link the Issue (`Closes #<N>` or `Refs #<N>`).
- Put mathematical witnesses and book counterexamples in `Bretto/Chapter*/Examples.lean` so every new theorem has a non-trivial instance checking its hypotheses are satisfiable.

## Adversarial statement-fidelity review (required for every proof PR)

Every proof PR must complete the 5-vector checklist in `.github/PULL_REQUEST_TEMPLATE.md` (ideally verified by an independent reviewer or clean-context subagent) and report two separate verdicts on the exact head commit SHA:

1. **Local correctness (`PASS` / `FAIL`):** does the Lean proof establish the exact Lean statement under its stated hypotheses?
2. **Source applicability (`Source-faithful` / `Conditional` / `Unverified`):** does a reader starting from the cited book hypotheses actually obtain the promised conclusion?

The 5 mandatory attack vectors:
1. **Vacuity & non-trivial witness** — confirm hypotheses are satisfiable by a non-trivial hypergraph/instance.
2. **Silent hypothesis inflation** — diff every binder/typeclass against the book; flag undisclosed extra assumptions.
3. **Weakened / tautological conclusion** — unfold definitions transitively to catch dummy predicates, private duplicate carriers, or weakened claims.
4. **Axioms & hygiene** — `0 sorry`, `0 admit`, `0 custom axioms`, `./scripts/check.sh` green.
5. **Prior-art & `LICENSES/` audit** — verify upstream compatibility and attribution notices.
