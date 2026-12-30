---
name: Work Unit
about: Scoped, independently reviewable formalisation task, proof, or fix
title: "[ChX / Tag] Short imperative description"
labels: ["kind:work-unit", "status:ready"]
---

## Target

- **Book reference & page:** (e.g., §4.6, Theorem 4.14, pp. 80–81)
- **Ledger / tag ref:** (e.g., `B4.6-gap-1-faces` in `docs/ledger.csv`)
- **Target module(s):** (e.g., `Bretto/Chapter4/Faces.lean`)

## Prerequisites

- [ ] Required declarations/Issues already merged on `main`: (list or "None")

## Mathematical specification

State the exact definitions/hypotheses/conclusion to be formalised (paraphrased in our own words, noting any known errata or conventions from `docs/ERRATA.md` / `docs/GAPS.md`).

## Acceptance criteria

- [ ] Target declaration(s) implemented with `@[bretto ...]` tag(s) and no `sorry` / `admit` / custom axioms
- [ ] Non-trivial witness or counterexample added in `Bretto/Chapter*/Examples.lean`
- [ ] `lake --wfail build` and `./scripts/check.sh` pass
- [ ] `docs/TAGS.md`, `docs/ledger.csv`, and `docs/GAPS.md` / `docs/ERRATA.md` updated if status changes
- [ ] Independent 5-vector adversarial statement-fidelity review recorded on the PR
