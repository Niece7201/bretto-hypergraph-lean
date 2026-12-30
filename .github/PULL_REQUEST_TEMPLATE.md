## Summary

- **Linked Issue:** `Closes #` / `Refs #`
- **Book reference / tag(s):**
- **What changed:**

## Mechanical gates (run on exact head SHA)

- [ ] `lake --wfail build` passes with zero warnings
- [ ] `./scripts/check.sh` passes (imports, source scan, axiom audit)
- [ ] `lake exe bretto-report` produces no diff (or updated `docs/TAGS.md` is committed)
- [ ] `python3 scripts/generate_ledger.py --check` passes
- [ ] Relevant `docs/GAPS.md`, `docs/ERRATA.md`, and `blueprint/src/` entries updated (if applicable)

## Adversarial Statement-Fidelity Review

*(Complete via an independent reviewer or clean-context subagent on the exact head commit SHA.)*

- **Reviewed commit SHA:**
- **Reviewer setup:** (e.g., human reviewer, clean-context subagent)
- **Local correctness:** `PASS` / `FAIL` — *(does the Lean proof follow from its stated Lean hypotheses?)*
- **Source applicability:** `Source-faithful` / `Conditional` / `Unverified` / `N/A` — *(does a reader starting from the book's hypotheses get the promised conclusion?)*

### Five mandatory attack vectors

- [ ] **Attack 1 — Vacuity & non-trivial witness:** Verified that hypotheses are satisfiable by a concrete non-trivial instance (witness in `Examples.lean` if new).
- [ ] **Attack 2 — Silent hypothesis inflation (source fidelity):** Compared every binder, typeclass, and side condition against the book; any extra hypothesis is explicitly documented in `@[bretto]` fidelity + `docs/GAPS.md` / `docs/ERRATA.md`.
- [ ] **Attack 3 — Weakened / tautological conclusion:** Unfolded definitions transitively; verified no dummy predicates (`:= True`), private duplicate carriers, or weakened claims.
- [ ] **Attack 4 — Axioms & hygiene:** Confirmed `0 sorry`, `0 admit`, `0 unsafe`, `0 custom axioms`, and `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`.
- [ ] **Attack 5 — Prior-art & `LICENSES/` audit:** Confirmed any adapted proof text/ideas cite the source commit and preserve upstream licence notices under `LICENSES/`.

- **Verdict:** `PASS` | `CHANGES_REQUESTED` | `ESCALATE_TO_HUMAN`
- **Blocking findings:** None
