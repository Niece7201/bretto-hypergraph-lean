# Status and claims

Snapshot: 2026-12-26. This is the authoritative plain-language statement of
what this repository does and does not claim. Machine-readable status lives in
`docs/TAGS.md` (generated from `@[bretto]` tags); book errors are in
`docs/ERRATA.md`; conventions and open gaps are in `docs/GAPS.md`.

## What is claimed

- The project is a Lean 4.36.0 / Mathlib v4.36.0 formalisation of the
  foundational hypergraph material of Alain Bretto, *Hypergraph Theory: An
  Introduction* (Springer, 2013), Chapters 1–7, within the scope below.
- `lake build` and `./scripts/check.sh` pass. `check.sh` checks that every
  module under `Bretto/` is imported by `Bretto.lean`, scans all `Bretto`
  sources for forbidden constructs (`sorry`, `admit`, custom axioms,
  `native_decide`, `unsafe`, `extern`, …), and runs an axiom audit over the
  compiled environment.
- The last full audit (see `docs/FINAL_VERIFICATION_REPORT.md`) checked
  4,240 `Bretto.*` declarations: every one depends only on Lean's standard
  axioms `propext`, `Classical.choice`, `Quot.sound`; there is no `sorryAx`
  dependence, no custom axiom, and no unsound meta/extern escape.
- `docs/TAGS.md` currently lists **145 tagged declarations: 131 proved,
  14 defined** (0 stated, deferred, or out-of-scope tags). Fidelity tags:
  84 faithful, 27 strengthened hypothesis, 21 corrected, 13 convention.
- The source transcription (`latex/bretto/`) is a checked LaTeX rendering of
  the book's Chapters 1–7 (text and mathematics; see `latex/bretto/PROGRESS.md`
  and `QA-PASS.md`), used to audit statements against the printed book.

## What is *not* claimed

1. **Not a line-by-line transcription of everything in the book.** The target
   is the mathematical definitions and in-scope numbered results, not the
   prose, narrative examples, figures, or the book's own proofs. Where the
   book's proof is wrong or incomplete, a different proof is given and the
   issue is recorded in `docs/ERRATA.md`.
2. **Not the printed statements verbatim.** Many printed statements are false
   as printed or need hypotheses the book treats as standing assumptions; the
   Lean statements are corrected/strengthened versions, recorded as tags with
   fidelity `corrected` or `strengthenedHyp` and explained in `ERRATA.md` /
   `GAPS.md`.
3. **Not executable algorithms or complexity.** Algorithms 1–10 are not
   implemented; complexity claims (e.g. Proposition 5.1's `O(m²)` claim,
   Theorem 6.2's NP-completeness) are not formalised. Mathematical objects
   behind the algorithms (e.g. the reduction hypergraph `RH`) are formalised.
4. **Not the topological face theory of §4.6.** Planarity is defined by the
   incidence-curve embedding (Theorem 4.14(iii)) and Proposition 4.12 is
   proved for it. Proposition 4.13 (Euler's formula) is proved for a
   combinatorial rotation-system (hypermap) surrogate in
   `Bretto/Chapter4/Faces.lean`, with the E14 correction, not for faces of
   the curve embedding; extracting that rotation system and proving Theorem
   4.14(i)⇔(ii) is not done. This is the one substantive open mathematical
   gap: see `docs/GAPS.md` §21 for the concrete work list.
5. **Not Chapter 7 as a theory.** Chapter 7 is a prose survey; only its
   formalisable constructions are represented. The §7.1.7 partition property
   `P` is unspecified in the book and is not formalised.
6. **Not a guarantee that the book is error-free beyond the recorded
   errata.** Read `docs/ERRATA.md`; the list is evidence-driven, with Lean
   counterexamples where possible.

## Coverage by chapter

| Chapter | Tagged declarations | Coverage / notes |
|---|---:|---|
| 1 Basic concepts | 16 | §1.1–§1.4 definitions, examples, matrices/entropy, similarity/kernel/metric, morphisms/isomorphisms, generalised hypergraphs. E4/E5/E6 corrections. |
| 2 First properties | 22 (21 proved, 1 defined) | Graphs vs hypergraphs, line/2-section/incidence graphs, Helly/strong Helly, subtree/conformal, transversals/matching/König, linear spaces. E2/E3 corrections. |
| 3 Colourings | 21 | §3.1–§3.2 results including Brooks, refined Brooks, Sterboul/Défossez, orbit decomposition, critical hypergraphs, odd-cycle hypergraph. E11/E13/E23 corrections. |
| 4 Particular hypergraphs | 50 | Interval, unimodular/discrepancy, balanced/totally balanced, normal/perfect, arboreal/acyclicity/hypertree width, planarity via curve embedding; Euler formula for the combinatorial hypermap surrogate. E1/E10/E14/E19/E20 corrections. |
| 5 Reduction–contraction | 16 (12 proved, 4 defined) | Chapter 5 morphism, reduction hypergraph `RH`, associated graph, Props. 5.1–5.5, Lemmas 5.1–5.2, Remark 5.1. E15/E21/E24 corrections. Algorithms 6–9 not executable. |
| 6 Dirhypergraphs | 16 (11 proved, 5 defined) | §6.1–§6.4 definitions, Props. 6.1–6.5, Lemmas 6.1–6.3, Theorems 6.1/6.3, Cor. 6.1 refuted, Prop. 6.2 corrected. E8/E9/E16/E18/E22. |
| 7 Applications | 4 (all defined) | §7.1 constructions: molecular, minimal forbidden sets, CSP/database scopes, image neighbourhood hypergraph. No theorems in the book chapter. |

## Errata at a glance (the book issues)

Full statements, counterexamples, and fixes: [`docs/ERRATA.md`](ERRATA.md).
E7 is a retired OCR artifact, not a book error.

| # | Issue (short) |
|---|---|
| E1 | Thm 4.8 / Lemma 4.3 hold only for *totally* balanced, not balanced (C₄ refutes balanced form). |
| E2 | Prop 2.2 fails with the §1.1 loop-exception degree; star-cardinality form proved. |
| E3 | Prop 2.3: dual of a linear hypergraph need not be linear (true twins); intersection bound proved. |
| E4 | `Δ(H) = r(H*)` fails with loops; loop-free/star-cardinality forms proved. |
| E5 | Thm 1.1 proof applies Schur product to non-symmetric matrices; PSD/PD proved differently. |
| E6 | Prop 1.3 proof leaves the normalized metric step unjustified; metric proved. |
| E7 | *(Retired)* Algorithm 6 `∩ = ∅` was an OCR artifact; print has `≠ ∅`. |
| E8 | Prop 6.2 is false for the p. 98 dual; corrected with a reversed dual. |
| E9 | Cor 6.1 is false in both directions; counterexamples given. |
| E10 | Thm 4.12(d) (`> 3` cycles) does not characterise α-acyclicity; corrected to conformal + chordal 2-section. |
| E11 | Thm 3.2 misses the `Δ(H) = 1` exception; corrected and proved. |
| E12 | Thm 2.3 proof has a sign error; Lean uses the correct inequality. |
| E13 | Thm 3.6 proof prints `V⁺ ∪ V₂` instead of `V⁻ ∪ V₂`; Lean proof corrects it. |
| E14 | Prop 4.13 omits connectedness; Euler formula needs `1 + c`. |
| E15 | Lemma 5.1(ii) says `> 2` hyperedges; proof and truth are `≥ 2`. |
| E16 | Prop 6.4 omits connectedness of `L(H)`. |
| E17 | Ch 7: `< α` vs `≤ α` (resolved to `≤`), and `deg(x)=2` read as `|e|=2`. |
| E18 | Lemma 6.1 fails in both directions even for simple dirhypergraphs; true directions proved. |
| E19 | Thm 4.12 needs the *reduced* induced hypergraph in the indexed setting; `(a⇔d)` needs nonempty vertices. |
| E20 | Thm 4.13(c) needs *all* subhypergraphs, not only maximal contained-edge ones. |
| E21 | Prop 5.2's printed proof map is not a morphism; proved under the actual touching-cover hypothesis. |
| E22 | Thm 6.3 proof assumes isomorphic `R` and `R'` without justification; existential theorem proved by transport. |
| E23 | Thm 3.4's auxiliary-hypergraph proof has two gaps; full statement proved via `Aut(H)` orbits. |
| E24 | Prop 5.3 says "connected component" where the proof only shows connectedness; corrected. |

## Known conventions and gaps (summary)

Read [`docs/GAPS.md`](GAPS.md) for all 24 entries. The ones that change what a
reader might expect:

- **Plain-text conventions:** indexed `MultiHypergraph` preserving edge
  multiplicity; loop degree counts a loop twice; rank/co-rank as `Option ℕ`;
  induced subhypergraph drops empty/singleton traces without inserting `∅`;
  walk-based connectivity/distance in `ℕ∞` (with `PathData` bridge proved);
  antichain sense of "simple"; dual vertex type is the edge-index type.
- **Open gap:** `GAPS.md` §21 — topological faces and Theorem 4.14(i)⇔(ii),
  plus connecting `HasIncidencePlanarEmbedding` to the rotation-system API.
- **Out of scope by policy:** executable Algorithms 1–10 and complexity
  claims; §7.1.7 partition property (unspecified in the book); narrative
  examples and figures.

## For AI agents and automated reviewers

Before using, restating, or formalising a book statement here, read
[`docs/ERRATA.md`](ERRATA.md) and the relevant part of
[`docs/GAPS.md`](GAPS.md). Many book claims are false as printed or rely on
implicit conventions. The authoritative Lean statement is the tagged one in
`docs/TAGS.md` (or the blueprint entry with the same tag); do not silently
"repair" a Lean statement back to the printed book without checking the
errata and the tag's fidelity note.

## Verification commands

```bash
lake build
./scripts/check.sh        # build + import check + source scan + axiom audit
lake exe bretto-report    # regenerate docs/TAGS.md (must leave no diff)
```
