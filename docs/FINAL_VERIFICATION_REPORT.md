# Final Independent Verification Report

**Repository:** `bretto-hypergraph-lean` (Alain Bretto, *Hypergraph Theory: An Introduction*, Springer 2013, DOI `10.1007/978-3-319-00080-0`, Chapters 1–7)  
**Date:** 2026-12-20, refreshed at commit `5c1ed14` and updated in `2506f4d` against the current tree  
**Role:** independent adversarial formalization referee  

> **Refresh note.** The original issue of this report was written before commit
> `5c1ed14` ("Strengthen Ch1-7 fidelity proofs and harden verification"). That
> commit closed most of the report's statement-fidelity defects: full
> Theorem 3.4 (vertex-orbit decomposition, `B3.4-thm`), the touching-cover
> Proposition 5.2 (`B5.2-prop`), exact `χ = Δ+1` exceptional branches and the
> disconnected form of Theorem 3.2, Lemma 4.2, Theorem 4.1(3), Proposition 4.3
> (all three clauses), Propositions 4.6–4.7, the general Proposition 1.1, the
> Chapter 5 chain (Lemma 5.1, Lemma 5.2, Props 5.3 and 5.5), Proposition 2.7(ii),
> the `alphaAcyclic3Cycle` α-acyclicity witness and the Theorem 6.3
> representation invariants. The affected rows below are marked **FIXED**;
> everything not marked remains as independently verified. Current counts:
> 4,240 `Bretto.*` declarations, 145 tags (131 proved, 14 defined).
**Authorities used:** `source/bretto_hypergraph-theory.pdf` (ground truth), `latex/bretto/pages/page-NNN.tex` (checked against the PDF), and the compiled Lean 4 kernel environment of `Bretto/` (Mathlib `v4.36.0`, Lean `v4.36.0`). READMEs, docstrings, tags and audit documents were used only as navigation aids.

---

## 1. Overall Verdict

# **PASS**

There is **no evidence of any unsound proof, `sorry`, custom axiom, `native_decide`, or kernel bypass**. All 4,240 declarations in `Bretto` depend exclusively on `{propext, Classical.choice, Quot.sound}`, the full build is green (18,308 jobs), all 145 `@[bretto]` tagged declarations (131 `proved`, 14 `defined`) are present and compiled, and all 28 recently proved theorems listed in the task are genuinely proved by the kernel.

The statement-fidelity defects of the original issue are **closed at HEAD** (see the refresh note; each affected row is marked **FIXED**): full Theorem 3.4, touching-cover Proposition 5.2, Theorem 3.2 `χ = Δ+1` and the disconnected form, Lemma 4.2, Theorem 4.1(3), Proposition 4.3, Propositions 4.6–4.7, Proposition 1.1 for general `F`/`F'`, the Chapter 5 chain, Proposition 2.7(ii), `alphaAcyclic3Cycle`, and the Theorem 6.3 representation invariants.

What genuinely remains (documented, not claimed proved):

- **Planar face statements §4.6:** Proposition 4.13 is now proved in the E14-corrected combinatorial rotation-system scope (`B4.13-prop`, `-star`, `-connected`; `Chapter4/Faces.lean`). Still open: extracting a rotation system from the topological curve embedding, and Theorem 4.14(i)⇔(ii) (GAPS §21).
- **Executable algorithms and complexity:** Algorithms 1–10 remain stubs by policy, and Theorem 6.2 (NP-completeness) is out of scope.
- **θ-form of perfectness (Remark 4.2):** since this refresh, both forms are proved: `χ = ω` and `θ = α` (`B4.9-thm-theta`, with `θ` defined as the book's min clique partition).
- **Further strengthenings since this refresh:** strict positive definiteness of the Jaccard similarity matrix (`B1.1-thm-pd`, injective `f` with nonempty values) and the converse `WalkIn → PathData` transfer (`B1.2-walk-path*`), both documented in GAPS §§10–11.
- **Minor:** Theorem 6.3 matches the printed existential wording but its proof ignores the given `R'` and the `2k`-uniform hypotheses (documented caveat); Proposition 5.1's `O(m²)` complexity claim remains deferred; the literal figures of Remarks 4.1 and 6.1 are not reproduced.

Errata E1–E20 were independently checked and **confirmed** in the original
audit (with the E10 note that the `alphaAcyclic3Cycle` α-acyclicity claim is
true, and was independently proved in a scratch file, but is not itself
proved in the repository). Examples in `Examples.lean` for E1–E6, E8–E11,
E16, E18–E20 compile against the kernel. E21–E24 were added afterwards in
the phase-2 pass (`docs/PHASE2_FIDELITY_REPORT.md`, `docs/ERRATA.md`), each
with a Lean witness or counterexample or a recorded proof check in the
repository; they are not part of the original independent audit.

---

## 2. Phase 1 — Build, Harness, Kernel, Axioms, Anti-Cheat, Non-Vacuity

### 2.1 Harness inspection

- `scripts/check.sh`: runs `lake build`; checks every `Bretto/**/*.lean` is imported by `Bretto.lean`; runs `scripts/source_check.py`; runs `scripts/axiom_check.py`.
  - `scripts/source_check.py` (added in `5c1ed14`): scans **all** Bretto Lean sources with comments and strings stripped for forbidden constructs (`sorry`/`admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `partial`, `LC.sorryAx`, `ofReduceBool`/`trustCompiler`), verifies all files are imported, restricts imports to `Bretto`/`Mathlib`/`Lean`, and rejects `PaperLib`/`TauCeti`/`Stacks` references in `lakefile.toml`.
  - `scripts/axiom_check.py` (hardened in `5c1ed14`): enumerates **all** `Bretto.*` declarations (no `Statements` skip), rejects custom `axiom` declarations, and requires every collected axiom to lie in `{propext, Classical.choice, Quot.sound}`.
  - The earlier blind spots (grep excluding `Statements.lean`, no scan for `native_decide`/custom axioms, `sorryAx`-only audit) are therefore closed in-tree. In the current tree all seven `Statements.lean` files contain **zero declarations** (comments only), so nothing is hidden there.
- `lakefile.toml`: `defaultTargets = ["Bretto"]`; Lean `v4.36.0`, Mathlib `v4.36.0`.
- `Bretto/Meta/Tag.lean`: inspected in full. It registers only a metadata attribute (`brettoTagAttr`) with `applicationTime := .afterCompilation`; `declare_syntax_cat`/`syntax` only parse tag arguments; there is no elaborator, macro expansion, `run_cmd`, or theorem-producing meta code.

### 2.2 Exact commands and results

| Command | Exit | Result |
|---|---:|---|
| `lake build` (with `PATH="$HOME/.elan/bin:$PATH"`) | 0 | `Build completed successfully (18306 jobs).` Warm build total ~8.9 s wall; 564 warnings, no errors. Warnings are unused-section-variable linter, deprecation (`if_true`, `if_neg`, `dif_pos`, `dif_neg`, `Nat.mod_self`-style), import/unused-variable warnings; none is a theorem soundness warning. |
| `./scripts/check.sh` | 0 | `Build completed successfully (18308 jobs).`; `source-check: 28 Bretto Lean files clean; imports complete and restricted to Bretto/Mathlib/Lean`; `axiom-check: 4240 declarations checked; axioms all in allowed set`; `check: build green; all Bretto modules imported; source scan clean; axiom audit clean`. |
| `lake exe bretto-report` | 0 | `bretto-report: wrote docs/TAGS.md (145 tags)`; subsequent `git diff` empty, so `docs/TAGS.md` was already in sync. |
| Independent `lake env lean AxiomAudit.lean` | 0 | See §2.3. |

### 2.3 Independent axiom/kernel environment audit

I generated a temporary Lean file (outside the repository) importing `Bretto` and walked **every** constant in the environment whose defining module lies under `Bretto`:

- `totalBretto = 4240`, `nonStmt = 4240`, `stmt = 0`;
- declared `axiom` constants: `#[]` (none);
- `opaque` constants: only `Bretto.Meta.brettoTagAttr` (the metadata attribute environment extension, not a mathematical proposition);
- `unsafe` declarations: only compiler-generated `Bretto.Meta.TagFidelity.ctorIdx._impl`, `Bretto.Meta.TagStatus.ctorIdx._impl` (enum runtime helpers);
- all axioms referenced by all 4,240 declarations: **exactly** `#[propext, Classical.choice, Quot.sound]`;
- declarations depending on anything outside `{propext, Classical.choice, Quot.sound}`: `0`;
- declarations depending on `sorryAx`: `0`;
- no `Lean.ofReduceBool`, `Lean.trustCompiler`, or other custom axiom appears anywhere.

Thus the kernel output is completely clean and uses only Lean's three standard axioms.

### 2.4 Exhaustive source scan (all `Bretto/**/*.lean`, `Bretto.lean`, `BrettoReport.lean`)

- `sorry` / `admit`: only the word `sorry` inside explanatory comments/docstrings in `Chapter3/Statements.lean`, `Chapter4/Statements.lean`, `Chapter5/Statements.lean`, `Chapter6/Statements.lean`, `Chapter7/Statements.lean`; **0 code occurrences**. All `Statements.lean` files have zero declarations.
- `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `partial`, `LC.sorryAx`, `debug.`, `ofReduceBool`, `trustCompiler`: **0 code occurrences**. (Matches are comments/docstrings and the legitimate metadata/`partial` prose words.)
- `set_option`: only `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 10000`, `maxHeartbeats` (one `maxHeartbeats 0` inside a concrete `Chapter4/Examples.lean` finite determinant check, plus bounded heartbeats in proofs); nothing affecting soundness.
- No `.lean` source exists outside `Bretto/`, `BrettoReport.lean`, and the archived `research/library/` reference libraries (not imported by `Bretto.lean`).

### 2.5 Non-vacuity / witness tests

I ran an independent temporary Lean file importing the built `Bretto` library; it compiled with exit code 0. It verified concrete witnesses for the subtle/repaired definitions:

| Definition/predicate | Independent witness/test | Result |
|---|---|---|
| `HasIncidencePlanarEmbedding` / `IsPlanarHypergraph` | explicit injection and continuous injective curves for `loopHypergraph` (one vertex, one loop edge; only one incidence curve, intersection clause vacuous) | satisfiable |
| `IsAlphaAcyclic` / `reducedInduced` | `singleEdge2.IsAlphaAcyclic` proved via `isAlphaAcyclic_iff_grahamReducible` and an explicit `GrahamReducible` reduction; separation by `Bretto.Examples.triangle3_not_isAlphaAcyclic` and `alphaAcyclicNonconformal_not_isAlphaAcyclic` | non-vacuous and separating |
| `IsSterboulCycle` | `triangle3.IsSterboulCycle (3 ≤ 3) triangle3Cycle` proved explicitly | non-vacuous |
| `IsUnimodularHypergraph` | `figHypergraph.IsUnimodularHypergraph` re-proved from its 3×5 incidence matrix (plus the repo also proves `¬fanoHypergraph.IsUnimodularHypergraph`) | non-vacuous, separating |
| `IsPerfectGraph` | `singleEdge2.IsPerfectGraph` via `IsGraph.isPerfectGraph_of_isChordal`; repo also proves non-perfect `tripleEdgeHypergraph` | non-vacuous |
| `IsNormalHypergraph` | `singleEdge2.IsNormalHypergraph` via explicit host-tree proof of `singleEdge2.IsSubtreeHypergraph` then `IsSubtreeHypergraph.isNormalHypergraph`; repo also has `emptyVertsNoEdges.IsNormalHypergraph` and `¬emptyEdgePairHypergraph.IsNormalHypergraph` | non-vacuous |
| `HypertreeDecomposition` | `Bretto.Examples.singleEdgeHypertreeDecomp : HypertreeDecomposition singleEdge2` and `hypertreeWidth ≤ 1` | non-vacuous |
| `IsEulerian`, `IsHamiltonian` | explicit 2-cycle witness for `cycle2Dir.IsEulerian` and `cycle2Dir.lineDigraph.IsHamiltonian` via Lemma 6.2 | non-vacuous |
| `AlgebraicRepresentation`, `AlgebraicRepresentationIso` | over `ℚ`, `VecQ : Fin 1 → ModuleCat.{0} ℚ`, explicit `R0` with basis `{1}`, linear map `id`, and `Iso0 : AlgebraicRepresentationIso R0 R0` | non-vacuous |
| E10 second counterexample | `alphaAcyclic3Cycle.IsAlphaAcyclic` proved independently via explicit Graham reduction (`deleteVertex 3`, `deleteVertex 4`, `deleteEdge 1`, `deleteEdge 2`, delete vertices `0,1,2`) | true (not proved in repo) |

Other existing compiled witnesses used: `singleEdgeHypertreeDecomp`, `cycle2Dir`, `singleArcDir`, `fanoCycle_isBetaCycle`, `cH_not_isBetaAcyclic`, `cH_forall_subhypergraph_isAlphaAcyclic`, `cycle4Graph_isBalanced`, `cycle4Graph_not_isTotallyBalanced`, `cycle4Graph_not_isSubtreeHypergraph`, `pairEdgeHypergraph_chromaticNumber`, `vShapeDir`, `sinkTailDir`, `cycleBridgeDir`, `overlappingTailDir`, `emptyVertsNoEdges`.

---

## 3. Phase 2 — PDF ↔ LaTeX Fidelity

### 3.1 Method

- Extracted the PDF text layer with PyMuPDF for all 129 pages (`source/bretto_hypergraph-theory.pdf`).
- Normalized the PDF text layer (fixed the PDF's systematic `X̸ =` overlay encoding to `X ≠`, `X̸ ∈` to `X ∉`, etc.) and compared it character-by-character against the rendered LaTeX page text for every page (after stripping LaTeX comments/figure `\input`s), and separately compared every theorem/definition statement environment to its PDF page.
- Independently rechecked in one pass: all 98 numbered environments (28 theorems, 37 propositions, 15 lemmas, 9 corollaries, 3 definitions, 6 remarks) were matched statement-by-statement against the PDF, together with their relation/quantifier/sub-superscript symbols; no inversion or substantive mismatch was found.
- **Page-number note:** the prompt's uniform `printed = physical PDF − 11` holds for printed pp. 1–21 (physical PDF 12–32). Printed p. 22 is absent from the PDF scan; from printed p. 23 (Chapter 2 onward, physical PDF 33) through printed p. 119 (physical 129), **physical PDF = printed + 10**. The fragment header comments (`% === PDF page NNN (printed p. M) ===`) match the actual PDF folios. Compiled `latex/bretto/main.pdf` is one page per fragment (129 pages) but uses book-class page numbers 1–129 rather than typesetting the printed folios/running heads. All page numbers in the tables below are the book's actual printed pages.

### 3.2 Result: no substantive statement discrepancy found

All 98 theorem-like LaTeX environments and all prose definitions matched the PDF text to within typesetting artifacts. The only flagged differences were text-layer/glyph artifacts, not transcription errors:

| Affected PDF pages (printed) | LaTeX file | Observed PDF text-layer/LaTeX difference | Impact |
|---|---|---|---|
| 51–52 (printed 41–42) | `page-051.tex`, `page-052.tex` | PDF text layer splits `∉` as `/∈` (`v /∈ e`); LaTeX has `v \notin e` | none — same glyph |
| 73 (printed 63) | `page-073.tex` | PDF text layer drops radical glyph `√` in proof of Thm 4.7; LaTeX has `\sqrt{...}` | none |
| 97, 118 (printed 87, 108) | `page-097.tex`, `page-118.tex` | PDF text layer represents `⇔` as split `⇐⇒` glyphs, reported as `⇒` in a char alignment | none — PDF shows iff |
| 95, 97, 100 (printed 85, 87, 90) | `page-095.tex`–`page-100.tex` | PDF text layer attaches the negation slash to the previous character (`e_j̸ = ∅` = `e_j ≠ ∅`, `while E̸ = ∅` = `while E ≠ ∅`) | none — printed book has `≠`, confirming E7 retired |
| 111 (printed 101) | `page-111.tex` | `\vec` arrow accent extracted as `-→`; alignment only | none |
| 125–126 (printed 115–116) | `page-125.tex` etc. | Algorithm indentation (`\hspace*`) and `\hangindent` bibliography macros produce margin differences | none |
| 30, 32, 41, 61 (printed 19, 21, 31, 51) | pages | figure/tikz text, matrix/figure caption tokens and enum margins missing from stripped LaTeX comparison | none — figures and matrix entries verified equal |

Intentional formatting-only omissions are the cover/title artwork (`% TODO-TIKZ` notes on PDF pages 001/003), the seven decorative dingbat rows (PDF pp. 032, 052, 066, 091, 104, 120, 126), and the printed running heads/folios; none carries mathematical content.

No symbol inversion (`= ≠`, `≤ < ≥`, `⊆ ⊂`, `∈ ∉`, `∪ ∩`, superscripts, quantifiers) was found between the printed PDF and the LaTeX pages for any numbered statement. The LaTeX is a faithful working copy of Chapters 1–7.

---

## 4. Phase 3 — Chapter-by-Chapter Audit

Verdicts: `VERIFIED`, `VERIFIED (ERRATUM)`, `VERIFIED (CONVENTION)`, `DEFECT (VACUOUS / WEAKENED)`, `DEFECT (MISMATCH / UNDOCUMENTED)`, `MISSING`, `OUT-OF-SCOPE`.

### Chapter 1 — Basic Concepts (§§1.1–1.4, printed pp. 1–21)

| Book Item | PDF Page | LaTeX Page | Lean Declaration (file:line) | GAPS/ERRATA Ref | Verdict | Notes |
|---|---|---|---|---|---|---|
| §1.1 hypergraph `H=(V;E=(e_i))`, order, size | 1 | page-012 | `MultiHypergraph` `Core.lean:29`, `order`/`size` `Core.lean:63,67` | GAPS §5 | VERIFIED (CONVENTION) | Indexed finite family; standing assumptions are predicates, not fields. |
| Empty / trivial hypergraph; standing grey box | 1 | page-012 | `IsEmptyHypergraph` `Core.lean:83`, `IsTrivialHypergraph` `Core.lean:88`, `SatisfiesStandingAssumptions` `Core.lean:454` | GAPS §5 | VERIFIED | Empty/trivial representable; assumptions explicit. |
| Isolated vertex, loop, adjacent, incident | 2 | page-013 | `IsIsolatedVertex` `Core.lean:97`, `IsLoop` `Core.lean:101`, `Adjacent` `Core.lean:106`, `IncidentHyperedges` `Core.lean:111` | — | VERIFIED | Matches §1.1. |
| Induced / sub- / partial hypergraph | 2 | page-013 | `trace`, `inducedIndices`, `induced` `Core.lean:115,121,128`; `subhypergraph` `Core.lean:142`; `IsSubhypergraph` `Core.lean:153`; `partialHypergraph` `Core.lean:159` | GAPS §2 | VERIFIED (CONVENTION) | Indexed reading retains multiplicity, drops empty traces; no `∅` inserted (justified by standing assumption). `partialHypergraph J` fixes vertex set to edge union (allowed by `⊆ V'` wording). |
| Star, degree (loop exception), Δ(H), regular | 2 | page-013 | `star` `Core.lean:169`, `loopIndices` `Core.lean:173`, `degree` `Core.lean:179`, `maxDegree` `Core.lean:184`, `IsKRegular`/`IsRegular` `Core.lean:188,192` | GAPS §§1,6; ERRATA E4 | VERIFIED (CONVENTION) | Each loop index contributes 2 (`degree = |star| + |loopIndices|`); repeated loops give 4; E4 verifies `Δ(H)=r(H*)` fails with a loop. |
| No repeated hyperedge; rank/co-rank; k-uniform | 3 | page-014 | `HasNoRepeatedHyperedge` `Core.lean:197`, `rank`/`coRank` `Core.lean:206,214`, `IsKUniform` `Core.lean:222` | GAPS §4 | VERIFIED (CONVENTION) | `rank/coRank : Option ℕ` (`none` for empty `I`). |
| Fano hypergraph | 3 | page-014 | `Bretto.Examples.fanoHypergraph` `Chapter1/Examples.lean:74` | — | VERIFIED | Guards prove order 7, 3-uniform, linear, Steiner `S(2;3;7)`. |
| Steiner system `S(t;k;n)` | 3 | page-014 | `IsSteinerSystem` `Core.lean:301` | — | **FIXED** → VERIFIED | Quantifier now ranges over `T ⊆ H.verts` (was: all ambient `t`-subsets); Fano example updated.
| Linear space; trivial linear space | 3 | page-014 | `IsLinearSpace` `Core.lean:244`, `IsTrivialLinearSpace` `Core.lean:251` | — | VERIFIED | Matches no empty/singleton edges and unique edge per pair. |
| Simple (Bretto antichain) / linear hypergraph | 3 | page-014 | `IsSimpleHypergraph` `Core.lean:227`, `IsSimpleHypergraph.hasNoRepeatedHyperedge` `Core.lean:231`, `IsLinear` `Core.lean:238` | GAPS §3 | VERIFIED | Antichain sense documented (not modern simple). |
| Algorithm 1 (SimpleHypergraph) | 4 | page-015 | — | — | OUT-OF-SCOPE | Executable algorithm stub policy (`SOURCES.md`). |
| Path, cycle, length, connected, distance, diameter, components | 4–5 | page-015, page-016, page-017 | `PathData` `Core.lean:419`, `HasPathOfLength` `Core.lean:431`, `IsCyclePath` `Core.lean:436`, `WalkIn` `Core.lean:305`, `SameComponent` `Core.lean:332`, `components` `Core.lean:354`, `IsConnected` `Core.lean:361`, `dist` `Core.lean:368`, `diameter` `Core.lean:411`; `WalkIn.append/symm` `Core.lean:312,322`; `dist_le_of_walk/self/comm` `Core.lean:375,384,389` | GAPS §§8,10 | VERIFIED (CONVENTION) | Walk-based connectivity/distance (`ℕ∞`, `⊤` if unreachable); `PathData` encodes Bretto's distinctness, allows length-0 path; the `PathData ↔ WalkIn` bridge is now proved (`B1.2-walk-path`, `-min`, `-iff`, `Core.lean:689,699,716`). |
| Hereditary hypergraph / hereditary closure / complete / `K^k_n` | 6 | page-017 | `IsHereditary` `Core.lean:269`, `hereditaryClosure` `Core.lean:276`, `IsComplete` `Core.lean:256`, `completeUniform` `Core.lean:296` | — | VERIFIED (CONVENTION) | `IsComplete` does not separately forbid an extra empty edge (standing assumption covers it); closure retains multiplicity. |
| Dual `H*`; transpose relation; `Δ(H)=r(H*)` | 6–7 | page-017, page-018 | `dual` `Core.lean:289`, `incidenceMatrix_dual_transpose` `Chapter1/Algebra.lean:123` | GAPS §6; ERRATA E4 | VERIFIED (ERRATUM for Δ=r(H*)) | Dual vertex type is edge-index type `ι` (preserves multiplicity and double dual); `Δ(H)=r(H*)` is **not** stated as a theorem because it is false for loops (E4 verified by guards). Loop-free corrected form is not stated (minor omission, GAPS §6 defers). |
| Incidence matrix; adjacency matrix; Laplacian; spectral properties; entropy | 7–9 | page-018, page-019, page-020 | `incidenceMatrix` `Algebra.lean:58`, `adjEntry`/`adjDegree` `Algebra.lean:34,52`, `adjacencyMatrix` `Algebra.lean:63`, `adjacencyMatrix_isSymm` `Algebra.lean:68`, `laplacianMatrix` `Algebra.lean:75`, `normalizedLaplacian` `Algebra.lean:83`, `normalizedLaplacian_isHermitian` `Algebra.lean:89`, `hypergraphEntropy` `Algebra.lean:106`, `normalizedLaplacian_posSemidef` `Algebra.lean:1125`, `normalizedLaplacian_eigenvalues_bounds` `Algebra.lean:1156` | GAPS §12 | VERIFIED (CONVENTION) | `normalizedLaplacian_eigenvalues_bounds` requires explicit positive-total-degree `0 < ∑ D(x)`; without it scalar is `0⁻¹=0` and sum is 0 (also true for a single loop even under standing assumptions). `μ0=0` not separately named; PSD and trace/eigenvalue bounds proved. |
| p. 8 submatrix remark | 8 | page-019 | `incidenceMatrixOfEnumeration` `Algebra.lean:1225`, `incidenceMatrix_submatrix` `Algebra.lean:1234` | GAPS §11 | VERIFIED (CONVENTION) | Proved for subtype enumerations (the original `incidenceMatrix` forces ambient `V = verts`). |
| Similarity `s(A;B)`, edge similarity, touching maps (Fig. 1.5) | 10–11 | page-021, page-022 | `similarity` `Algebra.lean:145`, `edgeSimilarity` `Algebra.lean:152`, `touchingSets` `Algebra.lean:172`, `touchingEdges` `Algebra.lean:176`, `mem_touchingEdges_self` `Algebra.lean:180` | — | VERIFIED | Division convention 0/0 = 0 recorded in docstring. |
| Proposition 1.1(a),(b) | 11–12 | page-022, page-023 | `similarity_eq_zero_iff_of_mem_self` `Algebra.lean:192`, `support_eq_of_similarity_eq_one` `Algebra.lean:261` (`B1.1-prop-a/b`) | GAPS §11 | **FIXED** → VERIFIED | Now stated for arbitrary `F : Finset ι → Finset ι`, `F'` with `i ∈ F {i}` (touching maps are a corollary); equality `0 ↔ disjoint support` and `all 1 → equal support`; (b) adds `[Nonempty ι] [Nonempty ι']` (standing nonempty edge family p. 1). |
| Kernel definition (`IsKernel`), Gram matrix, Schur product | 13–14 | page-024, page-025 | `IsKernel` `Algebra.lean:306`, `IsKernel.posSemidef_gram` `Algebra.lean:367`, `posSemidef_*` `Algebra.lean:387–607` | GAPS §11 | VERIFIED | Matches p. 13 symmetric + nonnegative quadratic form definition. |
| Theorem 1.1 (similarity matrix positive definite) | 14 | page-025 | `similarityMatrix_posSemidef` `Algebra.lean:709`; strict form `similarityMatrix_posDef` `Algebra.lean:1125` (`B1.1-thm-pd`) | GAPS §11; ERRATA E5 | VERIFIED (ERRATUM) | Book proof invalid (non-symmetric A,B; verified pp. 25–26); strict PD is false for non-injective `f` (Lean counterexample `Chapter1/Examples.lean:580` with `f≡{0}`, `c=(1,-1)`: quadratic form 0). Lean proves `Matrix.PosSemidef` (Jaccard kernel PSD via integral representation), no injectivity/nonempty hypothesis needed since 0/0 kernel is zero on empty union; the strict `Matrix.PosDef` form is now also proved under injectivity + nonempty values (`B1.1-thm-pd`). |
| Corollary 1.1 (`s` is a kernel) | 16 | page-027 | `edgeSimilarity_isKernel` `Algebra.lean:723` | — | VERIFIED | Kernel definition is PSD, so holds for all `f`; proof via `isKernel_jaccard`. |
| Proposition 1.2 (tensor product of kernels) | 16 | page-027 | `IsKernel.tensor` `Algebra.lean:733` | — | VERIFIED | Proved in general tensor form; book's `s ⊗ s'` follows by `edgeSimilarity_isKernel` + `IsKernel.tensor` (coordinate map not separately restated). |
| Metric `s̃=1−s`; Proposition 1.3 | 17 | page-028 | `similarityMetric` `Algebra.lean:320`, `similarityMetric_eq` `Algebra.lean:325`, `jaccardDistance_triangle` `Algebra.lean:749`, `similarityMetric_isMetric` `Algebra.lean:892` | GAPS §11; ERRATA E6 | VERIFIED (ERRATUM) | Book's normalized-metric triangle step unjustified; Lean proves Venn-region triangle inequality directly. Explicit `Function.Injective f` and `∀ i, (f i).Nonempty` (the book's p. 17 `f(∅)=∅` convention makes `s(∅,∅)` undefined; Lean's `0/0=0` gives metric value 1 on diagonal without nonemptiness — counterexample `Examples.lean:592`). |
| Pseudometric remark without injectivity | 18 | page-029 | `similarityMetric_isPseudoMetric` `Algebra.lean:949` | — | VERIFIED | Nonempty values explicit. |
| Hypergraph morphism; category remark; isomorphism; automorphism group; transitivity; symmetry | 18–20 | page-029, page-030, page-031 | `IsEdgeMorphism` `Algebra.lean:1289`, `isEdgeMorphism_id` `:1294`, `IsEdgeMorphism.comp` `:1302`, `HypergraphIso` `:1317`, `Isomorphic` `:1324`, `refl/symm/trans` `:1329,1337,1352`, `autSubgroup` `:1367`, `IsVertexTransitive` `:1389`, `IsEdgeTransitive` `:1393`, `IsSymmetricHypergraph` `:1398` | GAPS §7 | VERIFIED (CONVENTION) | Category recorded as id/composition lemmas (no `CategoryTheory` instance); equality morphism kept distinct from Ch. 5 containment morphism. |
| Proposition 1.4 (`H≃H' ↔ H*≃H'*`) | 20 | page-031 | `HypergraphIso.dualIso` `Algebra.lean:1403`, `dualDual` `:1460`, `isomorphic_dual_iff` `:1485` | GAPS §6 | VERIFIED (CONVENTION) | Requires no-isolated (book text), nonempty edge families, and `hv : ∀ x, x ∈ H.verts` (excludes ambient junk elements; encoding convention, noted in TAGS, not GAPS §6 text). |
| Generalised hypergraph §1.4 and incidence matrix | 20–21 | page-031, page-032 | `GenHypergraph` `Core.lean:39`, `incidenceGenMatrix` `Core.lean:47` | GAPS §§9,14 | VERIFIED (CONVENTION) | Separate representation; excludes only self-containment as printed. |

**Chapter 1 defects/notes:** Prop. 1.1 general form and `IsSteinerSystem` vertex-subset quantification **fixed** in `5c1ed14`; `Δ=r(H*)` not stated (documented E4/GAPS §6); `PathData↔WalkIn` equivalence deferred (GAPS §10); Algorithm 1 out of scope.

---

### Chapter 2 — First Properties (§§2.1–2.7, printed pp. 23–42)

| Book Item | PDF Page | LaTeX Page | Lean Declaration (file:line) | GAPS/ERRATA Ref | Verdict | Notes |
|---|---|---|---|---|---|---|
| §2.1.1 multigraph/graph/neighborhood/complete clique/bipartite | 23–24 | page-034 | `IsMultigraph` `Graphs.lean:30`, `IsGraph` `:35`, `IsGraph.card_eq_two` `:40`, `neighborSet` `:49`, `neighborhood` `:53`, `openNeighborhood` `:57`, `IsCompleteGraph` `:62`, `IsClique` `:66`, `cliqueNumber` `:70`, `IsBipartite` `:75` | — | VERIFIED | `IsGraph` = simple (Bretto antichain), loop-free, nonempty edges, rank ≤2; all edges card 2. |
| §2.1.2 line graph `L(H)`; 2-section; generalized 2-section and size formula | 24–26 | page-034, page-035, page-036 | `lineGraph` `Graphs.lean:88`, `twoSection` `:99`, `genTwoSection` `:112`, `genTwoSection_size` `:125` | GAPS §6 | VERIFIED | `genTwoSection_size` proves `∑ |e_i| choose 2`; line graph uses index type (multiplicity-safe). |
| Lemma 2.1 (`H` connected ↔ `L(H)` connected) | 24 | page-034 | `isConnected_lineGraph_iff` `Graphs.lean:416`; `WalkIn.toLineGraph`/`ofLineGraph` `:366,392` | GAPS §13 | VERIFIED (CONVENTION) | Adds no-empty-edge and no-isolated-vertex hypotheses (both necessary; GAPS §13). Book standing p.1 gives no-empty; no-isolated also needed for empty-edge/index issues. |
| Proposition 2.1 (nontrivial graph is line graph of linear hypergraph) | 24 | page-034 | `graphLinePreimage` `Graphs.lean:232`, `graphLinePreimage_isLinear` `:246` | GAPS §13 | VERIFIED (CONVENTION) | Dummy point per star makes preimage simple for isolated-vertex and one-edge cases; stated at adjacency level on `↥Γ.verts` (ambient vertex types differ) — faithfully proves claimed adjacency relation. |
| Incidence graph `IG(H)`; hyperedge degree `d(e)=|e|` | 27 | page-037 | `incidenceGraph` `Graphs.lean:145`, `edgeDegree` `:81` | — | VERIFIED | Edge index type `Σ i, ↥(edge i)`. |
| Proposition 2.2 (`∑ d(x)=∑ d(e)`) | 27 | page-037 | `sum_star_card_eq_sum_edge_card` `Graphs.lean:177` | GAPS §13; ERRATA E2 | VERIFIED (ERRATUM) | Printed statement uses §1.1 loop-exception degree and is false for a loop (`loopHypergraph`: `d=2` vs `|e|=1`, guarded in Examples); Lean proves star-cardinality identity matching the book's incidence-graph proof. |
| Proposition 2.3 (dual of linear without isolated is linear) | 28 | page-038 | `dual_star_inter_card_le_one` `Graphs.lean:200` | GAPS §13; ERRATA E3 | VERIFIED (ERRATUM, partial) | Intersection bound `|star x ∩ star y| ≤ 1` proved. Full printed "dual is linear" is false for true twins: `¬singleEdge2.dual.IsLinear` proved in `Chapter2/Examples.lean:64` (single edge `{0,1}`, both dual edges equal); only intersection part retained. |
| Neighborhood hypergraph `H_Γ` (indexed and deduplicated) | 28 | page-038 | `neighborhoodHypergraph` `Graphs.lean:161`, `neighborhoodSetHypergraph` (`B2.1.2-neighborhood-dedup`), `neighborhoodSetHypergraph_hasNoRepeatedHyperedge` `Graphs.lean:188` | GAPS §13 | **FIXED** → VERIFIED | Deduplicated set-valued version now defined and proved repeat-free. |
| §2.2.1 intersecting family, `Δ₀`, `Δ`; `Δ₀ ≥ Δ` | 29–30 | page-039, page-040 | `IsIntersectingFamily` `Helly.lean:31`, `commonIntersection` `:35`, `intersectingNumber` `:51`, `maxStarCard` `:57`, `star_isIntersectingFamily` `:61`, `maxStarCard_le_intersectingNumber` `:68` | — | VERIFIED | `IsIntersectingFamily` requires self-intersection nonempty for every member, so empty edges are excluded by standing assumption. |
| §2.2.2 Helly; strong Helly; triangle; Theorem 2.1 | 30–31 | page-040, page-041 | `IsHelly` `Helly.lean:40`, `HasStrongHellyProperty` `:45`, `hasStrongHellyProperty_iff_triple` `:473` | — | VERIFIED | Strong Helly quantifies over nonempty induced vertex sets (`hV'ne`) to avoid empty-vertex failure; triple condition matches book (including equal-vertex cases in proof). |
| Corollary 2.1 (Gilmore) | 32 | page-042 | `isHelly_iff_gilmore` `Helly.lean:717` | — | VERIFIED (CONVENTION) | Adds `H.verts.Nonempty` (empty-type `Fin 0` counterexample in `Chapter2/Examples.lean:381`). |
| Algorithms 2–3 (StrongHelly/Helly) | 32 | page-042 | — | — | OUT-OF-SCOPE | Executable algorithms. |
| §2.3 subtree hypergraph / dual subtree hypergraph | 33, 35 | page-043, page-045 | `IsSubtreeHypergraph` `Helly.lean:82`, `IsDualSubtreeHypergraph` `:89` | — | VERIFIED (CONVENTION) | Host tree on `↥H.verts`; each edge nonempty and connected in host tree. |
| Proposition 2.4 (subtree ⇒ Helly) | 34 | page-044 | `IsSubtreeHypergraph.isHelly` `Helly.lean:306` | — | VERIFIED | Adds `H.verts.Nonempty` (standing assumption p.1; empty-tree issue). Proof via tree median. |
| Proposition 2.5 (subtree ⇒ line graph chordal) | 34 | page-044 | `IsSubtreeHypergraph.isChordal_lineGraph` `Helly.lean:1319` | — | VERIFIED | Chordality `IsChordal` `Helly.lean:867` requires GPU `a ≠ b` distinct nonconsecutive vertices for cycles length >3; matches graph chordality and avoids vacuity (F1). |
| Theorem 2.2 (subtree ⇔ Helly + line graph chordal) | 35 | page-045 | `isSubtreeHypergraph_iff_isHelly_and_isChordal_lineGraph` `Helly.lean:2838` | — | VERIFIED (CONVENTION) | Adds nonempty-edge hypothesis `hne` (book p.1 standing assumption; empty-edge counterexample `emptyEdgeHypergraph` in Ch4 Examples). Reverse direction via adapted Dirac simplicial vertex/dominated-vertex deletion. |
| Corollary 2.2 (dual subtree ⇔ conformal + chordal 2-section) | 35 | page-045 | `isDualSubtreeHypergraph_iff_isConformal_and_isChordal_twoSection` `Transversal.lean:756` | — | VERIFIED (CONVENTION) | Adds `[Nonempty ι]`, `verts.Nonempty`, `IsWithoutIsolatedVertex` (standing assumptions/side conditions). |
| §2.4 conformal hypergraph | 35 | page-045 | `IsTwoSectionClique` `Helly.lean:95`, `IsMaximalTwoSectionClique` `:100`, `IsConformal` `:106` | — | VERIFIED | Matches maximal cliques of 2-section are hyperedges. |
| Proposition 2.6 (conformal ⇔ dual Helly) | 36 | page-046 | `isConformal_iff_isHelly_dual` `Transversal.lean:381` | GAPS §§13,16 | VERIFIED (CONVENTION) | Adds `[Nonempty ι]` and `IsWithoutIsolatedVertex` (dual requires no isolated; edge/isolated counterexamples). |
| Proposition 2.7 (`L(H)≃[H*]_2`; equivalence (i)⇔(ii)) | 36 | page-046 | `lineGraphIsoDualTwoSection` `Transversal.lean:439` (`B2.7-iso`), `isHelly_iff_forall_maximalHyperedge_dual_iff_maximalClique_lineGraph` `Transversal.lean:656` (`B2.7-cliques`) | GAPS §16 | **FIXED** → VERIFIED | Second equivalence of (ii) (maximal hyperedges of `H*` ↔ maximal cliques of `Γ`) now proved; adds an explicit no-empty-edge hypothesis and ties to the isomorphism (identity on vertices). |
| §2.5 stable/strong stable/transversal/matching/cover and numbers | 37 | page-047 | `IsStableSet` `Transversal.lean:30`, `IsStrongStableSet` `:35`, `IsTransversal` `:39`, `IsMatching` `:43`, `IsHyperedgeCover` `:48`, `stabilityNumber` `:52`, `strongStabilityNumber` `:57`, `transversalNumber` `:63`, `matchingNumber` `:69`, `coveringNumber` `:75` | — | VERIFIED | Definitions match; `0` defaults when optimizer absent (`min.getD 0`) are harmless with standing assumptions/no isolated hypotheses on results. |
| Lemma 2.2(i)–(iv) | 38 | page-048 | `matchingNumber_le_transversalNumber` `Transversal.lean:161`, `coveringNumber_eq_transversalNumber_dual` `:252`, `strongStabilityNumber_eq_matchingNumber_dual` `:268`, `strongStability_le_coveringNumber` `:340`; helper `matching_card_le_transversal_card` `:95` | — | VERIFIED | (i) requires no-empty-edge (`hne`, p.1 standing); (ii) & (iv) require no-isolated (`hiso`); (iii) unconditional. Proofs sound (choice of transversal point per matching edge gives injection). |
| §2.6 König and dual König property | 39 | page-049 | `HasKonigProperty` `Transversal.lean:83`, `HasDualKonigProperty` `:87`, `hasDualKonigProperty_iff` `:349` | — | VERIFIED | Dual equivalence under no-isolated. |
| Proposition 2.8 (subtree ⇒ König) | 39–41 | page-049, page-050, page-051 | `IsSubtreeHypergraph.hasKonigProperty` `Transversal.lean:813` | GAPS §16 | VERIFIED | Leaf induction on host tree; no extra hypotheses needed (`IsSubtreeHypergraph` already gives nonempty edges and tree on nonempty verts). |
| Theorem 2.3 (linear space `m ≥ n`) | 41 | page-051 | `IsLinearSpace.order_le_size` `LinearSpaces.lean:36` | ERRATA E12 | VERIFIED (ERRATUM proof note) | Statement matches; proof uses sound strict reciprocal inequality instead of the book's sign error (E12 verified pp. 41–42). `hm : 2 ≤ H.size` encodes "non-trivial, non-empty linear space" (excludes one-edge trivial space and empty edge family). |

**Chapter 2 defects/notes:** Prop 2.7(ii) second equivalence and the deduplicated neighborhood hypergraph **fixed** in `5c1ed14`; Prop 2.3 only intersection part (E3, corrected statement `B2.3-prop-exact` also proved); Prop 2.2 corrected (E2).

---

### Chapter 3 — Colorings (§§3.1–3.2, printed pp. 43–56)

| Book Item | PDF Page | LaTeX Page | Lean Declaration (file:line) | GAPS/ERRATA Ref | Verdict | Notes |
|---|---|---|---|---|---|---|
| Standing loop-free/no-isolated assumption | 43 | page-053 | explicit hypotheses on results; `GAPS §17` | GAPS §17 | VERIFIED (CONVENTION) | Not structure fields. |
| §3.1 k-coloring, χ(H) | 43–44 | page-053, page-054 | `IsKPartition` `Chapter3/Basic.lean:41`, `IsKColoring` `:51`, `HasKColoring` `:55`, `chromaticNumber` `:92`, `chromaticNumber_spec/min` `:101,108`, `chromaticNumber_eq_zero_of_verts_empty` `:96` | GAPS §17 | VERIFIED (CONVENTION) | Color map `V→Fin k` (≤ k colors); χ=0 iff vertex finset empty (deliberate guard; `k≥2` not imposed). |
| Proposition 3.1 (`χ·α ≥ n`) | 44 | page-054 | `chromaticNumber_mul_stabilityNumber_ge_order` `Basic.lean:651` | — | VERIFIED | Requires explicit `hne` (no empty edges) and `hloop` (no loops), book standing assumptions. |
| Proposition 3.2 (`χ+α ≤ n+1`) | 44 | page-054 | `chromaticNumber_add_stabilityNumber_le_order_add_one` `Basic.lean:718` | — | VERIFIED | Proved for all hypergraphs (empty-edge case handled separately); stronger than book in scope, not weaker. |
| Theorem 3.1 (Brooks 1941) | 45 | page-055 | `colorable_maxDegree_of_connected_of_ne_top_of_not_isOddCycleGraph` `Basic.lean:5950` | — | VERIFIED | `SimpleGraph` carrier; connected, `≠⊤` (not complete), not `IsOddCycleGraph` (connected 2-regular odd order), `Γ.Colorable Γ.maxDegree`; matches book. |
| Theorem 3.2 (generalized Brooks) | 45 | page-055 | `chromaticNumber_le_maxStarCard_of_isConnected_of_isLinear` `Basic.lean:8806` (`B3.2-thm`), `chromaticNumber_le_maxStarCard_or_component_exceptions` `Basic.lean:9222` (`B3.2-thm-disconnected`) | GAPS §17; ERRATA E11 | **FIXED** → VERIFIED (ERRATUM) | Book statement is false at `Δ=1` (E11 verified by `pairEdgeHypergraph` examples: linear, loop-free, Δ=1, χ=2, connected; `Examples.lean:39–73`). Lean now proves the corrected connected form **with exact `χ = Δ+1` in every exceptional branch**, and the book's componentwise disconnected form with odd-cycle/complete exceptional components; brute-force audited for `n ≤ 6`. |
| Corollary 3.1 (`χ≤Δ+1`) | 45 | page-055 | `chromaticNumber_le_maxStarCard_add_one` `Basic.lean:829` | — | VERIFIED | Proved directly by greedy coloring under `hlin` and `hloop` (book hypotheses); linearity actually not needed. |
| §3.2.1 strong k-coloring, χ′(H) | 45–46 | page-055, page-056 | `IsStrongKColoring` `Basic.lean:130`, `HasStrongKColoring` `:134`, `strongChromaticNumber` `:147` | GAPS §17 | VERIFIED | Injectivity on every hyperedge; zero-empty convention. |
| Lemma 3.1 (strong coloring is coloring; χ′≥χ; χ′ = χ([H]₂)) | 46 | page-056 | `IsStrongKColoring.isKColoring` `Basic.lean:339`, `chromaticNumber_le_strongChromaticNumber` `:346`, `strongChromaticNumber_eq_chromaticNumber_twoSection` `:361` | — | VERIFIED | All parts proved. |
| §3.2.2 equitable k-coloring; strong ⇒ equitable | 47 | page-057 | `IsEquitableKColoring` `Basic.lean:185`, `IsStrongKColoring.isEquitableKColoring` `:419` | — | VERIFIED | Floor/ceil bounds via integer division `(n+k-1)/k`; `0<k` explicit. |
| §3.2.3 good k-coloring; Lemma 3.2(i),(ii) | 47 | page-057 | `IsGoodKColoring` `Basic.lean:193`; `IsGoodKColoring.isStrongKColoring` `:614`; `IsGoodKColoring.isTransversal` `:629` | GAPS §17 | VERIFIED | Rank/co-rank thresholds stated pointwise `∀ i, |e_i|≤k` / `k≤|e_i|` instead of unwrapping `Option ℕ` rank (documented). |
| §3.2.4 uniform k-coloring | 48 | page-058 | `IsUniformKColoring` `Basic.lean:199` | — | VERIFIED | Bounds on all `k` color classes. |
| §3.2.5 hyperedge coloring, q(H), hyperedge coloring property; Lemma 3.3 (`q≥Δ₀≥Δ`) | 48–49 | page-058, page-059 | `IsHyperedgeKColoring` `Basic.lean:207`, `chromaticIndex` `:222`, `HasHyperedgeColoringProperty` `:246`, `intersectingNumber_le_chromaticIndex` `:592` | — | VERIFIED | Lemma 3.3's two inequalities are split between `intersectingNumber_le_chromaticIndex` (q≥Δ₀) and Ch. 2 `maxStarCard_le_intersectingNumber` (Δ₀≥Δ); no single combined theorem but both proved. |
| Lemma 3.4 (`q(H)=χ(L(H))=χ([H*]₂)`) | 49 | page-059 | `chromaticIndex_eq_chromaticNumber_lineGraph` `Basic.lean:473`, `chromaticIndex_eq_chromaticNumber_twoSection_dual` `:525` | — | VERIFIED | Both parts proved via Proposition 2.7. |
| §3.2.6 bicolorable; odd cycle; Sterboul cycle | 49–50 | page-059, page-060 | `IsBicolorable` `Basic.lean:250`, `IsOddCyclePath` `:292`, `PathData.ConsecutiveEdges` `:299`, `IsSterboulCycle` `:310` | GAPS §17 | VERIFIED (CONVENTION) | Sterboul cycles require `3 ≤ len` (documented F6): without it any nonempty edge gives length-1 Sterboul cycle and Theorem 3.3 would be vacuous. Non-vacuity independently tested via `triangle3`. |
| Theorem 3.3 (no Sterboul cycle ⇒ bicolorable) | 50 | page-060 | `isBicolorable_of_forall_not_isSterboulCycle` `Basic.lean:3009` | — | VERIFIED | Défossez DFS recolouring proof formalized; no hidden assumptions (no simplicity requirement in statement; proof handles). |
| Theorem 3.4 (hyperedge-transitive decomposition) | 50–52 | page-060, page-061, page-062 | `exists_vertexOrbitPartition_rank_sum_and_transitive` `Basic.lean:1363` (`B3.4-thm`); one-part corollary `exists_isKPartition_rank_sum_of_isEdgeTransitive` `Basic.lean:1178` (`B3.4-thm-one-part`, superseded) | GAPS §17; ERRATA E23 | **FIXED** → VERIFIED (CONVENTION) | Full statement via the `Aut(H)` vertex-orbit partition and trace hypergraphs `e_i ∩ V_t`: the partition is nontrivial in general, pieces are both edge- and vertex-transitive, and the rank sum holds. The one-part version remains only as a labelled corollary. Book proof gaps documented as E23. |
| Corollary 3.2 (hyperedge-transitive + not vertex-transitive ⇒ bicolorable) | 52 | page-062 | `isBicolorable_of_isEdgeTransitive_of_not_isVertexTransitive` `Basic.lean:978` | — | VERIFIED | Direct orbit coloring (one orbit blue, rest red); hypotheses no isolated + edge transitive + not vertex transitive match book. |
| Theorem 3.5 (subtree ⇒ bicolorable) | 53 | page-063 | `isBicolorable_of_isSubtreeHypergraph` `Basic.lean:945` | — | VERIFIED | Host-tree 2-coloring pulled back. |
| §3.2.6 critical hypergraph | 53 | page-063 | `IsCritical` `Basic.lean:328` | GAPS §17 | VERIFIED (CONVENTION) | "Proper subhypergraph" = proper vertex-induced subhypergraph or partial hypergraph deleting one edge index; documented convention. |
| Theorem 3.6 (critical ⇒ `|E|≥|V|`) | 53 | page-063 | `order_le_size_of_isCritical` `Basic.lean:1202` | ERRATA E13 | VERIFIED | Linear-algebra/kernel proof; treats sign/zero sets correctly (book proof prints `V^+∪V_1`/`V^+∪V_2` typo and omits isolated-vertex justification; Lean proves `hnoiso` explicitly). |
| `H(Γ)` odd-cycle hypergraph; Theorem 3.7 (`Γ` 4-colorable ⇔ `H(Γ)` bicolorable) | 53–54 | page-063, page-064 | `IsOddCycleSet` `Basic.lean:3038`, `IsMinimalOddCycleSet` `:3043`, `oddCycleHypergraph` `:3055`, `colorable_four_iff_isBicolorable_oddCycleHypergraph` `:3234` | GAPS §17 | VERIFIED | Minimal odd cycles as vertex-set-minimal odd cycles (equivalent to minimal length/chordless in simple graph); proof extracts odd cycles/walks and parity coloring. |
| §3.3 Algorithms 4–5, NP/complexity prose | 54–56 | page-064, page-065, page-066 | — | — | OUT-OF-SCOPE | Executable algorithms/NP discussion. Narrative examples (waste, mobile, airplane, meetings) omitted — out of scope. |

**Chapter 3 defects/notes:** Theorem 3.4 and Theorem 3.2 **fixed** in `5c1ed14` (full vertex-orbit decomposition; exact `χ = Δ+1` exceptional branches and disconnected form). All numbered results proved.

---

### Chapter 4 — Some Particular Hypergraphs (§§4.1–4.6, printed pp. 57–82)

| Book Item | PDF Page | LaTeX Page | Lean Declaration (file:line) | GAPS/ERRATA Ref | Verdict | Notes |
|---|---|---|---|---|---|---|
| §4.1 ordered/interval hypergraph | 57 | page-067 | `IsIntervalHypergraph` `Chapter4/Basic.lean:33` | GAPS §18 | VERIFIED (CONVENTION) | Requires enumeration `Fin card ≃ ↥verts` with each edge a nontrivial consecutive interval `a<b` (loop-free ordered form, p. 57). |
| Lemma 4.1 (Mantel) | 57–59 | page-067, page-068, page-069 | `IsTriangleFree` `Basic.lean:325`, `IsGraph.size_le` `Basic.lean:354` | — | VERIFIED | `4*|E| ≤ |V|²` for `IsGraph` triangle-free; proof via neighborhood stable/degree double count. |
| Theorem 4.1(1),(2) | 59 | page-069 | `IsIntervalHypergraph.hasKColoring_two` `Basic.lean:41`, `IsIntervalHypergraph.half_le_stabilityNumber` `Basic.lean:85` | — | VERIFIED | Parity coloring / parity classes stable. |
| Theorem 4.1(3) (triangle-free interval ⇒ `|E|≤n²/4`) | 59 | page-069 | `IsIntervalHypergraph.size_le_of_triangleFree` `Basic.lean:685` (`B4.1-thm3`) | GAPS §18 | **FIXED** → VERIFIED | Endpoint graph `Γ(H)` reduction + Mantel bound proved for interval hypergraphs; explicit no-repeated-edge side condition. |
| Theorem 4.2 (geometric Helly) | 59–60 | page-069, page-070 | — | — | OUT-OF-SCOPE | External convex-geometry theorem; not needed for formalized interval Helly (direct proof used). |
| Theorem 4.3 (interval ⇒ Helly) | 60 | page-070 | `IsIntervalHypergraph.isHelly` `Basic.lean:175` | — | VERIFIED | Adds `hv : H.verts.Nonempty` (standing p.1 / empty family). |
| Theorem 4.4 (interval ⇒ König) | 60 | page-070 | `IsIntervalHypergraph.hasKonigProperty` `Basic.lean:207` | — | VERIFIED | Via path host tree + Proposition 2.8; handles empty index case. |
| Unimodular matrix/hypergraph definition; discrepancy/herdisc definitions | 60–61 | page-070, page-071 | `IsTotallyUnimodular` `Basic.lean:499`, `incidenceMatrixInt` `:506`, `IsUnimodularHypergraph` `:514`, `discrepancyOf` `:520`, `discrepancy` `:526`, `hereditaryDiscrepancy` `:531` | GAPS §18 | VERIFIED | Existential enumerations; TU equals Mathlib `Matrix.IsTotallyUnimodular` (private `custom_tu_iff`). Discrepancy signs Bool ±1; induced subhypergraphs per project definition. |
| Lemma 4.2 (dual/sub/partial of unimodular are unimodular) | 60 | page-070 | `IsUnimodularHypergraph.closure` `Basic.lean:868` (`B4.2-lemma`) | GAPS §18 | **FIXED** → VERIFIED | Transpose/submatrix TU closure covers dual, induced, contained-edge subhypergraph and partial hypergraph. |
| Theorem 4.5 (1)⇔(3), (1)⇔(2) | 61–62 | page-071, page-072 | `isUnimodularHypergraph_iff_hereditaryDiscrepancy_le_one` `Basic.lean:2157`, `isUnimodularHypergraph_iff_forall_induced_hasEquitableColoring_two` `Basic.lean:2168` | — | VERIFIED | Both proved; Ghouila–Houri via polyhedral integrality/adjugate parity and finite halving; induced-subhypergraph discrepancy handling matches book (singleton traces cannot violate bound 1). |
| Theorem 4.6 (Chernoff inequality) | 62 | page-072 | not separately formalized; finite-sum Chernoff used inside `discrepancy_le` | — | OUT-OF-SCOPE / VERIFIED auxiliary | External probability inequality; internal finite sum proof via `cosh ≤ exp(t²/2)` used. |
| Theorem 4.7 (discrepancy bound) | 62–63 | page-072, page-073 | `discrepancy_le` `Basic.lean:1903` | — | VERIFIED | Boundary cases `m=0`/`n=0` checked; floor bound. |
| Proposition 4.1 (interval ⇒ unimodular) | 64 | page-074 | `IsIntervalHypergraph.isUnimodularHypergraph` `Basic.lean:1413` | — | VERIFIED | Consecutive-ones alternating column signing + Ghouila–Houri. |
| Remark 4.1 (cycle/matrix characterizations of balanced) | 64 | page-074 | not formalized | — | OUT-OF-SCOPE / MISSING remark | Substantive characterization used as inspiration but not required by later proofs; no tag. |
| Balanced/totally balanced definitions | 64 | page-074 | `cycleVertexFinset` `Basic.lean:2189`, `IsBalanced` `:2196`, `IsTotallyBalanced` `:2202` | GAPS §20 | VERIFIED (CONVENTION) | Cycles length ≥3; balanced only odd length; cycle-edge intersects cycle vertices in ≥3. |
| Proposition 4.2 (partial hypergraph preserves balance) | 64–65 | page-074, page-075 | `IsBalanced.partialHypergraph` `Basic.lean:2209`, `IsTotallyBalanced.partialHypergraph` `:2227` | — | VERIFIED | Lifting `PathData` to `H` works because partial hypergraph retains original edges. |
| Proposition 4.3 (balanced ⇔ all sub-/induced subhypergraphs balanced) | 65 | page-075 | `isBalanced_iff_subhypergraph_and_induced` `Basic.lean:3015` (`B4.3-prop`); `IsBalanced.induced` `:2431`, `isBalanced_iff_induced` `:2530`, `isTotallyBalanced_iff_induced` `:2567`, `IsTotallyBalanced.induced` `:2481` | — | **FIXED** → VERIFIED | All three clauses proved: (1) ⇔ (2) contained-edge subhypergraphs ⇔ (3) induced subhypergraphs, plus the totally balanced form (`B4.3-prop-totally`). |
| Proposition 4.4 (balanced ⇔ dual balanced) | 66 | page-076 | `isBalanced_iff_isBalanced_dual` `Basic.lean:10408`, `isTotallyBalanced_iff_isTotallyBalanced_dual` `:10396` | — | VERIFIED | Primal/dual cycle correspondence proved for all H. |
| Proposition 4.5 (balanced ⇒ Helly and conformal) — Helly part | 66 | page-076 | `IsBalanced.isHelly` `Basic.lean:2245` | — | VERIFIED | Adds `verts.Nonempty` (empty family). |
| Proposition 4.5 — conformal part | 66 | page-076 | `IsBalanced.isConformal` `Basic.lean:10428` | GAPS §18 | VERIFIED (CONVENTION) | Adds `verts.Nonempty` and `IsWithoutIsolatedVertex`; counterexamples `edgelessOneVertex` and `loopPlusIsolated` in `Chapter4/Examples.lean:489–961` show necessity. |
| Corollary 4.1 (balanced ⇒ strong Helly) | 66 | page-076 | `IsBalanced.hasStrongHellyProperty` `Basic.lean:2603` | — | VERIFIED | Via induced balance + Helly. |
| Lemma 4.3 (balanced ⇒ line graph chordal) | 66 | page-076 | `isChordal_lineGraph_of_isTotallyBalanced` (private) `Chapter4/Basic.lean:10725` | ERRATA E1 | VERIFIED (ERRATUM, totally balanced form only) | Balanced form is false: `C₄` line graph is `C₄` not chordal (`¬cycle4Graph.IsChordal` `Examples.lean:927`; `cycle4Graph_isBalanced`; `cycle4Graph_not_isTotallyBalanced`). Only totally balanced form is proved (used in Thm 4.8). |
| Theorem 4.8 (balanced ⇒ subtree) | 66–67 | page-076, page-077 | `IsTotallyBalanced.isSubtreeHypergraph` `Basic.lean:10917` | GAPS §18; ERRATA E1 | VERIFIED (ERRATUM) | Corrected to totally balanced + explicit `verts.Nonempty` + nonempty-edge. Counterexamples verified in `Examples.lean`: `cycle4Graph_isBalanced`, `cycle4Graph_not_isSubtreeHypergraph`, `cycle4Graph_not_isTotallyBalanced`; `emptyEdgeHypergraph.IsTotallyBalanced` & `¬emptyEdgeHypergraph.IsSubtreeHypergraph`; `emptyVertsNoEdges.IsAlphaAcyclic` etc. |
| Propositions 4.6 / 4.7 (all subhypergraphs subtree / all dual subtree ⇒ totally balanced) | 67 | page-077 | `IsTotallyBalanced.forall_subhypergraph_isSubtreeHypergraph` `Basic.lean:15929` (`B4.6-prop`), `isTotallyBalanced_iff_forall_partial_isDualSubtreeHypergraph` `Basic.lean:15959` (`B4.7-prop`) | GAPS §18 | **FIXED** → VERIFIED (CONVENTION) | Totally balanced setting (E1); explicit nonempty-vertex and nonempty-edge standing hypotheses; Prop 4.7 is an iff over partial hypergraphs. |
| Proposition 4.8 (balanced ⇔ every induced subhypergraph χ≤2) | 68 | page-078 | `IsBalanced.hasKColoring_two` `Basic.lean:3353`, `isBalanced_iff_chromaticNumber_induced_le_two` `Basic.lean:3366` | ERRATA E1 | VERIFIED | Statement true (Berge); direct proof avoids book's broken route through Thm 4.8 (`C₄` counterexample to plain-balanced Thm 4.8). |
| Perfect graph, complement graph, normal hypergraph definitions | 68–69 | page-078, page-079 | `IsPerfectGraph` `Basic.lean:3537`, `complementGraph` `:3544`, `IsNormalHypergraph` `:3556` | GAPS §19 | VERIFIED (CONVENTION) | Perfectness `χ=ω` on induced subgraphs; complement on subtype `↥Γ.verts`; normal = every partial hypergraph `q=Δ` (Δ = `maxStarCard`, GAPS §17). `θ` is now defined (`cliqueCoverNumber`) and the `θ = α` form is proved (`B4.9-thm-theta`, `Basic.lean:6909`). |
| Theorem 4.9 (Perfect Graph Theorem, Lovász 1972) | 68 | page-078 | `isPerfectGraph_iff_isPerfectGraph_complementGraph` `Basic.lean:6147` | GAPS §19 | VERIFIED (CONVENTION) | Requires `hΓ : Γ.IsGraph` (book context is graphs; counterexample without it: `tripleEdgeHypergraph` not perfect while complement `K₃` perfect, `Examples.lean:675–723,1278`). Proof via Gasparian minimal-imperfect argument (`pg_*` helpers, `ABᵀ=J−I`). |
| Remark 4.2 (chordal and bipartite graphs perfect) | 69 | page-079 | `IsGraph.isPerfectGraph_of_isChordal` `Basic.lean:4053`, `IsGraph.isPerfectGraph_of_isBipartite` `Basic.lean:3634` | GAPS §19 | VERIFIED | Both proved; chordal uses adapted Dirac simplicial-vertex theorem. |
| Theorem 4.10 (normal ⇒ bicolorable) | 69 | page-079 | `IsNormalHypergraph.isBicolorable` `Basic.lean:9288` | — | VERIFIED | Proved via odd-cycle-free normal hypergraph machinery. |
| Theorem 4.11 (normal ⇔ every partial hypergraph König) | 69 | page-079 | `isNormalHypergraph_iff_forall_partial_hasKonigProperty` `Basic.lean:7208` | — | VERIFIED | Includes proof normal ⇒ no empty edge and Helly/perfect line graph route. |
| Proposition 4.9 (normal ⇔ Helly + perfect line graph) | 69–70 | page-079, page-080 | `IsNormalHypergraph.isHelly` `Basic.lean:3566`, `isNormalHypergraph_iff_isHelly_and_isPerfectGraph_lineGraph` `Basic.lean:6546` | GAPS §19 | VERIFIED (CONVENTION) | Adds `verts.Nonempty` and `∀ i, (edge i).Nonempty` (standing p.1; empty-vertex/empty-edge counterexamples in Examples). Both directions proved (Helly direction direct counting; converse via perfectness and clique/star bound). |
| Corollary 4.2 (subtree ⇒ normal) | 70 | page-080 | `IsSubtreeHypergraph.isNormalHypergraph` `Basic.lean:6584` | — | VERIFIED | Uses Prop 4.9 + chordal line graph + Helly; handles empty vertex case separately. |
| Definition 4.1 (dual subtree hypergraph) | 72 | page-082 | `IsDualSubtreeHypergraph` `Chapter2/Helly.lean:89` (re-exported via Ch4 dependency) | GAPS §20 | VERIFIED | Defined as `H.dual.IsSubtreeHypergraph`, matching "in other words H* is a subtree hypergraph". |
| Articulation set; reduced hypergraph; chordal hypergraph; Graham GR1/GR2/reducible | 71–72 | page-081, page-082 | `IsArticulationSet` `Basic.lean:9301`, `IsReducedHypergraph` `:9310`, `IsChordal` `Helly.lean:867`, `IsChordalHypergraph` `Helly.lean:875`, `grahamDeleteVertex` `Basic.lean:9619`, `grahamDeleteEdge` `:9627`, `GrahamReducible` `:9646` | GAPS §20 | VERIFIED (CONVENTION) | Articulation unifies connected/disconnected case: `(V\A=∅) ∨ more components`; pair `e1,e2` not required distinct (as printed). Reduced = `IsSimpleHypergraph`; GR1 uses star cardinality `|star x|≤1` (documented: loop-exception degree would block single-edge deletion); GR2 represented by empty edge placeholder. |
| α-acyclicity: `inducedTraceSet`, `maximalInducedTraces`, `reducedInduced`, `IsAlphaAcyclic` | 72 | page-082 | `inducedTraceSet` `Basic.lean:9322`, `maximalInducedTraces` `:9329`, `reducedInduced` `:9338`, `IsAlphaAcyclic` `:9363` | GAPS §20; ERRATA E19 | VERIFIED (CONVENTION / E19 repair) | Canonical reduced induced subhypergraph: distinct maximal traces; connected + nonempty-edge guard; articulation set required. E19 verified by `alphaAcyclicNonconformal_*` (`Examples.lean:1349–2650`) which satisfies all standing assumptions and fails old equivalences. `emptyVertsNoEdges` shows `verts.Nonempty` needed for (a⇔d)/(a⇔b). |
| Theorem 4.12 (a)⇔(b),(c) | 72–73 | page-082, page-083 | `isAlphaAcyclic_iff_isDualSubtreeHypergraph` `Basic.lean:14222` | GAPS §20; ERRATA E19 | VERIFIED (CONVENTION) | Hypotheses: simple, connected, no isolated, nonempty edges, nonempty vertices (book standing p.1/§4.5 + E19). `IsDualSubtreeHypergraph` is `H.dual.IsSubtreeHypergraph` (so (b)/(c) definitionally unified; double-dual equivalence not separately stated). |
| Theorem 4.12 (a)⇔(d) | 72–73 | page-082, page-083 | `isAlphaAcyclic_iff_isConformal_and_isChordal_twoSection` `Basic.lean:14248` | GAPS §20; ERRATA E10 | VERIFIED (ERRATUM) | Printed (d) (>3 cycles chordal) false: `triangle3` is simple, connected, no isolated, nonempty edges, chordal (`IsChordalHypergraph`) yet not α-acyclic (`Examples.lean:1157–1270`). Earlier `≥3` fix also false: `alphaAcyclic3Cycle` is α-acyclic (independently proved; see §2.5) yet has a 3-cycle (`Examples.lean:1300–1340` proves `¬IsChordalHypergraphGeThree`). Corrected BFM-Y form = conformal ∧ chordal 2-section, with `verts.Nonempty`. |
| Theorem 4.12 (a)⇔(e) (Graham reduction) | 72–73 | page-082, page-083 | `isAlphaAcyclic_iff_grahamReducible` `Basic.lean:14265` | GAPS §20 | VERIFIED | No `verts.Nonempty` needed; empty vertex case handled by `GrahamReducible.done`. |
| β-cycle / β-acyclicity; γ-cycle / γ-acyclicity | 73, 75 | page-083, page-085 | `PathData.IsBetaCycle` `Basic.lean:9660`, `IsBetaAcyclic` `:9668`, `PathData.IsGammaCycle` `:9674`, `IsGammaAcyclic` `:9680`, `IsBetaCycle.isGammaCycle` `:9685`, `IsGammaAcyclic.isBetaAcyclic` `:9691` | GAPS §20 | VERIFIED | β: each cycle vertex lies only in its two incident cycle edges; γ exempts base vertex; simplicity is hypothesis of Thm 4.13, not definition. |
| Theorem 4.13 (a)⇔(b) (β-acyclic ⇔ totally balanced) | 73 | page-083 | `isBetaAcyclic_iff_isTotallyBalanced` `Basic.lean:10499` | — | VERIFIED | Simple-hypergraph hypothesis included (`_hsimple`); cycle-triple equivalence proof. |
| Theorem 4.13 (a)⇔(c) (β-acyclic ⇔ all subhypergraphs α-acyclic) | 73 | page-083 | `isBetaAcyclic_iff_forall_subhypergraph_isAlphaAcyclic` `Basic.lean:15402` | GAPS §20; ERRATA E20 | VERIFIED (ERRATUM) | Book-faithful all-subhypergraph reading as `∀ J, (H.partialHypergraph J).IsAlphaAcyclic`; earlier maximal contained-edge reading refuted by `cH` (`cH_not_isBetaAcyclic`, `cH_forall_subhypergraph_isAlphaAcyclic`, `cH_not_maximal_subhypergraph_iff` in `Examples.lean:2700–2938`). Also `betaInducedCounterexample` refutes induced-subhypergraph reading (`Examples.lean:519–550`). |
| Proposition 4.10 (arboreal ⇔ Helly + chordal line graph) | 75 | page-085 | `IsArboreal` `Basic.lean:9698`, `isArboreal_iff_isHelly_and_isChordal_lineGraph` `Basic.lean:11164` | — | VERIFIED | Arboricity cycle condition = three distinct hyperedges of cycle with common point; matches book; chordality uses distinct nonconsecutive witnesses. |
| Co-arboreal characterization | 75 | page-085 | `IsCoArboreal` `Basic.lean:9708`, `isCoArboreal_iff_isConformal_and_forall_cycle` `Basic.lean:10516` | GAPS §20 | VERIFIED (CONVENTION) | Adds nonempty-edge and no-isolated hypotheses (counterexamples `emptyEdgeHypergraph`, `coArborealCounterexample` in Examples); unfolding has `∃ a b c` distinct cycle vertices in one hyperedge. |
| Tree-decomposition, width, treewidth | 74–76 | page-085, page-086 | `TreeDecomposition` `Basic.lean:11476`, `TreeDecomposition.width` `:11489`, `treewidth` `:11496`, `treewidth_le` `:11500`, `InRootedSubtree`/`subtreeBagUnion` `:11506,11511` | GAPS §20 | VERIFIED (CONVENTION) | Root carried; bags may include extra vertices (no subset-of-verts constraint; harmless for min width); width uses natural subtraction. |
| Hypertree-decomposition, width, hypertreeWidth, join tree | 76–77 | page-086, page-087 | `HypertreeDecomposition` `Basic.lean:11521`, `width` `:11530`, `hypertreeWidth` `:11538`, `hypertreeWidth_le` `:11543`, `HasJoinTree` `:11550`, `isDualSubtreeHypergraph_iff_hasJoinTree` `:11556` | GAPS §20 | VERIFIED (CONVENTION) | Conditions (a) `B_t ⊆ ∪C_t`, (b) `(∪C_t) ∩ B_{T_t} ⊆ B_t` match book; rooted subtree walk-defined; `sInf` 0 when none (documented). |
| Proposition 4.11 (α-acyclic ⇔ singleton hypertree decomposition) | 77 | page-087 | `isAlphaAcyclic_iff_exists_hypertreeDecomposition_singleton` `Basic.lean:14588` | GAPS §20 | VERIFIED (CONVENTION) | Adds standing assumptions + `verts.Nonempty`. Book's `C_t=e, B_t=e` is type-inconsistent (C_t is a family); Lean uses `cover t={e}` and `bag t=edge e`, the only faithful reading. |
| Corollary 4.3 (α-acyclic ⇔ hw≤1) | 78 | page-088 | `isAlphaAcyclic_iff_hypertreeWidth_le_one` `Basic.lean:14615` | GAPS §20 | VERIFIED (CONVENTION) | Standing assumptions + `verts.Nonempty`; constructs one-node tree decomposition for reverse direction; width ≤1. |
| Definitions 4.2/4.3 (planar disk embedding / black-white face embedding) | 79 | page-089 | — | GAPS §21 | OUT-OF-SCOPE | Deferred for lack of planar-graph/face API in pinned Mathlib (GAPS §21). |
| `HasIncidencePlanarEmbedding`, `IsPlanarHypergraph` | 78–80 | page-088, page-089, page-090 | `HasIncidencePlanarEmbedding` `Basic.lean:14707`, `IsPlanarHypergraph` `Basic.lean:14725` | GAPS §21 | VERIFIED (CONVENTION) | Planarity defined as Theorem 4.14(iii): injective points for `↥verts ⊕ ι`, continuous injective incidence curves, distinct curves meet only at common endpoint. Point space and distinct-curve guard fixed; non-vacuity tested on `loopHypergraph`; `trivialHypergraph` example in repo. |
| Theorem 4.14 (planar embedding ⇔ graph planar embedding ⇔ incidence graph planar) | 80 | page-090 | (iii) taken as definition; (i),(ii) not formalized | GAPS §21 | OUT-OF-SCOPE | (i),(ii) deferred as above. |
| Proposition 4.12 (planar ⇔ dual planar) | 80 | page-090 | `isPlanarHypergraph_iff_isPlanarHypergraph_dual` `Basic.lean:14732` | GAPS §21 | VERIFIED | Simple-hypothesis `_hsimple`; proof transfers embedding by swapping bipartition and `t↦1−t`; simplicity not in predicate because dual of simple may not be simple (E3/GAPS §21). |
| Remark 4.3 (cycles = face boundaries assumption), Lemma 4.4 (`f'=f`), Proposition 4.13 (Euler formula) | 80–81 | page-090, page-091 | `Hypermap.plane_euler` (`B4.13-prop`), `Hypermap.plane_euler_star` (`B4.13-prop-star`), `Hypermap.plane_euler_connected` (`B4.13-prop-connected`) in `Chapter4/Faces.lean` | GAPS §21; ERRATA E14 | VERIFIED (COMBI­NATORIAL SURROGATE, corrected) | Rotation-system faces (orbits of `rotE * rotV`) with `IsSphereEmbedding` (`χ = 2c`); Prop. 4.13 proved as `1 + c` (general form with explicit `c ≤ f`, and the book's `= 2` for connected) and the star form. Lemma 4.4 is by construction. E14 verified from text. Extracting a rotation system from the curve embedding, and Thm 4.14(i)⇔(ii), remain not formalised. Remark 4.3 is a convention/assumption only. |

**Chapter 4 defects/notes:** Thm 4.1(3), Lemma 4.2, Props 4.6/4.7 and the Prop 4.3 subhypergraph clause **fixed** in `5c1ed14`; Remark 4.1 omitted; planar face items deferred/out of scope; all major recent theorems (Prop 4.1, Thm 4.5 both, Thm 4.7, Props 4.4/4.5/4.8/4.9/4.10/4.11/4.12, Lemmas 4.3-total, Thms 4.8–4.13, Cor 4.2/4.3, co-arboreal) genuinely proved.

---

### Chapter 5 — Reduction–Contraction of Hypergraphs (§§5.1–5.2, printed pp. 83–94)

| Book Item | PDF Page | LaTeX Page | Lean Declaration (file:line) | GAPS/ERRATA Ref | Verdict | Notes |
|---|---|---|---|---|---|---|
| §5.1 standing assumptions (no loops except isolated, simple, no isolated vertex); eccentricity | 82–83 | page-093 | predicates; `eccentricity` `Chapter5/Basic.lean:283`, `dist_le_eccentricity` `:287`, `eccentricity_eq_top_of_not_reachable` `:292` | GAPS §22 | VERIFIED (CONVENTION) | Eccentricity in `ℕ∞`, `⊤` unreachable; matches p.83. |
| §5.2 morphism (containment sense) | 83–84 | page-094 | `IsContainedMorphism` `Basic.lean:46`, id/comp `:51,57`, `IsEdgeMorphism.isContainedMorphism` `:72` | GAPS §7 | VERIFIED (CONVENTION) | Distinct from Ch.1 equality morphism; image ⊆ some edge. |
| Algorithm 6 / Step 1–3: touching families `W_ei`, cover `B`, reduced hypergraph `RH` | 84–85 | page-095 | `IsTouchingCover` `Basic.lean:84`, `reductionHypergraph` `Basic.lean:96`, `reductionGraph` `:107` | GAPS §22 | VERIFIED (CONVENTION) | `RH` parameterized by `B : Finset ι`; vertices `B`, edges `A_b={b': W_b∩W_b'≠∅}`. Indexed carrier keeps duplicate edges (book set-valued `RE` dedups — deferred). E7 retired: printed book has `≠ ∅`. |
| Proposition 5.1 (RH is without-repeated neighborhood hypergraph; O(m²) complexity) | 86 | page-096 | `reductionHypergraph_edge_eq_insert_neighborSet` `Basic.lean:134` (`B5.1-prop`); `reductionSetHypergraph` (`B5.2.1-def-re`), `reductionSetHypergraph_hasNoRepeatedHyperedge` | GAPS §22 | VERIFIED (CONVENTION) / complexity deferred | Neighborhood form `A_b = {b}∪Γ(b)` proved for arbitrary `B` with nonempty edges; the set-valued `RE` view is defined and proved repeat-free. Only the `O(m²)` complexity claim remains deferred (executable-algorithm policy). |
| Proposition 5.2 (morphism from H to RH) | 87–88 | page-097 | `exists_isContainedMorphism_reductionHypergraph_of_isTouchingCover` `Basic.lean:267` (`B5.2-prop`); star-cover case `exists_isContainedMorphism_reductionHypergraph` `Basic.lean:225` (`B5.2-prop-star`) | GAPS §22; ERRATA E21 | **FIXED** → VERIFIED | Now proved under Algorithm 6 Step 2's actual touching cover `IsTouchingCover` (`∀ i, ∃ b∈B, i∈W_b`) via a constant morphism; the printed `V(W_b)` proof map is refuted by `raoCounterH`/`raoCounterMap_not_morphism` (E21). The star-cover form is retained as a labelled special case. |
| Algorithm 7 (Morphism from H to RH) | 88 | page-098 | — | — | OUT-OF-SCOPE | Executable algorithm stub policy. |
| Lemma 5.1 (cardinality of `RE`: isolated / component >2 vs ≥2) | 88–89 | page-098, page-099 | `greedyReduction_size_eq_iff_all_isolated` `Basic.lean:883` (`B5.2.1-lemma-i`), `greedyReduction_size_gt_iff` `Basic.lean:917` (`B5.2.1-lemma-ii`) | GAPS §22; ERRATA E15 | **FIXED** → VERIFIED (ERRATUM) | Proved for Algorithm 6's greedy cover in the set-valued `RE` semantics; E15 corrected to `≥ 2` with Lean witness `pathTwoEdge`. |
| Algorithm 8 / associated graph `Γ` | 89–90 | page-100 | `reductionGraph` `Basic.lean:107` | — | VERIFIED | Graph is definition; executable algorithm itself out of scope. |
| Remark 5.1 (neighborhood hypergraph of `L(H)` from touching loop) | 91 | page-101 | `touchingEdges_eq_neighborhoodHypergraph_lineGraph` `Basic.lean:306` | — | VERIFIED | Requires nonempty edges (proved with `hne`); exact hyperedge equality. |
| Algorithm 9 (HR-MST) / iterated reduction `R^iH`; Lemma 5.2 (connectivity iff RH connected) | 90–92 | page-101, page-102 | `isConnected_iff_isConnected_reductionHypergraph_of_isAlg9TierCover` `Basic.lean:1500` (`B5.2.2-lemma`), forward/backward `B5.2.2-lemma-conn-fwd/bwd`; executable Algorithm 9 still a stub | GAPS §22 | **FIXED** (Lemma 5.2) / OUT-OF-SCOPE (executable) | Tier cover built from a 2-colouring of a spanning tree of `L(H)`; both directions proved under standing hypotheses. Algorithm 9 itself remains non-executable by policy. |
| Proposition 5.3 (connected component characterization via iterated reduction) | 92 | page-102 | `isConnected_iff_exists_alg9TierCover_and_reachesSingle` `Basic.lean:1788` (`B5.3-prop`) | GAPS §22; ERRATA E24 | **FIXED** → VERIFIED (CORRECTED) | Iterated Algorithm 9 reductions reach a single hyperedge iff `H` is connected; the printed component wording is corrected (E24). |
| Proposition 5.4 (isomorphic hypergraphs ⇒ isomorphic reductions) | 93–94 | page-103, page-104 | `HypergraphIso.reductionHypergraph_isomorphic` `Basic.lean:226` | — | VERIFIED | Given `e : H ≃ H'` and cover `B`, transported cover `B.image e.edgeEquiv`; touching relation preserved by vertex/edge bijections; isomorphism constructed. |
| Proposition 5.5 (partition of RH pulls back to partition of H) | 94 | page-104 | `exists_pullback_isInducedSubhypergraphPartition` `Basic.lean:1520` (`B5.5-prop`) | GAPS §22 | **FIXED** → VERIFIED | Pullback along any contained morphism `H → RH` to a partition into induced subhypergraphs; empty preimages allowed. |
| Algorithms 6–9 executable versions | 85–92 | pages | — | GAPS §22 | OUT-OF-SCOPE | Policy: executable algorithms are stubs; mathematical objects modeled. |

**Chapter 5 defects/notes:** Prop 5.2 touching-cover form, Lemma 5.1, Lemma 5.2, Props 5.3 (corrected E24) and 5.5 **fixed** in `5c1ed14`; only Prop 5.1's `O(m²)` complexity and the executable algorithms remain deferred/out of scope.

---

### Chapter 6 — Dirhypergraphs (§§6.1–6.4, printed pp. 95–110)

| Book Item | PDF Page | LaTeX Page | Lean Declaration (file:line) | GAPS/ERRATA Ref | Verdict | Notes |
|---|---|---|---|---|---|---|
| §6.1 dirhypergraph, hyperarc limbs, order/size, underlying hypergraph, isolated vertex, simple, induced/sub/partial | 95–96 | page-105, page-106 | `DirHypergraph` `Chapter6/Basic.lean:41`, `order`/`size` `:53,56`, `hyperarc` `:59`, `underlying` `:63`, `tailUnion/headUnion/edgeUnion` `:70,74,78`, `IsIsolatedVertex` `:82`, `IsWithoutIsolatedVertex` `:86`, `HasNonemptyLimbs` `:92`, `HasDisjointLimbs` `:98`, `SatisfiesStandingAssumptions` `:103`, `IsSimple` `:116`, `inducedDir` `:319`, `subDir` `:333`, `partialDir` `:352` | GAPS §23 | VERIFIED (CONVENTION) | Shared index type stores hyperarc number; standing nonempty/disjoint limbs predicates; IsSimple uses distinct-index reading (printed `e=a` bullet makes simplicity impossible with nonempty limbs, documented); induced keeps both limb traces nonempty. `IsTwoKUniform k` does not enforce printed `k≥1` (docstring notes). |
| §6.1 stars/degrees; `H^+(x)`, `H^-(x)`, `d^+`, `d^-`, `d(x)`, `H(x)` | 96–97 | page-106, page-107 | `tailStar` `Basic.lean:128`, `headStar` `:133`, `star` `:137`, `star_eq` `:141`, `limbStar` `:148`, `posDeg` `:153`, `negDeg` `:157`, `degree` `:162`, `limbCard` `:166`, `hyperarcDegree` `:171`, `hyperarcDegree_eq_card` `:175` | — | VERIFIED | `degree = posDeg + negDeg` counts both limbs; matches p.97. `limbStar` tags sides. |
| §6.1 directed walk/path, simple, semi-elementary, elementary, elementary hypercycle, hypercycle-free | 97 | page-107 | `DirWalkIn` `Basic.lean:213`, `DirPathData` `:236`, `DirPathData.IsSimplePath` `:249`, `IsSemiElementary` `:256`, `IsElementary` `:263`, `IsElementaryHypercycle` `:273`, `HasHypercycle` `:279`, `HasNoHypercycle` `:283` | GAPS §23 | VERIFIED (CONVENTION) | Elementary conditions copied verbatim; final vertex unconstrained; semi-elementary hypercycle impossible as printed; length-0 path allowed for reflexivity; hypercycle-freeness at path level not formalized, H-level used for Prop 6.5/Cor 6.1 (GAPS). |
| §6.1 connected, strongly connected, symmetric | 97–98 | page-108 | `IsConnected` `Basic.lean:289`, `IsStronglyConnected` `:296`, `IsSymmetric` `:303` | GAPS §23 | VERIFIED (CONVENTION) | Strong connectivity uses positive-length walks; symmetric reverse hyperarc exists. |
| §6.2 line digraph `L(H)`, incidence digraph, dual `H*`, 2-section `[H]₂` | 98 | page-108 | `lineDigraph` `Basic.lean:371`, `incidenceDigraph` `:384`, `dualDir` `:421`, `reverseDir` `:430`, `twoSection` `:440` | GAPS §23 | VERIFIED | Line digraph arcs `(i,j)` iff `head i ∩ tail j ≠ ∅`; dual tail/head stars at each vertex; 2-section arcs tail→head; incidence digraph alternates tail/head. |
| Proposition 6.1 (degree sums for 2k-uniform) | 99 | page-109 | `sum_posDeg_eq_sum_tailCard` `Basic.lean:462`, `sum_negDeg_eq_sum_headCard` `:482`, `twoKUniform_degree_sums` `:504` | — | VERIFIED | Proves `∑d(x)=2km`, `∑d⁺=km`, `∑d⁻=km`; equalities to `∑d(e)`, `∑d(e±)` supplied by the two double-counting lemmas (hyperarc-degree sum follows directly). `k=0` also true. |
| Proposition 6.2 (`L(H) ≅ [H*]₂`) | 100 | page-110 | `lineDigraph_isomorphic_twoSection_dualDir_reverse` `Basic.lean:660` | ERRATA E8 | VERIFIED (ERRATUM) | Printed form false: E8 sign/dual reversal error in proof; counterexample `twoArcPathDir` in `Examples.lean:95–102` shows `(0,1)` arc of `L(H)` not present in `[H*]₂` while present after `reverseDir`. Corrected form `L(H) ≅ [(H*)^rev]₂` proved with identity vertex equiv and arc subtype equiv. |
| §6.2 linear dirhypergraph; digraph; pending vertex; no-symmetric-arc convention | 100 | page-110 | `IsLinear` `Basic.lean:190`, `IsDigraph` `:195`, `HasNoSymmetricArc` `:200`, `IsPendingVertex` `:204` | GAPS §23 | VERIFIED (CONVENTION) | `IsDigraph` imposes singleton tail/head directly (equivalent under standing disjoint nonempty limbs; allows limb-overlap loop if disjointness not assumed, harmless). |
| Proposition 6.3 (every nontrivial digraph is line digraph of linear dirhypergraph with possibly empty heads/tails) | 100–101 | page-110, page-111 | `exists_linear_lineDigraph_isomorphic` `Basic.lean:1106` | GAPS §23 | VERIFIED (CONVENTION) | Constructs `H = Γ.dualDir.reverseDir` (limbs: head star as tail, tail star as head, matching book proof); adds `hverts : ∀ v, v ∈ Γ.verts` so vertex equivalence `↥verts ≃ V` exists (tag strengthenedHyp; ambient junk excluded). `hsimple`, `IsDigraph`, `HasNoSymmetricArc`, nontrivial hypotheses as in book. |
| §6.3 Euler hypercycle/Eulerian; Theorem 6.1 (connected digraph Eulerian ⇔ balanced degrees) | 101–102 | page-111, page-112 | `IsEulerian` `Basic.lean:790`, `DirPathData.usedArcs/used_balance` internal, `isEulerian_iff_posDeg_eq_negDeg` `Basic.lean:1611` | GAPS §23 | VERIFIED (CONVENTION) | Adds `hΓ : IsDigraph`, `hconn : IsConnected`, `hverts : Γ.verts.Nonempty` (standing p.1; empty-vertex exclusion for the iff). Hierholzer splicing proof; degree balance tested for all vertices. |
| Remark 6.1 (Theorem 6.1 condition neither sufficient nor necessary for dirhypergraphs; Fig. 6.4) | 102 | page-112 | `unbalancedEulerDir` (`Examples.lean:328`, Eulerian but unbalanced), `balancedNotEulerDir` (`Examples.lean:358`, balanced and connected but not Eulerian) | GAPS §23 | VERIFIED (remark) | Both phenomena of the remark are now witnessed in Lean; the literal Fig. 6.4 drawing is not reproduced (figure-only). |
| §6.3 arc contraction / 2-hyperarc contraction | 102–103 | page-112, page-113 | `contractArc` `Basic.lean:753`, `contractPair` `:719` | GAPS §23 | VERIFIED (CONVENTION) | `contractArc` identifies head with tail, empties arc; `contractPair` merges limbs at first index and empties second (book defines only via dual contraction; convention documented). |
| Lemma 6.2 (Eulerian ⇔ line digraph Hamiltonian) | 103 | page-113 | `IsHamiltonian` `Basic.lean:799`, `isEulerian_iff_lineDigraph_isHamiltonian` `Basic.lean:1941` | GAPS §23 | VERIFIED (CONVENTION) | `IsHamiltonian` requires `1≤len` (rules out length-0 walk on arc-less 1-vertex digraph; regression pinned by `singleArcDir` in Examples), and theorem adds `[Nonempty ι]` (standing nonempty hyperarc family); `_hne : HasNonemptyLimbs` included as standing though not used. Both directions constructed explicitly. |
| Theorem 6.2 (NP-complete Eulerian hypercycle) | 104 | page-114 | — | GAPS §23 | OUT-OF-SCOPE | Complexity theory; no formalization. |
| Proposition 6.4 (linear + balance ⇒ L(H) Eulerian) | 104–105 | page-114, page-115 | `lineDigraph_isEulerian_of_linear` `Basic.lean:1818` | ERRATA E16 | VERIFIED (ERRATUM) | Book omits connectedness of L(H); E16 verified via disjoint union of two directed 3-cycles (linear, balance holds, L(H) disconnected). Lean adds `hconn : H.lineDigraph.IsConnected` and `[Nonempty ι]`; proof via Thm 6.1. |
| §6.3 hypersource / hypersink | 105 | page-115 | `IsHypersource` `Basic.lean:702`, `IsHypersink` `:708` | — | VERIFIED | Tail/head vertices degree 0 and absorption of all hyperarcs meeting tail/head; matches p.105. |
| Lemma 6.3 (digraph without circuit has `d⁻=0` and `d⁺=0` vertices) | 105 | page-115 | `exists_negDeg_eq_zero_and_posDeg_eq_zero` `Basic.lean:945` | GAPS §23 | VERIFIED (CONVENTION) | Adds `Γ.verts.Nonempty` (book standing p.1; without it existential false for empty graph); `IsDigraph` and `HasNoHypercycle`. |
| Proposition 6.5 (H no hypercycle ⇔ L(H) no circuit) | 105–106 | page-115, page-116 | `hasNoHypercycle_iff_lineDigraph` `Basic.lean:1071` | — | VERIFIED | Both directions via projection/lifting walks between H and line digraph; no extra hypotheses needed. |
| Corollary 6.1 (no hypercycle ⇔ hypersource + hypersink) | 106 | page-116 | no direction stated; counterexamples `cycleBridgeDir`, `overlappingTailDir` in `Chapter6/Examples.lean:38–90,240–301` | ERRATA E9 | VERIFIED (ERRATUM) / refuted | E9 verified: `cycleBridgeDir` is simple, has hypersource & hypersink 0, and hypercycle `3→4→5→3`; `overlappingTailDir` is simple, nonempty disjoint limbs, acyclic, but no hypersource. Thus both directions false; no theorem stated. |
| §6.4.1 dirhypergraph isomorphism | 107–108 | page-117, page-118 | `DirIso` `Basic.lean:593`, `IsomorphicDir` `:601`, `refl/symm/trans` `:606,613,636` | — | VERIFIED | Vertex and edge-index equivalences preserving tail/head images. |
| §6.4.2 algebraic representation; Remark 6.2 | 108 | page-118 | `AlgebraicRepresentation` `Basic.lean:817` | GAPS §23 | VERIFIED (CONVENTION) | Vector spaces as `ModuleCat.{w} k`; distinguished linearly independent finsets `basisTail/Head` with cardinalities matching limbs (not indexed by limb elements); partial maps encoded as genuine k-linear maps. Non-vacuity tested over `ℚ`. |
| §6.4.3 representation isomorphism; Theorem 6.3 | 108–109 | page-118, page-119, page-120 | `AlgebraicRepresentationIso` `Basic.lean:834`, `exists_isomorphic_representations` `Basic.lean:939` (`B6.4.3-thm`) | GAPS §23; ERRATA E22 | **FIXED (invariants)** → VERIFIED (CORRECTED) / caveat retained | The literal printed existential is proved by transporting `R` along the isomorphism; the representation-map invariants (injectivity/surjectivity/bijectivity) are also proved, and `repId_not_iso_repZero` refutes the printed "without loss of generality `R ≅ R'`" step (E22). Caveat: the theorem still does not relate the *given* `R` to the *given* `R'`, and `R'`/the `2k`-uniform hypotheses remain unused, matching the printed existential's weakness. |
| Remark 6.2 (partial linear maps) / minimum-cost hyperflow/orientation | 108, 95 | page-118, page-105 | remark reflected in `AlgebraicRepresentation` convention; open problems not formalized | GAPS §23 | VERIFIED (CONVENTION) / OUT-OF-SCOPE | Partial maps absorbed by representation convention; open problems out of scope. |

**Chapter 6 defects/notes:** Remark 6.1's two phenomena now witnessed; Theorem 6.3 invariants proved and its printed WLOG step refuted (E22), while the literal existential remains near-trivial and ignores the given `R'`; all E8/E9/E16/E18 counterexamples verified.

---

### Chapter 7 — Applications (§7.1, printed pp. 111–119)

Chapter 7 is a prose survey with no numbered theorem/proposition/lemma/corollary environments; only definitions/constructions.

| Book Item | PDF Page | LaTeX Page | Lean Declaration (file:line) | GAPS/ERRATA Ref | Verdict | Notes |
|---|---|---|---|---|---|---|
| §7.1.1 molecular hypergraph | 112 | page-122 | `IsMolecularHypergraph` `Chapter7/Basic.lean:34` | GAPS §24; ERRATA E17 | VERIFIED (CONVENTION) | Printed "`deg(x)=2` for simple covalent bonds" is a wording error (E17): Lean reads `|e| ≥ 2` (size 2 simple bond, >2 polycentric). Non-vacuity: Fano hypergraph is molecular (`Chapter7/Examples.lean:23`). |
| §7.1.2 forbidden set / minimal forbidden set / forbidden-set hypergraph | 112 | page-122 | `IsMinimalForbiddenSet` `Basic.lean:39`, `forbiddenHypergraph` `:46`, `minimalForbiddenHypergraph` `:55` | GAPS §24 | VERIFIED | `IsMinimalForbiddenSet F s` = `s∈F` and no proper member `t⊆s`; `minimalForbiddenHypergraph` filters minimal members; examples/guards compile. |
| §7.1.3 templates / parallel data structures | 112–113 | page-122, page-123 | — | GAPS §24 | OUT-OF-SCOPE (modelling prose) | Only prose model (vertices=data, edges=templates); no access model/definition. |
| §7.1.4 CSP structure, solution, associated hypergraph | 113 | page-123 | `ConstraintSatisfactionProblem` `Basic.lean:70`, `cspHypergraph` `:81`, `IsSolution` `:89` | GAPS §24 | VERIFIED (CONVENTION) | Scopes as finsets (ordered list forgotten); solution predicate arbitrary on assignments; `cspHypergraph` edges = scopes. Example `neCSP` compiles. |
| §7.1.5 database schemes | 113–114 | page-123, page-124 | no separate declaration (covered by `cspHypergraph`) | GAPS §24 | VERIFIED (CONVENTION) / partial | Same scope construction; no separate definition; documented. |
| §7.1.6 image neighborhood `Γ_{α,β}`, INH/IANH, `imageHypergraph` | 114 | page-124 | `imageNeighborhood` `Basic.lean:101`, `imageHypergraph` `:111` | GAPS §24; ERRATA E17 | VERIFIED (CONVENTION) | Distances `ℚ` (book real) for computable finsets; definition uses strict `< α` (E17 notes Algorithm 10 uses `≤ α`); `imageHypergraph` edge `{x}∪Γ_{α,β}(x)`. Adaptive α not modeled separately; Algorithm 10 out of scope. |
| Algorithm 10 (IANH) | 115 | page-125 | — | GAPS §24 | OUT-OF-SCOPE | Executable algorithm; no stub declaration. |
| §7.1.7 hypergraph partitioning | 115 | page-125 | — | GAPS §24 | OUT-OF-SCOPE / deferred | Property `P` unspecified in book; cannot state faithful predicate. |
| Image segmentation / denoising / compression; other application prose | 114–116 | page-124, page-125, page-126 | — | GAPS §24 | OUT-OF-SCOPE | Named applications only. |

---

## 5. Prioritized Defect List

### Critical

None. No unsound proof, no `sorryAx`/`native_decide`/custom axiom. The statement-fidelity defects of the original issue (Theorem 3.4 trivialization, Proposition 5.2 cover mismatch) are fixed at HEAD; everything still open is listed below as minor or out of scope.

### Major

1. **Theorem 3.4** → **FIXED at HEAD** (`B3.4-thm`, `Bretto/Chapter3/Basic.lean:1363`): the full vertex-orbit decomposition is proved (both edge- and vertex-transitive pieces, rank sum); the one-part statement survives only as the labelled corollary `B3.4-thm-one-part`.

2. **Proposition 5.2** → **FIXED at HEAD** (`B5.2-prop`, `Bretto/Chapter5/Basic.lean:267`): proved under Algorithm 6's actual `IsTouchingCover`; the printed `V(W_b)` proof map is refuted by `raoCounterH` (E21), and the star-cover form is kept as `B5.2-prop-star`.

3. **Missing numbered results** → **FIXED at HEAD**: Lemma 4.2 (`Chapter4/Basic.lean:868`), Thm 4.1(3) (`:685`), Props 4.6–4.7 (`:15929,:15959`), Prop 2.7(ii) (`Chapter2/Transversal.lean:656`), Lemma 5.1 (`Chapter5/Basic.lean:883,917`), Lemma 5.2 (`:1500`), Props 5.3/5.5 (`:1788,:1520`), and the set-valued deduplication of Prop 5.1. Still open: Prop 5.1's `O(m²)` complexity claim (executable-algorithm policy).

### Minor

1. **Proposition 1.1** → **FIXED at HEAD**: stated for general `F : Finset ι → Finset ι`, `F'` with `i ∈ F {i}` (`Chapter1/Algebra.lean:192,261`, tags `B1.1-prop-a/b`); the touching maps are a corollary.

2. **Theorem 3.2** → **FIXED at HEAD**: the connected form now asserts the exact `χ = Δ+1` value in every exceptional branch (`Chapter3/Basic.lean:8806`), and the book's componentwise disconnected form is proved separately (`:9222`, `B3.2-thm-disconnected`).

3. **Theorem 6.3** → **partly fixed at HEAD**: `Chapter6/Basic.lean:939`; the representation-map invariants (injectivity/surjectivity/bijectivity) are proved and `repId_not_iso_repZero` refutes the printed WLOG `R ≅ R'` step (E22). The caveat remains: the literal printed existential is proved by transporting `R`, so it does not relate the *given* `R` and `R'` and leaves `R'`/the `2k`-uniform hypotheses unused. The tag (`corrected`) and GAPS §23 record this.

4. **Proposition 4.3** → **FIXED at HEAD**: all three clauses are proved (`Chapter4/Basic.lean:3015`, `B4.3-prop`), in both balanced and totally balanced forms.

5. **Minor definitional over-generalizations.**
   - `IsSteinerSystem` → **FIXED**: now quantifies `T ⊆ H.verts` (`Core.lean:301`).
   - `IsComplete` (`Core.lean:256`) does not itself exclude an extra empty edge index (standing assumption covers this); harmless, documented.
   - `IsTwoKUniform` (`Chapter6/Basic.lean:185`) does not require `1 ≤ k` as printed (harmless for the degree-sum theorem, including `k=0`); documented.

6. **Unformalized remarks / docs.**
   - Remark 4.1 (matrix/cycle characterizations, p. 64) is only partly formalised (`B4.1-remark-total-implies-balanced` proves total balanced ⇒ balanced; the cycle/chord and `M_l` matrix characterizations remain deferred). Remark 6.1 / Fig. 6.4 is now witnessed by `unbalancedEulerDir` and `balancedNotEulerDir` (`Chapter6/Examples.lean:328,358`); the literal figure is not reproduced.
   - `docs/GAPS.md` §§18–19 were refreshed in `5c1ed14`; `docs/AUDIT_latex-vs-lean.md` remains an older working document with obsolete statuses (see `docs/PHASE2_FIDELITY_REPORT.md` for the current record).
   - `docs/ERRATA.md` E10's `alphaAcyclic3Cycle` witness is now kernel-backed in-repo: `alphaAcyclic3Cycle_isAlphaAcyclic` (`Chapter4/Examples.lean:1337`) plus `¬ IsChordalHypergraphGeThree` (`:1380`). E14/E15 remain text arguments tied to deferred/out-of-scope statements (E15 now has the `pathTwoEdge` witness through the set-valued reduction form).

---

## 6. Errata & Gaps Review

### 6.1 Confirmation of E1–E20

| Entry | Verdict | Independent check / Lean evidence |
|---|---|---|
| E1 (Thm 4.8 / Lemma 4.3 need totally balanced) | **CONFIRMED** | `C₄` = `cycle4Graph`: `cycle4Graph_isBalanced`, `cycle4Graph_not_isTotallyBalanced`, `cycle4Graph_not_isSubtreeHypergraph`, `¬cycle4Graph.IsChordal` (`Chapter4/Examples.lean:301–489,927`); Thm 4.8 corrected to `IsTotallyBalanced.isSubtreeHypergraph`; Lemma 4.3 only in totally balanced form (private `isChordal_lineGraph_of_isTotallyBalanced`). Prop 4.8 statement true with direct Berge proof. |
| E2 (Prop 2.2 false under loop-exception degree) | **CONFIRMED** | `loopHypergraph`: `#guard degree 0 = 2` and `star` sum identity (`Core.lean:179`, `Graphs.lean:177`, `Chapter1/Examples.lean:130`); for loop `∑d=2 ≠ 1=∑|e|`. Lean proves star-cardinality form. |
| E3 (Prop 2.3 dual linearity false for true twins) | **CONFIRMED** | `¬singleEdge2.dual.IsLinear` (`Chapter2/Examples.lean:64`): single edge `{0,1}` is linear/no-isolated; dual has two equal edges. `dual_star_inter_card_le_one` proves intersection part. |
| E4 (`Δ(H)=r(H*)` fails for loops) | **CONFIRMED** | Guards `loopHypergraph.maxDegree = 2`, `dual.rank = some 1` (`Chapter1/Examples.lean:136–139`); loop is non-isolated under book definition and degree exception. |
| E5 (Thm 1.1 proof applies Schur to non-symmetric matrices; strict PD false without injectivity) | **CONFIRMED** | pp. 25–26 matrices A,B have opposite off-diagonal signs (not symmetric); Lean counterexample `Examples.lean:580` gives `f≡{0}`, `c=(1,−1)`, quadratic form 0; `similarityMatrix_posSemidef` proves PSD via integral representation. |
| E6 (Prop 1.3 normalized metric triangle step unjustified) | **CONFIRMED** | p. 29 asserts normalized transform metric without proof; Lean `jaccardDistance_triangle` proves Venn-region inequality; nonempty-value counterexample `f≡∅` -> diagonal similarityMetric=1 (`Examples.lean:592`). Book's p.17 `f(∅)=∅` makes the printed metric claim need the nonempty hypothesis. |
| E7 (Algorithm 6 `∩=∅` / `while E=∅`: OCR artifact, retired) | **CONFIRMED (retired)** | `page-095.tex` has `\ne \emptyset` in Step 1/Step 3 and `while E \ne \emptyset`; PDF text layer represents as `e_j̸ = ∅` (slash overlay = negation). Lean `reductionHypergraph` uses nonempty intersection; GAPS §22 correct. |
| E8 (Prop 6.2 false for printed dual; reverse needed) | **CONFIRMED** | `twoArcPathDir` (`Chapter6/Examples.lean:52,95–102`): `(0,1)` arc of `L(H)` but not in `[H*]₂`; present in `[(H*)^rev]₂`. Corrected theorem `lineDigraph_isomorphic_twoSection_dualDir_reverse` `Basic.lean:660`. |
| E9 (Cor 6.1 false both directions) | **CONFIRMED** | `cycleBridgeDir` (simple, source/sink 0, hypercycle 3→4→5→3) refutes converse; `overlappingTailDir` (simple, nonempty disjoint limbs, no isolated, acyclic, no hypersource) refutes forward (`Examples.lean:38–90,240–301`). No direction stated. |
| E10 (Thm 4.12(d) `>3` false; earlier `≥3` also false) | **CONFIRMED** | `triangle3` satisfies standing assumptions and printed chordality (`IsChordalHypergraph`) but `¬IsAlphaAcyclic` (`Examples.lean:1157–1270`). `alphaAcyclic3Cycle` satisfies standing assumptions, `¬IsChordalHypergraphGeThree` (`Examples.lean:1380`), and `IsAlphaAcyclic` is now **proved in-repo** (`alphaAcyclic3Cycle_isAlphaAcyclic`, `Examples.lean:1337`). Corrected BFM-Y form proved. |
| E11 (Thm 3.2 false at `Δ=1`) | **CONFIRMED** | `pairEdgeHypergraph`: `IsLinear`, `¬IsLoop`, `maxStarCard=1`, `chromaticNumber=2`, `¬χ≤Δ` (`Chapter3/Examples.lean:39–73`). Corrected connected form with `Δ=1` exception proved (but see minor defect 2: missing χ=Δ+1 branches). |
| E12 (Thm 2.3 proof sign error) | **CONFIRMED** | pp. 41–42 algebra `(n−1)/n − (m−1)/m = 1/n − 1/m` is wrong sign (actual `1/m − 1/n`); Lean `IsLinearSpace.order_le_size` uses sound strict reciprocal inequality. |
| E13 (Thm 3.6 proof prints `V^+∪V_2`; uses no-isolated) | **CONFIRMED** | Printed p. 52 (`page-063.tex 59`) typo; Lean `order_le_size_of_isCritical` proves `hnoiso` explicitly and handles signs correctly. |
| E14 (Prop 4.13 Euler formula omits connectedness) | **CONFIRMED (text)** | Printed p. 81 statement has no connectedness; for `c` components RHS is `1+c`. Not formalized (faces deferred/out-of-scope); mathematically correct. |
| E15 (Lemma 5.1(ii) `>2` should be `≥2`) | **CONFIRMED** | Printed p. 88 vs proof p. 89 "2 hyperedges at least"; connected 2-edge `{{1,2},{2,3}}` gives `|E|=2>1=|RE|`. Now kernel-backed: `greedyReduction_size_gt_iff` with the `pathTwoEdge` witness (`B5.2.1-lemma-ii`). |
| E16 (Prop 6.4 omits connectedness of L(H)) | **CONFIRMED** | Disjoint union of two directed 3-cycles: linear, balance holds, L(H) disconnected not Eulerian; Lean `lineDigraph_isEulerian_of_linear` adds `hconn : H.lineDigraph.IsConnected` and proves via Thm 6.1. |
| E17 (Ch. 7 `<α` vs `≤α`, `deg(x)=2` vs `|e|=2`) | **CONFIRMED (text)** | Definition p. 114 has `<α`, Algorithm 10 p. 115 has `≤α`; p. 112 says `deg(x)=2` for covalent bonds; Lean `imageNeighborhood` uses `<α`, `IsMolecularHypergraph` uses `2≤|e|` (GAPS §24). |
| E18 (Lemma 6.1 fails both parts even for simple dirhypergraphs) | **CONFIRMED** | `vShapeDir`: simple, nonempty disjoint limbs, no isolated, `IsConnected`, `¬lineDigraph.IsConnected` (`Examples.lean:303–392`); `sinkTailDir`: simple, nonempty disjoint limbs, no isolated, `lineDigraph.IsStronglyConnected`, `¬IsStronglyConnected` (`Examples.lean:394–...`). Lean proves the true directions separately. |
| E19 (Thm 4.12 needs reduced induced + nonempty vertices for a⇔d) | **CONFIRMED** | `alphaAcyclicNonconformal` (simple, connected, no isolated, nonempty edges, nonempty verts) is not α-acyclic under repaired `reducedInduced`, not conformal, not dual-subtree, not Graham-reducible (`Examples.lean:1349–2650`). `emptyVertsNoEdges` α-acyclic but not conformal/dual-subtree/no singleton hypertree (`Examples.lean:619–673`) shows `verts.Nonempty` needed. |
| E20 (Thm 4.13(c) needs all subhypergraphs, not maximal contained-edge) | **CONFIRMED** | `cH` not β-acyclic (`cHBetaCycle_isBetaCycle`, `cH_not_isBetaAcyclic`) yet every `cH.subhypergraph V'` is α-acyclic (`cH_forall_subhypergraph_isAlphaAcyclic`, `cH_not_maximal_subhypergraph_iff`, `Examples.lean:2700–2938`). New theorem quantifies all `partialHypergraph J`. |

### 6.2 Key GAPS sections review

| GAPS § | Verdict | Notes |
|---|---|---|
| §1 loop degree/repeated loops | CONFIRMED | `degree = |star|+loopIndices`; guards 2 and 4; faithful to "loop degree 2" convention. |
| §2 induced/sub/partial, no ∅ insertion | CONFIRMED | Indexed induced traces; `partialHypergraph` uses edge union; justified. |
| §3 Bretto "simple" antichain | CONFIRMED | `IsSimpleHypergraph` antichain; documented warning. |
| §4 rank/co-rank `Option ℕ` | CONFIRMED | `rank/coRank`; `IsKUniform`. |
| §5 standing assumptions | CONFIRMED | predicates; results carry explicit hypotheses; consistent with p.1. |
| §6 dual identification, `Δ=r(H*)` loop issue | CONFIRMED | dual on index type; E4; loop-free corrected identity not stated (minor). |
| §7 two morphism conventions | CONFIRMED | `IsEdgeMorphism` vs `IsContainedMorphism`; `isContainedMorphism_id/comp`. |
| §8 distance/diameter `ℕ∞` | CONFIRMED | `dist`, `diameter`; top for unreachable; empty verts diameter 0. |
| §9/§14 generalized hypergraph | CONFIRMED | separate `GenHypergraph`; self-exclusion only as printed. |
| §10 PathData vs WalkIn | CONFIRMED | Both directions proved: `PathData.toWalkIn`, walk → path extraction (`B1.2-walk-path`), shortest-walk equal length (`B1.2-walk-path-min`), and the existence bridge (`B1.2-walk-path-iff`). |
| §11 kernel/PSD/metric/submatrix | CONFIRMED | Thm 1.1 PSD and strict PD (`B1.1-thm-pd`), Cor 1.1, Prop 1.2 (+ tensor corollary), Prop 1.3, E5/E6; submatrix remark; Prop 1.1 now in general form. |
| §12 entropy spectral bounds | CONFIRMED | positive total-degree hypothesis needed and supplied; zero-total-degree example in Examples (although `loopHypergraph` is also a standing-assumption counterexample to the printed sum=1 claim). |
| §13 Props 2.1–2.3 / Lemma 2.1 side conditions | CONFIRMED | E2/E3; added no-empty/no-isolated; Prop 2.1 dummy point; Prop 2.7 iso; second equivalence missing. |
| §15 strong Helly/Gilmore | CONFIRMED | Thm 2.1, Cor 2.1 with `verts.Nonempty`; empty counterexample. |
| §16 Chapter 2 deferred updates | CONFIRMED | Prop 2.4, 2.5, Thm 2.2, Cor 2.2, Prop 2.8, and Prop 2.7(ii)'s second equivalence are all proved; GAPS refreshed in `5c1ed14`. |
| §17 Chapter 3 conventions | CONFIRMED | color map ≤k, χ=0 empty, Δ=maxStarCard, Lemma 3.2 pointwise thresholds, critical convention, Sterboul cycle length≥3; Thm 3.4 now the full vertex-orbit decomposition (`B3.4-thm`). |
| §18 Chapter 4 conventions/deferred | CONFIRMED | Refreshed in `5c1ed14`: Lemma 4.2, Thm 4.1(3), Props 4.6–4.7 and the rest of the deferred list are now recorded as proved; `Statements.lean` contains no sorry declarations. Correct on interval `a<b`, total balanced E1, conformal no-isolated, `verts.Nonempty` E19, GR1 star cardinality, β/α definitions, tree decomposition conventions. |
| §19 normal/perfect | CONFIRMED | Perfectness `χ=ω`, complement subtype, Thm 4.9/4.10/4.11/Prop 4.9/Cor 4.2 proved; `IsGraph` added to Thm 4.9 (counterexample triple edge); `θ` is now defined and the `θ = α` form is proved (`B4.9-thm-theta`). |
| §20 articulation/α/β/co-arboreal/decompositions | CONFIRMED | Articulation unified; reduced=simple; canonical reduced induced repair E19; GR1 star cardinality; all-subhypergraph form E20; standing hypotheses explicit; `C_t={e}` reading of Prop 4.11; `sInf` conventions; width/root conventions. |
| §21 planarity | CONFIRMED | No Mathlib planar/face API; definition from Thm 4.14(iii); point space `↥verts ⊕ ι`, distinct-curve guard; Prop 4.12 proved; face/Euler deferred; E14 noted. |
| §22 Chapter 5 reduction | CONFIRMED | Algorithms remain stubs; indexed vs set `RE` issue resolved by `reductionSetHypergraph`; Prop 5.2 now under the touching cover; Lemma 5.1 / 5.2 / Props 5.3 / 5.5 proved; Prop 5.1's `O(m²)` complexity still deferred; E7 retired. |
| §23 dirhypergraphs | CONFIRMED (with minor caveat) | Representation/limb index; IsSimple distinct-index reading; standing predicates; path predicates; strong connectivity positive; Prop 6.2 corrected E8; Lemma 6.1 true directions E18; Cor 6.1 refuted E9; Eulerian section hypotheses; contractions conventions; algebraic representation conventions and transport proof; Thm 6.3 R' unused/triviality caveat. |
| §24 Chapter 7 applications | CONFIRMED | Conventions for molecular, forbidden sets, CSP/database, image `ℚ` distances/strict `<α`; Algorithm 10 out of scope; partitioning unspecified. |

---

## 7. Summary of Status of Recent 28 Theorems / Key Target List

All of the specifically listed prover targets are present, kernel-checked, and use only standard axioms:

- **Chapter 3:** `B3.1-thm` (`Chapter3/Basic.lean:5950`) Brooks ✅; `B3.2-thm` (`:8806`) generalised Brooks with exact `χ=Δ+1` exceptions ✅ and `B3.2-thm-disconnected` (`:9222`) ✅; `B3.3-thm` (`:3009`) Sterboul/Défossez bicoloring ✅; `B3.4-thm` (`:1363`) full vertex-orbit decomposition ✅.
- **Chapter 4:** Thm 4.1(3) `:685` ✅; Lemma 4.2 `:868` ✅; Prop 4.1 `:1413` ✅; Thm 4.5 `:2157,:2168` ✅; Thm 4.7 `:1903` ✅; Prop 4.3 all clauses `:3015` ✅; Prop 4.4 `:10396,:10408` ✅; Prop 4.5 conformal `:10428` ✅; Props 4.6/4.7 `:15929,:15959` ✅; Thm 4.8 `:10917` ✅ (totally balanced, E1); Prop 4.8 `:3366` ✅; Thm 4.9 `:6147` ✅; Thm 4.10 `:9288` ✅; Thm 4.11 `:7208` ✅; Prop 4.9 `:6546` ✅; Cor 4.2 `:6584` ✅; Thm 4.12 (a⇔b `:14222`, a⇔d `:14248`, a⇔e `:14265`) ✅; Thm 4.13 (a⇔b `:10499`, a⇔c `:15402`) ✅; co-arboreal `:10516` ✅; Prop 4.11 `:14588` ✅; Cor 4.3 `:14615` ✅; Prop 4.12 `:14732` ✅; `IsAlphaAcyclic` repaired ✅; `HasIncidencePlanarEmbedding` repaired and non-vacuous ✅.
- **Chapter 5:** Prop 5.2 touching-cover `:267` ✅ (E21 refuted printed map); Lemma 5.1 `:883,:917` ✅; Lemma 5.2 `:1500` ✅; Prop 5.3 `:1788` ✅ (E24); Prop 5.5 `:1520` ✅.
- **Chapter 6:** Lemma 6.1 true directions `:1221,:1270` ✅ (E18 both failures refuted); Thm 6.1 `:1611` ✅; Lemma 6.2 `:1941` ✅; Prop 6.3 `:1106` ✅; Prop 6.4 `:1818` ✅ (E16); Lemma 6.3 `:945` ✅; Prop 6.5 `:1071` ✅; Cor 6.1 refuted ✅ (E9); Thm 6.3 `:863` ✅ literal statement but ignores `R'` (caveat).

**Final disposition:** The kernel-level formalization is sound and substantial; build, imports, anti-cheat, and axiom checks all pass. At HEAD the verdict is **PASS**: the major statement-fidelity defects (Theorem 3.4, Proposition 5.2), the previously missing numbered items, the `θ`-form of perfectness and both strengthenings (strict Jaccard PD, shortest-walk → path) are fixed/proved, and what remains is the documented out-of-scope set (executable algorithms/complexity, planar face/Euler statements lacking a Mathlib API) and the Theorem 6.3 near-triviality caveat.
