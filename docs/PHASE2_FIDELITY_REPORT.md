# Phase 2 fidelity and strengthening report (2026-12-20)

Scope: mathematical fidelity/strengthening pass over the Lean 4 formalisation
of Bretto's *Hypergraph Theory* (Chapters 1–7). The LaTeX transcription was
treated as trusted ground truth; no PDF/LaTeX re-check was performed.

## Completed in this pass

- **Core / Chapter 1**
  - Steiner-system quantifier fixed to vertex subsets; Fano example updated.
  - Proposition 1.1 generalised to arbitrary `F`/`F'` with `i ∈ F {i}`.
  - Theorem 1.1 PSD proof kept with `corrected` fidelity (book Schur-product
    proof invalid; strict PD needs injectivity and is not yet formalised).
  - Proposition 1.2 explicit similarity-tensor corollary added
    (`edgeSimilarity_tensor_isKernel`, `B1.2-cor`).
  - Proposition 1.4 hypothesis audit retained (`B1.4-prop`).
- **Chapter 2**
  - Degree/dual-rank identities with loop-free hypotheses (`B1.2-degree-dual`).
  - Exact dual-linearity characterisation (`B2.3-prop-exact`).
  - Clique/2-section/dual characterisations (`B2.7-cliques`).
  - Deduplicated neighborhood hypergraph and repeat-freeness
    (`B2.1.2-neighborhood-dedup`).
- **Chapter 3**
  - Lemma 3.3 combined chain `Δ ≤ Δ₀ ≤ q` (`B3.3-lemma-full`).
  - Theorem 3.2 strengthened with exact `χ = Δ + 1` in exceptional branches
    (connected form `B3.2-thm`) and proved in the book's componentwise
    disconnected form (`B3.2-thm-disconnected`).
  - Theorem 3.4 proved in full via `Aut(H)` vertex-orbit partition and trace
    hypergraphs (both edge- and vertex-transitive pieces, rank sum); trivial
    one-part corollary retained. Book proof gaps documented as ERRATA E23.
- **Chapter 4**
  - Total-unimodularity closure under transpose/submatrix/dual/induced/
    contained/partial operations (Lemma 4.2, `B4.2-lemma`).
  - Endpoint graph + Mantel bound for interval hypergraphs (`B4.1-thm3`).
  - Proposition 4.3 all three clauses in balanced and totally balanced forms.
  - Remark 4.1 (`IsTotallyBalanced.isBalanced`).
  - Propositions 4.6 and 4.7 (`B4.6-prop`, `B4.7-prop`).
  - Graham-reduction witness `alphaAcyclic3Cycle`.
- **Chapter 5**
  - Set-valued `RE` view and repeat-freeness.
  - Proposition 5.2 under the actual touching cover (`B5.2-prop`), with printed
    `V(W_b)` proof-map counterexample (`raoCounterH`,
    `raoCounterMap_not_morphism`) and ERRATA E21; star-cover corollary kept.
  - Algorithm 6 greedy cover, Lemma 5.1(i)/(ii) in set semantics, E15
    corrected to `≥ 2` with `pathTwoEdge` witness.
  - Algorithm 9 tier cover from a 2-colouring of a spanning tree of `L(H)`;
    Lemma 5.2 both directions and existence (`B5.2.2-lemma`).
  - Proposition 5.3 iterated reduction termination/connectedness in corrected
    form (`B5.3-prop`, ERRATA E24).
  - Proposition 5.5 induced-subhypergraph partition pullback (`B5.5-prop`).
- **Chapter 6**
  - Remark 6.1 witnesses: Eulerian-but-unbalanced `unbalancedEulerDir`;
    balanced-and-connected-but-not-Eulerian `balancedNotEulerDir`.
  - Theorem 6.3 representation-isomorphism invariants (injectivity,
    surjectivity, bijectivity of representation maps) and counterexample
    `repId_not_iso_repZero` refuting the printed WLOG step (ERRATA E22);
    literal existential theorem still proved by transport.
- **Core**
  - `IsSubhypergraph` reflexivity, transitivity, partial/contained-edge
    closure.
  - `PathData.toWalkIn` (path-to-walk direction). The converse shortest-walk
    construction remains documented as deferred.
- **Documentation and verification**
  - `docs/ERRATA.md`: added E21–E24 and E14 disconnected witness note; E15
    linked to Lean witness.
  - `docs/GAPS.md`: refreshed §§6, 7, 10, 11, 13, 16–24 status.
  - `docs/TAGS.md`: regenerated (137 tags, 123 proved, 14 defined, 0 stated/
    deferred/out-of-scope; all tag IDs unique).
  - `blueprint/src/ch3.tex`, `ch4.tex`, `ch5.tex`, `ch6.tex`: updated to
    current theorem names and status.
  - `scripts/source_check.py` added; `scripts/check.sh` hardened to scan all
    Bretto sources (comments/strings stripped) for forbidden constructs,
    verify all files imported, restrict imports to Bretto/Mathlib/Lean, and
    reject PaperLib/TauCeti/Stacks references in `lakefile.toml`.
  - `scripts/axiom_check.py` hardened to enumerate all `Bretto.*` declarations
    (no `Statements` skip), reject custom `axiom` declarations, and require
    every collected axiom in `{propext, Classical.choice, Quot.sound}`.

## Final gates (all passed)

- `lake build` — exit 0, 18,306 jobs.
- `./scripts/check.sh` — exit 0.
- `lake exe bretto-report` — exit 0, 137 tags.
- Independent full axiom audit — 4,067 declarations; all depend only on
  `{propext, Classical.choice, Quot.sound}` (no `sorryAx`, no
  `Lean.ofReduceBool`, no custom axioms).

## Remaining documented gaps (not claimed proved)

- Planar face/Euler statements §4.6 (no face API in pinned Mathlib; E14
  connectedness correction recorded).
- Executable Algorithms 1–10 / complexity claims (including Prop 5.1's
  `O(m²)` claim).

## Follow-up pass

Closed after this report:

- **`WalkIn ↔ PathData`**: `exists_pathData_of_walkIn`,
  `exists_pathData_of_walkIn_min`, `exists_pathData_iff_exists_walkIn`
  (`B1.2-walk-path`, `-min`, `-iff`, `Bretto/Core.lean`). Since `WalkIn` is a
  proposition, the extraction goes through a classically chosen type-valued
  copy `EWalkIn`.
- **Strict positive definiteness of the Jaccard similarity matrix**:
  `similarityMatrix_posDef` (`B1.1-thm-pd`) for injective `f` with nonempty
  values, plus `similarityMatrix_posSemidef_of_injective` recovering the PSD
  form. Proof: integral representation, continuity/nonnegativity, and a
  minimal-size row argument at `s → ∞`.
- **`θ`-form of perfectness (Remark 4.2)**: `cliqueCoverNumber` (the book's
  minimum `k` for a partition into `k` disjoint cliques) with
  `chromaticNumber_complementGraph_eq_cliqueCoverNumber`,
  `pg_cliqueNumber_complementGraph_eq_stabilityNumber`, and
  `isPerfectGraph_iff_forall_induced_cliqueCoverNumber_eq_stabilityNumber`
  (`B4.9-thm-theta`).
- **§4.6 faces (combinatorial scope, agreed with the author)**: new file
  `Bretto/Chapter4/Faces.lean` with a rotation-system (hypermap) core:
  `Hypermap` (cyclic orders at vertices and hyperedges), `orbitCount`,
  `facePerm`, `faceCount`, `eulerChar`, `IsSphereEmbedding` (`χ = 2c`) and
  `planeFaceCount`. Proposition 4.13 is proved in the E14-corrected form
  `n - ∑(|e_i| - 1) + f = 1 + c` (`B4.13-prop`), its star form
  (`B4.13-prop-star`), and the book's connected `= 2` shape
  (`B4.13-prop-connected`). The general form takes the component-covering
  count `c ≤ f` explicitly; the connected case derives it from a dart.
  This is a combinatorial surrogate: no rotation system is extracted from the
  curve embedding `HasIncidencePlanarEmbedding`, and Theorem 4.14(i)⇔(ii) is
  not formalised.

Gates after the follow-up pass: `lake build` green (18,308 jobs);
`./scripts/check.sh` green (28 Bretto files, source scan clean, axiom audit
clean over 4,240 declarations); `lake exe bretto-report` wrote 145 tags
(131 proved, 14 defined).
