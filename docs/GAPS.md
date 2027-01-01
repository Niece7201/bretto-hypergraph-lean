# Gaps, ambiguities, and conventions

Each item below was re-checked against the verified local PDF (printed book
pages). Status tags: **resolved** (convention implemented and tested),
**decided** (setup planned, code deferred), **deferred** (future phase),
**open gap** (not formalised; see §21). Several entries retain their original
"deferred/stated" wording followed by dated **Update** notes; the current
proved status is always in the generated `docs/TAGS.md` and the summary in
`docs/STATUS.md`. The one substantive open mathematical gap left is the
topological face theory of §4.6 in §21 below.

1. **Loop degree and repeated loops (p. 2) — resolved.** Bretto counts star
   indices, “excepted for a loop `{x}` where the degree `d(x) = 2`,” without
   addressing repeated loops. Analysis: the graph-theoretic handshaking
   convention (a loop contributes 2) applied per index is the reading
   consistent with the indexed-family representation. **Convention:**
   `degree x = |star x| + |loopIndices x|`, i.e. each loop index contributes
   an extra 1 on top of its star count, total 2 per loop; two copies of `{x}`
   give degree 4. Implemented and tested (`repeatedLoopHypergraph`).

2. **Induced subhypergraph edge family (p. 2) — resolved.** The text writes
   `E′` as a set, then says it “can be represented a multi-set,” and that the
   empty set may be added. Analysis: the indexed reading (retain original
   indices whose trace is nonempty and either from a loop or of size ≥ 2) is
   the only one preserving multiplicity per §1.1; adding `∅` would violate
   the no-empty-edge standing assumption, so it is rejected as a default.
   Implemented as `inducedIndices`/`induced`.

3. **“Simple hypergraph” terminology (p. 3) — resolved.** Bretto's
   `IsSimpleHypergraph` is the antichain condition `eᵢ ⊆ eⱼ → i = j`, not the
   common modern no-loops/no-repeats predicate. Analysis of later uses
   (§1.3.3 transitivity, §4.4 articulation/chordal, §4.5 α-acyclicity, §4.6
   planarity, and Graham rule GR2 deleting contained edges) found them all
   consistent with the antichain reading; no conflicting usage found. **Setup:**
   keep Bretto's name with a docstring warning; if a standard-sense predicate
   is ever needed it gets a different name.

4. **Rank and co-rank on an empty index set (p. 3) — resolved.** Max/min over
   `I` are undefined for `I = ∅`, yet the trivial hypergraph (p. 1) has
   `E = ∅`. Options considered: defaulting to `0` (rejected — it would make
   the trivial hypergraph spuriously `0`-uniform) versus `Option ℕ`.
   **Convention:** `rank`/`coRank` return `Option ℕ`, `none` on empty `I`;
   `IsKUniform k` requires both to be `some k`.

5. **Standing assumptions versus empty/trivial hypergraphs (p. 1) —
   setup in place, audit ongoing.** The grey-box assumptions (nonempty
   vertices, nonempty edge family, no empty hyperedge) are predicates, not
   structure fields, so empty/trivial hypergraphs remain representable.
   Analysis: later text relies on the assumptions silently in places — the
   dual is stated for hypergraphs without isolated vertices (pp. 6–7), the
   hereditary closure for hypergraphs without repeated edges (p. 6), paths
   for hypergraphs without isolated vertices (p. 4). **Setup rule:** every
   future definition/lemma must state the assumptions it needs as explicit
   hypotheses; the per-chapter audit is deferred to each chapter's phase.

6. **Dual identification and `Δ(H) = r(H*)` (pp. 6–7) — implemented, one
   residual discrepancy.** Identifying `V*` with the support `E` forgets
   indices/multiplicity. **Convention:** the dual's vertex type is the edge
   index type `ι` (implemented as `dual`), so `(H*)*` retains the original
   data. Residual issue found by analysis: Bretto's `Δ(H) = r(H*)` (p. 7)
   conflicts with the loop-exception degree — for a single loop `{x}`,
   `Δ = 2` but the dual rank is `1` (star cardinality). **Resolved:**
   `maxStarCard_eq_dual_rank_getD` proves the star-cardinality identity
   unconditionally (`B1.2-degree-dual`), and the loop-free form for
   `maxDegree` is proved in `Chapter2/Helly.lean`; the single-loop
   counterexample is recorded in `Chapter1/Examples.lean` (ERRATA E4).
   The dual is defined for all `H` in our code, while Bretto assumes no
   isolated vertices (else dual edges can be empty).

7. **Two morphism conventions (p. 18 vs p. 84) — §1.3.3 side implemented.**
   §1.3.3 requires `f(e)` to *be* an edge (for hypergraphs without repeated
   edges); Ch. 5 requires `f(e)` to be *contained in* an edge (for simple
   hypergraphs) and explicitly flags the difference. **Setup rule:** two
   distinct names, never unify. Implemented: `IsEdgeMorphism` (§1.3.3) with
   identity/composition lemmas (the book's category remark is recorded, not
   formalised as a `CategoryTheory` instance). The Ch. 5 contained version is
   `IsContainedMorphism` in `Chapter5/Basic.lean`, kept distinct; every
   §1.3.3 morphism is a contained morphism
   (`IsEdgeMorphism.isContainedMorphism`).

8. **Infinite distance and diameter (p. 5) — resolved.** Bretto uses `∞`
   with no Lean-ready convention. **Setup:** distance takes values in `ℕ∞`
   via minimum walk length (`⊤` when unreachable); diameter is the `Finset`
   supremum in `ℕ∞`, hence `∞` for disconnected hypergraphs with ≥ 2
   vertices in different components and `0` for empty vertex sets (sup over
   `∅`; book silent, recorded here).

9. **Generalised hypergraphs (§1.4, p. 20) — implemented separately (see §14).**
   Allowing hyperedges to contain hyperedges is not a conservative extension
   of the §1.1 structure, so `GenHypergraph` and `incidenceGenMatrix` live in
   `Bretto/Core.lean` as a separate representation rather than retrofitting
   `MultiHypergraph`.

10. **Paths versus walks, and the length-0 path (pp. 4–5) — both setups in
    place, equivalence deferred.** Bretto's path requires distinct vertices
    (except possibly first = last) and distinct edges. Analysis: connectivity,
    distance, and components depend only on existence and minimum length, and
    a shortest walk is automatically repeat-free, so the walk-based notions
    (`WalkIn`, `dist`, `IsConnected`, components) agree with the book's.
    Nevertheless `PathData` encodes Bretto's path faithfully, including
    distinctness; it also allows the degenerate length-0 path (`x = y`) for
    reflexivity — the book folds this into the relation `R` separately
    (p. 5). A cycle is a positive-length closed path (`IsCyclePath`).
    **Update:** both directions are now proved in `Core.lean`:
    `PathData.toWalkIn` (a path yields a walk of the same length) and the
    converse extraction `exists_pathData_of_walkIn` (any walk of length `n`
    shortens to a path of length `≤ n`) together with the shortest-walk form
    `exists_pathData_of_walkIn_min` (a walk with no shorter walk is already a
    repeat-free `PathData` of the same length) and the bridge
    `exists_pathData_iff_exists_walkIn`.

11. **Kernel and metric theorems (§§1.3.2.1–1.3.2.2) — proved.**
    Definitions (`similarity`, `edgeSimilarity`, `touchingSets`,
    `similarityMatrix`, `IsKernel`, `similarityMetric`) and Proposition 1.1
    are formalised, as is the identity `s̃ = |△|/|∪|` of Proposition 1.3.
    - *Theorem 1.1* (`similarityMatrix_posSemidef`): the book's proof applies
      the Schur product theorem for symmetric positive-definite matrices to
      the non-symmetric matrices `A`, `B` it constructs — invalid as written
      (ERRATA E5). Mathlib v4.36.0 *does* have Schur/Kronecker PSD
      preservation (`Matrix.PosSemidef.hadamard` et al.), correcting the
      earlier gap note. The Jaccard kernel is proved PSD by the integral
      representation `|A∩B|/|A∪B| = ∫₀^∞ Σ_{u∈A∩B} Π_v k_s(v,A,B) ds` with
      per-element PSD factors `k_s = r + (1-r)(1-1_A v)(1-1_B v)`,
      `r = e^{-s}`. Strict positive-definiteness is false without
      injectivity/nonemptiness of `f` (duplicate-value counterexample in
      `Chapter1/Examples.lean`), so Theorem 1.1 is formalised in the
      positive-semidefinite (kernel) sense.
    - *Corollary 1.1* (`edgeSimilarity_isKernel`) is the same proof.
      *Proposition 1.2* (`IsKernel.tensor`): tensor product of kernels via
      Gram matrices and `Matrix.PosSemidef.hadamard`.
    - *Proposition 1.3* (`similarityMetric_isMetric`): `1 − Jaccard` is a
      metric for injective `f` with nonempty values. The book's proof does
      not justify the normalized triangle step (ERRATA E6); formal proof by
      Venn-region expansion (the cross-multiplied difference is a
      61-monomial polynomial with nonnegative coefficients). Nonempty values
      are explicit: at `f i = f j = ∅` the Lean value is `1 - 0/0 = 1` on the
      diagonal (counterexample in `Chapter1/Examples.lean`).
    - The p. 8 submatrix remark is proved as `incidenceMatrix_submatrix`
      for subtype enumerations (`incidenceMatrixOfEnumeration`); the
      pre-existing `incidenceMatrix` enumerates the ambient type and cannot
      express proper induced subhypergraphs.
    - **Update (2026-12-20):** Proposition 1.2's explicit tensor corollary
      for two similarity kernels is now proved as
      `edgeSimilarity_tensor_isKernel` (`B1.2-cor`). Strict positive
      definiteness of the Jaccard matrix under injectivity and nonempty
      values is now also formalised: `similarityMatrix_posDef`
      (`B1.1-thm-pd`, via the same integral representation plus a
      minimal-edge row argument), with
      `similarityMatrix_posSemidef_of_injective` recovering the PSD form.

12. **Entropy spectral facts (§1.3.1) — proved.** The definition
    (`hypergraphEntropy` via Hermitian eigenvalues of the normalized
    Laplacian) is formalised, and the book's claims `0 ≤ λᵢ ≤ 1`,
    `∑ λᵢ = 1` (p. 9, from Eq. 1.1 and positive semidefiniteness of `L(H)`)
    are proved in `normalizedLaplacian_eigenvalues_bounds`, under the
    explicit positive-total-degree hypothesis (at total degree `0` the
    scalar is `0⁻¹ = 0` and the sum is `0`; counterexample in
    `Chapter1/Examples.lean`).
    Audit against PaperLib's `Hypergraph/Laplacian/Basic.lean` (2026-12-13):
    **conventions do not match.** PaperLib's `lapMatrix` is Banerjee's
    normalized-weight Laplacian (diagonal = incident edges of size ≥ 2,
    off-diagonal weight `(|e|−1)⁻¹` per common edge), whereas Bretto's
    `L(H) = D − A(H)` is the ordinary Laplacian of the weighted graph with
    adjacency entries counting common hyperedges, and `ℒ(H)` merely rescales
    it by `(∑ D(x))⁻¹`. Nothing is adapted; the spectral bounds are to be
    proved natively for Bretto's matrix (trace = total weighted degree gives
    `∑ λᵢ = 1` under a positive-total-degree hypothesis — without it the
    scalar is `0⁻¹ = 0` in Lean and `∑ λᵢ = 0`, so the printed claim needs
    that side condition explicitly), via the pair-weight quadratic identity
    `xᵀLx = Σ_{a<b} a_{ab}(x_a − x_b)² ≥ 0`.

13. **Propositions 2.1–2.3 and Lemma 2.1 (§2.1) — side conditions found.**
    - *Prop. 2.2* (p. 27) as printed uses the §1.1 loop-exception degree and
      is then false (single loop `{x}`: `∑d = 2 ≠ 1 = ∑|e|`). Its
      incidence-graph proof proves the star-cardinality form, formalised as
      `sum_star_card_eq_sum_edge_card`.
    - *Prop. 2.3* (p. 28): the dual of a linear hypergraph need not be linear
      in Bretto's sense — dual simplicity fails for true twins (e.g. the
      single edge `{0,1}`: both stars equal `{e₀}`, tested). The
      intersection bound `|Xᵢ ∩ Xⱼ| ≤ 1` does transfer; formalised as
      `dual_star_inter_card_le_one`. The printed proof only addresses the
      intersection part.
    - *Lemma 2.1* (p. 24) needs side conditions in our generality: an empty
      hyperedge disconnects the line graph but not `H`; an isolated vertex
      disconnects `H` but not necessarily the line graph. Formalised as
      `isConnected_lineGraph_iff` under no-empty-edge + no-isolated-vertex.
    - *Prop. 2.1* (every nontrivial graph is a line graph of a linear
      hypergraph): **proved** (`graphLinePreimage_isLinear`), with a
      dummy-point modification of the book's star construction that removes
      the one-edge/isolated-vertex exceptions (fidelity `convention`);
      stated at the adjacency level since the ambient types differ.
    - Neighborhood hypergraph (p. 28): both versions are now defined — the
      indexed `neighborhoodHypergraph` and the deduplicated
      `neighborhoodSetHypergraph`, which is proved to have no repeated
      hyperedge (`neighborhoodSetHypergraph_hasNoRepeatedHyperedge`,
      `B2.1.2-neighborhood-dedup`). Proposition 2.3's dual-linear
      characterisation is also proved in exact form (`isLinear_dual_iff`,
      `B2.3-prop-exact`).

14. **Generalised hypergraphs (§1.4, p. 20) — implemented minimally.**
    Bretto only excludes a hyperedge containing *itself*; longer containment
    cycles (`e₁ ∋ e₂ ∋ e₁`) are not excluded by the text and remain
    representable in `GenHypergraph`. Whether acyclicity was intended is
    unstated. No theory beyond the incidence matrix is developed in the book
    here, so none is formalised.

15. **Strong Helly characterisation (§2.2.2) — proved.** Definitions
    (`IsHelly`, `HasStrongHellyProperty`, `intersectingNumber`) are in place,
    and Theorem 2.1 (`hasStrongHellyProperty_iff_triple`) and Gilmore's
    Corollary 2.1 (`isHelly_iff_gilmore`, with an explicit
    `verts.Nonempty` hypothesis backed by an empty-hypergraph counterexample
    in `Chapter2/Examples.lean`) are proved by induction on intersecting
    families. Algorithms 2–3 (pp. 31–32, executable algorithms) remain stubs
    by policy. The Fig. 2.9 example (Helly but not strong Helly) is
    figure-only in the source.

16. **Chapter 2 theorems (§§2.3, 2.6) — proved (heading retained for continuity).** Proposition 2.4 (subtree
    ⇒ Helly) needs the tree median argument (unique paths in a tree);
    Proposition 2.5 / Theorem 2.2 / Corollary 2.2 need a notion of chordal
    graph (not yet formalised — Bretto's is cycle-and-chord based, cf. the
    §2.1.1 remark); Proposition 2.8 (subtree ⇒ König) is an induction on
    tree leaves not yet carried out. Definitions for subtree/dual-subtree
    hypergraphs and the König properties are in place, as are Lemma 2.2,
    Propositions 2.6–2.7, and Theorem 2.3. Theorem 2.2 is stated in
    `Chapter4/Statements.lean` (where chordality is defined) with a
    nonempty-edge hypothesis — a single empty edge refutes the
    unrestricted form (audit, improvement_plan §2.2).
    **Update:** Proposition 2.4 is now proved (tree-median lemma in
    `Chapter2/Helly.lean`). For Proposition 2.8, the incidence-graph
    König–Egerváry bridge (TauCeti capacitated matching / PaperLib
    `KonigMatching`, assessed 2026-12-13) does **not** subsume the proof:
    a maximum matching in the incidence bipartite graph is a system of
    distinct representatives (transversal-matroid number), not the
    hypergraph matching number `ν` (pairwise disjoint edges) — e.g. the
    Fano plane has incidence matching number 7 but `ν = 1`, `τ = 3`.
    The leaf induction on the host tree (with the two cases: a `{x}`
    hyperedge at the leaf vs. all leaf edges through its neighbour) is
    therefore the route taken; the incidence bridge is not needed.
    **Update (2026-12-14):** Proposition 2.5 and Theorem 2.2 are now
    proved in `Chapter2/Helly.lean` (chordality and the adapted Dirac
    simplicial-vertex theorem were moved there from Chapter 4 so Chapter 2
    stays self-contained). Theorem 2.2's reverse direction deletes a
    dominated vertex (reattached as a leaf of the host tree), with a
    singleton-edge deletion case. Corollary 2.2 (dual subtree iff conformal +
    chordal 2-section, via Prop. 2.6/2.7 applied to the dual) is also proved
    in `Chapter2/Transversal.lean`.
    **Update:** Proposition 2.8 is also **proved**
    (`IsSubtreeHypergraph.hasKonigProperty` in `Chapter2/Transversal.lean`).

17. **Chapter 3 coloring conventions (pp. 43–53) — decided.** Bretto assumes the
    chapter's hypergraphs are loop-free and without isolated vertex; the
    definitions do not, and results carry explicit hypotheses. **Conventions:**
    - A `k`-coloring is a color map `V → Fin k` (at most `k` colors), not a
      literal `k`-tuple of parts; the book's partition is the family of fibers.
      `IsKPartition` encodes the book's partition formulation where a result
      genuinely speaks of partitions (e.g. Thm 3.4).
    - `χ(H)` is the least `k` with a coloring, so `χ(H) = 0` exactly when the
      vertex finset is empty; the book's `k ≥ 2` restriction is not imposed on
      the definitions (it is vacuous for empty vertex sets).
    - `Δ(H)` in Chapter 3 is the maximum star cardinality `maxStarCard` (as
      Lemma 3.3 states), not the §1.1 loop-exception `maxDegree`.
    - Lemma 3.2's rank/co-rank hypotheses are stated as `∀ i, |eᵢ| ≤ k`
      (`k ≥ r(H)`) and `∀ i, k ≤ |eᵢ|` (`k ≤ cr(H)`) instead of unwrapping the
      `Option ℕ` rank.
    - `IsCritical`: "proper subhypergraph" is read as a vertex-induced
      subhypergraph on a proper vertex subset, or the partial hypergraph
      obtained by deleting one edge index.
    - A minimal odd cycle of a graph (for `H(Γ)`, Thm 3.7) is minimal with
      respect to its vertex set.
    - Theorem 3.2 as printed is false at `Δ = 1` (E11). It is now proved in
      both the connected form (`B3.2-thm`) and the book's componentwise
      disconnected form (`B3.2-thm-disconnected`), with exact `χ = Δ + 1`
      in every exceptional branch. Theorem 3.4 is now proved in full
      (`B3.4-thm`) via the `Aut(H)` vertex-orbit partition and trace
      hypergraphs; the trivial one-part corollary is retained as
      `B3.4-thm-one-part`. The book's auxiliary-component proof gaps are
      recorded in ERRATA E23. Lemma 3.3's chain `Δ ≤ Δ₀ ≤ q` is listed as
      `B3.3-lemma-full`.

18. **Deferred Chapter 4 theorems (§§4.1–4.3).** Formalised and proved:
    interval parity coloring + stability bound (Thm 4.1(1)(2)), interval ⇒
    Helly (Thm 4.3), Mantel's lemma (Lemma 4.1, graph form), balanced ⇒
    Helly (Prop. 4.5 first part) and strong Helly (Cor. 4.1). Deferred at the
    time (kept for history; all of it is now proved, see the update at the
    end of this item): Thm 4.1(3) — Mantel
    is proved, but the graph `Γ(H)` reduction (edges = endpoint pairs of
    interval hyperedges) is not formalised; Thm 4.4 (interval ⇒ König) is
    now **proved** in `Chapter4/Basic.lean` via Prop. 2.8; Thm 4.5 (unimodular ⇔ hereditary discrepancy
    ≤ 1, via Ghouila-Houri); Thm 4.6/4.7 (Chernoff bound for discrepancy —
    probabilistic formalisation out of scope); Prop. 4.1 (interval ⇒
    unimodular, via Thm 4.5); Prop. 4.3 converses, Prop. 4.4 (dual
    balanced), Prop. 4.5 conformal part, Lemma 4.3/Thm 4.8/Props. 4.6–4.8
    (chordal line graphs not yet formalised). Conventions: interval
    hypergraphs here require `a < b` endpoints (Bretto's *ordered* form,
    p. 57), so loop edges are automatically excluded; `IsUnimodularHypergraph`
    is existential over enumerations (permutation-invariance of total
    unimodularity is not proved).
    **Correction:** Theorem 4.8 and Lemma 4.3 hold only for *totally*
    balanced hypergraphs; the balanced form is false (`C₄` counterexample,
    `docs/ERRATA.md` E1), which also breaks the book's proof of
    Proposition 4.8 (statement retained). Prop. 4.5's conformal part
    additionally needs no isolated vertex: an edgeless one-vertex
    hypergraph is balanced but not conformal (audit counterexample in
    `Chapter4/Examples.lean`).

    **Update (2026-12-20):** the Chapter 4 theory has advanced well beyond
    the list above. Lemma 4.2's transpose/submatrix TU closure and dual/
    induced/contained/partial closure are proved (`B4.2-lemma`); the
    endpoint graph and Mantel bound for interval hypergraphs are proved
    (`B4.1-thm3`); all three clauses of Proposition 4.3 (both balanced and
    totally balanced) are proved; Remark 4.1 (`IsTotallyBalanced.isBalanced`)
    and Propositions 4.6 and 4.7 (`IsTotallyBalanced.forall_subhypergraph_isSubtreeHypergraph`,
    `isTotallyBalanced_iff_forall_partial_isDualSubtreeHypergraph`) are proved.
    Theorems 4.5 and 4.7 are proved in full (Theorem 4.6 is used only through
    the internal finite-sum Chernoff estimate `discrepancy_le`); Proposition
    4.1 is proved. The remaining §4.6 face/Euler statements (Lemma 4.4,
    Theorem 4.14, Proposition 4.13) remain deferred for lack of a face API;
    E14 records that Proposition 4.13 also needs connectedness (RHS `1 + c`).

19. **Normal hypergraphs and perfect graphs (§4.4, pp. 68–70) — decided.**
    - Perfectness is the `χ(Γ') = ω(Γ')` form over the project's
      `induced` subhypergraphs; the clique-partition number `θ(Γ)` of
      Remark 4.2 is now defined (`cliqueCoverNumber`, fibers of a map to
      `Fin k` that are cliques) and the `θ = α` form is proved as
      `B4.9-thm-theta`, via `θ = χ(Γ̄)` and `α = ω(Γ̄)`.
    - The complement graph is built on the subtype `↥Γ.verts` (keeping every
      finset finite); its edges are the pairs `{x, y}` that are not edges of
      `Γ`. Theorem 4.9 (Perfect Graph Theorem, stated for graphs: the
      unrestricted form is refuted by a single triple edge, whose
      complement is the perfect graph `K₃` — §2.2 audit), Theorem 4.10 (normal ⇒
      bicolorable), Theorem 4.11 (normal ⇔ every partial hypergraph König),
      Proposition 4.9 (normal ⇔ Helly + line graph perfect, under a
      `verts.Nonempty` hypothesis — the empty-vertex edgeless hypergraph
      is normal but not Helly), and Corollary 4.2
      (subtree ⇒ normal) are stated in `Bretto/Chapter4/Statements.lean`.
      (Remark 4.2 is now proved in `Chapter4/Basic.lean` — see below.)
    - Proposition 4.9's Helly direction is **proved** (`IsNormalHypergraph.isHelly`),
      by direct counting (`|F| ≤ q(F) = Δ(F) ≤ |F|` for an intersecting
      family `F`) rather than the book's route through Theorem 4.11.
    - Remark 4.2 (both forms) is now **proved**
      (`IsGraph.isPerfectGraph_of_isChordal`,
      `IsGraph.isPerfectGraph_of_isBipartite`). Route chosen for the
      chordal form: route (2) direct Bretto-carrier induction after
      obtaining a simplicial vertex — because the expensive part is
      Dirac's theorem either way, and the Bretto carrier already has
      native `χ`/`ω` with the §17 conventions, whereas route (1)'s
      SimpleGraph bridge would additionally need χ/ω transfer across
      *two* different induced-subgraph notions (finset-induced
      hypergraphs vs. `SimpleGraph.induce` on sets). Dirac's
      minimal-separator and simplicial-vertex theorems are adapted from
      PaperLib's `SimpleGraph/Chordal/{Defs,Elimination}.lean` (commit
      `73c76b4…`, Apache-2.0, attribution in `Chapter4/Basic.lean`) on the
      Mathlib `SimpleGraph` carrier, with Bretto chordality transferred
      through `graphOfHypergraph`; PaperLib's perfection induction is
      *not* adapted (the Bretto induction replaces it). For the bipartite
      form a direct proof suffices (`ω ≤ 2` by pigeonhole on the parts);
      no König–Egerváry bridge was needed, so Batch B's incidence-graph
      bridge is not on the critical path for Remark 4.2.

    **Update (2026-12-20):** the listed §4.4 results are now all proved in
    `Chapter4/Basic.lean` (tags `B4.9-thm`, `B4.10-thm`, `B4.11-thm`,
    `B4.9-prop`, `B4.2-cor`, `B4.2-remark-chordal`,
    `B4.2-remark-bipartite`). Remark 4.2's `θ = α` clique-partition form is
    now proved (`B4.9-thm-theta`, `cliqueCoverNumber` defined above).

20. **Articulation sets, `α`-acyclicity, Graham reduction, decompositions
    (§4.5, pp. 71–78) — decided.** Bretto's own warning applies: the FYP
    GYO/HQA machinery is not imported or conflated (see the cross-chapter
    warning below).
    - *Articulation set:* the connected case ("`H(V∖A)` not connected or
      reduced to the empty hypergraph") and the disconnected generalization
      ("more components than `H`") are unified as: `(V∖A) = ∅` or
      `#components(H(V∖A)) > #components(H)`. The pair `e₁, e₂` need not be
      distinct, as printed.
    - *Reduced* means Bretto-simple (antichain): GR2 deleting contained
      edges, equal edges included, terminates in exactly that condition.
    - *`α`-acyclicity* (articulation sense) quantifies over connected
      **canonical reduced induced subhypergraphs** with at least one edge.
      Bretto treats `E` as a set of subsets; in the indexed carrier
      `induced` retains edge multiplicity, so the definition first forms
      the distinct traces `inducedTraceSet`, keeps the inclusion-maximal
      ones `maximalInducedTraces`, and requires an articulation set of the
      resulting `reducedInduced` hypergraph whenever it is connected and
      its edge family is nonempty (`ERRATA.md` E19; the doubled-triangle
      `alphaAcyclicNonconformal` in `Examples.lean` refuted the naive
      "require the indexed induced hypergraph itself to be reduced"
      reading). An edgeless reduced induced hypergraph has no hyperedge
      pair to articulate it, yet is Graham-reducible, so the nonempty-edge
      exemption is needed for Theorem 4.12(e) to have a chance. Theorem
      4.12/Proposition 4.11/Corollary 4.3 are stated under the book's
      standing assumptions for the section (simple, connected, no
      isolated vertex, no empty edge; "most of hypergraphs are connected",
      p. 71). The `(a⇔d)` statement additionally needs explicit
      `H.verts.Nonempty` (`emptyVertsNoEdges` is α-acyclic vacuously but
      not conformal); `(a⇔b)` already carries it and `(a⇔e)` does not need
      it.
    - *GR1 degree:* the book's "degree at most 1" is read as star
      cardinality `|H(x)| ≤ 1`, **not** the §1.1 loop-exception degree.
      Under the latter, deleting one endpoint of a single edge leaves the
      loop `{x}` of degree `2`, which GR1 can never delete and GR2 cannot
      remove (no second edge) — Theorem 4.12(e) would already fail for a
      single edge. (Verified while formalizing: the guarded
      `singleEdge2` Graham example needs the star reading.)
    - Graham steps stay over the same vertex/index types: GR1 traces edges
      on `verts ∖ {x}`; GR2 replaces the deleted edge by `∅`. Reducibility
      is an inductive predicate (`GrahamReducible`), not an executable
      algorithm, in line with Algorithms 1–5 being stubs.
    - `β`-cycles are defined in simple hypergraphs (p. 73); simplicity is a
      hypothesis of Theorem 4.13, not of `IsBetaAcyclic`. Theorem 4.13(c)'s
      "all its subhypergraphs" is Bretto's contained-edge `subhypergraph`
      (§1.1), **not** the induced trace construction: this corrects the
      earlier induced reading, refuted by audit — for edges `{0,1,3}`,
      `{0,1,2}` (simple, β-acyclic) the induced subhypergraph on `{0,1,2}`
      is not simple, hence not α-acyclic, while every contained-edge
      subhypergraph of a simple hypergraph is simple. Audit F10's
      maximal-contained-edge reading was refuted by `cH` in
      `Bretto/Chapter4/Examples.lean` (`ERRATA.md` E20); the proved
      statement uses the book-faithful all-subhypergraph form
      `∀ J, (H.partialHypergraph J).IsAlphaAcyclic`.
      Theorem 4.12(a⇔b), the `(a⇔d)`/Prop. 4.11/Cor. 4.3 statements carry
      explicit `verts.Nonempty` hypotheses where the empty-vertex edgeless
      hypergraph would be α-acyclic but its dual has no tree, is not
      conformal, or no root of a hypertree decomposition can satisfy the
      singleton-bag condition.
    - Tree-decompositions carry their root (unused by the two axioms, needed
      for hypertree condition (b)); nodes live in `Type u`, the universe of
      `V`. Width uses natural subtraction (empty bags contribute `0`).
      The co-arboreal characterization is stated with nonempty-edge and
      no-isolated-vertex hypotheses (a single empty edge, and the single
      edge `{0,1}` on `{0,1,2}`, are co-arboreal but not conformal;
      audits, improvement_plan §2.2 and F5). Rooted subtrees are walk-defined ("a walk from the root to `s`
      through `t`"), which in a tree is descent. `hypertreeWidth` is an
      `sInf`, hence `0` when no decomposition exists; Corollary 4.3 carries
      the no-isolated/nonempty hypotheses that make a one-node
      decomposition exist.

21. **Planar hypergraphs (§4.6, pp. 78–81) — decided, partially deferred.**
    The pinned Mathlib has no planar-graph, embedding, or face API
    (checked), so Definitions 4.2 (disk regions) and 4.3 (black/white
    faces) are not formalized. Planarity is **defined** by property (iii)
    of Theorem 4.14: a curve embedding of the incidence graph (points for
    vertices and hyperedges; an injective continuous curve on `[0,1]` per
    incidence; distinct curves meeting only at common endpoint points).
    The point space is `↥H.verts ⊕ ι` (not `V ⊕ ι`: vertices outside
    `H.verts` are not in the incidence graph and `V` may be uncountable),
    and the intersection clause carries the distinct-curve guard `q ≠ q'`
    (without it, taking `q = q'` at an interior point would force every
    curve point to be an endpoint, making the predicate unsatisfiable for
    nonempty edge families). Simplicity is not part of the predicate — the
    dual of a simple hypergraph need not be simple (true twins, §13), so
    including it would falsify Proposition 4.12; it remains a hypothesis
    there. Theorem 4.14(i)(ii), Lemma 4.4, and Proposition 4.13 (Euler's
    formula, via face counts) are deferred for lack of a face notion; the
    double-counting identity in Proposition 2.2 is the proved arithmetic
    shadow. ERRATA E14 records that Euler's formula as printed omits
    connectedness (`n - m + f = 1 + c` for `c` components); a disconnected
    two-component planar witness is noted there. Proposition 4.12 (dual planar ⇔ planar) is proved in
    `Bretto/Chapter4/Basic.lean` by the `t ↦ 1 − t` reparametrization
    composed with the bipartition swap.
    **Combinatorial faces (`Bretto/Chapter4/Faces.lean`):** a rotation-system
    (hypermap) model is formalised: cyclic orders `rotV`/`rotE` of the
    incidences at vertices/hyperedges, faces as orbits of the face permutation
    `rotE * rotV`, Euler characteristic `(n + m) - ∑|e_i| + f`, and
    `IsSphereEmbedding` (`χ = 2c`). From it Proposition 4.13 is proved in the
    E14-corrected form `n - ∑(|e_i| - 1) + f = 1 + c` (and its star form), plus
    the book's connected `= 2` shape. The general form carries the explicit
    counting hypothesis `c ≤ f` (`f` covers the components); for connected
    hypergraphs with a dart it is derived. This is a *combinatorial* surrogate
    for the curve-drawing faces: extracting a rotation system from
    `HasIncidencePlanarEmbedding`, and the equivalence Theorem 4.14(i)⇔(ii),
    are not formalised. Lemma 4.4 (`f' = f`) holds by construction, since the
    faces of `H` here *are* the faces of the incidence rotation system.

    **What is missing — open contribution target (2026-12-26).** This is the
    one substantive mathematical gap left in Chapters 1–7. It is recorded here
    so a stronger model or a future contributor can pick it up directly.
    Nothing below is claimed proved:

    1. *Faces of a curve embedding.* Define a face of a
       `HasIncidencePlanarEmbedding` as a connected component of the
       complement of the embedded points and curves in the plane (or supply
       an equivalent black/white-face API). The pinned Mathlib v4.36.0 has
       no planar-embedding, face, or Jordan-curve API (checked), so this
       needs the elementary planar topology to be built or imported.
    2. *Rotation system from the curve embedding.* Prove that a finite
       curve embedding induces cyclic orders of the incidences at each
       vertex point and each hyperedge point, i.e. a `Hypermap`
       (`Bretto/Chapter4/Faces.lean`), and that the orbits of the face
       permutation `rotE * rotV` are in bijection with the faces of step 1.
       This is the bridge from `HasIncidencePlanarEmbedding` to the
       combinatorial `Hypermap`/`IsSphereEmbedding` API.
    3. *Equivalence of the definitions.* Prove Theorem 4.14(i)⇔(ii) (the
       disk-region Definition 4.2, the black/white-face Definition 4.3, and
       the curve-embedding property (iii) used as the current definition),
       and Lemma 4.4 for the curve-embedding faces.
    4. *Topological Euler formula.* Instantiate `B4.13-prop` with the
       rotation system of step 2 so that Proposition 4.13 (E14-corrected:
       `n - m + f = 1 + c`) is proved for the faces of
       `HasIncidencePlanarEmbedding`, removing the explicit `c ≤ f`
       counting hypothesis from the combinatorial version.

    **Update (2026-12-31):** `Bretto/Chapter4/Faces.lean` now proves the
    non-tautological **combinatorial Euler–Poincaré inequality and integer
    genus identity** for arbitrary permutation pairs `(σ, α)` on a finite dart
    set (Jacques 1968; Cori 1975; Walsh 1975):
    `Hypermap.dartEulerChar_le` (`B4.13-hypermap-euler-ineq`, `χ_dart ≤ 2c`)
    and `Hypermap.dartEulerChar_eq_two_sub_two_genus` (`B4.13-hypermap-genus`,
    `χ_dart = 2c - 2g`), together with combinatorial hypermap duality
    `Hypermap.dual` and face-count invariance `Hypermap.dual_faceCount`
    (`B4.12-hypermap-dual-faces`). `HasIncidencePlanarEmbedding` also now
    carries the interior-point guard `∀ t ∈ Set.Ioo 0 1, ∀ p, curve q t ≠ pt p`
    forbidding curves from passing through isolated vertices or empty edges.
    Extracting a rotation system from `HasIncidencePlanarEmbedding` and proving
    Theorem 4.14(i)⇔(ii) remain open.

    Until then the public claim is: planarity is defined by property (iii)
    of Theorem 4.14; Proposition 4.12 is proved for that definition; and
    Proposition 4.13 is proved for the combinatorial rotation-system
    surrogate, not for topological faces.

    *Hints for step 1–2 (reference-only material already on disk, 2026-12-26).*
    The gitignored `research/library/` checkouts (not Lake dependencies; do
    not import them directly into `Bretto` without a dependency review, and
    note their pins may differ from this repo's Mathlib) contain relevant
    code to inspect: PaperLib
    `Combinatorics/RibbonGraph/{Hypermap,PlaneMap,RotationMap,CleanMap,
    DegreeFormula}.lean`, `Combinatorics/PlanarIncidence/{CurveIncidence,
    StraightLineRotation,PolygonalWinding,StraightLineEuler}.lean` and
    `Geometry/PlanarCurve`; TauCeti `Combinatorics/CombinatorialMap/Basic.lean`
    and `Combinatorics/RibbonGraph`. PaperLib/TauCeti are Apache-2.0;
    attributions and licence delivery are required if any code is adopted
    (see `docs/DESIGN.md`, "DeepMind Formal Papers / PaperLib survey").

22. **Reduction algorithms (§5.2, pp. 84–94) — audited.** Algorithms 6–9
    are stubs (executable algorithms out of scope, as Algorithms 1–5); the
    mathematical objects are formalized parameterized by the selected
    family `B` instead of by the algorithm's specific choices.
    - *Glyph audit (E7 retired):* the earlier claim that Algorithm 6 prints
      `∩ = ∅` (and `while E = ∅`) was an OCR/text-layer artifact; 600 dpi
      crops during the LaTeX transcription (`page-095.tex:15-18`,
      `page-097.tex:25,28,32,72`, `page-100.tex:13-15`) confirm the printed
      book has `≠ ∅` and `while E ≠ ∅` throughout.
    - *Set vs. indexed `RE`:* Proposition 5.1's "without repeated
      hyperedge" and Lemma 5.1's cardinalities use the book's set-valued
      `RE`, which deduplicates equal `A_b`. The indexed `RH` keeps
      multiplicity (path example: three copies of the whole vertex set),
      so those claims are deferred pending a set-cardinality audit.
      Proposition 5.1's neighborhood content is proved for every `B`
      (`reductionHypergraph_edge_eq_insert_neighborSet`).
    - *Proposition 5.2's cover:* as printed, `f` is defined from the sets
      `V(W_b)` (unions of edges in `W_b`), and the proof then asserts
      `eᵢ ∈ W_{f(v)}` for `v ∈ eᵢ` — which does not follow. The proof works
      with the star-cover form (every vertex lies in the selected edge
      `e_b` itself), which is the hypothesis of
      `exists_isContainedMorphism_reductionHypergraph`. The Step 2
      touching-cover property is kept separately as `IsTouchingCover`.
    - *Standing assumptions* (p. 83) gloss "simple" as "without repeated
      hyperedge", conflicting with Bretto's §1.2 antichain sense (§3);
      Chapter 5 results carry explicit hypotheses instead.
    - *HR-MST* (Algorithm 9) needs a spanning tree of `L(H)` as a
      `SimpleGraph` and eccentricity tiers in it; the project has no
      `SimpleGraph`↔line-graph bridge, so Lemma 5.2/Proposition 5.3 are
      deferred (`Chapter5/Statements.lean`). `eccentricity` is defined for
      the project's graph hypergraphs.
    - *Bridge-cost assessment (2026-12-13, Batch D):* PaperLib's
      `Graph/Kruskal.lean` (Kruskal on the TauCeti multigraph carrier
      `Graph α β` via cycle matroids) does not buy the missing lemma:
      Lemma 5.2's connectivity preservation needs only *some* spanning
      tree of `L(H)` plus the eccentricity-tier selection, not MST
      optimality, and Algorithm 9's tier selection itself is only
      sketched in the book. If revisited, the cheap bridge is
      `graphOfHypergraph L(H)` (now available from the Remark 4.2 work)
      plus Mathlib spanning-tree existence for connected simple graphs;
      the remaining cost is formalising the tier selection and branch
      argument natively. Deferred with Lemma 5.2/Proposition 5.3.

    **Update (2026-12-20):** most of §5.2 is now proved. Proposition 5.1's
    set-valued deduplication and neighborhood form are proved
    (`reductionSetHypergraph_hasNoRepeatedHyperedge`,
    `reductionSetHypergraph_edge_eq_insert_neighborSet`); Proposition 5.2 is
    proved under the actual touching-cover hypothesis (`B5.2-prop`; the
    printed `V(W_b)` proof-map counterexample is ERRATA E21, and the
    star-cover case remains as `B5.2-prop-star`); Lemma 5.1(i)/(ii) are
    proved with Algorithm 6's greedy cover in set semantics (`B5.2.1-lemma-i/ii`,
    E15 corrected to `≥ 2` with witness `pathTwoEdge`); Lemma 5.2 is proved
    for a parameterised Algorithm 9 tier cover (`B5.2.2-lemma` and forward/
    backward directions); Proposition 5.3 is proved in corrected
    connectedness form by induction on the strictly decreasing index
    cardinality (`B5.3-prop`, ERRATA E24); Proposition 5.5 is proved for
    induced-subhypergraph partitions (`B5.5-prop`); Remark 5.1 is proved
    (`B5.1-remark`). Algorithms 6–9 remain non-executable stubs by policy.
    The concrete tier cover `alg9Cover` is built from a 2-colouring of a
    spanning tree of `L(H)` and proved to be an `IsAlg9TierCover` with
    strictly smaller cardinality when `H` has at least two edges.

23. **Dirhypergraphs (§6.1–6.4, pp. 95–110) — decided, audited.**
    - *Representation:* a separate `DirHypergraph` structure with indexed
      tail/head families over one index type (§1.4/GenHypergraph precedent).
      The shared index is the book's limb-stored hyperarc number (p. 95);
      a pair of independent undirected hypergraphs would lose which limbs
      belong together. Standing assumptions (nonempty disjoint limbs;
      simple without isolated vertex) are predicates: Proposition 6.3's
      construction and §6.3 contraction create empty/intersecting limbs.
    - *Simplicity (p. 96):* as printed, the quantification ranges over all
      hyperarcs `e_i, e_j, e, a`, including `e = a`; then bullet 2 forces
      every head empty whenever a tail is nonempty, so no dirhypergraph
      satisfies the standing assumptions and simplicity simultaneously.
      **Convention:** bullets 2–3 range over distinct indices (bullet 1,
      the antichain condition, is as printed). The third bullet is the
      contrapositive of the second over all pairs and adds nothing.
      Bretto's "symmetric ⇒ not simple" (p. 98) is consistent under this
      reading via bullet 1 (a reverse pair has equal underlying sets).
    - *Paths:* `DirPathData` mirrors `PathData` with no distinctness built
      in; simple/semi-elementary/elementary are separate predicates, the
      elementary conditions copied verbatim (final vertex `v_{t+1}`
      unconstrained, as printed). A semi-elementary hypercycle is
      impossible as printed (`v_1 = v_{t+1}`). Length 0 is allowed for
      reflexivity, as in §1.2. The path-level "hypercycle free" notion
      (no contained cycle subpath) is not formalised (no subpath slicing);
      Proposition 6.5/Corollary 6.1 use the H-level `HasNoHypercycle`.
    - *Strong connectivity* uses positive-length directed walks (the
      book's hyperpath has `t ≥ 1` hyperarcs). This reading is load-bearing
      for Lemma 6.1: see the audit below.
    - *Induced/sub/partial dirhypergraphs* (p. 96, "defined in the same way
      as for the undirected case"): induced keeps indices with both limb
      traces nonempty (empty tail/head not allowed, as printed); sub keeps
      hyperarcs contained in `W`; partial keeps a subfamily `J`.
    - *Proposition 6.2 is false as printed* (sign swap between the p. 98
      dual definition and the proof); formalised corrected with a reversed
      dual. `docs/ERRATA.md` E8.
    - *Lemma 6.1 audit:* the strong part needs simplicity — two parallel
      arcs `0→1, 0→1` are a counterexample without it (L(H) strongly
      connected, H not). Stated in `Chapter6/Statements.lean` under
      simple + nonempty/disjoint limbs + no isolated vertex.
    - *Corollary 6.1:* both directions are false (E9,
      `cycleBridgeDir` and `overlappingTailDir`); no direction is stated.
      The book gives no proof ("Clearly we have").
    - *Eulerian section (§6.3):* the book's p. 1 standing convention
      (nonempty vertex set, nonempty edge family) is made explicit as
      `Γ.verts.Nonempty` in Theorem 6.1 and `Nonempty ι` in Lemma 6.2 and
      Proposition 6.4; `IsHamiltonian` carries `1 ≤ len` (E-degenerate
      one-vertex arc-less digraph guard).
    - *Contractions (§6.3):* `contractArc` removes the arc and identifies
      head with tail (vertices stay on the same type; the head leaves the
      vertex finset). `contractPair` for `H/(e,e')` is our convention
      (merged union limbs at `e`, empty at `e'`): the book defines it only
      through `[H*]₂` contraction and warns limbs may then intersect.
      Lemma 6.2's induction on contractions is a sketch as printed.
    - *Algebraic representations (§6.4.2):* vector spaces are bundled as
      `ModuleCat` objects over the field (carriers in the field's
      universe); the book's "possibly partially" maps are genuine linear
      maps, and the distinguished sets `B(e±)` are recorded by cardinality
      and linear independence, not indexed by limb elements. Theorem 6.3:
      the printed proof's commuting-bijection choice is unjustified; the
      existential statement (transport along the isomorphism) is proved
      by transporting `R` along the isomorphism (`R'` is unused).
    - *Theorem 6.2* (NP-completeness, p. 104): complexity, out of scope
      (cf. Proposition 5.1); also routes through deferred Prop. 6.3 and
      Lemma 6.2. Minimum-cost hyperflow / orientation (p. 95) are open
      problems in the book with no formal content.

    - *Update (2026-12-31):* E22 has been **retracted** after re-reading
      `page-119.tex`–`page-120.tex`: Bretto's proof constructs isomorphic
      sub-representations `W`, `W'` on the basis-spanned subspaces of `R` and
      `R'` using `2k`-uniformity, which is now faithfully proved as
      `exists_isomorphic_subrepresentations` (`B6.4.3-thm-subrep`), with
      `exists_isomorphic_representations` (`B6.4.3-thm`) as a corollary.
      In addition, `Bretto/Chapter6/DirectedAcyclicity.lean` adds the exact
      directed-hypergraph acyclicity characterizations (topological ordering
      `B6.1-cor-topological`, hereditary source hyperarcs
      `B6.1-cor-hereditary-source`) replacing E9, plus
      Gallo–Longo–Pallottino–Nguyen (1993) Theorems 4.1–4.2
      (`B6.GLPN-thm4.1`, `B6.GLPN-thm4.2`). Remark 6.1's two phenomena are
      witnessed by `unbalancedEulerDir` (Eulerian but unbalanced) and
      `balancedNotEulerDir` (balanced and connected but not Eulerian) in
      `Chapter6/Examples.lean`.

24. **Applications (§7.1, pp. 111–116) — conventions for the formalisable
    constructions.** The chapter is a prose survey; `Chapter7/Basic.lean`
    formalises only the constructions:
    - *Molecular hypergraphs (§7.1.1):* "hyperedges with `deg(x) = 2`
      correspond to simple covalent bonds" is read as `|e| = 2` (the
      subject is hyperedges, not vertices); polycentric bonds are
      `|e| > 2`. `IsMolecularHypergraph` is `∀ i, 2 ≤ |eᵢ|`.
    - *Channel assignment (§7.1.2):* `minimalForbiddenHypergraph` has the
      minimal forbidden sets as hyperedges; a channel assignment using
      `≤ k` channels (`Fin k`) with no forbidden set monochromatic is then a
      `k`-coloring (§3.1) of that hypergraph — noted, not formalised as a
      theorem. Cell geometry (distances, reuse distance `D`) is input data
      here, not modelled.
    - *CSPs (§7.1.4) and database schemes (§7.1.5):* one construction
      (`cspHypergraph`): scopes (constraint scopes = relation attribute
      sets) as hyperedges, order forgotten. The `domain` finset is carried
      in the structure but unused by the hypergraph.
    - *Images (§7.1.6):* distances `d, d'` are `ℚ`-valued (book: real) so
      neighborhoods are computable finsets; INH (constant `α`) and IANH
      (adaptive `α`, Algorithm 10) share `imageHypergraph`. Segmentation,
      denoising, compression are named without definitions — out of scope.
    - *Partitioning (§7.1.7):* the property `P` the parts must verify is
      unspecified in the book; nothing is stated (see
      `Chapter7/Statements.lean`).

## Cross-chapter warning: α-acyclicity

Bretto §4.5.1 (pp. 72–73) gives Graham reduction as deleting vertices of
degree at most 1 and deleting contained edges. The user's earlier FYP work at
`2025-2026/3rd-year-proj/formalization/` uses GYO/obsolete-vertex and HQA
machinery with a different `Set (Set V)` representation. It is inspiration and
a cross-reference only: do not import it or conflate its reduction rules with
Bretto's without a dedicated comparison.
