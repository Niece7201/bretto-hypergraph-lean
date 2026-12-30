# Source trace and roadmap

> **Status note (2026-12-26).** This file is a human-readable trace and was
> reconciled with the current code on 2026-12-26. The generated, authoritative
> tag inventory is `docs/TAGS.md` (rerun `lake exe bretto-report`); the summary
> of claims is `docs/STATUS.md`. Open gaps are in `docs/GAPS.md` and errata in
> `docs/ERRATA.md`.

Canonical source: the verified local copy
`source/bretto_hypergraph-theory.pdf` of Alain Bretto, *Hypergraph Theory: An
Introduction*, Springer, 2013, DOI 10.1007/978-3-319-00080-0. The PDF has 129
physical pages; printed book page 1 is physical PDF page 12. Page references below
are printed book pages.

## Chapter 1 declaration trace

All core names are in namespace `Bretto.MultiHypergraph` unless noted.

| Lean declaration | Book section | Book page | Status |
|---|---|---:|---|
| `MultiHypergraph` | 1.1 | 1 | Done |
| `MultiHypergraph.order`, `MultiHypergraph.size` | 1.1 | 1 | Done |
| `MultiHypergraph.support`, `edgeMultiset`, `edgeUnion` | 1.1 | 1–2 | Done (derived views) |
| `MultiHypergraph.IsEmptyHypergraph` | 1.1 | 1 | Done |
| `MultiHypergraph.IsTrivialHypergraph` | 1.1 | 1 | Done |
| `HasNonemptyVertices`, `HasNonemptyEdgeFamily`, `HasNoEmptyHyperedge`, `SatisfiesStandingAssumptions` | 1.1 | 1 | Done (predicates, see GAPS 5) |
| `MultiHypergraph.IsWithoutIsolatedVertex`, `IsIsolatedVertex` | 1.1 | 2 | Done |
| `MultiHypergraph.IsLoop` | 1.1 | 2 | Done |
| `MultiHypergraph.Adjacent` | 1.1 | 2 | Done |
| `MultiHypergraph.IncidentHyperedges` | 1.1 | 2 | Done |
| `MultiHypergraph.trace`, `inducedIndices`, `induced` | 1.1 | 2 | Done (see GAPS 2) |
| `MultiHypergraph.subhypergraphIndices`, `subhypergraph`, `IsSubhypergraph` | 1.1 | 2 | Done |
| `MultiHypergraph.partialHypergraph` | 1.1 | 2 | Done |
| `MultiHypergraph.star`, `loopIndices`, `degree` | 1.1 | 2 | Done (loop convention, GAPS 1) |
| `MultiHypergraph.maxDegree`, `IsKRegular`, `IsRegular` | 1.1 | 2 | Done |
| `MultiHypergraph.HasNoRepeatedHyperedge` | 1.1 | 3 | Done |
| `MultiHypergraph.edgeCardinalities`, `rank`, `coRank`, `IsKUniform` | 1.1 | 3 | Done (`Option ℕ`, GAPS 4) |
| `MultiHypergraph.IsLinearSpace`, `IsTrivialLinearSpace` | 1.2 | 3 | Done |
| `MultiHypergraph.IsSimpleHypergraph` | 1.2 | 3 | Done (antichain sense, GAPS 3) |
| `IsSimpleHypergraph.hasNoRepeatedHyperedge` | 1.2 | 3 | Done |
| `MultiHypergraph.IsLinear` | 1.2 | 3 | Done |
| `Bretto.Examples.fanoHypergraph`, `fanoEdge` | 1.2 | 3 | Done; §1.2 example |
| `Bretto.Examples.emptyHypergraph`, `trivialHypergraph`, `repeatedEdgeHypergraph`, `loopHypergraph`, `repeatedLoopHypergraph` | 1.1–1.2 | 1–3 | Done (test examples) |
| Algorithm 1 `SimpleHypergraph` | 1.2.1 | 4 | Stub only — executable algorithm out of scope |
| `MultiHypergraph.IsSteinerSystem` | 1.2 | 3 | Done (stretch); Fano = `S(2;3;7)` tested |
| `MultiHypergraph.WalkIn`, `WalkIn.append`, `WalkIn.symm` | 1.2 | 4–5 | Done (stretch; GAPS 10) |
| `MultiHypergraph.PathData`, `HasPathOfLength`, `IsCyclePath` | 1.2 | 4 | Done (stretch) |
| `MultiHypergraph.SameComponent`, `sameComponent_equivalence`, `sameComponentSetoid`, `components` | 1.2 | 5 | Done (stretch) |
| `MultiHypergraph.IsConnected` | 1.2 | 5 | Done (stretch) |
| `MultiHypergraph.dist`, `dist_le_of_walk`, `dist_self`, `dist_comm`, `diameter` | 1.2 | 5 | Done (stretch; `ℕ∞`, GAPS 8) |
| `MultiHypergraph.IsHereditary`, `hereditaryClosure` | 1.2 | 6 | Done (stretch) |
| `MultiHypergraph.IsComplete`, `completeUniform` (`K^k_n`) | 1.2 | 6 | Done (stretch) |
| `MultiHypergraph.dual` (`H*`) | 1.2 | 6–7 | Done (stretch; GAPS 6) |
| `Bretto.decidableExistsUniqueFintype` | — | — | Infrastructure for `decide` examples |
| `MultiHypergraph.adjEntry`, `adjEntry_symm`, `adjDegree` | 1.3.1 | 8 | Done |
| `MultiHypergraph.incidenceMatrix` | 1.3.1 | 7 | Done (explicit enumerations) |
| `MultiHypergraph.adjacencyMatrix`, `adjacencyMatrix_isSymm` | 1.3.1 | 8 | Done |
| `MultiHypergraph.laplacianMatrix` | 1.3.1 | 8 | Done |
| `MultiHypergraph.normalizedLaplacian`, `normalizedLaplacian_isHermitian` | 1.3.1 | 9 | Done |
| `MultiHypergraph.hypergraphEntropy` | 1.3.1 | 9 | Done (def, Eq. 1.2); spectral bounds proved (`normalizedLaplacian_eigenvalues_bounds`, GAPS §12) |
| `MultiHypergraph.enumEquivSubtype`, `incidenceMatrix_dual_transpose` | 1.3.1 | 8 | Done |
| `MultiHypergraph.similarity`, `edgeSimilarity` (+ singleton lemma, swap lemma) | 1.3.2 | 10 | Done |
| `MultiHypergraph.touchingSets`, `touchingEdges`, `mem_touchingEdges_self` | 1.3.2 | 10–11 | Done (Fig. 1.5 example function) |
| `MultiHypergraph.similarity_touching_eq_zero_iff` (Prop. 1.1a) | 1.3.2 | 12 | Done |
| `MultiHypergraph.support_eq_of_similarity_touching_eq_one` (Prop. 1.1b) | 1.3.2 | 12 | Done (Nonempty side conditions added) |
| `MultiHypergraph.IsKernel` | 1.3.2.1 | 13 | Done (definition) |
| `MultiHypergraph.similarityMatrix` | 1.3.2 | 15 | Done (def); Thm 1.1/Cor. 1.1 proved (`similarityMatrix_posSemidef`, `edgeSimilarity_isKernel`, GAPS §11) |
| `MultiHypergraph.similarityMetric`, `similarityMetric_eq` | 1.3.2.2 | 17 | Done (identity + metric axioms `similarityMetric_isMetric`, GAPS §11) |
| `MultiHypergraph.IsEdgeMorphism`, `isEdgeMorphism_id`, `IsEdgeMorphism.comp` | 1.3.3 | 18 | Done |
| `MultiHypergraph.HypergraphIso`, `Isomorphic`, `HypergraphIso.refl/symm/trans` | 1.3.3 | 18–19 | Done |
| `MultiHypergraph.autSubgroup` | 1.3.3 | 20 | Done |
| `MultiHypergraph.IsVertexTransitive`, `IsEdgeTransitive`, `IsSymmetricHypergraph` | 1.3.3 | 20 | Done |
| `HypergraphIso.dualIso`, `HypergraphIso.dualDual`, `isomorphic_dual_iff` (Prop. 1.4) | 1.3.3 | 20 | Done |
| `Bretto.Examples.figHypergraph`, `figEdge` | 1.3.1 | 8 | Done (Fig. 1.4 example) |
| `Bretto.GenHypergraph`, `Bretto.incidenceGenMatrix` | 1.4 | 20 | Done (separate representation) |
| `Bretto.Examples.bookGen` | 1.4 | 20–21 | Done (book example + matrix) |

## Chapter 2 declaration trace

All core names are in namespace `Bretto.MultiHypergraph` unless noted.

| Lean declaration | Book section | Book page | Status |
|---|---|---:|---|
| `MultiHypergraph.IsMultigraph`, `IsGraph`, `IsGraph.card_eq_two` | 2.1.1 | 23 | Done |
| `MultiHypergraph.neighborSet`, `neighborhood`, `openNeighborhood` | 2.1.1 | 23 | Done |
| `MultiHypergraph.IsCompleteGraph`, `IsClique`, `cliqueNumber` | 2.1.1 | 24 | Done |
| `MultiHypergraph.IsBipartite` | 2.1.1 | 24 | Done (definition; odd-cycle characterisation not formalised) |
| `MultiHypergraph.edgeDegree` | 2.1.2 | 27 | Done |
| `MultiHypergraph.lineGraph` | 2.1.2 | 24 | Done |
| `MultiHypergraph.twoSection` (`[H]₂`) | 2.1.2 | 25 | Done |
| `MultiHypergraph.genTwoSection`, `genTwoSection_size` | 2.1.2 | 25–26 | Done |
| `MultiHypergraph.incidenceGraph` | 2.1.2 | 27 | Done |
| `MultiHypergraph.sum_star_card_eq_sum_edge_card` (Prop. 2.2) | 2.1.2 | 27 | Done in star-cardinality form (GAPS §13) |
| `MultiHypergraph.dual_star_inter_card_le_one` (Prop. 2.3, intersection part) | 2.1.2 | 28 | Done; full Prop. 2.3 false as stated (GAPS §13) |
| `MultiHypergraph.neighborhoodHypergraph` | 2.1.2 | 28 | Done (indexed version) |
| `exists_lineGraph_edge`, `lineGraph_edge_inter`, `WalkIn.toLineGraph`, `WalkIn.ofLineGraph`, `isConnected_lineGraph_iff` (Lemma 2.1) | 2.1.2 | 24 | Done (with side conditions) |
| `graphLinePreimage`, `graphLinePreimage_isLinear` (Prop. 2.1) | 2.1.2 | 24–25 | Done (dummy point per star; adjacency-level) |
| `MultiHypergraph.IsIntersectingFamily`, `commonIntersection` | 2.2.1 | 29–30 | Done |
| `MultiHypergraph.intersectingNumber`, `maxStarCard`, `star_isIntersectingFamily`, `maxStarCard_le_intersectingNumber` | 2.2.1 | 30 | Done |
| `MultiHypergraph.IsHelly`, `HasStrongHellyProperty` | 2.2.2 | 30 | Done (definitions) |
| `hasStrongHellyProperty_iff_triple` (Thm 2.1), `isHelly_iff_gilmore` (Cor. 2.1) | 2.2.2 | 30–32 | Done (Gilmore adds `verts.Nonempty`); Algorithms 2–3 out of scope |
| `MultiHypergraph.IsSubtreeHypergraph`, `IsDualSubtreeHypergraph` | 2.3 | 33, 35 | Done (definitions) |
| Prop. 2.4 | 2.3 | 34 | Done (tree median); Props. 2.5, Thm. 2.2 and Cor. 2.2 also proved (GAPS §16) |
| `Bretto.Examples.pathExample` | 2.3 | 33 | Done (subtree example on the path tree) |
| `MultiHypergraph.IsTwoSectionClique`, `IsMaximalTwoSectionClique`, `IsConformal` | 2.4 | 35 | Done |
| `exists_isMaximalTwoSectionClique_sup` | 2.4 | 35 | Done (infrastructure for Prop. 2.6) |
| `isConformal_iff_isHelly_dual` (Prop. 2.6) | 2.4 | 36 | Done (with no-isolated + nonempty-index hypotheses) |
| `lineGraphIsoDualTwoSection` (Prop. 2.7) | 2.4 | 36 | Done |
| `MultiHypergraph.IsStableSet`, `IsStrongStableSet`, `IsTransversal`, `IsMatching`, `IsHyperedgeCover` | 2.5 | 37 | Done |
| `stabilityNumber`, `strongStabilityNumber`, `transversalNumber`, `matchingNumber`, `coveringNumber` | 2.5 | 37 | Done |
| `matching_card_le_transversal_card`, `matchingNumber_le_transversalNumber` (Lemma 2.2i) | 2.5 | 38 | Done |
| `isHyperedgeCover_iff_isTransversal_dual`, `coveringNumber_eq_transversalNumber_dual` (Lemma 2.2ii) | 2.5 | 38 | Done |
| `strongStabilityNumber_eq_matchingNumber_dual` (Lemma 2.2iii) | 2.5 | 38 | Done |
| `strongStability_le_coveringNumber` (Lemma 2.2iv) | 2.5 | 38 | Done |
| `MultiHypergraph.HasKonigProperty`, `HasDualKonigProperty`, `hasDualKonigProperty_iff` | 2.6 | 39 | Done |
| `IsSubtreeHypergraph.hasKonigProperty` (Prop. 2.8) | 2.6 | 39–41 | Done (leaf induction on host tree) |
| `IsLinearSpace.order_le_size` (Thm 2.3) | 2.7 | 41 | Done (Bretto's reciprocal-counting proof) |

## Chapter 4 declaration trace

All core names are in namespace `Bretto.MultiHypergraph` unless noted.
`Bretto/Chapter4/Statements.lean` is now a comment-only statement layer (no
`sorry` declarations); all in-scope Chapter 4 statements were proved in
`Bretto/Chapter4/Basic.lean` or `Bretto/Chapter4/Faces.lean`.

| Lean declaration | Book section | Book page | Status |
|---|---|---:|---|
| `MultiHypergraph.IsIntervalHypergraph` | 4.1 | 57 | Done |
| `IsIntervalHypergraph.hasKColoring_two` (Thm 4.1(1)) | 4.1 | 59 | Done |
| `IsIntervalHypergraph.half_le_stabilityNumber` (Thm 4.1(2)) | 4.1 | 59 | Done |
| `IsIntervalHypergraph.isHelly` (Thm 4.3) | 4.1 | 60 | Done |
| `MultiHypergraph.IsTriangleFree`, `exists_stable_card_eq` | 4.1 | 57 | Done (infrastructure) |
| `IsGraph.size_le` (Lemma 4.1, Mantel) | 4.1 | 57–59 | Done |
| Thm 4.1(3) (`Γ(H)` reduction): `IsIntervalHypergraph.size_le_of_triangleFree` | 4.1 | 59 | Done (`B4.1-thm3`) |
| `MultiHypergraph.IsTotallyUnimodular`, `incidenceMatrixInt`, `IsUnimodularHypergraph` | 4.2 | 60 | Done |
| `discrepancyOf`, `discrepancy`, `hereditaryDiscrepancy` | 4.2 | 61 | Done |
| `IsIntervalHypergraph.hasKonigProperty` (Thm 4.4) | 4.1 | 60 | Done (via Prop. 2.8) |
| Prop. 4.1, Thm 4.5 (both forms), Thm 4.7 | 4.2 | 61–64 | Done (proved: interval unimodularity, Ghouila-Houri and equitable discrepancy forms, finite-sum Chernoff discrepancy bound) |
| `cycleVertexFinset`, `IsBalanced`, `IsTotallyBalanced` | 4.3 | 64 | Done |
| `IsBalanced.isHelly` (Prop. 4.5, Helly part) | 4.3 | 65 | Done |
| `IsBalanced.induced` (Prop. 4.3 ⇒ direction) | 4.3 | 65 | Done |
| `IsBalanced.hasStrongHellyProperty` (Cor. 4.1) | 4.3 | 65 | Done |
| Props. 4.2 (`B4.2-prop-bal`, `B4.2-prop-tot`), 4.3 (bal/tot), 4.4 (bal/tot), 4.5 (conformal) | 4.3 | 65–66 | Done (proved) |
| Prop. 4.8 (Berge), Thm 4.8 (totally balanced ⇒ subtree), Props. 4.6–4.7, Lemma 4.3 | 4.3 | 66–68 | Done (proved; Thm 4.8/Lemma 4.3 corrected to *totally* balanced, ERRATA E1; `B4.6-prop`, `B4.7-prop`) |
| `Bretto.Examples.figEnum`, `idEnum3`, `fanoCycle` + Ch. 4 tests | 4.1–4.3 | 57–68 | Done |
| `MultiHypergraph.IsPerfectGraph` (`χ = ω` on induced subhypergraphs), `complementGraph` (on subtype `↥Γ.verts`), `cliqueCoverNumber` | 4.4 | 68 | Done (definitions; `θ = α` form proved, `B4.9-thm-theta`, GAPS §19) |
| `MultiHypergraph.IsNormalHypergraph` (every partial `q = Δ`) | 4.4 | 68 | Done |
| `IsNormalHypergraph.isHelly` (Prop. 4.9, Helly direction) | 4.4 | 69 | Done (direct counting; book routes via Thm 4.11) |
| Thm 4.9 (Perfect Graph Theorem) | 4.4 | 68 | Done (proved via Gasparian's linear-algebraic argument) |
| Thm 4.10, Thm 4.11, Prop. 4.9, Cor. 4.2 | 4.4 | 69–70 | Done (proved) |
| Remark 4.2 chordal/bipartite perfect (`IsGraph.isPerfectGraph_of_isChordal`, `…_of_isBipartite`) | 4.4 | 69 | Done (`Chapter4/Basic.lean`; Dirac simplicial adaption from PaperLib, GAPS §19) |
| `MultiHypergraph.IsArticulationSet`, `IsReducedHypergraph` (= simple), `IsAlphaAcyclic` (articulation sense) | 4.5–4.5.1 | 71–72 | Done (conventions, GAPS §20) |
| `MultiHypergraph.IsChordal` (distinct witnesses `a ≠ b`), `IsChordalHypergraph`; `IsChordalGeThree`, `IsChordalHypergraphGeThree` (in `Chapter2/Helly.lean`) | 4.5 | 71 | Done; note `IsChordalHypergraphGeThree` is refuted by `alphaAcyclic3Cycle` (ERRATA E10) |
| `grahamDeleteVertex`, `grahamDeleteEdge`, `GrahamReducible` (inductive; GR1 = star cardinality) | 4.5.1 | 72 | Done |
| `cyclePred`, `PathData.IsBetaCycle`, `IsBetaAcyclic`, `PathData.IsGammaCycle`, `IsGammaAcyclic`, `IsGammaAcyclic.isBetaAcyclic` | 4.5.1–4.5.2 | 73, 75 | Done |
| `MultiHypergraph.IsArboreal`, `IsCoArboreal` (dual of arboreal) | 4.5.2 | 75 | Done |
| `TreeDecomposition`, `TreeDecomposition.width`, `treewidth` (+ `treewidth_le`) | 4.5.3 | 75–76 | Done |
| `HypertreeDecomposition`, `InRootedSubtree`, `subtreeBagUnion`, `HypertreeDecomposition.width`, `hypertreeWidth` (+ `hypertreeWidth_le`) | 4.5.3 | 76–77 | Done |
| Prop. 4.10 (arboreal), co-arboreal characterization, Thm 4.13(a⇔b) (`β` ⇔ totally balanced) | 4.5 | 72–75 | Done (proved) |
| Thm 4.12 (`α`-acyclic ⇔ dual-subtree ⇔ BFM-Y `IsConformal ∧ twoSection.IsChordal` ⇔ Graham; E10/E19) | 4.5 | 72–73 | Done (proved; canonical reduced induced `IsAlphaAcyclic`, `(a⇔d)` adds `verts.Nonempty`, GAPS §20) |
| Thm 4.13(a⇔c) (all-subhypergraph form), Prop. 4.11, Cor. 4.3 | 4.5 | 73–78 | Done (proved; `cH` refutes maximal contained-edge reading, ERRATA E20) |
| `MultiHypergraph.HasIncidencePlanarEmbedding`, `IsPlanarHypergraph` (Thm 4.14(iii) as definition) | 4.6 | 78–80 | Done (convention, GAPS §21) |
| Prop. 4.12 (planar ⇔ dual planar) | 4.6 | 80 | Done (proved; `HasIncidencePlanarEmbedding` point space and distinct-curve guard fixed, GAPS §21) |
| Prop. 4.13 (`Hypermap.plane_euler`, `-star`, `-connected`) | 4.6 | 81 | Done for the combinatorial rotation-system (`Hypermap`) surrogate, in the E14-corrected `1 + c` form; `B4.13-prop` |
| Thm 4.14(i)(ii) (disk/face embeddings), Lemma 4.4 for curve embeddings, extraction of a rotation system from `HasIncidencePlanarEmbedding` | 4.6 | 79–81 | **Open gap** (no face/topology API in pinned Mathlib; GAPS §21 has the work list) |
| Ch. 4 §§4.4–4.6 examples in `Chapter4/Examples.lean` | 4.4–4.6 | 68–80 | Done (incl. `triangle3`, `alphaAcyclic3Cycle`) |

## Chapter 3 declaration trace

All core names are in namespace `Bretto.MultiHypergraph` unless noted. All
Chapter 3 results are proved; `Bretto/Chapter3/Statements.lean` is retained as
an empty statement layer with no `sorry` declarations.

| Lean declaration | Book section | Book page | Status |
|---|---|---:|---|
| `MultiHypergraph.IsKPartition` | 3.2 | 47 | Done (definition; GAPS §17) |
| `MultiHypergraph.IsKColoring`, `HasKColoring`, `chromaticNumber` | 3.1 | 43–44 | Done (definitions; GAPS §17) |
| `injectiveColoring`, `exists_hasKColoring`, `chromaticNumber_spec`, `chromaticNumber_min`, `HasKColoring.mono` | 3.1 | 43–44 | Done (infrastructure) |
| `chromaticNumber_mul_stabilityNumber_ge_order` (Prop. 3.1) | 3.1 | 44 | Done (loop/empty-edge hypotheses) |
| `chromaticNumber_add_stabilityNumber_le_order_add_one` (Prop. 3.2) | 3.1 | 44 | Done |
| `colorable_maxDegree_of_connected_of_ne_top_of_not_isOddCycleGraph` (Thm 3.1, Brooks) | 3.1 | 45 | Done (proved) |
| `chromaticNumber_le_maxStarCard_of_isConnected_of_isLinear` (Thm 3.2) | 3.1 | 45 | Done (proved, corrected: `Δ = 1` exception added, ERRATA E11) |
| `chromaticNumber_le_maxStarCard_add_one` (Cor. 3.1) | 3.1 | 45 | Done (direct greedy proof; Thm 3.2 stated separately) |
| `IsStrongKColoring`, `HasStrongKColoring`, `strongChromaticNumber` | 3.2.1 | 45–46 | Done (definitions) |
| `IsStrongKColoring.isKColoring`, `chromaticNumber_le_strongChromaticNumber`, `strongChromaticNumber_eq_chromaticNumber_twoSection` | 3.2.1 | 46 | Done (Lemma 3.1, all parts) |
| `IsEquitableKColoring` | 3.2.2 | 47 | Done (definition) |
| `IsStrongKColoring.isEquitableKColoring` | 3.2.2 | 47 | Done |
| `IsGoodKColoring` | 3.2.3 | 47 | Done (definition) |
| `IsGoodKColoring.isTransversal`, `IsGoodKColoring.isStrongKColoring` | 3.2.3 | 47 | Done (Lemma 3.2, cardinality form; GAPS §17) |
| `IsUniformKColoring` | 3.2.4 | 48 | Done (definition) |
| `IsHyperedgeKColoring`, `HasHyperedgeKColoring`, `chromaticIndex`, `HasHyperedgeColoringProperty` | 3.2.5 | 48–49 | Done (definitions) |
| `intersectingNumber_le_chromaticIndex` | 3.2.5 | 49 | Done (Lemma 3.3; `maxStarCard_le_intersectingNumber` from §2.2) |
| `chromaticIndex_eq_chromaticNumber_lineGraph`, `chromaticIndex_eq_chromaticNumber_twoSection_dual` | 3.2.5 | 49 | Done (Lemma 3.4, both parts) |
| `IsBicolorable` | 3.2.6 | 49 | Done (definition) |
| `IsOddCyclePath`, `PathData.ConsecutiveEdges`, `IsSterboulCycle` (length `≥ 3`) | 3.2.6 | 50 | Done (definitions; audit F6) |
| `isBicolorable_of_forall_not_isSterboulCycle` (Thm 3.3) | 3.2.6 | 50 | Done (proved via Défossez DFS recolouring) |
| `exists_vertexOrbitPartition_rank_sum_and_transitive` (Thm 3.4, `B3.4-thm`); trivial corollary `exists_isKPartition_rank_sum_of_isEdgeTransitive` (`B3.4-thm-one-part`) | 3.2.6 | 50 | Done (full vertex-orbit form proved; printed proof gaps in ERRATA E23) |
| `isBicolorable_of_isEdgeTransitive_of_not_isVertexTransitive` (Cor. 3.2) | 3.2.6 | 52 | Done (direct orbit colouring) |
| `IsCritical` | 3.2.6 | 53 | Done (definition; GAPS §17) |
| `isBicolorable_of_isSubtreeHypergraph` (Thm 3.5) | 3.2.6 | 53 | Done (host-tree 2-colouring) |
| `order_le_size_of_isCritical` (Thm 3.6) | 3.2.6 | 53 | Done (incidence-kernel argument) |
| `IsOddCycleSet`, `IsMinimalOddCycleSet`, `oddCycleHypergraph` (`H(Γ)`) | 3.2.6 | 53 | Done (definitions) |
| `colorable_four_iff_isBicolorable_oddCycleHypergraph` (Thm 3.7) | 3.2.6 | 53 | Done (odd-walk extraction + parity colouring) |
| `Bretto.Examples.figHypergraph_chromaticNumber`, `fanoHypergraph_chromaticNumber`, `singleEdge2_strongChromaticNumber`, `figHypergraph_chromaticIndex` | 3.1–3.2.5 | 44–49 | Done (examples) |

## Chapter 5 declaration trace

All core names are in namespace `Bretto.MultiHypergraph` unless noted.
Algorithms 6–9 are stubs; `RH` is parameterized by the selected family `B`.

| Lean declaration | Book section | Book page | Status |
|---|---|---:|---|
| `MultiHypergraph.IsIsolatedHyperedge` | 5.1 | 83 | Done |
| `MultiHypergraph.IsContainedMorphism` (+ id/comp, `IsEdgeMorphism.isContainedMorphism`) | 5.2 | 84 | Done (distinct from §1.3.3, GAPS §7) |
| `MultiHypergraph.IsTouchingCover` (Step 2 property) | 5.2.1 | 84 | Done |
| `MultiHypergraph.reductionHypergraph` (`RH`, Algorithm 6 Step 3) | 5.2.1 | 84–85 | Done (`B`-parameterized; printed book has `≠ ∅`, E7 retired) |
| `MultiHypergraph.reductionGraph` (Algorithm 8 associated graph) | 5.2.2 | 90 | Done |
| `mem_reductionHypergraph_self` (no isolated vertex in `RH`) | 5.2.1 | 84 | Done |
| `reductionHypergraph_edge_eq_insert_neighborSet` (Prop. 5.1 neighborhood form, `B5.1-prop`); `reductionSetHypergraph_hasNoRepeatedHyperedge` | 5.2.1 | 86–87 | Done (set-valued `RE` view proved; `O(m²)` complexity out of scope) |
| `exists_isContainedMorphism_reductionHypergraph_of_isTouchingCover` (Prop. 5.2, `B5.2-prop`); star-cover form `B5.2-prop-star` | 5.2.1 | 87–88 | Done (actual touching-cover hypothesis; printed proof map refuted, ERRATA E21) |
| `greedyReduction_size_eq_iff_all_isolated` (Lemma 5.1(i)); `greedyReduction_size_gt_iff` (Lemma 5.1(ii)) | 5.2.1 | 88–89 | Done (E15 corrected to `≥ 2`, `B5.2.1-lemma-i/ii`) |
| `touchingEdges_eq_neighborhoodHypergraph_lineGraph` (Remark 5.1, `B5.1-remark`) | 5.2.2 | 91 | Done |
| `HypergraphIso.reductionHypergraph_isomorphic` (Prop. 5.4, `B5.4-prop`) | 5.2.2 | 93–94 | Done |
| `isConnected_iff_isConnected_reductionHypergraph_of_isAlg9TierCover` (Lemma 5.2, `B5.2.2-lemma`) | 5.2.2 | 90–92 | Done (for an Algorithm 9 tier cover; executable Algorithm 9 out of scope) |
| `isConnected_iff_exists_alg9TierCover_and_reachesSingle` (Prop. 5.3, `B5.3-prop`) | 5.2.2 | 92 | Done (corrected: connectedness, ERRATA E24) |
| `exists_pullback_isInducedSubhypergraphPartition` (Prop. 5.5, `B5.5-prop`) | 5.2.2 | 94 | Done |
| `MultiHypergraph.eccentricity`, `dist_le_eccentricity`, `eccentricity_eq_top_of_not_reachable` | 5.1–5.2.2 | 83, 91 | Done |
| Algorithms 6–9 (executable versions) | 5.2 | 85–94 | Out of scope (mathematical objects defined/proved; no executable algorithm) |

## Chapter 6 declaration trace

All core names are in namespace `Bretto.DirHypergraph` unless noted.
All Chapter 6 results are proved (or refuted with counterexamples);
`Bretto/Chapter6/Statements.lean` is retained as an empty statement layer
with no `sorry` declarations.

| Lean declaration | Book section | Book page | Status |
|---|---|---:|---|
| `DirHypergraph` | 6.1 | 95 | Done (separate representation; limb-stored index, GAPS §23) |
| `order`, `size`, `hyperarc`, `underlying` | 6.1 | 95–96 | Done |
| `HasNonemptyLimbs`, `HasDisjointLimbs`, `SatisfiesStandingAssumptions` | 6.1 | 96 | Done (predicates, grey box) |
| `tailUnion`, `headUnion`, `edgeUnion`, `IsIsolatedVertex`, `IsWithoutIsolatedVertex` | 6.1 | 96 | Done |
| `IsSimple` | 6.1 | 96 | Done (distinct-index reading; `e = a` case unsatisfiable as printed, GAPS §23) |
| `inducedDir`, `subDir`, `partialDir` | 6.1 | 96 | Done ("same way as undirected"; induced keeps both traces nonempty) |
| `tailStar`, `headStar`, `star`, `limbStar`, `posDeg`, `negDeg`, `degree` | 6.1 | 96–97 | Done |
| `IsTwoKUniform` | 6.1 | 97 | Done |
| `DirWalkIn`, `DirPathData`, `IsSimplePath`, `IsSemiElementary`, `IsElementary`, `IsElementaryHypercycle` | 6.1 | 97 | Done (elementary conditions verbatim; length-0 for reflexivity) |
| `HasHypercycle`, `HasNoHypercycle` | 6.1, 6.3 | 97, 105 | Done |
| `IsConnected`, `IsStronglyConnected`, `IsSymmetric` | 6.1 | 98 | Done (strong = positive-length walks, GAPS §23) |
| `lineDigraph`, `incidenceDigraph` | 6.2 | 98 | Done |
| `dualDir`, `reverseDir`, `twoSection`, `limbCard`, `hyperarcDegree` | 6.2 | 98 | Done |
| `twoKUniform_degree_sums` (Prop. 6.1) | 6.2 | 99 | Done (proved, via double counting) |
| `lineDigraph_isomorphic_twoSection_dualDir_reverse` (Prop. 6.2) | 6.2 | 99–100 | Done (proved, corrected: printed form false, ERRATA E8) |
| `IsLinear`, `IsDigraph`, `HasNoSymmetricArc`, `IsPendingVertex` | 6.2 | 100 | Done |
| `exists_linear_lineDigraph_isomorphic` (Prop. 6.3) | 6.2 | 100–101 | Done (proved; ∀v∈verts added, GAPS §23) |
| `IsEulerian`, `IsHamiltonian` | 6.3 | 101–102 | Done (definitions) |
| `isEulerian_iff_posDeg_eq_negDeg` (Thm. 6.1) | 6.3 | 101 | Done (proved; `verts.Nonempty` explicit, GAPS §23) |
| Remark 6.1 (Fig. 6.4) | 6.3 | 102 | Not formalised (figure only) |
| `contractArc`, `contractPair` | 6.3 | 102–103 | Done (conventions, GAPS §23) |
| `isEulerian_iff_lineDigraph_isHamiltonian` (Lemma 6.2) | 6.3 | 103 | Done (proved; `1 ≤ len` in `IsHamiltonian`, `Nonempty ι` explicit) |
| Thm. 6.2 (NP-completeness) | 6.3 | 104 | Out of scope (no complexity formalisation) |
| `lineDigraph_isEulerian_of_linear` (Prop. 6.4) | 6.3 | 104 | Done (proved, corrected: connectedness of `L(H)` added, ERRATA E16; `Nonempty ι`) |
| `IsHypersource`, `IsHypersink` | 6.3 | 105 | Done |
| `exists_negDeg_eq_zero_and_posDeg_eq_zero` (Lemma 6.3) | 6.3 | 105 | Done (proved; `verts.Nonempty` added by audit) |
| `hasNoHypercycle_iff_lineDigraph` (Prop. 6.5) | 6.3 | 105–106 | Done (proved) |
| Cor. 6.1 | 6.3 | 106 | Refuted in both directions (ERRATA E9); no direction stated |
| `DirIso`, `IsomorphicDir` | 6.4.1 | 107–108 | Done |
| `AlgebraicRepresentation` | 6.4.2 | 108 | Done (ModuleCat spaces; partial maps as linear maps, GAPS §23) |
| `AlgebraicRepresentationIso` | 6.4.3 | 108–109 | Done |
| `exists_isomorphic_representations` (Thm. 6.3) | 6.4.3 | 109 | Done (proved by transporting `R` along the isomorphism; printed commuting-bijection choice bypassed, GAPS §23) |
| `Bretto.Examples.twoArcPathDir`, `cycle2Dir`, `singleArcDir`, `cycleBridgeDir`, `overlappingTailDir`, `vShapeDir`, `sinkTailDir` + guards | 6.1–6.3 | 95–106 | Done (incl. E8/E9/E18 counterexamples) |

## Chapter 7 declaration trace

Chapter 7 is a prose survey; only its constructions are formalised
(`Bretto/Chapter7/Basic.lean`). Names are in `Bretto.MultiHypergraph`
unless noted.

| Lean declaration | Book section | Book page | Status |
|---|---|---:|---|
| `MultiHypergraph.IsMolecularHypergraph` | 7.1.1 | 112 | Done (convention: `deg(x)=2` read as `|e|=2`, GAPS §24) |
| `IsMinimalForbiddenSet`, `forbiddenHypergraph`, `minimalForbiddenHypergraph` | 7.1.2 | 112 | Done |
| §7.1.3 templates | 7.1.3 | 112–113 | Modelling remark only (comment layer in `Chapter7/Statements.lean`) |
| `Bretto.ConstraintSatisfactionProblem`, `Bretto.cspHypergraph`, `Bretto.ConstraintSatisfactionProblem.IsSolution` | 7.1.4 | 113 | Done (scopes as finsets; in `Bretto`, not `Bretto.MultiHypergraph`) |
| §7.1.5 database schemes | 7.1.5 | 113–114 | Same construction as CSP scopes (no separate definition) |
| `Bretto.imageNeighborhood`, `Bretto.imageHypergraph` | 7.1.6 | 114 | Done (`ℚ`-valued distances, constant `α`, GAPS §24; in `Bretto`) |
| Algorithm 10 | 7.1.6 | 115 | Out of scope (no stub decl) |
| §7.1.7 hypergraph partitioning | 7.1.7 | 115 | Deferred (property `P` unspecified in book) |

## Chapter roadmap

Every section listed in the book's contents is seeded below. “Planned” means no
formalisation is claimed.

| Chapter | Section | Book page | Status |
|---|---|---:|---|
| 1 Basic Concepts | 1.1 First Definitions | 1 | MVP done |
| 1 Basic Concepts | 1.2 Example of Hypergraph | 3 | MVP + stretch done (Steiner, dual, hereditary, complete, paths/distance) |
| 1 Basic Concepts | 1.2.1 Simple Reduction Hypergraph Algorithm (Algorithm 1) | 4 | Stub only; executable algorithm out of scope |
| 1 Basic Concepts | 1.3 Algebraic Definitions for Hypergraphs | 7 | Done (GAPS §11; spectral bounds GAPS §12) |
| 1 Basic Concepts | 1.3.1 Matrices, Hypergraphs and Entropy | 7 | Done (spectral bounds proved, GAPS §12) |
| 1 Basic Concepts | 1.3.2 Similarity and Metric on Hypergraphs | 9 | Done (defs + Prop. 1.1; Thm 1.1/Prop. 1.2/Prop. 1.3 proved, GAPS §11) |
| 1 Basic Concepts | 1.3.3 Hypergraph Morphism; Groups and Symmetries | 18 | Done (incl. Prop. 1.4); distinct from Ch. 5 |
| 1 Basic Concepts | 1.4 Generalization of Hypergraphs | 20 | Done (separate `GenHypergraph` representation) |
| 2 First Properties | 2.1 Graphs versus Hypergraphs | 23 | Done (Prop. 2.1 proved) |
| 2 First Properties | 2.1.1 Graphs | 23 | Done |
| 2 First Properties | 2.1.2 Graphs and Hypergraphs | 24 | Done (Props. 2.2–2.3 as corrected, Lemma 2.1) |
| 2 First Properties | 2.2 Intersecting Families, Helly Property | 29 | Done (Thm 2.1, Cor. 2.1 proved) |
| 2 First Properties | 2.2.1 Intersecting Families | 29 | Done |
| 2 First Properties | 2.2.2 Helly Property | 30 | Done (Thm 2.1, Cor. 2.1 proved; Algs. 2–3 out of scope) |
| 2 First Properties | 2.3 Subtree Hypergraphs | 33 | Done (defs + example; Props. 2.4–2.5, Thm. 2.2 and Cor. 2.2 proved) |
| 2 First Properties | 2.4 Conformal Hypergraphs | 35 | Done (Prop. 2.6 proved; Prop. 2.7 iso defined) |
| 2 First Properties | 2.5 Stable (or Independent), Transversal and Matching | 37 | Done (incl. Lemma 2.2) |
| 2 First Properties | 2.5.1 Examples | 38 | Done (Fig. 1.4/Fano number computations; prose examples out of scope) |
| 2 First Properties | 2.6 König Property and Dual König Property | 39 | Done (defs + dual equivalence + Prop. 2.8 proved) |
| 2 First Properties | 2.7 Linear Spaces | 41 | Done (Thm. 2.3 proved) |
| 3 Colorings | 3.1 Coloring | 43 | Done (Props 3.1–3.2, Cor. 3.1, Thms 3.1–3.2 proved; Thm 3.2 corrected, E11) |
| 3 Colorings | 3.2 Particular Colorings | 45 | Done (all results including Thm 3.3 proved) |
| 3 Colorings | 3.2.1 Strong Coloring | 45 | Definitions + Lemma 3.1 (all parts proved) |
| 3 Colorings | 3.2.2 Equitable Coloring | 47 | Definition + strong ⟹ equitable proved |
| 3 Colorings | 3.2.3 Good Coloring | 47 | Definition + Lemma 3.2 proved (cardinality form) |
| 3 Colorings | 3.2.4 Uniform Coloring | 48 | Definition + example |
| 3 Colorings | 3.2.5 Hyperedge Coloring | 48 | Definitions + Lemmas 3.3–3.4 proved |
| 3 Colorings | 3.2.6 Bicolorable Hypergraphs | 49 | Done (Thm 3.3 via Défossez, full Thm 3.4 vertex-orbit form, Thms 3.5–3.7 and Cor. 3.2 proved) |
| 3 Colorings | 3.3 Graph and Hypergraph Coloring Algorithm | 54 | Out of scope — executable algorithms |
| 4 Particular Hypergraphs | 4.1 Interval Hypergraphs | 57 | Done (Thm 4.1(1)(2)(3), Mantel, Thm 4.3, Thm 4.4 König proved) |
| 4 Particular Hypergraphs | 4.2 Unimodular Hypergraphs | 60 | Done (Prop. 4.1, Thm 4.5 both forms, Thm 4.7 proved) |
| 4 Particular Hypergraphs | 4.2.1 Unimodular Hypergraphs and Discrepancy of Hypergraphs | 60 | Done (definitions) |
| 4 Particular Hypergraphs | 4.3 Balanced Hypergraphs | 64 | Done (Prop. 4.3–4.5, Thm 4.8, Prop. 4.8 proved; E1/E11/E19) |
| 4 Particular Hypergraphs | 4.4 Normal Hypergraphs | 68 | Done (Thm 4.9, Prop. 4.9, Thms 4.10–4.11, Cor. 4.2 proved) |
| 4 Particular Hypergraphs | 4.5 Arboreal Hypergraphs, Acyclicity and Hypertree Decomposition | 71 | Done (Thms 4.12–4.13, Prop. 4.10–4.11, Cor. 4.3, co-arboreal proved); compare, do not conflate, with FYP GYO/HQA |
| 4 Particular Hypergraphs | 4.5.1 Acyclic Hypergraph | 72 | Done (articulation/`α`, Graham GR1/GR2, `β`-cycles) |
| 4 Particular Hypergraphs | 4.5.2 Arboreal and Co-Arboreal Hypergraphs | 75 | Done (Prop. 4.10, co-arboreal characterization, Thm 2.2 proved) |
| 4 Particular Hypergraphs | 4.5.3 Tree and Hypertree Decomposition | 75 | Done (defs + widths; Prop. 4.11, Cor. 4.3 proved) |
| 4 Particular Hypergraphs | 4.6 Planar Hypergraphs | 78 | Prop. 4.12 and the §4.6 combinatorial `Hypermap` Euler formula (Prop. 4.13, E14-corrected) proved; topological face extraction and Thm 4.14(i)(ii) open (GAPS §21) |
| 5 Reduction–Contraction | 5.1 Introduction | 83 | Done (isolated hyperedge, eccentricity; standing assumptions explicit) |
| 5 Reduction–Contraction | 5.2 Reduction Algorithms | 84 | Done (Ch. 5 morphism + `RH` parameterized by cover; executable algorithms stub) |
| 5 Reduction–Contraction | 5.2.1 A Generic Algorithm (Algorithm 6) | 84 | Done (defs; Props. 5.1–5.2, Lemma 5.1 proved; executable Algorithm 6 out of scope) |
| 5 Reduction–Contraction | 5.2.2 A Minimum Spanning Tree Algorithm (HR-MST) | 90 | Done (Prop. 5.4, Remark 5.1, Lemma 5.2, Props. 5.3 & 5.5 proved for tier covers; `eccentricity` defined; executable Algorithm 9 out of scope) |
| 6 Dirhypergraphs | 6.1 Basic Definitions | 95 | Done (separate `DirHypergraph` representation; GAPS §23) |
| 6 Dirhypergraphs | 6.2 Basic Properties of Directed Hypergraphs | 98 | Done (Props. 6.1, 6.2-corrected, 6.3, Lemma 6.1 true directions proved) |
| 6 Dirhypergraphs | 6.3 Hypercycles in a Dirhypergraph | 101 | Done (Thm. 6.1, Lemma 6.2, Prop. 6.4, Lemma 6.3, Prop. 6.5 proved; Cor. 6.1 refuted E9; Thm. 6.2 out of scope) |
| 6 Dirhypergraphs | 6.4 Algebraic Representation of Dirhypergraphs | 107 | Done (Thm. 6.3 proved by representation transport) |
| 6 Dirhypergraphs | 6.4.1 Dirhypergraphs Isomorphism | 107 | Done (`DirIso`) |
| 6 Dirhypergraphs | 6.4.2 Algebraic Representation: Definition | 108 | Done (`AlgebraicRepresentation`, ModuleCat spaces) |
| 6 Dirhypergraphs | 6.4.3 Algebraic Representation Isomorphism | 108 | Done (`AlgebraicRepresentationIso`) |
| 7 Applications | 7.1 Hypergraph Theory and System Modeling for Engineering | 111 | Survey prose only |
| 7 Applications | 7.1.1 Chemical Hypergraph Theory | 112 | Done (`IsMolecularHypergraph`, convention GAPS §24) |
| 7 Applications | 7.1.2 Hypergraph Theory for Telecommunications | 112 | Done (minimal-forbidden hypergraph) |
| 7 Applications | 7.1.3 Hypergraph Theory for Parallel Data Structures | 112 | Modelling remark only |
| 7 Applications | 7.1.4 Hypergraphs and Constraint Satisfaction Problems | 113 | Done (`cspHypergraph`) |
| 7 Applications | 7.1.5 Hypergraphs and Database Schemes | 113 | Done via CSP scope construction (no separate def) |
| 7 Applications | 7.1.6 Hypergraphs and Image Processing | 114 | Done (`imageHypergraph`; Algorithm 10 stub) |
| 7 Applications | 7.1.7 Other Applications | 115 | Deferred (partition property `P` unspecified) |
