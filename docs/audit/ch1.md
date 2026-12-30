> **Historical snapshot (2026-12-19).** This audit predates later proof
> and documentation commits; some statuses below were fixed afterwards.
> See [`../STATUS.md`](../STATUS.md), [`../TAGS.md`](../TAGS.md), and
> [`README.md`](README.md) in this directory for current status.

# Chapter 1 Audit — *Hypergraphs: Basic Concepts* (pp. 1–21)

**Book pages:** printed pp. 1–21 (`latex/bretto/pages/page-012.tex`–`page-032.tex`).  
**Lean files:** `Bretto/Defs.lean`, `Bretto/Core.lean`, `Bretto/Chapter1/Algebra.lean`, `Bretto/Chapter1/Statements.lean` (0 declarations), `Bretto/Chapter1/Examples.lean`.  
**Docs checked:** `blueprint/src/ch1.tex`, `docs/TAGS.md`, `docs/SOURCES.md`, `docs/ERRATA.md` (E4, E5, E6), `docs/GAPS.md` (§§1–12, §14), `README.md`.

## Summary Counts (46 rows)

| Status | Count |
|---|---:|
| `PROVED` | 14 |
| `STATED` | 0 |
| `DEFINED` | 14 |
| `PARTIAL` | 6 |
| `CORRECTED` | 3 |
| `MISSING` | 8 |
| `OUT-OF-SCOPE` | 1 |
| `UNVERIFIED` | 0 |
| **Total** | **46** |

## Main Audit Table

| Book item | Page | Book statement (paraphrase) | Lean declaration(s) | Status | Evidence (book:line, lean:line) | Notes |
|---|---:|---|---|---|---|---|
| **§1.1** Def cluster: hypergraph, order, size, empty, trivial | p. 1 | Indexed family `H=(V; E=(eᵢ)_{i∈I})`, order `\|V\|`, size `\|E\|`, empty (`V=∅, E=∅`), trivial (`V≠∅, E=∅`). | `MultiHypergraph`, `order`, `size`, `IsEmptyHypergraph`, `IsTrivialHypergraph`, `support`, `edgeMultiset`, `edgeUnion` | `DEFINED` | `page-012.tex:24-43`, `Bretto/Core.lean:29-32,63-90` | Mapped via `SOURCES.md`, `blueprint`. |
| **§1.1** Grey box: standing assumptions | p. 1 | Unless stated otherwise: `V≠∅`, `E≠∅`, no empty hyperedge. | `HasNonemptyVertices`, `HasNonemptyEdgeFamily`, `HasNoEmptyHyperedge`, `SatisfiesStandingAssumptions` | `DEFINED` | `page-012.tex:45-49`, `Bretto/Core.lean:441-455` | Predicates, not structure fields (`GAPS.md` §5). |
| **§1.1** Def cluster: isolated vertex, loop, adjacent, incident, induced/sub/partial, star, degree, `Δ(H)`, regular, no repeats, rank, co-rank, `k`-uniform | pp. 2–3 | Standard §1.1 notions; loop `{x}` has `d(x)=2`. | `IsWithoutIsolatedVertex`, `IsIsolatedVertex`, `IsLoop`, `Adjacent`, `IncidentHyperedges`, `trace`, `inducedIndices`, `induced`, `subhypergraphIndices`, `subhypergraph`, `IsSubhypergraph`, `partialHypergraph`, `star`, `loopIndices`, `degree`, `maxDegree`, `IsKRegular`, `IsRegular`, `HasNoRepeatedHyperedge`, `edgeCardinalities`, `rank`, `coRank`, `IsKUniform` | `DEFINED` | `page-013.tex:14-64`, `page-014.tex:4-10`, `Bretto/Core.lean:92-223` | `GAPS.md` §§1,2,4. `rank`/`coRank` return `Option ℕ`. |
| **§1.2** Example: CS meeting | p. 3 | People attending `k≥1` sessions form a hypergraph. | — | `MISSING` | `page-014.tex:14-26`, grep | Illustrative prose example only. |
| **§1.2** Example: Fano hypergraph & `S(2;3;7)` | p. 3 | 7 vertices, 7 triples; 3-uniform, 3-regular, Steiner triple system `S(2;3;7)`. | `fanoEdge`, `fanoHypergraph` + `example` proofs | `PROVED` | `page-014.tex:28-39,48-49`, `Chapter1/Examples.lean:64-79,124-157,186-191` | Mapped via `SOURCES.md`. |
| **§1.2** Example: `K_n` is `S(2;2;n)` | p. 3 | Complete graph `K_n` is a Steiner system `S(2;2;n)`. | — | `MISSING` | `page-014.tex:45-46`, grep | `completeUniform (V := Fin 3) 2` checked for `IsKUniform 2`, not `IsSteinerSystem`. |
| **§1.2** Def cluster: Steiner system, linear space, trivial linear space, simple, linear | p. 3 | `S(t;k;n)` with `2≤t≤k<n`; linear space; simple (`eᵢ⊆eⱼ⇒i=j`); linear (`\|eᵢ∩eⱼ\|≤1`). | `IsSteinerSystem`, `IsLinearSpace`, `IsTrivialLinearSpace`, `IsSimpleHypergraph`, `IsLinear` | `DEFINED` | `page-014.tex:41-64`, `Bretto/Core.lean:227-265` | `GAPS.md` §3 (antichain simplicity). |
| **§1.2** Claim: simple ⇒ no repeated hyperedge | p. 3 | A simple hypergraph has no repeated hyperedge. | `IsSimpleHypergraph.hasNoRepeatedHyperedge` | `PROVED` | `page-014.tex:60-61`, `Bretto/Core.lean:231-234` | Mapped via `SOURCES.md`. |
| **§1.2.1** **Algorithm 1:** `SimpleHypergraph` | p. 4 | Iteratively removes edges `eⱼ ⊆ eᵢ` (`i≠j`). | — | `OUT-OF-SCOPE` | `page-015.tex:15-32`, `SOURCES.md:38` | Executable algorithm out of scope. |
| **§1.2** Def cluster: path, cycle, length, connected, distance, component, diameter | pp. 4–5 | Repeat-free vertex-edge sequence; cycle; distance (`∞` if disconnected); diameter. | `WalkIn`, `PathData`, `HasPathOfLength`, `IsCyclePath`, `SameComponent`, `components`, `IsConnected`, `dist`, `diameter` | `DEFINED` | `page-015.tex:34-44`, `page-016.tex:11-33`, `Bretto/Core.lean:305-438` | `GAPS.md` §§8,10. |
| **§1.2** Claim: `x R y` is an equivalence relation | p. 5 | Reachability (or `x=y`) is an equivalence relation; classes are connected components. | `sameComponent_equivalence`, `sameComponentSetoid` | `PROVED` | `page-016.tex:35-41`, `Bretto/Core.lean:337-350` | Walk-based formulation (`GAPS.md` §10). |
| **§1.2** Def cluster: hereditary, hereditary closure, complete, `K_n^k`, dual | pp. 6–7 | Hereditary `H`; closure `Ĥ`; complete `P(V)\{∅}`; `K_n^k`; dual `H*`. | `IsHereditary`, `hereditaryClosure`, `IsComplete`, `completeUniform`, `dual` | `DEFINED` | `page-017.tex:11-52`, `Bretto/Core.lean:256-300` | `dual` indexes vertices by `ι` (`GAPS.md` §6). |
| **§1.2** Claim: `A^t` is incidence matrix of `H*` | pp. 6–7 | Transpose of `H`'s incidence matrix is `H*`'s incidence matrix. | `incidenceMatrix_dual_transpose` | `PROVED` | `page-017.tex:54-56`, `page-018.tex:6-7`, `Chapter1/Algebra.lean:123-136` | Also restated in §1.3.1 p. 8. |
| **§1.2** Claim: `(H*)* = H` | p. 7 | Double dual equals original hypergraph. | `HypergraphIso.dualDual` | `PROVED` | `page-018.tex:7`, `Chapter1/Algebra.lean:1429-1447` | Up to `HypergraphIso`, assuming `∀ x, x ∈ H.verts`. |
| **§1.2** Claim: `Δ(H) = r(H*)` | p. 7 | Maximal degree equals rank of dual. | `#guard loopHypergraph.maxDegree = 2`, `#guard loopHypergraph.dual.rank = some 1` | `CORRECTED` | `page-018.tex:12-15`, `Chapter1/Examples.lean:116-117` | **ERRATA E4:** fails with §1.1 loop-exception degree. |
| **§1.2** Table: dual nomenclature (`H` vs `H*`) | p. 7 | `d(x)↔\|f(x)\|`, `\|e\|↔d(f(e))`, `k`-uniform ↔ `k`-regular. | — | `PARTIAL` | `page-018.tex:19-28`, grep | Only matrix transpose + Fano example; no general lemmas. |
| **§1.3.1** Def cluster: incidence, adjacency, `D(x)`, Laplacian, `L'(H)` | pp. 7–9 | `n×m` incidence matrix; `A(H)`; `D(x)=∑a_{x,y}`; `L(H)=D-A(H)`; `L'(H)=L(H)/∑D(x)`. | `incidenceMatrix`, `incidenceMatrixOfEnumeration`, `adjEntry`, `adjDegree`, `adjacencyMatrix`, `laplacianMatrix`, `normalizedLaplacian` | `DEFINED` | `page-018.tex:37-52`, `page-019.tex:21-43`, `page-020.tex:24-26`, `Chapter1/Algebra.lean:34-86,1194-1196` | `GAPS.md` §12. |
| **§1.3.1** Example: Fig. 1.4 incidence, adjacency, dual | pp. 7–8 | Matrices for Fig. 1.4; `H` has no repeats but `H*` does. | `figEdge`, `figHypergraph` + `example` proofs | `PROVED` | `page-018.tex:53-55`, `page-019.tex:8-37`, `Chapter1/Examples.lean:373-411` | Mapped via `SOURCES.md`. |
| **§1.3.1** Remark: submatrix remark | p. 8 | Incidence matrix of induced/sub/partial hypergraph is a submatrix of `H`'s. | `incidenceMatrix_submatrix` (`B1.8-remark`) | `PROVED` | `page-019.tex:19-21`, `Chapter1/Algebra.lean:1203-1249` | Uses `incidenceMatrixOfEnumeration`. |
| **§1.3.1** Claim: `A(H)` symmetric | pp. 8–9 | `a_{x,y}=a_{y,x}`, `A(H)` symmetric. | `adjEntry_symm`, `adjacencyMatrix_isSymm` | `PROVED` | `page-019.tex:27`, `page-020.tex:8`, `Chapter1/Algebra.lean:39-48,68-72` | Mapped via `SOURCES.md`. |
| **§1.3.1** Claim: `L(H)` PSD & real eigenvalues | p. 9 | Real eigenvalues; `L(H)` positive semidefinite. | `laplacianMatrix_map_posSemidef`, `normalizedLaplacian_isHermitian`, `normalizedLaplacian_posSemidef` | `PROVED` | `page-020.tex:9-10`, `Chapter1/Algebra.lean:89-102,946-1118` | Proved via pair-weight quadratic form. |
| **§1.3.1** Claim: smallest eigenvalue `μ₀ = 0` | p. 9 | Smallest eigenvalue of `L(H)` is `μ₀ = 0`. | — | `MISSING` | `page-020.tex:11`, grep | Not separately stated. |
| **§1.3.1** **Eq. (1.1):** `∑ μᵢ = Tr(L(H)) = ∑ D(xᵢ)` | p. 9 | Sum of Laplacian eigenvalues equals trace equals total weighted degree. | Inside `normalizedLaplacian_eigenvalues_bounds` (for `L'(H)`) | `PARTIAL` | `page-020.tex:15-17`, `Chapter1/Algebra.lean:1139-1183` | Unnormalized `L(H)` form not exported separately. |
| **§1.3.1** Claim: `0 ≤ λᵢ ≤ 1`, `∑ λᵢ = 1` | p. 9 | Normalized Laplacian eigenvalues form a discrete probability distribution. | `normalizedLaplacian_eigenvalues_bounds` (`B1.3.1-spectral`) | `PROVED` | `page-020.tex:33-37`, `Chapter1/Algebra.lean:1125-1187` | Adds `0 < ∑ x ∈ H.verts, H.adjDegree x`. |
| **§1.3.1** **Eq. (1.2):** `I(H) = -∑ λᵢ log₂ λᵢ` | p. 9 | Algebraic hypergraph entropy definition. | `hypergraphEntropy` | `DEFINED` | `page-020.tex:43-45`, `Chapter1/Algebra.lean:106-109` | Empty hypergraph check in `Examples.lean:415-420`. |
| **§1.3.2** Def cluster: similarity `s(A;B)`, `s(e,e')`, touching map | pp. 10–11 | Jaccard ratio via maps `f_{P(E)}, f_E`; example map `f_{P(E)}(A) = {e : V(A)∩V(e)≠∅}`. | `similarity`, `edgeSimilarity`, `edgeSimilarity_eq_similarity_singleton`, `edgeSimilarity_comm`, `touchingSets`, `touchingEdges`, `mem_touchingEdges_self` | `DEFINED` | `page-021.tex:16-62`, `Chapter1/Algebra.lean:145-182` | Mapped via `SOURCES.md`. |
| **§1.3.2** Example: Fig. 1.5 similarity values | pp. 10–11 | Explicit Jaccard similarity fractions for `H₁, H₂` in Fig. 1.5. | — | `MISSING` | `page-021.tex:55-65`, `page-022.tex:11-36`, grep | `Examples.lean` checks Fig. 1.4 instead. |
| **§1.3.2** **Proposition 1.1(a)** | pp. 11–12 | `∀(eᵢ,eⱼ), s(eᵢ,eⱼ)=0 ↔ E∩E'=∅`. | `similarity_touching_eq_zero_iff` | `PARTIAL` | `page-022.tex:39-43`, `page-023.tex:24-31`, `Chapter1/Algebra.lean:186-231` | Touching maps only, not general `f_E, f_{E'}`. Untagged. |
| **§1.3.2** **Proposition 1.1(b)** | pp. 11–12 | `∀(eᵢ,eⱼ), s(eᵢ,eⱼ)=1 → E=E'`. | `support_eq_of_similarity_touching_eq_one` | `PARTIAL` | `page-022.tex:39-43`, `page-023.tex:24-27,32-34`, `Chapter1/Algebra.lean:236-298` | Touching maps only; adds `[Nonempty ι] [Nonempty ι']`. Untagged. |
| **§1.3.2.1** Def cluster: inner product, PSD/PD, Gramian, kernel, similarity matrix | pp. 12–16 | Standard definitions; `K` is a positive-definite kernel; `M=(s(eᵢ,eⱼ))`. | `IsKernel`, `similarityMatrix` | `DEFINED` | `page-023.tex:57-79`, `page-024.tex:9-66`, `page-025.tex:38-46`, `page-027.tex:23-32`, `Chapter1/Algebra.lean:302-312` | Inner product/PSD/PD/Schur/Kronecker from Mathlib. |
| **§1.3.2.1** Claim: Gram matrix PSD; kernel ↔ Gram PD | p. 13 | Gramian is PSD; `K` is a kernel iff all Gram matrices are "positive definite". | `IsKernel.posSemidef_gram`, `posSemidef_quadratic_eq_sum` | `PARTIAL` | `page-024.tex:41,67-69`, `Chapter1/Algebra.lean:363-395` | Only forward PSD proved; book says PD for PSD. |
| **§1.3.2.1** **Theorem 1.1** | p. 14 | `M = (s(eᵢ; eⱼ))` is positive definite. | `similarityMatrix_posSemidef` (`B1.1-thm`) | `CORRECTED` | `page-025.tex:52-58`, `Chapter1/Algebra.lean:704-715` | **ERRATA E5:** book proof invalid; PSD proved via integral representation. |
| **§1.3.2.1** **Corollary 1.1** | p. 16 | The similarity `s` is a kernel. | `edgeSimilarity_isKernel` (`B1.1-cor`) | `PROVED` | `page-027.tex:19-21`, `Chapter1/Algebra.lean:718-722` | Mapped via `TAGS.md`, `blueprint`. |
| **§1.3.2.1** **Proposition 1.2** | p. 16 | `s''((eᵢ,eⱼ);(e'ᵢ,e'ⱼ)) = s(eᵢ,eⱼ) · s'(e'ᵢ,e'ⱼ)` is a kernel. | `IsKernel.tensor` (`B1.2-prop`) | `PROVED` | `page-027.tex:63-74`, `Chapter1/Algebra.lean:728-738` | General tensor product of kernels. |
| **§1.3.2.2** Def: metric space, `s̃ = 1 - s` | pp. 16–17 | Standard metric axioms; `∅∈E`, `f(∅)=∅`. | `similarityMetric`, `similarityMetric_eq` | `DEFINED` | `page-027.tex:78-80`, `page-028.tex:12-21,27`, `Chapter1/Algebra.lean:316-345` | Axioms inlined in `similarityMetric_isMetric`. |
| **§1.3.2.2** **Proposition 1.3** | p. 17 | For injective `f`, `s̃(e,e') = 1 - s(e,e')` is a metric. | `similarityMetric_isMetric` (`B1.3-prop`) | `CORRECTED` | `page-028.tex:23-28`, `Chapter1/Algebra.lean:887-939` | **ERRATA E6:** book proof unjustified; adds `hne : ∀ i, (f i).Nonempty`. |
| **§1.3.2.2** Remark: non-injective `f` gives pseudo-metric | p. 18 | If `f` is not injective, `s̃` is a pseudo-metric. | — | `MISSING` | `page-029.tex:35-37`, grep | Easy corollary of `jaccardDistance_triangle`. |
| **§1.3.3** Def cluster: morphism, category, iso, aut, transitive, symmetric | pp. 18–20 | Equality morphism `e∈E⇒f(e)∈E'`; iso `(f,π)`; `Aut(H)`; transitivity; symmetric. | `IsEdgeMorphism`, `HypergraphIso`, `Isomorphic`, `autSubgroup`, `IsVertexTransitive`, `IsEdgeTransitive`, `IsSymmetricHypergraph` | `DEFINED` | `page-029.tex:41-47`, `page-030.tex:65-81`, `page-031.tex:32-43`, `Chapter1/Algebra.lean:1258-1368` | `GAPS.md` §7. |
| **§1.3.3** Claim: hypergraphs form a category | pp. 18–19 | Category axioms for hypergraph morphisms. | `isEdgeMorphism_id`, `IsEdgeMorphism.comp` | `PARTIAL` | `page-029.tex:48-67`, `page-030.tex:55-63`, `Chapter1/Algebra.lean:1263-1282` | No `CategoryTheory.Category` instance. |
| **§1.3.3** Example: Fig. 1.6 morphism | p. 19 | Explicit map between 9-vertex and 6-vertex hypergraphs is a morphism. | — | `MISSING` | `page-030.tex:47-52`, grep | Not in `Examples.lean`. |
| **§1.3.3** Claim: equivalent iso def without repeated edges | pp. 19–20 | Without repeats, iso = bijection `f:V→V'` with `e∈E ↔ f(e)∈E'`. | — | `MISSING` | `page-030.tex:83-93`, `page-031.tex:10`, grep | Not formalised. |
| **§1.3.3** **Proposition 1.4** | p. 20 | `H ≃ H' ↔ H* ≃ H'*` (without isolated vertex). | `HypergraphIso.dualIso`, `isomorphic_dual_iff` | `PROVED` | `page-031.tex:12-15`, `Chapter1/Algebra.lean:1372-1489` | Adds `hne, hne', hv, hv'`. Untagged. |
| **§1.3.3** Claim: `Aut(H)` is a group | p. 20 | Automorphisms form a group under composition. | `autSubgroup` | `DEFINED` | `page-031.tex:33-35`, `Chapter1/Algebra.lean:1336-1354` | Group axioms via `Subgroup`. |
| **§1.3.3** Remark: edge-transitive ↔ dual vertex-transitive | p. 20 | Simple `H` is hyperedge-transitive iff `H*` is vertex-transitive. | — | `MISSING` | `page-031.tex:43-45`, grep | Not formalised. |
| **§1.4** Def: generalised hypergraph + incidence matrix | p. 20 | Hyperedges may contain vertices and other hyperedges (`≠ e`); `\|E\| × (\|V\|+\|E\|)` matrix. | `GenHypergraph`, `incidenceGenMatrix` | `DEFINED` | `page-031.tex:49-62`, `Bretto/Core.lean:39-52` | Separate type (`GAPS.md` §14). |
| **§1.4** Example: `e₁,e₂,e₃` + incidence matrix | pp. 20–21 | Explicit 3-vertex, 3-edge generalised hypergraph and its `3×6` matrix. | `bookGen` + `example` proof | `PROVED` | `page-031.tex:54-58`, `page-032.tex:13-22`, `Chapter1/Examples.lean:556-572` | Mapped via `SOURCES.md`. |

## Gap Subsections

- **§1.2** — CS meeting (`MISSING`): leave unformalised. `K_n = S(2;2;n)` (`MISSING`): add `completeUniform_two_isSteinerSystem`. `Δ(H) = r(H*)` (`CORRECTED`, E4): add loop-free theorem `maxDegree_eq_dual_rank_of_no_loops`. Dual nomenclature table (`PARTIAL`): add loop-free dual correspondence lemmas.
- **§1.3.1** — `μ₀ = 0` (`MISSING`): prove `laplacianMatrix_mulVec_one = 0` and deduce smallest eigenvalue `0`. Eq. (1.1) (`PARTIAL`): export unnormalized `laplacianMatrix_trace_eq_sum_adjDegree`.
- **§1.3.2** — Fig. 1.5 (`MISSING`): optional example. Prop 1.1(a)/(b) (`PARTIAL`): generalise to arbitrary reflexive `f, f'` and add `@[bretto]` tags. Gram/kernel iff (`PARTIAL`): add `IsKernel.of_forall_posSemidef_gram`. Thm 1.1 (`CORRECTED`, E5) & Prop 1.3 (`CORRECTED`, E6): update stale docs (`ERRATA.md`, `README.md`, `Algebra.lean:308`). Pseudo-metric remark (`MISSING`): add 5-line corollary.
- **§1.3.3** — Category (`PARTIAL`): keep as is unless needed. Fig. 1.6 (`MISSING`): optional. Iso without repeats (`MISSING`): add equivalence lemma for `HasNoRepeatedHyperedge`. Edge-transitive ⇔ dual vertex-transitive (`MISSING`): prove via `dualIso`/`dualDual`.

## Reverse Sweep & Documentation Drift

- **Orphans:** None (`Bretto/Defs.lean` is a shim; `Statements.lean` is empty). Missing `@[bretto]` tags on `similarity_touching_eq_zero_iff`, `support_eq_of_similarity_touching_eq_one`, `isomorphic_dual_iff`.
- **Doc drift:** `ERRATA.md:68-80` (E5/E6), `README.md:48,73-74`, and `Algebra.lean:307-309` still call kernel/metric proofs deferred; `GAPS.md:79-83` (§9) contradicts `GAPS.md:173-178` (§14) on `GenHypergraph`; `TAGS.md:13-14` uses `faithful` for `B1.3-prop`/`B1.3.1-spectral` despite explicit hypotheses.
- **Errata candidates:** p. 13 (`page-024.tex:67-69`) PD vs PSD for Gram matrices; p. 12 (`page-023.tex:26`) `e ∈ f_{E'}(e')` typo; p. 12 Prop 1.1(b) vacuous for `E=∅, E'≠∅`; p. 15 (`page-026.tex:19-20`) repeated `-a_{3,j}`; p. 15 missing `X ≠ 0`; p. 7 dual nomenclature fails with loops (generalises E4).
