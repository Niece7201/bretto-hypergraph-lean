# Audit: Bretto LaTeX vs Lean formalisation (Chapters 1–7)

> **Historical snapshot — 2026-12-19.** This audit was taken before commit
> `5c1ed14` (2026-12-20) and the later proof/documentation commits, which
> closed many of the `STATED`/`MISSING`/`PARTIAL` items listed here (for
> example Prop. 5.2 under the touching cover, Lemma 5.1, Lemma 5.2,
> Props. 5.3/5.5, Thm 3.4, Thm 3.2, Thm 4.1(3), Lemma 4.2, Prop. 4.3,
> Props. 4.6–4.7, and the §4.6 combinatorial Euler formula). Its counts and
> per-chapter verdicts describe the repository at that date, **not** the
> current tree. For current status use `docs/STATUS.md`, the generated
> `docs/TAGS.md`, `docs/SOURCES.md`, and `docs/FINAL_VERIFICATION_REPORT.md`
> (refreshed at `5c1ed14`). The per-page LaTeX-vs-PDF findings and the Lean
> counterexamples remain useful as evidence.

Date: 2026-12-19  
Scope: `latex/bretto/` (pages `page-012.tex`–`page-129.tex`, printed pp. 1–118) vs Lean modules under `Bretto/` imported by `Bretto.lean`.

## Methodology / evidence rules

- **Authorities (only):** book LaTeX in `latex/bretto/pages/` and Lean source in `Bretto/` (+ `Bretto.lean`). Docs/blueprint/tags were used only as mapping aids and were checked against code.
- **Status taxonomy (only):** `PROVED`, `STATED`, `DEFINED`, `PARTIAL`, `CORRECTED`, `MISSING`, `OUT-OF-SCOPE`, `UNVERIFIED`.
- **PROVED rule:** declaration inspected and no `sorry`/`admit` found in the containing proof/file context; project baseline also checked with `./scripts/check.sh` (axiom-check confirms no `sorryAx` dependence project-wide). A doc tag saying “Done/proved” was **not** treated as evidence.
- **Book-side enumeration:** every numbered Theorem/Proposition/Lemma/Corollary/Algorithm/Remark/Definition found in chapter page ranges was listed; important named-but-unnumbered definitions were noted separately per chapter (not forced into numbered rows except where the book gives a number).
- **Lean-side mapping:** blueprint `\lean{}` tag → `docs/TAGS.md` → `docs/SOURCES.md` → grep in `Bretto/ChapterN/`, `Bretto/Defs.lean`, `Bretto/Core.lean`; then the declaration was opened/read.
- **Read-only audit:** no Lean/LaTeX sources edited.

## Baseline verification

Command run: `./scripts/check.sh` (from repo root).

Result (tail): build completed successfully (`18306 jobs`), `axiom-check: 1633 declarations, no sorryAx dependence`, `check: build green; imports complete; no sorry/admit outside Statements.lean; no sorryAx dependence`.

Notes: warnings observed during build were linter/deprecation warnings in `Bretto/Chapter6/Basic.lean` and expected `declaration uses sorry` warnings in `Bretto/Chapter6/Statements.lean` (statement-only layer). No build failure.

## Page coverage / OCR note

All chapter page files exist for the audited ranges: Ch1 `012-032`, Ch2 `033-052`, Ch3 `053-066`, Ch4 `067-092`, Ch5 `093-104`, Ch6 `105-120`, Ch7 `121-129` (no missing files). `latex/bretto/PROGRESS.md` reports a completed QA pass (129/129 pages, clean build, OCR recall reviewed); no chapter/page was absent. A few book-typo/notation oddities in the LaTeX transcription are noted where relevant, but no page was treated as missing/OCR-blocking for this audit.


## 1. Executive summary

Counts are row counts from the per-chapter audit tables (one row per audited book item/definition group; includes named-but-unnumbered definitions where they were tracked as rows, plus numbered theorems/propositions/lemmas/corollaries/algorithms/remarks/definitions). "Formalized" = `PROVED + STATED + DEFINED + PARTIAL + CORRECTED` (has some Lean counterpart).

| Chapter | Total rows | PROVED | STATED | DEFINED | PARTIAL | CORRECTED | MISSING | OUT-OF-SCOPE | UNVERIFIED | Formalized (P+S+D+Pa+C) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 21 | 5 | 0 | 9 | 0 | 6 | 1 | 0 | 0 | 20 (95%) |
| 2 | 30 | 13 | 0 | 10 | 3 | 1 | 2 | 1 | 0 | 27 (90%) |
| 3 | 33 | 11 | 2 | 10 | 1 | 2 | 4 | 3 | 0 | 26 (78%) |
| 4 | 60 | 7 | 21 | 15 | 2 | 3 | 10 | 2 | 0 | 48 (80%) |
| 5 | 17 | 1 | 0 | 3 | 4 | 1 | 8 | 0 | 0 | 9 (52%) |
| 6 | 33 | 1 | 8 | 18 | 0 | 2 | 3 | 1 | 0 | 29 (87%) |
| 7 | 11 | 0 | 0 | 7 | 1 | 0 | 3 | 0 | 0 | 8 (72%) |
| **All** | **205** | **38** | **31** | **72** | **11** | **15** | **31** | **7** | **0** | **167 (81%)** |

### Top 10 gaps (ranked by severity)

1. **Ch4 Theorem 4.8 / Lemma 4.3 / Prop 4.8 chain (E1, corrected but unproved/missing).** Book proof is wrong for plain balanced hypergraphs; Lean correctly states Thm 4.8 for `IsTotallyBalanced` but it is `STATED` (`sorry`) and Lemma 4.3 is `MISSING`. This blocks a clean balanced/subtree story. (Ch4, E1)
2. **Ch3 Theorem 3.4 is materially weakened despite being tagged proved.** `exists_isKPartition_rank_sum_of_isEdgeTransitive` proves only the trivial one-part partition and uses hyperedge-transitivity for (ii), not the book's auxiliary-hypergraph/vertex-transitive component decomposition. This is a fidelity overclaim risk. (`Chapter3/Basic.lean:1061+`, TAGS `B3.4-thm`)
3. **Ch6 Proposition 6.2 was false as stated; corrected form is proved but the surrounding Chapter 6 results remain mostly `STATED`.** Lemma 6.1, Prop 6.3, Thm 6.1, Lemma 6.2, Prop 6.4, Lemma 6.3, Prop 6.5, Cor 6.1 (forward), Thm 6.3 are all `sorry` in `Chapter6/Statements.lean`. (E8/E9 context)
4. **Ch4 acyclicity equivalences are definition-rich but proof-poor.** Thm 4.12 (a<=>(b)/(c)/(d)/(e)), Thm 4.13 (a<=>(b)/(c)), Prop 4.10/4.11, Cor 4.3, co-arboreal characterization are all `STATED`. These are central structural results.
5. **Ch4 normal/perfect chain is mostly `STATED`.** Thm 4.9, 4.10, 4.11, Prop 4.9 full equivalence, Cor 4.2 are unproved (only Prop 4.9 Helly direction and Remark 4.2 chordal/bipartite are proved). 
6. **Ch5 reduction algorithms/results are largely missing/partial.** Algorithm 6/8 only modeled abstractly; Prop 5.1/5.2 are partial/corrected; Lemma 5.1/5.2, Prop 5.3/5.5, Algorithms 7/9, iterated reduction missing. E7 glyph is handled.
7. **Ch3 Theorem 3.2 remains `STATED` and book-false without the E11 correction.** Lean states corrected connected form (good) but no proof.
8. **Ch2 Proposition 2.3 is only partially formalized.** Lean proves the intersection bound (`dual_star_inter_card_le_one`) but not the book's false-as-stated "dual is linear" claim (E3); docs should avoid implying full Prop 2.3 proved.
9. **Doc drift: SOURCES/TAGS/Statements headers are stale in several places.** E.g. Ch4 Thm 4.4 listed as Stated in `docs/SOURCES.md` but proved in `Chapter4/Basic.lean`; Ch3 Lemma 3.1 last part listed as Stated in SOURCES but proved; Ch2 `Statements.lean` header says "sorry form" though no deferred statements remain; Prop 2.4/2.8 Ch2 trace row is stale.
10. **Chapter 7 is modelling-only with no proved theorems.** Expected for a survey chapter, but Algorithm 10 / partitioning `P` / §7.1.3/7.1.5 have no formal counterparts (mostly intentional).


## 2. Per-chapter audit (full tables)

Full per-chapter detail is also in `docs/audit/ch1-2.md`, `docs/audit/ch3-4.md`, `docs/audit/ch5-7.md`.

## Chapter 1

Scope audited: `latex/bretto/pages/page-012.tex`–`page-032.tex` (printed pp. 1–21), Lean `Bretto/Core.lean`, `Bretto/Defs.lean`, `Bretto/Chapter1/Algebra.lean`, `Bretto/Chapter1/Examples.lean`, `Bretto/Chapter1/Statements.lean`, blueprint `blueprint/src/ch1.tex`, docs `SOURCES/TAGS/GAPS/ERRATA.md`.

Named-but-unnumbered definitions/items (not numbered in book, tracked separately): hypergraph/order/size (`page-012.tex:16-20`), empty/trivial hypergraph (`page-012.tex:22-35`), isolated vertex/loop/adjacent/incident (`page-013.tex:19-27`), induced subhypergraph/subhypergraph/partial hypergraph/star/degree/Δ/regular (`page-013.tex:29-66`), no-repeated-hyperedge/rank/co-rank/k-uniform (`page-014.tex:3-10`), Fano hypergraph example (`page-014.tex:31-45`), Steiner system/S(t;k;n)/STS (`page-014.tex:47-59`), linear space/trivial linear space/simple(Bretto)/linear (`page-014.tex:61-73`), Algorithm 1 SimpleHypergraph (`page-015.tex:15-36`), path/cycle/length/connected/distance/diameter/component (`page-015.tex:38-57`, `page-016.tex:11-35`), hereditary/hereditary closure/complete/K_n^k (`page-017.tex:15-36`), dual (`page-017.tex:37-60`), incidence/adjacency/laplacian/normalized Laplacian/entropy Eq. (1.1)-(1.2) (`page-018.tex:46-73`, `page-019.tex:31-56`, `page-020.tex:21-56`), similarity/kernel/Gram/Schur/Kronecker (`page-021.tex:26-65`, `page-023.tex:52-80`, `page-024.tex:1-66`, `page-025.tex:35-56`, `page-027.tex:20-35`), morphism/category/isomorphism/automorphism/transitive/symmetric (`page-029.tex:45-67`, `page-030.tex:35-70`, `page-031.tex:20-39`), generalized hypergraph/§1.4 example (`page-031.tex:41-56`, `page-032.tex:5-18`).

| Book item | Page | Book statement (paraphrase) | Lean declaration(s) | Status | Evidence (book:line, lean:line) | Notes |
|---|---:|---|---|---|---|---|
| §1.1 def. hypergraph `H=(V;(e_i)_{i∈I})` | 1 | Indexed finite family of subsets (hyperedges) on finite vertex set; order/size. | `Bretto.MultiHypergraph`, `order`, `size`, `edge`, `edge_subset_verts` | DEFINED | `page-012.tex:16-20`, `Core.lean:29-67` | Standing assumptions are predicates (`SatisfiesStandingAssumptions`, `Core.lean:454-456`), not fields. |
| §1.1 empty/trivial hypergraph | 1 | Empty: `V=∅,E=∅`; trivial: `V≠∅,E=∅`. | `IsEmptyHypergraph`, `IsTrivialHypergraph` | DEFINED | `page-012.tex:22-35`, `Core.lean:83-90` | Representable because standing assumptions are not structure fields. |
| §1.1 isolated vertex / no isolated vertex | 2 | `x` isolated if `x ∈ V \\ ⋃e_i`; hypergraph without isolated vertex if union is `V`. | `IsIsolatedVertex`, `IsWithoutIsolatedVertex`, `edgeUnion` | DEFINED | `page-013.tex:19-23`, `Core.lean:78-99` | — |
| §1.1 loop/adjacent/incident | 2 | Loop is edge of cardinality 1; adjacency by common edge (loop => self-adjacent); incident edges have nonempty intersection. | `IsLoop`, `Adjacent`, `IncidentHyperedges` | DEFINED | `page-013.tex:24-28`, `Core.lean:101-113` | — |
| §1.1 induced subhypergraph `H(V')` | 2 | Traces on `V'`, keep nonempty traces that are loops or have size ≥2; may be multiset / may add emptyset by remark. | `trace`, `inducedIndices`, `induced` | CORRECTED | `page-013.tex:29-39`, `Core.lean:115-135`; `docs/GAPS.md:19-26` | Lean keeps multiplicity by index and drops empty traces; it does **not** add `∅` (would violate standing assumption). Convention recorded in GAPS §2. |
| §1.1 subhypergraph / partial hypergraph | 2 | Subhypergraph on `V'` uses edges contained in `V'`; partial hypergraph generated by `J` keeps `e_j, j∈J`. | `subhypergraphIndices`, `subhypergraph`, `IsSubhypergraph`, `partialHypergraph` | DEFINED | `page-013.tex:40-52`, `Core.lean:137-167` | `partialHypergraph` fixes vertex set as edge union (`V'=⋃_{j∈J}e_j`), which is within Bretto's allowance. |
| §1.1 star / degree / Δ / regular | 2 | Star `H(x)`; degree `|J|` except loop gets degree 2; max degree `Δ(H)`; k-regular/regular. | `star`, `loopIndices`, `degree`, `maxDegree`, `IsKRegular`, `IsRegular` | CORRECTED | `page-013.tex:54-66`, `Core.lean:169-194`; `docs/GAPS.md:10-17`, `docs/ERRATA.md E4` | Loop exception encoded per index (`degree = |star| + |loopIndices|`), including repeated loops (GAPS §1). Makes Bretto's later `Δ(H)=r(H*)` false for loops (E4). |
| §1.1 no repeated hyperedge / rank / co-rank / k-uniform | 3 | Injective edge family; rank max cardinality, co-rank min; uniform when equal. | `HasNoRepeatedHyperedge`, `edgeCardinalities`, `rank`, `coRank`, `IsKUniform` | CORRECTED | `page-014.tex:3-10`, `Core.lean:197-224`; `docs/GAPS.md:35-41` | `rank/coRank` are `Option ℕ` (`none` for empty index set); `IsKUniform k` requires `some k` (GAPS §4). |
| §1.2 Fano plane example | 3 | 7 vertices, 7 lines `013,045,026,124,346,235,156`, 3-uniform. | `Bretto.Examples.fanoEdge`, `fanoHypergraph` | PROVED | `page-014.tex:31-45`, `Chapter1/Examples.lean:79-193` | Example facts checked by `#guard`/`example`; no `sorry` in file. |
| §1.2 Steiner system `S(t;k;n)` / STS | 3 | k-uniform, order n, every t-subset in exactly one edge; STS is `S(2;3;n)`. | `IsSteinerSystem` | DEFINED | `page-014.tex:47-59`, `Core.lean:256-265` | Formalized as predicate. |
| §1.2 linear space / trivial linear space | 3 | Each pair in exactly one edge; no empty/singleton edges; trivial has one edge containing all vertices. | `IsLinearSpace`, `IsTrivialLinearSpace` | DEFINED | `page-014.tex:61-68`, `Core.lean:244-254` | Matches text. |
| §1.2 simple (Bretto) / linear hypergraph | 3 | Simple: `e_i ⊆ e_j => i=j` (antichain); linear: simple and pairwise intersections size ≤1. | `IsSimpleHypergraph`, `IsSimpleHypergraph.hasNoRepeatedHyperedge`, `IsLinear` | PROVED | `page-014.tex:70-73`, `Core.lean:227-242` | `hasNoRepeatedHyperedge` proved. Terminology differs from modern "simple hypergraph" (GAPS §3), documented in code/docs. |
| §1.2.1 Algorithm 1 Simple Reduction | 4 | Imperative algorithm removing included hyperedges. | *(none)* | MISSING | `page-015.tex:15-36`, `docs/SOURCES.md:52` | Deliberately not formalized as executable algorithm. |
| §1.2 path/cycle/connected/distance/diameter/component | 4-5 | Alternating path with distinct vertices/edges; cycle when closed; distance min path length, `∞` disconnected; diameter max distance; components as equivalence classes. | `PathData`, `HasPathOfLength`, `IsCyclePath`, `WalkIn`, `WalkIn.append/symm`, `SameComponent`, `components`, `IsConnected`, `dist`, `dist_le_of_walk`, `dist_self`, `dist_comm`, `diameter` | CORRECTED | `page-015.tex:38-57`, `page-016.tex:11-35`, `page-017.tex:1-12`, `Core.lean:312-456`; `docs/GAPS.md:71-78,90-100` | Two representations: walk-based connectivity/distance and `PathData` with Bretto distinctness. `PathData` allows length-0 reflexive path (GAPS §10). Distance uses `ℕ∞` (GAPS §8). No proved equivalence `PathData`↔`WalkIn` yet. |
| §1.2 hereditary / hereditary closure / complete / `K_n^k` | 6 | Hereditary: every nonempty subset of an edge is an edge; closure smallest hereditary containing H; complete `P(V)\{∅}`; complete k-uniform `P_k(V)`. | `IsHereditary`, `hereditaryClosure`, `IsComplete`, `completeUniform` | DEFINED | `page-017.tex:15-36`, `Core.lean:269-307` | `IsComplete` quantifies over subsets of `H.verts` and requires unique indexed edge. |
| §1.2 dual `H*` | 6-7 | Dual vertices biject with edges; dual edges are stars/incidence sets; `(H*)*=H` and matrix transpose relation stated. | `dual`, `incidenceMatrix_dual_transpose` | CORRECTED | `page-017.tex:37-65`, `page-018.tex:1-10`, `Core.lean:289-294`, `Algebra.lean:123-156` | Lean uses edge-index type `ι` as dual vertex type (preserves multiplicity) rather than support identification (GAPS §6). Book's `Δ(H)=r(H*)` not formalized as theorem; counterexample noted for loop case (E4). |
| §1.3.1 incidence matrix / adjacency / Laplacian / entropy | 7-9 | Incidence matrix `A=(a_ij)`; adjacency `a_{x,y}` count of common edges, `a_{x,x}=0`; Laplacian `L=D-A`; normalized eigenvalues give entropy `I(H)`. | `incidenceMatrix`, `adjEntry`, `adjDegree`, `adjacencyMatrix`, `laplacianMatrix`, `normalizedLaplacian`, `hypergraphEntropy`, `adjEntry_symm`, `adjacencyMatrix_isSymm`, `normalizedLaplacian_isHermitian`, `normalizedLaplacian_posSemidef`, `normalizedLaplacian_eigenvalues_bounds` | PROVED | `page-018.tex:46-73`, `page-019.tex:31-56`, `page-020.tex:21-56`, `Algebra.lean:34-1175` | Spectral bounds proved under explicit positive-total-degree hypothesis (GAPS §12). No `sorry` in Algebra.lean. |
| §1.3.1 submatrix remark (incidence of induced/sub/partial) | 8 | "Incidence matrix of any induced subhypergraph (resp. subhypergraph, partial hypergraph) ... is a submatrix..." | `incidenceMatrixOfEnumeration`, `incidenceMatrix_submatrix` | PROVED | `page-019.tex:31-35`, `Algebra.lean:1194-1256`; TAGS `B1.8-remark` | Proved for subtype enumerations. |
| §1.3.2 similarity / touching example / Proposition 1.1 | 10-12 | General similarity `s(A,B)=|F(A)∩F'(B)|/|F(A)∪F'(B)|`; edge similarity; touching function example; Proposition 1.1. | `similarity`, `edgeSimilarity`, `edgeSimilarity_eq_similarity_singleton`, `edgeSimilarity_comm`, `touchingSets`, `touchingEdges`, `mem_touchingEdges_self`, `similarity_touching_eq_zero_iff`, `support_eq_of_similarity_touching_eq_one` | PROVED | `page-021.tex:26-65`, `page-022.tex:36-67`, `page-023.tex:5-49`, `Algebra.lean:158-300` | Prop 1.1(b) has explicit `Nonempty` side conditions (TAGS/GAPS). |
| §1.3.2.1 kernel / Theorem 1.1 / Corollary 1.1 / Proposition 1.2 | 13-16 | Positive-definite kernel definition; similarity matrix `M` positive definite (Thm 1.1); `s` is kernel (Cor 1.1); tensor product gives kernel (Prop 1.2). | `IsKernel`, `similarityMatrix`, `IsKernel.posSemidef_gram`, `similarityMatrix_posSemidef`, `edgeSimilarity_isKernel`, `IsKernel.tensor` | CORRECTED | `page-024.tex:37-67`, `page-025.tex:47-75`, `page-027.tex:1-70`, `Algebra.lean:302-743`; `docs/ERRATA.md E5` | Book proof of Thm 1.1 invalid (Schur applied to non-symmetric matrices). Lean proves PSD/kernel form by integral Jaccard representation; strict PD false without injectivity/nonempty values. |
| §1.3.2.2 metric / Proposition 1.3 | 17-18 | `\tilde s(e,e')=1-s(e,e')` is a metric under injective map; proof gives symmetric-difference ratio. | `similarityMetric`, `similarityMetric_eq`, `jaccardDistance_triangle`, `similarityMetric_isMetric` | CORRECTED | `page-027.tex:72-83`, `page-028.tex:17-78`, `page-029.tex:3-34`, `Algebra.lean:321-944`; `docs/ERRATA.md E6` | Book triangle step unjustified. Lean proves metric under explicit injective + nonempty-value hypotheses. |
| §1.3.3 morphism/category/isomorphism/automorphism/transitivity | 18-20 | Morphism maps edges to edges; category remark; isomorphism; automorphism group; vertex/edge/symmetric transitive. | `IsEdgeMorphism`, `isEdgeMorphism_id`, `IsEdgeMorphism.comp`, `HypergraphIso`, `Isomorphic`, `HypergraphIso.refl/symm/trans`, `autSubgroup`, `IsVertexTransitive`, `IsEdgeTransitive`, `IsSymmetricHypergraph` | DEFINED | `page-029.tex:45-67`, `page-030.tex:35-70`, `page-031.tex:20-39`, `Algebra.lean:1258-1370` | Category recorded as morphism/id/comp lemmas, not a `CategoryTheory` instance. |
| Proposition 1.4 (iso iff dual iso) | 20 | `H ≃ H'` iff `H* ≃ H'*` (without isolated vertex in text). | `HypergraphIso.dualIso`, `HypergraphIso.dualDual`, `isomorphic_dual_iff` | PROVED | `page-031.tex:3-18`, `Algebra.lean:1372-1478` | Lean proof uses index/vertex equivalence and subtype-attach encoding; no `sorry`. Statement in code does not require isolated-vertex hypothesis explicitly; book states it. |
| §1.4 generalized hypergraph / incidence matrix | 20-21 | Hyperedge may contain vertices and other hyperedges; incidence matrix is `|E| x (|V|+|E|)`. | `Bretto.GenHypergraph`, `Bretto.incidenceGenMatrix` | DEFINED | `page-031.tex:41-56`, `page-032.tex:5-18`, `Core.lean:39-57` | Separate representation (not retrofit of `MultiHypergraph`), matching GAPS §14. |

### Gaps
- `MISSING` §1.2.1 Algorithm 1 (`page-015.tex:15-36`): no Lean algorithm/proof. Recommendation: keep out of scope unless an executable simplification API is needed.
- `PARTIAL` Path/cycle theory (`Core.lean:419-439`): `PathData`/`WalkIn` both exist but no theorem connecting them. Recommendation: prove shortest-walk-to-path and path-to-walk lemmas when needed.
- `CORRECTED` induced subhypergraph (`page-013.tex:33-39`): no emptyset insertion; index-retention convention.
- `CORRECTED` loop degree / repeated loops (`page-013.tex:54-60`): per-loop-index +2 convention (E4 context).
- `CORRECTED` rank/co-rank empty index set (`page-014.tex:7-10`): `Option ℕ`.
- `CORRECTED` Thm 1.1 / Cor 1.1 / Prop 1.2 / Prop 1.3 (`page-025.tex:47-75`, `page-028.tex:17-78`): proof repairs + explicit hypotheses.

### Reverse trace
- `Bretto.decidableExistsUniqueFintype` (`Core.lean:18-21`) — infrastructure.
- `support`, `edgeMultiset` (`Core.lean:70-76`) — derived views.
- `loopIndices` (`Core.lean:173-175`) — loop-degree helper.
- `IsSubhypergraph` (`Core.lean:153-157`) — relation-form convenience.
- `sameComponentSetoid/components` and walk/path helper lemmas (`Core.lean:312-418`) — connectivity packaging.
- `enumEquivSubtype` (`Algebra.lean:112-121`) — enumeration plumbing.
- `IsKernel.posSemidef_*`, `jaccard_eq_integral`, `isKernel_jaccard`, `jaccardDistance_triangle` (`Algebra.lean`) — proof infrastructure for Thm 1.1/Cor 1.1/Prop 1.3.
- `normalizedLaplacian_posSemidef` / spectral helpers (`Algebra.lean`) — proof infrastructure.
- `Bretto.Examples.*` (`Chapter1/Examples.lean`) — executable tests/examples.

### Doc drift / errata notes
- `Bretto/Chapter1/Statements.lean` says no Chapter 1 statements remain deferred and all listed items are proved in `Algebra.lean`; this matches the scanned files (no `sorry` in `Bretto/Core.lean`, `Defs.lean`, `Chapter1/Algebra.lean`, `Chapter1/Examples.lean`, `Chapter1/Statements.lean`).
- `docs/SOURCES.md` omits Proposition 1.4 (`isomorphic_dual_iff`) as a numbered book-item trace entry; Lean code has it proved (`Algebra.lean:1452-1478`). Blueprint `blueprint/src/ch1.tex` also omits Prop 1.4.
- ERRATA covered: E4 (loop-degree vs `Δ(H)=r(H*)`), E5 (Thm 1.1 proof invalid), E6 (Prop 1.3 triangle gap).
- Minor source typos in TeX (Fig. 1.5 labels, Prop 1.3 extra parenthesis) not formalization issues.

## Chapter 2

Scope audited: `latex/bretto/pages/page-033.tex`–`page-052.tex` (printed pp. 23–42), Lean `Bretto/Chapter2/Graphs.lean`, `Bretto/Chapter2/Helly.lean`, `Bretto/Chapter2/Transversal.lean`, `Bretto/Chapter2/LinearSpaces.lean`, `Bretto/Chapter2/Examples.lean`, `Bretto/Chapter2/Statements.lean`, blueprint `blueprint/src/ch2.tex`, docs `SOURCES/TAGS/GAPS/ERRATA.md`.

Named-but-unnumbered definitions/items: multigraph/graph/neighborhood/complete graph/clique/clique number/bipartite (`page-033.tex:20-40`, `page-034.tex:1-11`), line graph/2-section/generalized 2-section/incidence graph/edge degree/neighborhood hypergraph (`page-034.tex:24-43`, `page-035.tex:26-41`, `page-037.tex:17-26`, `page-038.tex:39-49`), intersecting family/star/triangle/Δ₀ (`page-039.tex:40-47`, `page-040.tex:3-15`), Helly/strong Helly (`page-040.tex:21-33`), subtree hypergraph/dual subtree hypergraph (`page-043.tex:14-40`, `page-045.tex:19-25`), conformal (`page-045.tex:35-39`), stable/strong stable/transversal/matching/hyperedge cover and numbers (`page-047.tex:10-46`), König/dual König (`page-049.tex:31-47`).

| Book item | Page | Book statement (paraphrase) | Lean declaration(s) | Status | Evidence (book:line, lean:line) | Notes |
|---|---:|---|---|---|---|---|
| §2.1.1 multigraph/graph | 23 | Multigraph: rank ≤2; graph: simple (Bretto), no loop. | `IsMultigraph`, `IsGraph`, `IsGraph.card_eq_two` | DEFINED | `page-033.tex:20-25`, `Graphs.lean:30-48` | Lean `IsGraph` also requires nonempty edge and uses Bretto-simple antichain. |
| §2.1.1 neighborhood / open neighborhood | 23 | `Γ(x)` adjacent vertices; `Γ(A)=⋃Γ(x)`; `Γ^o(A)=Γ(A)\A`. | `neighborSet`, `neighborhood`, `openNeighborhood` | DEFINED | `page-033.tex:25-40`, `Graphs.lean:49-60` | — |
| §2.1.1 complete graph / clique / clique number / bipartite | 24 | Complete graph by all pairs; clique is complete subgraph; `ω(Γ)` max clique size; bipartite by 2-partition. | `IsCompleteGraph`, `IsClique`, `cliqueNumber`, `IsBipartite` | DEFINED | `page-034.tex:3-11`, `Graphs.lean:62-83` | `cliqueNumber` is noncomputable sup over finset cliques. |
| §2.1.2 line graph `L(H)` | 24 | Vertices are hyperedges/indices; adjacent when intersection nonempty. | `lineGraph` | DEFINED | `page-034.tex:24-31`, `Graphs.lean:88-97` | Uses index type. |
| Lemma 2.1 | 24 | `H` connected iff `L(H)` connected. | `isConnected_lineGraph_iff` (+ `WalkIn.toLineGraph/ofLineGraph`) | PROVED | `page-034.tex:35-38`, `Graphs.lean:363-452`; blueprint `B2.1-lemma` | Adds necessary hypotheses: no empty hyperedge and no isolated vertex (GAPS §13). |
| Proposition 2.1 | 24 | Any nontrivial graph is line graph of a linear hypergraph. | `graphLinePreimage`, `graphLinePreimage_isLinear` | PROVED | `page-034.tex:39-60`, `page-035.tex:20-26`, `Graphs.lean:229-361`; blueprint `B2.1-prop` | Adjacency-level construction with dummy point; fidelity `convention`. |
| §2.1.2 2-section / generalized 2-section | 25-26 | `[H]_2` pairs in common hyperedge; `G[H]_2` labeled multigraph with count `∑ (|e_i| choose 2)`. | `twoSection`, `genTwoSection`, `genTwoSection_size` | PROVED | `page-035.tex:28-41`, `page-036.tex:28-33`, `Graphs.lean:99-142` | Size identity proved. |
| §2.1.2 incidence graph / edge degree | 27 | `IG(H)` bipartite on `V ⊔ E`; degree of hyperedge is cardinality. | `incidenceGraph`, `edgeDegree` | DEFINED | `page-037.tex:17-26`, `Graphs.lean:81-158` | — |
| Proposition 2.2 | 27 | `∑_{x∈V} d(x)=∑_{e∈E} d(e)`. | `sum_star_card_eq_sum_edge_card` | CORRECTED | `page-037.tex:28-41`, `Graphs.lean:176-195`; `docs/ERRATA.md E2` | Book uses loop-exception degree (false for loops); Lean proves star-cardinality/incidence form. |
| §2.1.2 neighborhood hypergraph `H_Γ` | 28 | `H_Γ=(V,(e_x={x}∪Γ(x))_{x∈V})`, also dedup version. | `neighborhoodHypergraph` | PARTIAL | `page-038.tex:39-51`, `Graphs.lean:160-174` | Indexed version only; deduplicated support version not defined. |
| Proposition 2.3 | 28 | Dual of linear hypergraph without isolated vertex is linear. | `dual_star_inter_card_le_one` (intersection part) | PARTIAL | `page-038.tex:19-37`, `Graphs.lean:197-227`; `docs/ERRATA.md E3` | Only intersection bound proved. Full Bretto linearity of dual fails for true twins (dual simplicity). |
| §2.2.1 intersecting family / Δ₀ / Δ | 29-30 | Pairwise-intersecting family; max size `Δ₀(H)`; star gives `Δ₀(H)≥Δ(H)`. | `IsIntersectingFamily`, `intersectingNumber`, `maxStarCard`, `star_isIntersectingFamily`, `maxStarCard_le_intersectingNumber` | PROVED | `page-039.tex:40-47`, `page-040.tex:3-15`, `Helly.lean:31-80` | Uses `maxStarCard` for Bretto's §2.2 `Δ(H)` (star cardinality). |
| §2.2.2 Helly / strong Helly | 30 | Helly: every intersecting family has common point; strong Helly: every induced subhypergraph Helly. | `IsHelly`, `HasStrongHellyProperty` | DEFINED | `page-040.tex:21-33`, `Helly.lean:40-48` | — |
| Theorem 2.1 | 30-31 | Strong Helly iff every 3 vertices / 3 hyperedges triple has common point among those vertices. | `hasStrongHellyProperty_iff_triple` | PROVED | `page-040.tex:39-62`, `page-041.tex:18-37`, `Helly.lean:473-715`; blueprint `B2.1-thm` | No `sorry`. |
| Algorithm 2 StrongHelly | 32 | Algorithm from generalized 2-section. | *(none)* | MISSING | `page-042.tex:14-31` | Algorithm out of scope. |
| Algorithm 3 Helly | 32 | Gilmore-based algorithm. | *(none)* | MISSING | `page-042.tex:35-60` | Algorithm out of scope. |
| Corollary 2.1 (Gilmore) | 32 | Helly iff for any three vertices, hyperedges containing at least two of them intersect. | `isHelly_iff_gilmore` | PROVED | `page-042.tex:5-11`, `Helly.lean:717-846`; blueprint `B2.1-cor` | Lean adds `verts.Nonempty` hypothesis (empty-family counterexample documented). |
| §2.3 subtree hypergraph | 33 | Tree on V with every hyperedge inducing a subtree. | `IsSubtreeHypergraph` | DEFINED | `page-043.tex:14-40`, `Helly.lean:82-88` | Host tree on `↥H.verts`. |
| Proposition 2.4 | 34 | Subtree hypergraph associated with a tree has Helly property. | `IsSubtreeHypergraph.isHelly` | PROVED | `page-044.tex:10-27`, `Helly.lean:306-471`; blueprint `B2.4-prop` | Proof uses tree median. |
| Proposition 2.5 | 34-35 | Line graph of subtree hypergraph is chordal. | `IsSubtreeHypergraph.isChordal_lineGraph` | PROVED | `page-044.tex:28-65`, `page-045.tex:5-11`, `Helly.lean:1319-1457`; blueprint `B2.5-prop` | Proved. |
| Theorem 2.2 | 35 | Subtree hypergraph iff Helly and line graph chordal. | `isSubtreeHypergraph_iff_isHelly_and_isChordal_lineGraph` | PROVED | `page-045.tex:15-18`, `Helly.lean` (tagged `B2.2-thm`); blueprint `B2.2-thm` | Tagged proved in TAGS/blueprint; no `sorry` in Chapter2 source files. Statement has strengthened hypotheses noted in TAGS (nonempty-edge, chordality `a != b`). |
| §2.3 dual subtree hypergraph / Corollary 2.2 | 35 | Dual of subtree hypergraph concept; conformal + chordal 2-section iff dual is subtree hypergraph. | `IsDualSubtreeHypergraph`, `isDualSubtreeHypergraph_iff_isConformal_and_isChordal_twoSection` | PROVED | `page-045.tex:19-33`, `Helly.lean:89-91`, `Transversal.lean:754-781`; blueprint `B2.2-cor` | Proved with explicit standing assumptions. |
| §2.4 conformal hypergraph | 35 | Every maximal clique of 2-section is a hyperedge. | `IsConformal`, `IsTwoSectionClique`, `IsMaximalTwoSectionClique` | DEFINED | `page-045.tex:35-53`, `Helly.lean:95-108` | — |
| Proposition 2.6 | 36 | Conformal iff dual has Helly property. | `isConformal_iff_isHelly_dual` | PROVED | `page-046.tex:12-49`, `Transversal.lean:379-435`; blueprint `B2.6-prop` | Adds side conditions (`[Nonempty ι]`, `IsWithoutIsolatedVertex`). |
| Proposition 2.7 | 36 | `L(H) ≃ [H*]_2`; equivalence (i)-(ii). | `lineGraphIsoDualTwoSection` | PARTIAL | `page-046.tex:51-83`, `Transversal.lean:437-473`; blueprint `B2.7-iso` | Isomorphism proved. The second equivalence (Helly of `H` iff maximal hyperedges of `H*` are maximal cliques of `Γ=L(H)`) is not stated as a separate theorem. |
| §2.5 stable/strong stable/transversal/matching/cover and numbers | 37 | Definitions of stable, strong stable, transversal, matching, hyperedge cover and α,α',τ,ν,ρ. | `IsStableSet`, `IsStrongStableSet`, `IsTransversal`, `IsMatching`, `IsHyperedgeCover`, `stabilityNumber`, `strongStabilityNumber`, `transversalNumber`, `matchingNumber`, `coveringNumber` | DEFINED | `page-047.tex:10-46`, `Transversal.lean:30-79` | Numbers use `Finset.sup`/`min` with `0` default conventions. |
| §2.5.1 Examples (1)-(2) | 38 | Scheduling/engineering applications. | *(none)* | OUT-OF-SCOPE | `page-048.tex:12-37` | Narrative examples. |
| Lemma 2.2 (i)-(iv) | 38-39 | `ν(H)≤τ(H)`, `ρ(H)=τ(H*)`, `α'(H)=ν(H*)`, `α'(H)≤ρ(H)`. | `matching_card_le_transversal_card`, `matchingNumber_le_transversalNumber`, `isHyperedgeCover_iff_isTransversal_dual`, `coveringNumber_eq_transversalNumber_dual`, `strongStabilityNumber_eq_matchingNumber_dual`, `strongStability_le_coveringNumber` | PROVED | `page-048.tex:39-79`, `page-049.tex:5-29`, `Transversal.lean:95-345`; blueprint `B2.2-lemma-*` | Proofs formalized; some parts require no-empty-edge/no-isolated-vertex hypotheses (explicit in Lean). |
| §2.6 König / dual König property | 39 | `ν(H)=τ(H)` and `α'(H)=ρ(H)`. | `HasKonigProperty`, `HasDualKonigProperty`, `hasDualKonigProperty_iff` | DEFINED | `page-049.tex:31-47`, `Transversal.lean:83-353` | Dual equivalence proved under no-isolated-vertex assumption. |
| Proposition 2.8 | 39-41 | Subtree hypergraph associated with a tree has König property. | `IsSubtreeHypergraph.hasKonigProperty` | PROVED | `page-049.tex:56-83`, `page-050.tex:13-46`, `page-051.tex:5-35`, `Transversal.lean:811+`; blueprint `B2.8-prop` | Tagged proved in TAGS/SOURCES; no `sorry` in Chapter2 source files. |
| Theorem 2.3 | 41-42 | Nontrivial linear space with `n` vertices and `m` edges has `m>=n`. | `IsLinearSpace.order_le_size` | PROVED | `page-051.tex:41-75`, `page-052.tex:5-31`, `LinearSpaces.lean:36-308`; blueprint `B2.3-thm` | No `sorry`. |

### Gaps
- `MISSING` Algorithm 2/3 (`page-042.tex:14-60`): no executable Lean algorithms.
- `PARTIAL` Proposition 2.3 (`page-038.tex:19-37`): only intersection bound formalized, not "dual is linear".
- `PARTIAL` Neighborhood hypergraph deduplicated variant (`page-038.tex:45-51`): indexed version only.
- `PARTIAL` Proposition 2.7(ii) equivalence (`page-046.tex:67-83`): isomorphism proved, but not maximal-hyperedges/maximal-cliques equivalence.
- `UNVERIFIED` Theorem 2.2 full statement-body proof details were not re-walked line-by-line in this pass (tagged proved, no `sorry` in file); statement hypotheses should be treated as the authoritative Lean form.

### Reverse trace
- `graphLinePreimage` support lemmas / walk-lifting helpers (`Graphs.lean`) — infrastructure for Prop 2.1 and Lemma 2.1.
- Tree-median/leaf/chordal graph machinery (`Helly.lean`) — infrastructure for Prop 2.4/2.5/Thm 2.2.
- `IsChordal*`, `graphOfHypergraph`, Dirac/chordal-graph machinery (`Helly.lean`) — used by Ch2/Ch4.
- `exists_transversal_card_eq`, `exists_cover_card_eq`, dual edge-degree helpers (`Transversal.lean`) — finite-optimum infrastructure.
- `exists_isMaximalTwoSectionClique_sup` (`Transversal.lean`) — Prop 2.6 infrastructure.
- Chordality transfer/dual-dual lemmas (`Transversal.lean`) — Cor 2.2 / duality.
- `Bretto.Examples` Ch2 tests (`Chapter2/Examples.lean`) — executable checks.

### Doc drift / errata notes
- No `sorry`/`admit` proof terms found in `Bretto/Chapter2/{Graphs,Helly,LinearSpaces,Transversal,Examples,Statements}.lean`.
- `Bretto/Chapter2/Statements.lean` header is stale/confusing ("These are in `sorry` form..." while also saying no Chapter 2 statements remain deferred). There are no deferred statements in the file.
- `docs/SOURCES.md` marks Prop 2.4/2.8 as Stated in older rows but also notes later they are proved; current row at top says Stated in `Chapter2/Statements.lean` — stale/conflicting with TAGS/blueprint and actual code.
- Book text typos observed (not Lean bugs): triangle `e_1,e_3,e_3` (`page-040`), `H`/`H*` swap in Prop 2.6 proof (`page-046`), Lemma 2.2 proof sign typo (`page-048`), proof label scrambling (`page-049`), `exaclty` etc (`page-051`).

## Chapter 3

Scope: `latex/bretto/pages/page-053.tex`–`page-066.tex` (printed pp. 43–56), Lean `Bretto/Chapter3/{Basic,Examples,Statements}.lean`, blueprint `blueprint/src/ch3.tex`, docs `SOURCES.md`, `TAGS.md`, `GAPS.md`, `ERRATA.md`.

| Book item | Page | Book statement (paraphrase) | Lean declaration(s) | Status | Evidence (book:line, lean:line) | Notes |
|---|---:|---|---|---|---|---|
| Ch. 3 standing assumption (unnumbered grey box) | 43 | Hypergraphs considered are without loop and without isolated vertex. | No structure field; conventions in file header | DEFINED | `page-053.tex:34-37`; `Chapter3/Basic.lean:15-19` | Matches project convention (GAPS §5/§17): assumptions are explicit hypotheses on results, not fields. |
| Def. `k`-coloring (§3.1) | 43 | Vertex coloring with (i) one color per vertex, (ii) k colors used, (iii) no edge of cardinality > 1 monochromatic; induces a k-partition. | `MultiHypergraph.IsKColoring`, `HasKColoring`, `IsKPartition` | DEFINED | `page-053.tex:41-55`; `Chapter3/Basic.lean:40-55` | Lean uses color map `V → Fin k` ("at most k colors") and fiber/partition view; faithful to book intent (GAPS §17). No `k ≥ 2` restriction imposed (documented). |
| Def. chromatic number `χ(H)` (§3.1) | 44 | Smallest k such that H has a k-coloring. | `MultiHypergraph.chromaticNumber`, `chromaticNumber_spec/min/eq_zero_of_verts_empty` | DEFINED | `page-054.tex:16-17`; `Chapter3/Basic.lean:87-129` | Lean sets `χ(H)=0` iff vertex finset empty (GAPS §17). Guarded `if` avoids `Nat.find` junk when `verts=∅` in nonempty ambient type; examples pin this (`Chapter3/Examples.lean:91-131`). |
| Example (unnumbered, waste disposal) | 44 | Model dangerous waste combinations as hyperedges; χ(H) is minimum number of disposal sites. | — | MISSING | `page-054.tex:20-26` | Narrative example only; no Lean counterpart expected/needed. |
| Proposition 3.1 | 44 | For hypergraph of order n, `χ(H) * α(H) >= n`. | `MultiHypergraph.chromaticNumber_mul_stabilityNumber_ge_order` (`B3.1-prop`) | PROVED | `page-054.tex:28-49`; `Chapter3/Basic.lean:644-709`; `TAGS.md:34`; `blueprint/src/ch3.tex` (Prop 3.1) | Lean adds explicit hypotheses `hne : ∀ i, (edge i).Nonempty` and `hloop : ∀ i, ¬ IsLoop i` (standing-assumption made explicit). Proof follows partition/color-class argument. No `sorry` in `Chapter3/Basic.lean`. |
| Proposition 3.2 | 44 | For hypergraph of order n, `χ(H) + α(H) <= n + 1`. | `MultiHypergraph.chromaticNumber_add_stabilityNumber_le_order_add_one` (`B3.2-prop`) | PROVED | `page-054.tex:51-57`, `page-055.tex:11-23`; `Chapter3/Basic.lean:711-821`; `TAGS.md:37` | Faithful. Proof colors a max stable set one color and remaining vertices distinctly. |
| Theorem 3.1 (BROOKS 1941) | 45 | Connected simple loopless graph, neither complete nor odd cycle, has `χ(Γ) <= Δ(Γ)`. | `Bretto.colorable_maxDegree_of_connected_of_ne_top_of_not_isOddCycleGraph` (`B3.1-thm`) | STATED | `page-055.tex:28-33`; `Chapter3/Statements.lean:88-101`; `TAGS.md:35` | Statement-only (`sorry`), as book quotes Brooks. Placed at top-level `Bretto` (SimpleGraph setting), not `MultiHypergraph`. Fidelity faithful; proof not formalized. |
| Theorem 3.2 (generalized Brooks) | 45 | Linear loopless hypergraph: `χ(H) <= Δ(H)` except (i) `Δ(H)=2` and a component is an odd graph cycle, or (ii) `Δ(H)>2` and a component is complete graph on `Δ(H)+1`; in those cases `χ(H)=Δ(H)+1`. | `MultiHypergraph.chromaticNumber_le_maxStarCard_of_isConnected_of_isLinear` (`B3.2-thm`) | CORRECTED | `page-055.tex:37-52`; `Chapter3/Statements.lean:37-60`; `TAGS.md:38`; `ERRATA.md:155-167` | Corrected/strengthened statement: adds missing `Δ=1` exception (book form false for single edge, `χ=2>Δ=1`; counterexample `pairEdgeHypergraph` in `Chapter3/Examples.lean:38-85`, ERRATA E11). Also formalized in connected case (book states componentwise). Status STATED (`sorry`). |
| Corollary 3.1 | 45 | Linear loopless hypergraph: `χ(H) <= Δ(H)+1`. | `MultiHypergraph.chromaticNumber_le_maxStarCard_add_one` (`B3.1-cor`) | PROVED | `page-055.tex:54-61`; `Chapter3/Basic.lean:822-937`; `TAGS.md:32` | Conclusion faithful. Proof is direct greedy coloring (does not use Thm 3.2 and needs neither linearity nor loop-freeness), documented in blueprint note. |
| Def. strong `k`-coloring / strong chromatic number `χ'(H)` (§3.2.1) | 45-46 | Partition where same color does not appear twice in same hyperedge (`|e ∩ C_i| <= 1`); `χ'(H)` smallest k. | `MultiHypergraph.IsStrongKColoring`, `HasStrongKColoring`, `strongChromaticNumber` | DEFINED | `page-055.tex:69-76`, `page-056.tex:11-14`; `Chapter3/Basic.lean:127-183` | Faithful map/injectivity formulation. `χ̄` represented as `strongChromaticNumber`. |
| Lemma 3.1 | 46 | Strong coloring is a coloring; `χ'(H) >= χ(H)`; `χ'(H)` is chromatic number of graph `[H]_2`. | `IsStrongKColoring.isKColoring`, `chromaticNumber_le_strongChromaticNumber`, `strongChromaticNumber_eq_chromaticNumber_twoSection` (`B3.1-lemma`) | PROVED | `page-056.tex:16-41`; `Chapter3/Basic.lean:336-471`; `TAGS.md:33` | All three claims proved (first two as small lemmas, last as `B3.1-lemma`). Book proof idea matches Lean proof (injective on edges ↔ proper on 2-section pairs). |
| Def. equitable `k`-coloring (§3.2.2) | 47 | k-partition where in every edge all colors appear same number of times to within one if k does not divide |e_i|: `floor(|e|/k) <= |e∩C_i| <= ceil(|e|/k)`. | `MultiHypergraph.IsEquitableKColoring` | DEFINED | `page-057.tex:10-22`; `Chapter3/Basic.lean:181-190` | Faithful. Uses `(card+k-1)/k` for ceil; carries `0 < k` proof. |
| Remark (§3.2.2): strong => equitable | 47 | "It is easy to see that a strong k-coloring is an equitable k-coloring." | `IsStrongKColoring.isEquitableKColoring` (`B3.2.2-strong-equitable`) | PROVED | `page-057.tex:24-25`; `Chapter3/Basic.lean:413-471`; `TAGS.md:39` | Promoted from remark to proved theorem (tagged). Faithful. |
| Def. good `k`-coloring (§3.2.3) | 47 | k-partition where each edge contains largest possible number of different colors, i.e. `min{|e|,k}`. | `MultiHypergraph.IsGoodKColoring` | DEFINED | `page-057.tex:27-32`; `Chapter3/Basic.lean:192-195` | Faithful (image-cardinality formulation). |
| Example (unnumbered, mobile network / good coloring) | 47 | Relay-interference hypergraph; good coloring gives minimal frequencies k so communications do not interfere; necessarily `k >= r(H)`. | — | MISSING | `page-057.tex:34-48` | Narrative example only; no Lean counterpart. |
| Lemma 3.2 | 47 | For good k-coloring: (i) if `k <= cr(H)` then partition classes are transversals; (ii) if `k >= r(H)` then good coloring is strong. | `IsGoodKColoring.isTransversal`, `IsGoodKColoring.isStrongKColoring` | PROVED | `page-057.tex:50-76`; `Chapter3/Basic.lean:589-642` | Lean states cardinality hypotheses (`∀ i, k ≤ (edge i).card` / `∀ i, (edge i).card ≤ k`) rather than unwrapping `Option ℕ` co-rank/rank (GAPS §17 convention). Mathematically equivalent under intended reading. |
| Def. uniform `k`-coloring (§3.2.4) | 48 | k-partition of n vertices with class sizes `floor(n/k)` or `ceil(n/k)`. | `MultiHypergraph.IsUniformKColoring` | DEFINED | `page-058.tex:10-22`; `Chapter3/Basic.lean:197-204` | Faithful; carries `0 < k`. |
| Example (unnumbered, airplane manufacturer) | 48 | Scheduling tasks/workshops/days; strong uniform q-coloring gives feasibility condition. | — | MISSING | `page-058.tex:24-57` | Narrative example only; no Lean counterpart. |
| Def. hyperedge `k`-coloring / chromatic index `q(H)` (§3.2.5) | 48-49 | Color hyperedges so each gets one color, k colors used, intersecting distinct hyperedges get different colors; `q(H)` min such k. | `IsHyperedgeKColoring`, `HasHyperedgeKColoring`, `chromaticIndex` (+ spec/min/mono) | DEFINED | `page-058.tex:61-66`, `page-059.tex:10-17`; `Chapter3/Basic.lean:206-244` | Faithful. |
| Lemma 3.3 | 49 | `q(H) >= Δ0(H) >= Δ(H)` where `Δ0` is max cardinality of intersecting families and `Δ` max star cardinality. | `intersectingNumber_le_chromaticIndex` (and Chapter 2 `maxStarCard_le_intersectingNumber`) | PARTIAL | `page-059.tex:19-31`; `Chapter3/Basic.lean:589-608`; Ch2 `Basic.lean` has `maxStarCard_le_intersectingNumber` | The two inequalities are available as separate Lean facts (`q >= intersectingNumber` in Ch3; `intersectingNumber >= maxStarCard` in Ch2), but no single named lemma states the combined chain `q(H) >= Δ0(H) >= Δ(H)` as in the book. Book notation `Δ0`/`Δ` mapped to existing project names. |
| Def. hyperedge coloring property | 49 | `q(H) = Δ(H)`. | `MultiHypergraph.HasHyperedgeColoringProperty` | DEFINED | `page-059.tex:33-35`; `Chapter3/Basic.lean:245-247` | Faithful (`Δ` = `maxStarCard`, per GAPS §17). |
| Lemma 3.4 | 49 | Chromatic index of H is chromatic number of `L(H)`; moreover `q(H)=χ([H*]_2)`. | `chromaticIndex_eq_chromaticNumber_lineGraph` (`B3.4-lemma-a`), `chromaticIndex_eq_chromaticNumber_twoSection_dual` (`B3.4-lemma-b`) | PROVED | `page-059.tex:37-45`; `Chapter3/Basic.lean:472-588`; `TAGS.md:41-42` | Both forms proved. Uses Prop 2.7 relation through dual/2-section argument as in book. |
| Example (unnumbered, meeting scheduling / hyperedge coloring property) | 49 | Meetings/hyperedges colored by days; all meetings in k days iff H has hyperedge coloring property. | — | MISSING | `page-059.tex:47-56` | Narrative example only. |
| Def. bicolorable / bipartite hypergraph remark (§3.2.6) | 49-50 | Bicolorable (2-colorable); sometimes called bipartite hypergraphs; recognizing bicolorable hypergraphs is NP-complete. | `MultiHypergraph.IsBicolorable` | DEFINED | `page-059.tex:58-68`, `page-060.tex:12-17`; `Chapter3/Basic.lean:249-251` | Definition formalized. NP-completeness remark is not formalized (and not a theorem statement to prove). Book's "bipartite hypergraph" synonym noted only in prose; Lean uses `IsBicolorable`. |
| Def. odd cycle / Sterboul cycle | 50 | Odd cycle = odd number of hyperedges; Sterboul cycle: odd cycle with distinct vertices and `x1∈e1∩ek`, nonconsecutive hyperedges disjoint, consecutive intersections size 1. | `IsOddCyclePath`, `PathData.ConsecutiveEdges`, `IsSterboulCycle` | DEFINED | `page-060.tex:21-30`; `Chapter3/Basic.lean:289-322` | Lean adds explicit cycle-length `≥ 3` (audit F6): length≥1 would make hypothesis of Thm 3.3 vacuously force empty edges. Also requires `IsOddCyclePath` (closed path + odd length). This is a deliberate corrected convention; documented in code/TAGS/ERRATA context. |
| Theorem 3.3 | 50 | If hypergraph H has no Sterboul cycle then it is bicolorable. | `isBicolorable_of_forall_not_isSterboulCycle` (`B3.3-thm`) | STATED | `page-060.tex:34-36`; `Chapter3/Statements.lean:68-87`; `TAGS.md:40` | Statement-only (`sorry`), blocked (book cites Défossez thesis; no proof in book). Lean uses corrected Sterboul-cycle length condition (`3 ≤ len`) per audit F6. |
| Theorem 3.4 | 50-52 | Hyperedge-transitive hypergraph without isolated vertex admits partition `(V1,...,Vk)` with (i) `∑ r(H(V_t)) = r(H)` and (ii) each `H(V_t)` transitive. | `exists_isKPartition_rank_sum_of_isEdgeTransitive` (`B3.4-thm`) | CORRECTED | `page-060.tex:42-50`, `page-061.tex:11-87`, `page-062.tex:11-48`; `Chapter3/Basic.lean:1061-1194`; `TAGS.md:43` | CORRECTED/PARTIAL-in-content: proved only for trivial one-part partition; condition (ii) formalized as hyperedge-transitive (property actually used), not vertex-transitive as book states/proves. Book's connected-components-of-auxiliary-hypergraph construction not captured. Material fidelity weakening; status in tags is `proved` but fidelity is `corrected` (and note says so). |
| Corollary 3.2 | 52 | Hyperedge-transitive, no isolated vertex, not vertex-transitive => bicolorable. | `isBicolorable_of_isEdgeTransitive_of_not_isVertexTransitive` (`B3.2-cor`) | PROVED | `page-062.tex:49-72`; `Chapter3/Basic.lean:938-1060`; `TAGS.md:36` | Conclusion faithful. Lean proves directly by orbit coloring (one orbit blue, rest red), not via Thm 3.4 auxiliary hypergraph; documented. |
| Theorem 3.5 | 53 | Subtree hypergraph associated with a tree is bicolorable. | `isBicolorable_of_isSubtreeHypergraph` (`B3.5-thm`) | PROVED | `page-063.tex:10-18`; `Chapter3/Basic.lean:938-970`; `TAGS.md:44` | Faithful. Lean uses host-tree 2-coloring and pulls back to vertices. |
| Def. critical hypergraph | 53 | Not 2-colorable but any proper subhypergraph is 2-colorable. | `MultiHypergraph.IsCritical` | DEFINED | `page-063.tex:20-24`; `Chapter3/Basic.lean:325-334` | Convention made explicit (GAPS §17): proper subhypergraph means proper induced vertex-subhypergraph or partial hypergraph deleting one edge index. Reasonable but narrower/explicit than book prose. |
| Theorem 3.6 | 53 | A critical hypergraph has at least as many edges as vertices. | `order_le_size_of_isCritical` (`B3.6-thm`) | PROVED | `page-063.tex:24-61`; `Chapter3/Basic.lean:1195-1421`; `TAGS.md:45` | Faithful to book's incidence-matrix/kernel argument; formalized over `ℝ` (documented). |
| Def. `H(Γ)` (odd-cycle hypergraph of graph) | 53 | For simple graph Γ, `H(Γ)` has same vertices and hyperedges = minimal odd cycles of Γ. | `IsOddCycleSet`, `IsMinimalOddCycleSet`, `oddCycleHypergraph` (as `SimpleGraph` namespace defs) | DEFINED | `page-063.tex:64-71`; `Chapter3/Basic.lean:1422-1453` | "Minimal odd cycle" interpreted as vertex-set minimal (GAPS §17), matching Lean def. |
| Theorem 3.7 | 53-54 | Graph Γ is 4-colorable iff hypergraph `H(Γ)` is bicolorable. | `colorable_four_iff_isBicolorable_oddCycleHypergraph` (`B3.7-thm`) | PROVED | `page-063.tex:73-78`, `page-064.tex:10-20`; `Chapter3/Basic.lean:1623-1825` (and helper lemmas above); `TAGS.md:46` | Faithful. Uses odd-walk extraction / parity coloring / parity flipping on odd cycle, matching book proof structure. |
| Algorithm 4 (ColoringGraph) | 54 | Greedy graph vertex-coloring algorithm; polynomial, not chromatic number. | — | OUT-OF-SCOPE | `page-064.tex:24-69` | Executable algorithm; out of scope per project policy (SOURCES: "Algorithm 1 ... Stub only"). |
| Algorithm 5 (ColoringHypergraph) | 55 | Greedy hypergraph vertex-coloring algorithm. | — | OUT-OF-SCOPE | `page-065.tex:46-68` | Executable algorithm; out of scope. |
| Complexity/NP discussion (§3.3 text) | 54-56 | P/NP/NP-complete remarks, graph k-coloring NP-complete, references. | — | OUT-OF-SCOPE | `page-064.tex:71-81`, `page-065.tex:10-45`, `page-066.tex` refs | Narrative/complexity context; no formal theorem statement targeted. |

### Gaps
- **STATED (proof missing):** Theorem 3.1 (`B3.1-thm`, Brooks 1941) — quoted in book; needs Brooks proof or trusted import strategy.
- **CORRECTED but STATED:** Theorem 3.2 (`B3.2-thm`) — book statement false at `Δ=1` (E11) and componentwise; Lean states corrected connected form only.
- **STATED (blocked):** Theorem 3.3 (`B3.3-thm`) — no proof in book (Défossez thesis).
- **CORRECTED (materially weakened proof/content):** Theorem 3.4 (`B3.4-thm`) — book proves vertex-transitive components via auxiliary orbit hypergraph and rank decomposition; Lean proves trivial one-part partition and uses hyperedge-transitivity for (ii). Treat as PARTIAL/CORRECTED in effect; TAGS currently says proved/corrected.
- **PARTIAL:** Lemma 3.3 — combined chain `q(H) >= Δ0(H) >= Δ(H)` not named as one theorem; constituents exist.
- **MISSING (narrative examples only):** waste-disposal, mobile-network, airplane-scheduling, meeting-scheduling examples.
- **OUT-OF-SCOPE:** Algorithms 4-5 and NP/P complexity discussion (§3.3).

### Reverse trace
- `MultiHypergraph.injectiveColoring`, `exists_hasKColoring`, `chromaticNumber_*`, `HasKColoring.mono` (`Chapter3/Basic.lean:57-126`) — infrastructure.
- `strongChromaticNumber` spec/min/mono/existence (`Chapter3/Basic.lean:136-183`) — infrastructure.
- `chromaticIndex` spec/min/mono/existence (`Chapter3/Basic.lean:213-244`) — infrastructure.
- `HasStrongKColoring.mono`, `HasHyperedgeKColoring.mono` (`Chapter3/Basic.lean`) — monotonicity lemmas.
- Decidability instances for colorings (`Chapter3/Basic.lean:252-288`) — `decide` support.
- `intersectingNumber_le_chromaticIndex` (`Chapter3/Basic.lean:589-608`) — supports Lemma 3.3.
- `exists_isKPartition_rank_sum_of_isEdgeTransitive` helper lemmas (`Chapter3/Basic.lean:1063-1162`) — support for Thm 3.4.
- `IsOddCycleSet`, `IsMinimalOddCycleSet`, `oddCycleHypergraph`, odd-walk/parity helpers (`Chapter3/Basic.lean:1422-1622`) — support for Thm 3.7.
- `Bretto.Examples.pairEdgeHypergraph*` (`Chapter3/Examples.lean:31-85`) — counterexample for E11.
- `Bretto.Examples` coloring witnesses (`Chapter3/Examples.lean`) — executable checks.

### Doc drift / errata notes
- **ERRATA E11 correctly surfaced:** Theorem 3.2 corrected; counterexample in `Chapter3/Examples.lean`.
- **Theorem 3.4 overclaim risk:** TAGS marks `B3.4-thm` proved/corrected but statement is only the trivial one-part partition and (ii) is edge-transitive not vertex-transitive. Blueprint note is honest; TAGS/status could be misread.
- **SOURCES drift:** `docs/SOURCES.md` lists `strongChromaticNumber_eq_chromaticNumber_twoSection` as "Stated (Lemma 3.1, last part)" but it is proved in `Chapter3/Basic.lean:360` and tagged `B3.1-lemma` proved.
- **Lemma 3.3 naming drift:** no `B3.3-lemma` tag/decl; combined chain absent (constituents exist). SOURCES omits Lemma 3.2/3.3 rows.
- **Sterboul-cycle convention (F6):** length `≥ 3` documented in code/TAGS; not an ERRATA entry.

## Chapter 4

Scope: `latex/bretto/pages/page-067.tex`–`page-092.tex` (printed pp. 57–82), Lean `Bretto/Chapter4/{Basic,Examples,Statements}.lean`, blueprint `blueprint/src/ch4.tex`, docs.

| Book item | Page | Book statement (paraphrase) | Lean declaration(s) | Status | Evidence (book:line, lean:line) | Notes |
|---|---:|---|---|---|---|---|
| Ch. 4 intro assumption (repeated-edge) | 57 | "In the sequel we will suppose most of the time that hypergraph are without repeated hyperedge." | No global field; local hypotheses where needed | DEFINED | `page-067.tex:18-20` | Consistent with project convention (explicit hypotheses). |
| Def. ordered / interval hypergraph (§4.1) | 57 | Totally ordered vertices; each hyperedge is an interval `[x;y]` / consecutive labels. | `MultiHypergraph.IsIntervalHypergraph` | DEFINED | `page-067.tex:24-38`; `Chapter4/Basic.lean:30-37` | Requires nontrivial interval `a < b` in an enumeration of `H.verts` (GAPS §18). |
| Lemma 4.1 (MANTEL 1907) | 57-59 | Simple triangle-free graph has `|E| <= |V|^2/4`. | `MultiHypergraph.IsGraph.size_le` | PROVED | `page-067.tex:42-51`, `page-068.tex:36-73`, `page-069.tex:11-17`; `Chapter4/Basic.lean:351-495` | Proved in graph-hypergraph setting. |
| Theorem 4.1(1) | 59 | Connected ordered hypergraph is 2-colorable. | `IsIntervalHypergraph.hasKColoring_two` (`B4.1-thm1`) | PROVED | `page-069.tex:19-24,33-38`; `Chapter4/Basic.lean:38-83`; `TAGS.md:49` | Proved via parity coloring for interval hypergraph. |
| Theorem 4.1(2) | 59 | `α(H) >= |V(H)|/2`. | `IsIntervalHypergraph.half_le_stabilityNumber` (`B4.1-thm2`) | PROVED | `page-069.tex:25,39-48`; `Chapter4/Basic.lean:84-173`; `TAGS.md:50` | Faithful. |
| Theorem 4.1(3) | 59 | If H triangle-free then `|E(H)| <= |V(H)|^2/4`. | (no direct theorem decl) | PARTIAL | `page-069.tex:26,52-72`; `Chapter4/Basic.lean:322-350` has `IsTriangleFree` + Mantel `IsGraph.size_le`; `GAPS.md §18` | Mantel for graphs proved, but the book's `Γ(H)` reduction from interval hypergraph to graph is not formalized. |
| Def. convex set / Helly reminder (grey box) | 59 | Convex subset of R^k; Helly's theorem recalled. | — | MISSING | `page-069.tex:74-84` | Background reminder only. |
| Theorem 4.2 (HELLY geometric) | 59-60 | Finite family of convex subsets of R^d, d<k, every d+1 intersect => whole intersection nonempty. | — | OUT-OF-SCOPE | `page-069.tex:86-93`, `page-070.tex:10-12` | External geometric theorem. |
| Theorem 4.3 | 60 | Ordered/interval hypergraph has Helly property. | `IsIntervalHypergraph.isHelly` (`B4.3-thm`) | PROVED | `page-070.tex:14-24`; `Chapter4/Basic.lean:174-205`; `TAGS.md:67` | Faithful; Lean adds `verts.Nonempty`. |
| Theorem 4.4 | 60 | Ordered/interval hypergraph has König property. | `IsIntervalHypergraph.hasKonigProperty` (`B4.4-thm`) | PROVED | `page-070.tex:26-39`; `Chapter4/Basic.lean:206-321`; `TAGS.md:70` | Proved via subtree/path-host-tree + Prop 2.8 route. |
| Def. totally unimodular / unimodular hypergraph (§4.2.1.1) | 60 | Matrix totally unimodular if every square submatrix det in {-1,0,1}; hypergraph unimodular if incidence matrix totally unimodular. | `IsTotallyUnimodular`, `incidenceMatrixInt`, `IsUnimodularHypergraph` | DEFINED | `page-070.tex:45-60`; `Chapter4/Basic.lean:496-515` | Faithful. |
| Lemma 4.2 | 60 | Dual and any subhypergraph or partial hypergraph of unimodular hypergraph is unimodular. | — | MISSING | `page-070.tex:62-65` | No Lean theorem declaration found. |
| Def. discrepancy / hereditary discrepancy (§4.2.1.2) | 61 | 2-coloring χ:V->{±1}; `disc(H,χ)=max_e|χ(e)|`; `disc(H)=min_χ disc(H,χ)`; `herdisc(H)=max_{V'⊆V} disc(H(V'))`. | `discrepancyOf`, `discrepancy`, `hereditaryDiscrepancy` | DEFINED | `page-071.tex:10-49`; `Chapter4/Basic.lean:516-533` | Faithful. |
| Theorem 4.5 (1)<=>(3) | 61-62 | H unimodular iff `herdisc(H) <= 1`. | `isUnimodularHypergraph_iff_hereditaryDiscrepancy_le_one` (`B4.5-thm`) | STATED | `page-071.tex:51-61,76-112`, `page-072.tex:10-45`; `Chapter4/Statements.lean:33-44`; `TAGS.md:74` | Statement-only (`sorry`). |
| Theorem 4.5 (1)<=>(2) | 61-62 | H unimodular iff for all `V'⊆V`, induced `H(V')` has equitable 2-coloring. | `isUnimodularHypergraph_iff_forall_induced_hasEquitableColoring_two` (`B4.5-thm-equiv2`) | STATED | `page-071.tex:54-57`, `page-072.tex:19-61`; `Chapter4/Statements.lean:45-58`; `TAGS.md:75` | Statement-only (`sorry`). |
| Theorem 4.6 (Chernoff's Inequality) | 62 | Chernoff tail bound for sum of independent ±1 variables. | — | OUT-OF-SCOPE | `page-072.tex:65-79` | External probability theorem. |
| Theorem 4.7 | 62-63 | If |V|=n,|E|=m then `disc(H) <= sqrt(2n ln(2m))`. | `discrepancy_le` (`B4.7-thm`) | STATED | `page-072.tex:83-88`, `page-073.tex:10-72`; `Chapter4/Statements.lean:59-69`; `TAGS.md:76` | Statement-only (`sorry`). |
| Proposition 4.1 | 64 | Interval hypergraph is unimodular. | `IsIntervalHypergraph.isUnimodularHypergraph` (`B4.1-prop`) | STATED | `page-074.tex:10-20`; `Chapter4/Statements.lean:24-32`; `TAGS.md:48` | Statement-only (`sorry`). |
| Def. balanced / totally balanced hypergraph (§4.3) | 64 | Balanced: every odd cycle has an edge containing >=3 cycle vertices. Totally balanced: every cycle of length>=3 has such an edge. | `cycleVertexFinset`, `IsBalanced`, `IsTotallyBalanced` | DEFINED | `page-074.tex:24-41`; `Chapter4/Basic.lean:534-552` | Faithful. |
| Remark 4.1 (matrix/cycle characterization) | 64 | Balanced/totally balanced iff no induced `C_{4k+2}`/`C_{2k}` chord in incidence graph iff incidence matrix avoids `M_l`. | — | MISSING | `page-074.tex:43-69` | Characterization remark not formalized. |
| Proposition 4.2 | 64-65 | If H totally balanced (resp. balanced) then every partial hypergraph H' is totally balanced (resp. balanced). | — | MISSING | `page-074.tex:71-77`, `page-075.tex:19-26` | No corresponding Lean declaration found. |
| Proposition 4.3 (balanced) | 65 | Equivalent: H balanced; every subhypergraph balanced; every induced subhypergraph balanced. | `isBalanced_iff_induced` (`B4.3-prop`) and `IsBalanced.induced` | PARTIAL | `page-075.tex:28-41`; `Chapter4/Basic.lean:805-854`; `Chapter4/Statements.lean:70-80`; `TAGS.md:65` | Forward direction proved in Basic. Converse/other equivalences stated with `sorry`. |
| Proposition 4.3 (totally balanced form) | 65 | Same equivalence for totally balanced. | `isTotallyBalanced_iff_induced` (`B4.3-prop-totally`) | STATED | `page-075.tex:28-41`; `Chapter4/Statements.lean:81-92`; `TAGS.md:66` | Statement-only. |
| Proposition 4.4 (balanced dual) | 66 | H balanced iff dual H* balanced. | `isBalanced_iff_isBalanced_dual` (`B4.4-prop`) | STATED | `page-076.tex:10-17`; `Chapter4/Statements.lean:93-102`; `TAGS.md:68` | Statement-only. |
| Proposition 4.4 (totally balanced dual) | 66 | Totally balanced iff dual totally balanced. | `isTotallyBalanced_iff_isTotallyBalanced_dual` (`B4.4-prop-totally`) | STATED | `page-076.tex:10-17`; `Chapter4/Statements.lean:103-111`; `TAGS.md:69` | Statement-only. |
| Proposition 4.5 (Helly part) | 66 | Balanced hypergraph has Helly property. | `IsBalanced.isHelly` (`B4.5-prop-helly`) | PROVED | `page-076.tex:19-64`; `Chapter4/Basic.lean:553-804`; `TAGS.md:73` | Proved (induction on intersecting family). Adds `verts.Nonempty`. |
| Proposition 4.5 (conformal part) | 66 | Balanced hypergraph is conformal. | `IsBalanced.isConformal` (`B4.5-prop-conformal`) | STATED | `page-076.tex:65-68`; `Chapter4/Statements.lean:112-129`; `TAGS.md:72` | Statement-only. CORRECTED with extra `IsWithoutIsolatedVertex`/`verts.Nonempty` hypotheses. |
| Corollary 4.1 | 66 | Any (totally) balanced hypergraph has strong Helly property. | `IsBalanced.hasStrongHellyProperty` (`B4.1-cor`) | PROVED | `page-076.tex:70-72`; `Chapter4/Basic.lean:855-865`; `TAGS.md:47` | Proved via induced balanced + Helly. |
| Lemma 4.3 | 66 | For any (totally) balanced hypergraph, its line graph is chordal. | — | MISSING | `page-076.tex:74-85` | No Lean declaration/tag. Affected by E1 (only totally balanced safe). |
| Theorem 4.8 | 66-67 | Every (totally) balanced hypergraph H is a subtree hypergraph. | `IsTotallyBalanced.isSubtreeHypergraph` (`B4.8-thm`) | CORRECTED | `page-076.tex:87-91`, `page-077.tex:10-15`; `Chapter4/Statements.lean:130-150`; `TAGS.md:78`; `ERRATA.md E1` | Corrected: plain balanced false (C4 counterexample). Stated for totally balanced with standing hypotheses. |
| Proposition 4.6 | 67 | If H totally balanced then all subhypergraphs are subtree hypergraphs. | — | MISSING | `page-077.tex:17-25` | No Lean counterpart found. |
| Proposition 4.7 | 67 | If all subhypergraphs of H are dual subtree hypergraphs, then H is totally balanced. | — | MISSING | `page-077.tex:27-48` | No Lean counterpart found. |
| Proposition 4.8 | 68 | H balanced iff for every `V'⊆V`, induced `H(V')` satisfies `χ(H(V')) <= 2`. | `isBalanced_iff_chromaticNumber_induced_le_two` (`B4.8-prop`) | CORRECTED | `page-078.tex:10-31`; `Chapter4/Statements.lean:151-166`; `TAGS.md:77`; `ERRATA.md E1` | Statement plausible (Berge) but book's proof routes through false-for-balanced Thm 4.8 (E1). Stated as `sorry`. |
| Def. normal hypergraph / q(H)/Δ(H) reminder (§4.4) | 68 | Normal if every partial hypergraph H' has hyperedge coloring property `q(H')=Δ(H')`. | `IsNormalHypergraph` | DEFINED | `page-078.tex:35-45`; `Chapter4/Basic.lean:942-945` | Faithful. |
| Def. perfect graph (§4.4) | 68 | Graph perfect if chromatic number of every induced subgraph equals size of largest clique of that subgraph. | `IsPerfectGraph` | DEFINED | `page-078.tex:55-57`; `Chapter4/Basic.lean:867-885` | Faithful to `χ=ω` form. |
| Def. complement graph (grey box) | 68 | Complement `Γ̄=(V,Ē)`. | `complementGraph` | DEFINED | `page-078.tex:59-63`; `Chapter4/Basic.lean:886-941` | Lean uses subtype vertex type `↥Γ.verts` (GAPS §19). |
| Theorem 4.9 (Perfect Graph Theorem, Lovász) | 68 | Graph perfect iff complement perfect. | `isPerfectGraph_iff_isPerfectGraph_complementGraph` (`B4.9-thm`) | STATED | `page-078.tex:67-72`; `Chapter4/Statements.lean:193-210`; `TAGS.md:81` | Statement-only (`sorry`). Corrected with `IsGraph` hypothesis (audit). |
| Remark 4.2 (chordal/bipartite perfect) | 69 | Chordal graphs and bipartite graphs are perfect. | `IsGraph.isPerfectGraph_of_isChordal` (`B4.2-remark-chordal`), `IsGraph.isPerfectGraph_of_isBipartite` (`B4.2-remark-bipartite`) | PROVED | `page-079.tex:21-25`; `Chapter4/Basic.lean` (proved); `TAGS.md:62-63` | Both proved despite "remark" in book. |
| Theorem 4.10 | 69 | Any normal hypergraph is bicolorable. | `IsNormalHypergraph.isBicolorable` (`B4.10-thm`) | STATED | `page-079.tex:29-31`; `Chapter4/Statements.lean:211-221`; `TAGS.md:52` | Statement-only (`sorry`). |
| Theorem 4.11 | 69 | H normal iff every partial hypergraph has König property. | `isNormalHypergraph_iff_forall_partial_hasKonigProperty` (`B4.11-thm`) | STATED | `page-079.tex:33-39`; `Chapter4/Statements.lean:222-233`; `TAGS.md:54` | Statement-only (`sorry`). |
| Proposition 4.9 (full equivalence) | 69-70 | H normal iff Helly property and linegraph `L(H)` perfect. | `isNormalHypergraph_iff_isHelly_and_isPerfectGraph_lineGraph` (`B4.9-prop`) | STATED | `page-079.tex:45-56`, `page-080.tex:10-80`; `Chapter4/Statements.lean:234-257`; `TAGS.md:79` | Full equivalence stated with `sorry`. Strengthened by audit hypotheses. |
| Proposition 4.9 (Helly direction) | 69-70 | Normal => Helly property. | `IsNormalHypergraph.isHelly` (`B4.9-prop-helly`) | PROVED | `page-079.tex:48-56`; `Chapter4/Basic.lean:946+`; `TAGS.md:80` | Proved directly by counting argument. |
| Corollary 4.2 | 70 | Every subtree hypergraph is normal. | `IsSubtreeHypergraph.isNormalHypergraph` (`B4.2-cor`) | STATED | `page-080.tex:84-93`; `Chapter4/Statements.lean:258-268`; `TAGS.md:61` | Statement-only (`sorry`). |
| Def. articulation set / hypergraph reduction / reduced/chordal (§4.5) | 71 | Articulation set; reduction deletes contained edge; chordal cycle condition. | `IsArticulationSet`, `IsReducedHypergraph`, `IsChordal`/`IsChordalHypergraph` (+ corrected `*GeThree`) | DEFINED | `page-081.tex:43-69`; `Chapter4/Basic.lean` | Corrected `GeThree` variant for Thm 4.12(d). |
| Def. dual subtree hypergraph / α-acyclic / Graham (§4.5.1) | 72 | Dual subtree hypergraph; α-acyclic by articulation/Graham reduction. | `IsDualSubtreeHypergraph`, `IsAlphaAcyclic`, `grahamDeleteVertex`, `grahamDeleteEdge`, `GrahamReducible` | DEFINED | `page-082.tex:27-59`; `Chapter4/Basic.lean` | Both articulation and Graham characterizations represented. |
| Theorem 4.12 (a)<=>(b)/(c) | 72-73 | α-acyclic iff dual of subtree hypergraph iff H* subtree hypergraph. | `isAlphaAcyclic_iff_isDualSubtreeHypergraph` (`B4.12-thm-ab`) | STATED | `page-082.tex:61-71`, `page-083.tex:31-36`; `Chapter4/Statements.lean:270-289`; `TAGS.md:56` | Statement-only with standing assumptions. |
| Theorem 4.12 (a)<=>(d) | 72-73 | Chordality condition for α-acyclicity. | `isAlphaAcyclic_iff_isChordalHypergraphGeThree` (`B4.12-thm-ad`) | CORRECTED | `page-082.tex:69`, `page-083.tex:37`; `Chapter4/Statements.lean:290-310`; `TAGS.md:57`; `ERRATA.md E10` | Corrected `>3` to `>=3` cycle length (K3 counterexample). STATED. |
| Theorem 4.12 (a)<=>(e) | 72-73 | α-acyclic iff Graham reduction terminates. | `isAlphaAcyclic_iff_grahamReducible` (`B4.12-thm-ae`) | STATED | `page-082.tex:54-60`, `page-083.tex:38`; `Chapter4/Statements.lean:311-323`; `TAGS.md:58` | Statement-only. |
| Def. β-cycle / β-acyclic | 73 | β-cycle and β-acyclic hypergraph. | `cyclePred`, `PathData.IsBetaCycle`, `IsBetaAcyclic` | DEFINED | `page-083.tex:41-50`; `Chapter4/Basic.lean` | Faithful. |
| Theorem 4.13 (a)<=>(b) | 73 | β-acyclic iff totally balanced. | `isBetaAcyclic_iff_isTotallyBalanced` (`B4.13-thm-ab`) | STATED | `page-083.tex:52-60`; `Chapter4/Statements.lean:324-337`; `TAGS.md:59` | Statement-only. |
| Theorem 4.13 (a)<=>(c) | 73-74 | β-acyclic iff all subhypergraphs are α-acyclic. | `isBetaAcyclic_iff_forall_subhypergraph_isAlphaAcyclic` (`B4.13-thm-ac`) | STATED | `page-083.tex:60-61`, `page-084.tex:32-40`; `Chapter4/Statements.lean:338-361`; `TAGS.md:60` | Statement-only. Uses maximal-contained-edge `subhypergraph` reading (audit F10). |
| Def. γ-cycle / γ-acyclic (§4.5.2) | 75 | γ-cycle/acyclic. | `PathData.IsGammaCycle`, `IsGammaAcyclic`, `IsGammaAcyclic.isBetaAcyclic` | DEFINED | `page-085.tex:40-51`; `Chapter4/Basic.lean` | Includes proved implication γ=>β. |
| Def. arboreal / co-arboreal hypergraph (§4.5.2) | 75 | Arboreal and co-arboreal (dual of arboreal). | `IsArboreal`, `IsCoArboreal` | DEFINED | `page-085.tex:10-24`; `Chapter4/Basic.lean` | Faithful. |
| Proposition 4.10 | 75 | H arboreal iff Helly property and line-graph L(H) chordal. | `isArboreal_iff_isHelly_and_isChordal_lineGraph` (`B4.10-prop`) | STATED | `page-085.tex:26-37`; `Chapter4/Statements.lean:362-381`; `TAGS.md:51` | Statement-only. |
| Co-arboreal characterization (unnumbered in book text) | 75 | Co-arboreal iff conformal and each cycle of length>=3 has three vertices contained in same hyperedge. | `isCoArboreal_iff_isConformal_and_forall_cycle` (`B4.5-coarboreal`) | STATED | `page-085.tex:18-24`; `Chapter4/Statements.lean:382-405`; `TAGS.md:71` | Statement-only; strengthened hypotheses. |
| Def. tree-decomposition / width / tree-width (§4.5.3) | 75-76 | Tree decomposition and treewidth. | `TreeDecomposition`, `TreeDecomposition.width`, `treewidth`, `treewidth_le` | DEFINED | `page-085.tex:53-75`, `page-086.tex:10-26`; `Chapter4/Basic.lean` | Faithful. |
| Def. hypertree decomposition / width / hypertree-width (§4.5.3) | 76-77 | Hypertree decomposition and hypertree-width. | `HypertreeDecomposition`, `InRootedSubtree`, `subtreeBagUnion`, `HypertreeDecomposition.width`, `hypertreeWidth`, `hypertreeWidth_le` | DEFINED | `page-086.tex:40-69`, `page-087.tex:10-35`; `Chapter4/Basic.lean` | Faithful structural encoding. |
| Proposition 4.11 | 77-78 | H α-acyclic iff there is hypertree decomposition with each bag a hyperedge e and `C_t={e}`, `B_t=e`. | `isAlphaAcyclic_iff_exists_hypertreeDecomposition_singleton` (`B4.11-prop`) | STATED | `page-087.tex:39-72`, `page-088.tex:20-43`; `Chapter4/Statements.lean:406-425`; `TAGS.md:53` | Statement-only. |
| Corollary 4.3 | 78 | H α-acyclic iff `hw(H) <= 1`. | `isAlphaAcyclic_iff_hypertreeWidth_le_one` (`B4.3-cor`) | STATED | `page-088.tex:45-51`; `Chapter4/Statements.lean:426-443`; `TAGS.md:64` | Statement-only. |
| Def. planar embedding / faces / graph planar embedding (§4.6) | 78-80 | Planar embedding in plane via regions/curves. | `HasIncidencePlanarEmbedding`, `IsPlanarHypergraph` | DEFINED | `page-088.tex:59-75`, `page-089.tex:10-56`; `Chapter4/Basic.lean` | Lean uses Thm 4.14(iii)-equivalent incidence-graph/curve embedding as definition (GAPS §21). |
| Theorem 4.14 | 80 | Equivalent: planar embedding; graph planar embedding; incidence graph I(H) planar. | (no theorem decl; (iii) used as definition) | PARTIAL | `page-090.tex:10-42`; `GAPS.md §21`; `SOURCES.md` | (i),(ii) not formalized (no face API). (iii) taken as definition. |
| Proposition 4.12 | 80 | Simple hypergraph planar iff dual planar. | `isPlanarHypergraph_iff_isPlanarHypergraph_dual` (`B4.12-prop`) | STATED | `page-090.tex:44-53`; `Chapter4/Statements.lean:444-460`; `TAGS.md:55` | Statement-only (`sorry`). |
| Remark 4.3 | 80-81 | Assume cycles of H are boundaries of faces of embedding. | — | MISSING | `page-090.tex:55-60`, `page-091.tex:10-11` | Depends on unavailable face notion. |
| Lemma 4.4 | 81 | For planar simple hypergraph, face counts coincide for graph/incidence embeddings. | — | MISSING | `page-091.tex:13-16` | No face API. |
| Proposition 4.13 | 81 | Euler-like formula for planar simple hypergraph. | — | MISSING | `page-091.tex:18-54` | No face API / Euler formula. |

### Gaps
- **MISSING:** Lemma 4.2, Proposition 4.2, Proposition 4.6, Proposition 4.7, Lemma 4.3, Remark 4.1, Remark 4.3, Lemma 4.4, Proposition 4.13.
- **PARTIAL:** Theorem 4.1(3) (`Γ(H)` reduction missing), Theorem 4.14(i)(ii) equivalence missing (iii used as definition).
- **STATED (major):** Thm 4.5 (both forms), Prop 4.1, Thm 4.7, Prop 4.3 converses/totally-balanced form, Prop 4.4 both forms, Prop 4.5 conformal, Thm 4.8, Prop 4.8, Thm 4.9-4.11, Prop 4.9 equivalence, Cor 4.2, Thm 4.12/4.13 all stated equivalences, Prop 4.10, co-arboreal char, Prop 4.11, Cor 4.3, Prop 4.12.
- **OUT-OF-SCOPE:** Theorem 4.2 geometric Helly (background), Theorem 4.6 Chernoff.

### Reverse trace
- `IsTriangleFree`, `exists_stable_card_eq` (`Chapter4/Basic.lean:322-350`) — Mantel/Thm 4.1(3) infrastructure.
- `IsBalanced.induced` (`Chapter4/Basic.lean:805-854`) — proved direction of Prop 4.3.
- `IsNormalHypergraph.isHelly` (`Chapter4/Basic.lean:946+`) — proved Helly direction of Prop 4.9.
- `IsGraph.induced_isGraph`, `IsChordal.induced_isChordal` — support for perfect/chordal bridge.
- `treewidth_le`, `hypertreeWidth_le` — sanity lemmas.
- `cycle4Graph*` and other counterexample declarations in `Chapter4/Examples.lean` — intentional audit counterexamples (E1/E10 support).
- `Bretto.Examples` Ch4 interval/unimodular/balanced/normal/decomposition examples — executable checks.

### Doc drift / errata notes
- **E1 handled:** Thm 4.8/Prop 4.8 corrected toward totally-balanced/Berge-safe forms.
- **E10 handled:** Thm 4.12(d) corrected to `>=3`.
- **SOURCES.md drift:** lists Thm 4.4 as Stated, but `IsIntervalHypergraph.hasKonigProperty` is proved in `Chapter4/Basic.lean:206` and tagged `B4.4-thm` proved.
- **SOURCES.md stale Ch4 row:** "Thm 4.2, subtree => Helly" in old trace context is confusing relative to actual Ch4 Thm 4.2 (geometric Helly). Ch4 trace table also omits many items now present in code.
- **Planarity convention drift risk:** Lean defines `IsPlanarHypergraph` via Thm 4.14(iii) incidence embedding; book states (iii) as equivalence after (i)(ii).

## Chapter 5

*Scope:* `latex/bretto/pages/page-093.tex`–`page-104.tex` (printed pp. 83–94), `Bretto/Chapter5/{Basic,Examples,Statements}.lean`, `blueprint/src/ch5.tex`, `docs/{SOURCES,TAGS,GAPS,ERRATA}.md`.

| Book item | Page | Book statement (paraphrase) | Lean declaration(s) | Status | Evidence (book:line, lean:line) | Notes |
|---|---:|---|---|---|---|---|
| §5.1 def. isolated hyperedge | 83 | Hyperedge is isolated if its intersection with every other hyperedge is empty (loops allowed only as isolated hyperedges). | `MultiHypergraph.IsIsolatedHyperedge` | DEFINED | `page-093.tex:34`, `Bretto/Chapter5/Basic.lean:33` | Definition only (used as a standing assumption / in Lemma 5.1 text). |
| §5.1 def. eccentricity `ε(v)` | 83 | `ε(v)=sup{d(v,u):u∈V}` in a connected graph, else `+∞`. | `MultiHypergraph.eccentricity`, `dist_le_eccentricity`, `eccentricity_eq_top_of_not_reachable` | DEFINED | `page-093.tex:34-39`, `Bretto/Chapter5/Basic.lean:272,276,281` | Lean uses `ℕ∞` sup of `dist` (project `dist` is already `⊤` when unreachable), matching book's `+∞` convention. |
| §5.2 def. morphism (containment sense) | 84 | Map `f:V1->V2` is a morphism if for every `e1∈E1`, `f(e1) ⊆ e2` for some `e2∈E2` (different from Ch.1 morphism). | `MultiHypergraph.IsContainedMorphism`, `isContainedMorphism_id`, `IsContainedMorphism.comp`, `IsEdgeMorphism.isContainedMorphism` | DEFINED | `page-094.tex:29-33`, `Bretto/Chapter5/Basic.lean:43,48,54,69` | Explicitly kept distinct from §1.3.3 edge-morphism equality (`docs/GAPS.md` §7/§22). No book theorem number; supporting algebraic properties are proved. |
| Algorithm 6 (Hypergraph Reduction using Intersecting Hyperedges) | 84–85 | Build `W_{e_i}` (intersecting hyperedges), greedy covering `B`, then reduced hypergraph `RH=(RV,RE)` with `A_{e_i}={w_{e_j}: W_{e_i}∩W_{e_j}≠∅}`. | `MultiHypergraph.IsTouchingCover`, `MultiHypergraph.reductionHypergraph` (data model) | PARTIAL | `page-094.tex:41-49`, `page-095.tex:18-56`, `Bretto/Chapter5/Basic.lean:81,91` | Executable algorithm is a stub by project policy (`Bretto/Chapter5/Statements.lean:44-48`, `docs/GAPS.md` §22). Lean models Step-2 property (`IsTouchingCover`) and Step-3 object (`reductionHypergraph`) parameterized by chosen `B`; Step-2 greedy loop is garbled in print and not formalized. Book prints `∩=∅` but means `≠∅` (ERRATA E7; `page-095.tex:27,49`, `Basic.lean:88-90`). |
| Proposition 5.1 | 86 | HR-IH produces a without-repeated-hyperedge neighborhood hypergraph; complexity `O(m^2)`. | `mem_reductionHypergraph_self`, `reductionHypergraph_edge_eq_insert_neighborSet` (+ `reductionGraph`) | PARTIAL | `page-096.tex:36-40`, `page-096.tex:45-56`, `page-097.tex:2-16`, `Bretto/Chapter5/Basic.lean:101,113,126` | Neighborhood form proved: `A_b = insert b (Γ(b))` for the associated graph `Γ` (`reductionGraph`, Algorithm 8 graph; `Basic.lean:101-111,126-177`). Not proved/represented: `O(m^2)` complexity and "without repeated hyperedge" for book set semantics (Lean indices may duplicate equal `A_b`) (`Statements.lean:27-33`, `GAPS.md` §22). |
| Def. RAO / `V(W_{e_i})` (unnumbered) | 87 | Total order on `B` induced by order on `E`; `V(W_{e_i})=∪_{e_j∈W_{e_i}}{v:v∈e_j}`. | (none) | MISSING | `page-097.tex:18-25` | No Lean definition of RAO or `V(W_{e_i})`; Prop. 5.2 is formalized via a star-cover hypothesis instead. |
| Proposition 5.2 | 87–88 | There is a morphism `f` from `H` to `RH`. | `exists_isContainedMorphism_reductionHypergraph` | CORRECTED | `page-097.tex:27-56`, `page-098.tex:23-27`, `Bretto/Chapter5/Basic.lean:179` | Lean proves existence of a Chapter-5 containment morphism, but under an explicit star-cover hypothesis `∀v∈H.verts, ∃b∈B, v∈H.edge b` (and `B.Nonempty`) rather than the book's `V(W_b)` construction; `docs/GAPS.md` §22 notes the printed proof's gap. Also depends on E7 reading of intersections. |
| Algorithm 7 (Morphism from H to RH) | 88 | Compute `MinW_{e_j}` for each vertex using covering `B`. | (none, only existential morphism in Prop. 5.2) | MISSING | `page-098.tex:29-47` | No executable/functional Lean counterpart; only existential `exists_isContainedMorphism_reductionHypergraph`. |
| Lemma 5.1 | 88–89 | `|E|=|RE|` iff every hyperedge is isolated; `|E|>|RE|` iff `|E|>1` and some connected component has >2 hyperedges. | (none) | MISSING | `page-098.tex:49-59`, `page-099.tex:2-46`, `Bretto/Chapter5/Statements.lean:34-39` | Deferred: cardinality statement is about Algorithm-6 output and set-valued `RE`; current `RH` is indexed and parameterized by arbitrary covering `B` (`GAPS.md` §22). |
| Algorithm 8 (Graph associated to a Reduced Hypergraph) | 90 | Build graph `Γ=(RV,A)` with edge `{w_{e_i},w_{e_j}}` when `W_{e_i}∩W_{e_j}≠∅`. | `MultiHypergraph.reductionGraph` | PARTIAL | `page-100.tex:22-39`, `Bretto/Chapter5/Basic.lean:101` | Graph object is defined; executable algorithm/stub not implemented. Same E7 intersection correction applies (`page-100.tex:17` note). |
| §5.2.2 def. HR-MST / weight context (unnumbered) | 91 | Uses minimum spanning tree `T_e` of line graph `L(H)`, edge weights, eccentricity in `T_e`. | `MultiHypergraph.eccentricity` (generic graph eccentricity only) | PARTIAL | `page-100.tex:41-49`, `page-101.tex:34-45`, `Bretto/Chapter5/Basic.lean:272` | Only eccentricity is formalized; no `SimpleGraph` tree/MST/weight machinery or bridge from `L(H)` to spanning tree. |
| Remark 5.1 | 91 | Step 1 of Algorithm 6 constructs the neighborhood hypergraph of the line graph `L(H)`, denoted `H_{L(H)}`. | (none) | MISSING | `page-101.tex:25-30` | No `H_{L(H)}` definition/theorem in Chapter 5 Lean files. |
| Algorithm 9 (Hypergraph Reduction using MST) | 91 | HR-MST reduction: build covering/`RV` by BFS-like tiers of eccentricity in MST of `L(H)`, then generate `RE` as in Alg. 6. | (none) | MISSING | `page-101.tex:46-79` | Executable algorithm stub only by policy; no faithful Lean construction (`Statements.lean:44-48`, `GAPS.md` §22). |
| Lemma 5.2 | 92 | `H` connected iff `RH` obtained by Algorithm 9 is connected. | (none) | MISSING | `page-102.tex:17-45`, `Bretto/Chapter5/Statements.lean:40-43` | Deferred: depends on Algorithm 9's MST/eccentricity construction and lacks SimpleGraph/MultiHypergraph bridge (`GAPS.md` §22). |
| Def. iterated reduction `R^0H=H, R^{i+1}H=R R^i H` (unnumbered) | 92 | Inductive iteration of reduction. | (none) | MISSING | `page-102.tex:48-53` | No Lean operator/notation for iterated reduction. |
| Proposition 5.3 | 92 | A subhypergraph `H'⊆H` is a connected component iff some iterated Algorithm-9 reduction gives an isolated hyperedge `R^iH'`. | (none) | MISSING | `page-102.tex:56-72`, `Bretto/Chapter5/Statements.lean:41-44` | Deferred with Lemma 5.2 / specific Algorithm 9 reduction operator. |
| Proposition 5.4 | 93–94 | If `H1 ≃ H2` then there is a reduction `RH` such that `RH1 ≃ RH2`. | `HypergraphIso.reductionHypergraph_isomorphic` | PROVED | `page-103.tex:16-71`, `page-104.tex:2-3`, `Bretto/Chapter5/Basic.lean:215` | Lean proves reduction isomorphism after transporting covering family along edge bijection (`B.image e.edgeEquiv`). No `sorry` in `Bretto/Chapter5/Basic.lean`; theorem is fully proved. |
| Proposition 5.5 | 94 | Every partition of `RH` into induced subhypergraphs gives a partition of `H` into induced subhypergraphs. | (none) | MISSING | `page-104.tex:29-54`, `Bretto/Chapter5/Statements.lean:49-52` | Deferred: project has no "partition into induced subhypergraphs" notion (`GAPS.md` §22). |

### Gaps
- `MISSING`: RAO/`V(W_{e_i})` definition (`page-097.tex:18-25`) — add only if needed; current Prop. 5.2 uses a star-cover workaround.
- `MISSING`: Algorithm 7 explicit morphism (`page-098.tex:29-47`) — optional constructive companion to `exists_isContainedMorphism_reductionHypergraph`.
- `MISSING`: Lemma 5.1 (`page-098.tex:49-59`) — needs a set-semantics/cardinality model for Algorithm 6 output (or a quotient/deduped `RE`).
- `MISSING`: Remark 5.1 / `H_{L(H)}` (`page-101.tex:25-30`) — define neighborhood hypergraph of line graph if Ch5 line-graph bridge is added.
- `MISSING`: Algorithm 9 / Lemma 5.2 / Prop. 5.3 (`page-101.tex:46-79`, `page-102.tex:17-72`) — blocked on SimpleGraph/MST/line-graph bridge and a concrete HR-MST operator.
- `MISSING`: Prop. 5.5 (`page-104.tex:29-54`) — blocked on partition-into-induced-subhypergraphs API.
- `PARTIAL`: Algorithm 6/8 objects exist but executable algorithms are stubs (`page-095.tex:18-56`, `page-100.tex:22-39`, `Statements.lean:44-48`).
- `CORRECTED`: Prop. 5.2 uses explicit star-cover hypothesis, not book's `V(W_b)` map (`page-097.tex:27-56`, `Basic.lean:179-213`, `GAPS.md` §22).

### Reverse trace
- `Bretto.Chapter5.Basic.isContainedMorphism_id` (`Basic.lean:48`) — supporting lemma for Ch5 morphism; no numbered book theorem.
- `Bretto.Chapter5.Basic.IsContainedMorphism.comp` (`Basic.lean:54`) — supporting composition lemma.
- `Bretto.Chapter5.Basic.IsEdgeMorphism.isContainedMorphism` (`Basic.lean:69`) — bridge lemma (Ch1 morphism => Ch5 morphism).
- `Bretto.Chapter5.Basic.mem_reductionHypergraph_self` (`Basic.lean:113`) — helper for Prop. 5.1 neighborhood form.
- `Bretto.Chapter5.Basic.dist_le_eccentricity` / `eccentricity_eq_top_of_not_reachable` (`Basic.lean:276,281`) — helper lemmas for eccentricity definition.
- `Bretto.Chapter5.Examples.*` — example/`#guard` witnesses, not book theorem statements.

### Doc drift / errata notes
- `docs/ERRATA.md` E7 is present and matches this chapter: Algorithm 6/Prop. 5.1/5.2 printed `∩=∅` should be `∩≠∅` (`ERRATA.md:133-143`, `page-095.tex:27,49`, `Basic.lean:88-90`).
- `docs/GAPS.md` §22 accurately records Ch5 conventions/deferred items (isolated-loop convention, RAO/`V(W_{e_i})` omitted, Prop. 5.2 star-cover hypothesis, Algorithms 6–9 stubs, E7) (`GAPS.md:387-430`).
- `docs/SOURCES.md` has Chapter 5 declaration trace section (`SOURCES.md:169`); `docs/TAGS.md` has no B5.* tags (only B6/B7 tags appear) — minor traceability drift (chapter has no `@[bretto "B5..."]` tags in Lean).
- No contradiction found between Chapter 5 Lean defs and E7/E8/E9 (E8/E9 concern Chapter 6).

## Chapter 6

*Scope:* `latex/bretto/pages/page-105.tex`–`page-120.tex` (printed pp. 95–110), `Bretto/Chapter6/{Basic,Examples,Statements}.lean`, `blueprint/src/ch6.tex`, `docs/{SOURCES,TAGS,GAPS,ERRATA}.md`.

| Book item | Page | Book statement (paraphrase) | Lean declaration(s) | Status | Evidence (book:line, lean:line) | Notes |
|---|---:|---|---|---|---|---|
| §6.1 def. directed hypergraph / hyperarc / limbs | 95–96 | `\vec H=(V; \vec E)`, each hyperarc `e_i=(e_i^+;e_i^-)` with tail/head vertex sets; index stored in limb. | `DirHypergraph`, `hyperarc`, `underlying`, `order`, `size` | DEFINED | `page-105.tex:52-66`, `page-106.tex:2-6`, `Bretto/Chapter6/Basic.lean:41,53,56,59,63` | Separate `DirHypergraph` structure (tails/heads indexed by same `ι`) per GAPS §23. |
| §6.1 defs. tail/head unions, isolated vertex, no isolated vertex | 96 | `V(E^±)=∪e_i^±`; vertex isolated if outside all tails/heads. | `tailUnion`, `headUnion`, `edgeUnion`, `IsIsolatedVertex`, `IsWithoutIsolatedVertex` | DEFINED | `page-106.tex:32-34`, `Bretto/Chapter6/Basic.lean:70,74,78,82,86` | Standing assumption "without isolated vertex" is predicate, not field. |
| §6.1 standing limb assumptions (grey box) | 96 | For every hyperarc, `e^+∩e^- = ∅`, `e^+≠∅`, `e^-≠∅`. | `HasNonemptyLimbs`, `HasDisjointLimbs`, `SatisfiesStandingAssumptions` | DEFINED | `page-106.tex:28-31`, `Bretto/Chapter6/Basic.lean:92,98,103` | Kept as predicates because Prop. 6.3/contraction constructions can create empty/intersecting limbs (GAPS §23). |
| §6.1 def. simple dirhypergraph | 96 | Antichain on hyperarc vertex sets + cross-limb disjointness conditions. | `IsSimple` | DEFINED | `page-106.tex:34-41`, `Bretto/Chapter6/Basic.lean:116` | Lean uses distinct-index reading (`i ≠ j`) for cross-limb bullets; printed self-case is unsatisfiable (GAPS §23). |
| §6.1 defs. induced/sub-/partial dirhypergraph | 96 | Induced (no empty tail/head allowed), subdirhypergraph, partial dirhypergraph. | `inducedDirIndices`, `inducedDir`, `subDirIndices`, `subDir`, `partialDir` | DEFINED | `page-106.tex:48-50`, `Bretto/Chapter6/Basic.lean:313,319,328,333,352` | Induced keeps only indices with both limb traces nonempty. |
| §6.1 defs. stars and degrees | 96–97 | Tail/head/positive/negative/star sets; `d^+, d^-, d=d^+ + d^-`; limb star `H(x)`. | `tailStar`, `headStar`, `star`, `limbStar`, `posDeg`, `negDeg`, `degree`, `star_eq` | DEFINED | `page-106.tex:51-56`, `page-107.tex:2-15`, `Bretto/Chapter6/Basic.lean:128,133,137,148,153,157,162` | Lean stores star as index finset; `degree` sums tail/head incidences. |
| §6.1 def. 2k-uniform dirhypergraph | 97 | `|e_i^+|=|e_i^-|=k` for some `k>=1`. | `IsTwoKUniform` | DEFINED | `page-107.tex:16-17`, `Bretto/Chapter6/Basic.lean:185` | Predicate omits `k>=1` existence constraint (noted in code). |
| §6.1 defs. directed path/hyperpath and path properties | 97 | Directed path sequence with tail/head incidences; simple/semi-elementary/elementary/hypercycle/hypercircuit. | `DirWalkIn`, `DirWalkIn.append`, `DirPathData`, `HasDirectedPathOfLength`, `DirPathData.IsSimplePath`, `DirPathData.IsSemiElementary`, `DirPathData.IsElementary`, `DirPathData.IsElementaryHypercycle`, `HasHypercycle`, `HasNoHypercycle` | DEFINED | `page-107.tex:18-54`, `Bretto/Chapter6/Basic.lean:213,220,236,245,249,256,263,273,279,283` | Lean also provides `DirWalkIn` for connectivity proofs; path-data keeps book adjectives as predicates. |
| §6.1 defs. connected / strongly connected / symmetric | 98 | Connected if underlying hypergraph connected; strongly connected if directed hyperpath between every pair; symmetric if every hyperarc has reverse. | `IsConnected`, `IsStronglyConnected`, `IsSymmetric` | DEFINED | `page-108.tex:35-38`, `Bretto/Chapter6/Basic.lean:289,296,303` | `IsStronglyConnected` uses positive-length walks (GAPS §23). |
| §6.2 def. line directed graph `L(H)` | 98 | Vertices are hyperarcs; arc `(e_i,e_j)` if `e_i^- ∩ e_j^+ ≠ ∅`. | `DirHypergraph.lineDigraph` | DEFINED | `page-108.tex:41-48`, `Bretto/Chapter6/Basic.lean:371` | Implemented as a `DirHypergraph` on index vertices with pair-subtype arc indices. |
| Lemma 6.1 (connected / strongly connected) | 98 | `H` (strongly) connected iff `L(H)` is (strongly) connected. | `isConnected_iff_lineDigraph_isConnected`, `isStronglyConnected_iff_lineDigraph_isStronglyConnected` | STATED | `page-108.tex:49-53`, `Bretto/Chapter6/Statements.lean:35,51` | Both deferred as `sorry`; statements add explicit hypotheses after audit (GAPS §23). |
| §6.2 def. incidence digraph | 98 | Bipartite digraph on `V ⊔ E` with arcs from tails to hyperarc and hyperarc to heads. | `DirHypergraph.incidenceDigraph` | DEFINED | `page-108.tex:54-64`, `Bretto/Chapter6/Basic.lean:384` | Sum-indexed arc families. |
| §6.2 def. dual dirhypergraph `H*` | 98 | `H*=(E; (H^+(x);H^-(x))_{x∈V})`. | `DirHypergraph.dualDir` | DEFINED | `page-108.tex:66-72`, `Bretto/Chapter6/Basic.lean:421` | Defined for all `H`; book states it without isolated vertex. |
| §6.2 def. 2-section `[H]_2` | 98 | Digraph on `V`; arc `(x,y)` iff some hyperarc has `x` in tail and `y` in head. | `DirHypergraph.twoSection` | DEFINED | `page-108.tex:73-80`, `Bretto/Chapter6/Basic.lean:440` | Pair-subtype arc indices. |
| §6.2 def. hyperarc degrees `d(e^+), d(e^-), d(e)` | 98 | `d(e^+)=|e^+|`, `d(e^-)=|e^-|`, `d(e)=|e^+|+|e^-|=|e|`. | `limbCard`, `hyperarcDegree`, `hyperarcDegree_eq_card` | DEFINED | `page-108.tex:82-84`, `Bretto/Chapter6/Basic.lean:166,171,175` | `hyperarcDegree_eq_card` requires disjoint limbs. |
| Proposition 6.1 | 99–100 | For 2k-uniform dirhypergraph, `∑d(x)=∑d(e)=2km`, `∑d^+(x)=km`, `∑d^-(x)=km`. | `sum_posDeg_eq_sum_tailCard`, `sum_negDeg_eq_sum_headCard`, `twoKUniform_degree_sums` | PROVED | `page-109.tex:36-44`, `page-110.tex:2-39`, `Bretto/Chapter6/Basic.lean:462,482,504` | No `sorry` in `Chapter6/Basic.lean`; degree-sum identities proved. |
| Proposition 6.2 | 100 | Book states `L(H) ≃ [H*]_2`. | `reverseDir`, `lineDigraph_isomorphic_twoSection_dualDir_reverse` | CORRECTED | `page-110.tex:56-65`, `Bretto/Chapter6/Basic.lean:430,660`, `docs/ERRATA.md E8` | Book claim false for dual as defined (orientation reversed). Lean proves corrected form `L(H) ≅ [(H*)^rev]_2`. |
| §6.2 def. linear dirhypergraph / digraph / pending vertex | 100 | Linear if distinct hyperarcs share <=1 vertex; digraph if every hyperarc has singleton tail/head; pending vertex has degree 1. | `IsLinear`, `IsDigraph`, `IsPendingVertex`, `HasNoSymmetricArc` | DEFINED | `page-110.tex:67-75`, `Bretto/Chapter6/Basic.lean:190,195,200,204` | `HasNoSymmetricArc` captures grey-box convention. |
| Proposition 6.3 | 100–101 | Every nontrivial digraph (simple, no symmetric arc) is line digraph of a linear dirhypergraph, possibly with empty heads/tails. | `exists_linear_lineDigraph_isomorphic` | STATED | `page-110.tex:83-113`, `page-111.tex:27-46`, `Bretto/Chapter6/Statements.lean:69` | Deferred (`sorry`). Lean adds `hverts : ∀v, v∈Γ.verts` and drops connectedness from construction requirement (GAPS §23). |
| §6.3 def. Euler hypercycle / Eulerian | 101 | Hypercycle including each hyperarc exactly once. | `IsEulerian` | DEFINED | `page-111.tex:60-65`, `Bretto/Chapter6/Basic.lean:790` | Definition in Basic. |
| Theorem 6.1 | 101–102 | Connected digraph is Eulerian iff `d^+(x)=d^-(x)` for all vertices. | `isEulerian_iff_posDeg_eq_negDeg` | STATED | `page-111.tex:66-80`, `page-112.tex:2-36`, `Bretto/Chapter6/Statements.lean:86` | Deferred (`sorry`); book proof sketchy. |
| Remark 6.1 | 102 | Theorem 6.1 condition is neither sufficient nor necessary for Eulerian dirhypergraphs. | (none) | MISSING | `page-112.tex:58-62` | No Lean remark/counterexample theorem object. |
| §6.3 def. contraction (arc / 2 hyperarcs) | 102–103 | Arc contraction in digraph; contraction of 2 hyperarcs via dual 2-section arc contraction. | (none found in Chapter6/Basic.lean) | MISSING | `page-112.tex:64-76`, `page-113.tex:2-5` | No formal def present. |
| Lemma 6.2 | 103 | Dirhypergraph Eulerian iff its line directed graph is Hamiltonian. | `IsHamiltonian`, `isEulerian_iff_lineDigraph_isHamiltonian` | STATED | `page-113.tex:33-40`, `Bretto/Chapter6/Statements.lean:99` | `IsHamiltonian` defined; equivalence deferred (`sorry`). |
| Theorem 6.2 | 104 | Deciding whether a dirhypergraph has an Eulerian hypercycle is NP-complete. | (none) | OUT-OF-SCOPE | `page-114.tex:61-91`, `Bretto/Chapter6/Statements.lean:21-24` | Complexity-theoretic; explicitly out of scope. |
| Proposition 6.4 | 104–105 | For linear dirhypergraph, if every hyperarc balances `∑_{x∈e^+}d^-(x)=∑_{x∈e^-}d^+(x)`, then `L(H)` is Eulerian. | `lineDigraph_isEulerian_of_linear` | STATED | `page-114.tex:92-101`, `page-115.tex:2-22`, `Bretto/Chapter6/Statements.lean:111` | Deferred (`sorry`). |
| §6.3 def. hypersource / hypersink | 105 | Hypersource: tail vertices have in-degree 0 and any hyperarc meeting tail has same tail; hypersink dual. | `IsHypersource`, `IsHypersink` | DEFINED | `page-115.tex:45-58`, `Bretto/Chapter6/Basic.lean:702,708` | Definitions present. |
| Lemma 6.3 | 105 | Digraph without circuit has a vertex with `d^-(x)=0` and one with `d^+(y)=0`. | `exists_negDeg_eq_zero_and_posDeg_eq_zero` | STATED | `page-115.tex:67-82`, `Bretto/Chapter6/Statements.lean:124` | Deferred (`sorry`); Lean adds `verts.Nonempty` after audit. |
| Proposition 6.5 | 105–106 | Dirhypergraph without hypercycle iff its line directed graph without circuit. | `hasNoHypercycle_iff_lineDigraph` | STATED | `page-115.tex:84-93`, `page-116.tex:23-30`, `Bretto/Chapter6/Statements.lean:137` | Deferred (`sorry`). Book notation anomaly `L(Γ)` but meaning clear. |
| Corollary 6.1 | 106 | Book states equivalence: no hypercycle iff has a hypersource and a hypersink. | `exists_hypersource_and_hypersink_of_hasNoHypercycle` | CORRECTED | `page-116.tex:32-40`, `Bretto/Chapter6/Statements.lean:146`, `docs/ERRATA.md E9` | Converse false (E9). Lean states only forward direction, with `Nonempty ι` and `HasNoHypercycle` hypotheses (`sorry`). |
| §6.4.1 def. dirhypergraph isomorphism | 107–108 | Isomorphism as vertex bijection + index bijection preserving tail/head images. | `IsomorphicDir` | DEFINED | `page-117.tex:36-71`, `page-118.tex:2-16`, `Bretto/Chapter6/Basic.lean:601` | Lean encodes isomorphism structure/predicate. |
| §6.4.2 def. algebraic representation | 108 | For each hyperarc, pair of vector spaces with bases corresponding to tail/head vertices, and family of linear maps. | `AlgebraicRepresentation` | DEFINED | `page-118.tex:42-61`, `Bretto/Chapter6/Basic.lean:815` | Convention/fidelity note in tag `B6.4.2-rep`: partial maps read as linear maps; basis sets handled by cardinality (GAPS §23). |
| Remark 6.2 | 108 | Linear map may depend on cardinality of `B(e_i^+)`; partial linear maps allowed. | (none) | MISSING | `page-118.tex:63-66` | Reflected partially in representation convention. |
| §6.4.3 def. algebraic representation isomorphism | 108–109 | Index bijection and bijective linear maps commuting with representation maps; basis transported. | `AlgebraicRepresentationIso` | DEFINED | `page-118.tex:68-81`, `page-119.tex:2-35`, `Bretto/Chapter6/Basic.lean:832` | Definition present. |
| Theorem 6.3 | 109–110 | Isomorphic 2k-uniform dirhypergraphs with algebraic representations admit isomorphic representations. | `exists_isomorphic_representations` | STATED | `page-119.tex:64-103`, `page-120.tex:2-9`, `Bretto/Chapter6/Statements.lean:163` | Deferred (`sorry`). Book proof has unjustified commuting-bijection choice (GAPS §23); Lean states existential transport-style conclusion. |

### Gaps
- `MISSING`: Remark 6.1 (`page-112.tex:58-62`) — optional counterexample object.
- `MISSING`: arc/hyperarc contraction defs (`page-112.tex:64-76`, `page-113.tex:2-5`) — needed for Lemma 6.2 proof route.
- `MISSING`: Remark 6.2 (`page-118.tex:63-66`) — absorbed into convention.
- `STATED` (all `sorry` in `Bretto/Chapter6/Statements.lean`): Lemma 6.1 conn/strong, Prop. 6.3, Thm 6.1, Lemma 6.2, Prop. 6.4, Lemma 6.3, Prop. 6.5, Cor. 6.1 forward, Thm 6.3.
- `OUT-OF-SCOPE`: Theorem 6.2 NP-completeness.

### Reverse trace
- `hyperarcDegree_eq_card` (`Basic.lean:175`) — helper for degree identity.
- `star_eq` (`Basic.lean`) — star = tailStar ∪ headStar helper.
- `DirWalkIn.append` (`Basic.lean:220`) — path-composition helper.
- `sum_posDeg_eq_sum_tailCard` / `sum_negDeg_eq_sum_headCard` (`Basic.lean:462,482`) — Prop. 6.1 lemmas.
- `reverseDir` (`Basic.lean:430`) — correction helper for E8/Prop. 6.2 (not a numbered book item).
- `Chapter6/Statements.lean` contains only deferred theorem statements (`sorry`), no proved extras.

### Doc drift / errata notes
- E8 matches Prop. 6.2 exactly; Lean uses corrected isomorphism.
- E9 matches Corollary 6.1 converse failure; Lean states only forward direction.
- `docs/TAGS.md` includes Ch6 tags B6.1-def-simple/B6.1-lemma-*/B6.2-prop/B6.3-prop/B6.4-prop/B6.4.2-rep/B6.4.3-rep-iso/B6.5-prop but omits some defined/statement items present in code (Prop 6.1 named theorem, Thm 6.1/6.3, Lemma 6.2/6.3, Cor 6.1) — tag granularity drift.
- Source anomalies in TeX: Fig 6.1/6.2 cross-reference swap, Prop 6.3 figure caption mismatch, `L(Γ)`/`L(H)` notation in Prop. 6.5/Cor. 6.1.

## Chapter 7

*Scope:* `latex/bretto/pages/page-121.tex`–`page-126.tex` (printed pp. 111–116; p. 127+ is index), `Bretto/Chapter7/{Basic,Examples,Statements}.lean`, `blueprint/src/ch7.tex`, `docs/{SOURCES,TAGS,GAPS,ERRATA}.md`.

| Book item | Page | Book statement (paraphrase) | Lean declaration(s) | Status | Evidence (book:line, lean:line) | Notes |
|---|---:|---|---|---|---|---|
| §7.1.1 def. molecular hypergraph | 112 | Molecular structure model: vertices = atoms, size-2 hyperedges = simple covalent bonds, size>2 = polycentric bonds. | `MultiHypergraph.IsMolecularHypergraph` | DEFINED | `page-122.tex:22-34`, `Bretto/Chapter7/Basic.lean:34` | Lean convention: book's `deg(x)=2` read as edge cardinality `|e|=2` (GAPS §24). |
| §7.1.2 def. forbidden set / minimal forbidden set | 112 | Forbidden set: cells cannot use a channel simultaneously; minimal if no proper forbidden subset is forbidden. | `MultiHypergraph.IsMinimalForbiddenSet` | DEFINED | `page-122.tex:36-57`, `Bretto/Chapter7/Basic.lean:39` | Definition only. |
| §7.1.2 def. forbidden-set / minimal-forbidden-set hypergraph model | 112 | Vertices = cells; hyperedges = minimal forbidden sets. | `MultiHypergraph.forbiddenHypergraph`, `MultiHypergraph.minimalForbiddenHypergraph` | DEFINED | `page-122.tex:51-57`, `Bretto/Chapter7/Basic.lean:46,55` | Both all-`F` and minimal-`F` variants defined. |
| §7.1.3 def. template/parallel-data-structures hypergraph model | 112–113 | Vertices = data elements; hyperedges = templates (sets processed in parallel). | (none specific beyond generic `MultiHypergraph`) | MISSING | `page-122.tex:59-67`, `page-123.tex:2-10`, `Bretto/Chapter7/Statements.lean:22-25` | Intentional prose/model omission; no conflict-free-access formalization. |
| §7.1.4 def. constraint satisfaction problem (CSP) | 113 | CSP tuple `(V,D,R1(S1),...,Rk(Sk))` with variable set, domain, scopes, relations. | `ConstraintSatisfactionProblem`, `ConstraintSatisfactionProblem.IsSolution` | DEFINED | `page-123.tex:33-50`, `Bretto/Chapter7/Basic.lean:70,89` | Scopes represented as finsets (order forgotten) per GAPS §24. |
| §7.1.4 def. hypergraph associated to CSP | 113 | Vertices = variables; hyperedge for each constraint scope. | `cspHypergraph` | DEFINED | `page-123.tex:51-56`, `Bretto/Chapter7/Basic.lean:81` | Faithful to scope-as-hyperedge model. |
| §7.1.5 def. database-scheme hypergraph model | 113–114 | Vertices = attributes; hyperedges = relations between attributes. | (covered by `cspHypergraph`-style scope construction; no separate def) | PARTIAL | `page-123.tex:57-71`, `page-124.tex:2-6`, `Bretto/Chapter7/Statements.lean:26-30` | Same construction as CSP scopes; no separate definition. |
| §7.1.6 def. image / pixel / neighborhood `Γ_{α,β}(x)` | 114 | Image as map to intensity levels; neighborhood by attribute distance `<α` and grid distance `≤β`. | `imageNeighborhood` | DEFINED | `page-124.tex:32-52`, `Bretto/Chapter7/Basic.lean:101` | Distances are `ℚ`-valued (book real-valued) for decidability/computability (GAPS §24). |
| §7.1.6 def. Image Neighborhood Hypergraph (INH) / IANH | 114 | `H_{α,β} = (X, ({x} ∪ Γ_{α,β}(x))_{x∈X})`; α constant (INH) or adaptive (IANH). | `imageHypergraph` | DEFINED | `page-124.tex:52-66`, `Bretto/Chapter7/Basic.lean:111` | Same Lean construction covers INH/IANH. |
| Algorithm 10 (Image Adaptive Neighborhood Hypergraph) | 115 | Compute adaptive α per pixel (std. deviation on grid neighborhood), build `Γ_{α,β}(x)` and `H_{α,β}`. | (none; `imageHypergraph` is resulting construction) | MISSING | `page-125.tex:8-29`, `Bretto/Chapter7/Statements.lean:35-38` | Executable algorithm stub only by policy. |
| §7.1.7 def. partitioning of a hypergraph | 115 | Partition vertices into disjoint `V1..Vk`; induced partial subhypergraphs satisfy properties `P1..Pk`. | (none) | MISSING | `page-125.tex:47-56`, `Bretto/Chapter7/Statements.lean:31-34` | `P` is unspecified in book, so no faithful predicate can be stated. |

### Gaps
- `MISSING`: §7.1.3 template/conflict-free access model (`page-122.tex:59-67`) — intentionally omitted as prose modelling.
- `MISSING`: Algorithm 10 (`page-125.tex:8-29`) — executable algorithm stub only.
- `MISSING`: §7.1.7 partitioning property `P` (`page-125.tex:47-56`) — unspecified in book.
- `PARTIAL`: §7.1.5 database scheme (`page-123.tex:57-71`) — no separate Lean definition; equivalent scope construction already exists as CSP hypergraph.

### Reverse trace
- `forbiddenHypergraph` (`Bretto/Chapter7/Basic.lean:46`) — convenience constructor adjacent to minimal-forbidden-set model.
- `ConstraintSatisfactionProblem.IsSolution` (`Bretto/Chapter7/Basic.lean:89`) — natural companion; not a numbered theorem.
- `Bretto.Chapter7.Examples.*` — example/guard witnesses only.

### Doc drift / errata notes
- `docs/GAPS.md` §24 matches Chapter 7 formalization choices and omissions.
- `docs/TAGS.md` has B7.1.1-def, B7.1.2-def, B7.1.4-def, B7.1.6-def but no tag for `forbiddenHypergraph`, `IsMinimalForbiddenSet`, or `ConstraintSatisfactionProblem.IsSolution` — minor tag granularity drift.
- No Chapter 7 errata entries in `docs/ERRATA.md`.

## 3. Global reverse-trace (Lean declarations not tied to a numbered book item)

(Consolidated; per-chapter details in §2.)

| Lean declaration(s) | Location | Classification | Notes |
|---|---|---|---|
| `decidableExistsUniqueFintype` | `Bretto/Core.lean:18` | Intentional infrastructure | Supports finite `decide` instances. |
| `support`, `edgeMultiset`, `loopIndices`, `IsSubhypergraph` (relation) | `Bretto/Core.lean` | Intentional extras/helpers | Derived views / convenience predicates. |
| `WalkIn`/`SameComponent`/`sameComponentSetoid`/`components`/distance helpers | `Bretto/Core.lean` | Intentional infrastructure | Packages book connectivity/distance notions. |
| `enumEquivSubtype`, incidence/PSD/Jaccard proof helpers (`posSemidef_*`, `jaccard_*`, `jaccardDistance_triangle`, spectral helpers) | `Bretto/Chapter1/Algebra.lean` | Intentional proof infrastructure | Supports Thm 1.1/Cor 1.1/Prop 1.2/1.3 and spectral bounds. |
| `graphLinePreimage*`, walk-lifting helpers, tree-median/chordal machinery, dual-transfer lemmas, transversal/cover existence helpers | `Bretto/Chapter2/Graphs.lean`, `Helly.lean`, `Transversal.lean` | Intentional infrastructure | Supports Props 2.1/2.4/2.5/2.6/2.7/2.8, Thm 2.2, Lemmas 2.1/2.2. |
| `injectiveColoring`, coloring/index monotonicity/spec/min lemmas, decidability instances, Thm 3.7 parity/walk helpers | `Bretto/Chapter3/Basic.lean` | Intentional infrastructure | Supports Ch3 numbered results and `decide` examples. |
| `IsTriangleFree`/`exists_stable_card_eq`, `IsBalanced.induced`, `IsNormalHypergraph.isHelly` direction, `treewidth_le`/`hypertreeWidth_le`, `cycle4Graph*` counterexamples | `Bretto/Chapter4/Basic.lean`, `Chapter4/Examples.lean` | Intentional infrastructure / audit counterexamples | Counterexamples support E1/E10/GAPS audit claims. |
| `isContainedMorphism_id/comp`, `IsEdgeMorphism.isContainedMorphism`, `mem_reductionHypergraph_self`, eccentricity helper lemmas | `Bretto/Chapter5/Basic.lean` | Intentional helpers | Support Ch5 morphism/reduction definitions. |
| `DirWalkIn.append`, `hyperarcDegree_eq_card`, `star_eq`, `sum_posDeg_eq_sum_tailCard/headCard`, `reverseDir` | `Bretto/Chapter6/Basic.lean` | Intentional helpers / correction helper | `reverseDir` exists because of E8 correction. |
| `forbiddenHypergraph`, `IsMinimalForbiddenSet`, `ConstraintSatisfactionProblem.IsSolution` | `Bretto/Chapter7/Basic.lean` | Intentional extras | Natural companions to Ch7 constructions; not numbered book theorems. |
| `Bretto.Examples.*` across chapters | `Bretto/Chapter*/Examples.lean` | Intentional executable checks | Not book theorems; include counterexample witnesses (E1/E3/E4/E10/E11, Jaccard/entropy edge cases). |

**Potential misattribution / overclaim to review (not orphan code):** `B3.4-thm` (`exists_isKPartition_rank_sum_of_isEdgeTransitive`, `Chapter3/Basic.lean:1061+`) is tagged proved but only proves a trivial one-part partition and uses hyperedge-transitivity for part (ii), whereas book Thm 3.4 states vertex-transitive components and a nontrivial decomposition. Treat as fidelity-weakened (see §4).

## 4. Errata candidates / truth-gap notes

### Already documented (confirmed by audit)
- **E1 (Ch4, p.67):** Thm 4.8/Lemma 4.3 need totally balanced; balanced form false (`C₄` counterexample). Confirmed in Lean/docs.
- **E2 (Ch2, p.27):** Prop 2.2 false with §1.1 loop-exception degree; star-cardinality form proved.
- **E3 (Ch2, p.28):** Prop 2.3 dual-simplicity/linearity fails for true twins; intersection bound proved.
- **E4 (Ch1, p.7):** `Δ(H)=r(H*)` fails for loops.
- **E5 (Ch1, §1.3.2.1):** Thm 1.1 proof invalid as written (Schur on non-symmetric matrices); kernel/PSD result formalized.
- **E6 (Ch1, §1.3.2.2):** Prop 1.3 normalized-metric triangle step unjustified; metric proved under explicit hypotheses.
- **E7 (Ch5, p.84):** Algorithm 6 printed `∩ = ∅` should be `∩ ≠ ∅`.
- **E8 (Ch6, pp.99-100):** Prop 6.2 false for dual as defined; corrected to `L(H) ≅ [(H*)^rev]_2`.
- **E9 (Ch6, p.106):** Cor 6.1 converse false; only forward direction stated.
- **E10 (Ch4, p.73):** Thm 4.12(d) `>3` should be `>=3` (K3 counterexample).
- **E11 (Ch3, p.45):** Thm 3.2 missing `Δ=1` exception.

### New errata/truth-gap candidates (not currently in `docs/ERRATA.md`)
- **Candidate C1 (Ch4, Lemma 4.2, p.60):** not formalized; statement should be checked carefully against unimodular-subhypergraph conventions (induced vs partial vs general subhypergraph) before proving. No Lean counterexample found; *unverified*.
- **Candidate C2 (Ch6, Prop 6.5 / Cor 6.1 text, p.105-106):** notation uses `L(Γ)` where `L(H)` is intended (TeX evidence `page-115.tex:31-34`, `page-116.tex:19-22`). This is a transcription/book-notation inconsistency, minor (not mathematical falsehood) but worth an errata-note if tracking source typos.
- **Candidate C3 (Ch3, Thm 3.4 proof/content):** Lean's "proved" statement is weaker than book claim (trivial partition, edge-transitive part (ii)). Not a book erratum; it is a formalization-fidelity gap that can be misread as a completed theorem.

No `Statements.lean` entry outside Ch6 was found to be obviously false by small-case inspection in this pass; Ch6 statements remain `sorry` and were not model-checked beyond existing E8/E9 counterexamples.

## 5. Documentation drift

| Location | Drift | Evidence |
|---|---|---|
| `docs/SOURCES.md` Ch4 trace row | Lists `Thm 4.4 ... Stated (Chapter4/Statements.lean)` but theorem is proved | `Bretto/Chapter4/Basic.lean:206` defines `IsIntervalHypergraph.hasKonigProperty` with no `sorry`; TAGS `B4.4-thm` = proved. |
| `docs/SOURCES.md` Ch3 trace row | Lists `strongChromaticNumber_eq_chromaticNumber_twoSection` as Stated (Lemma 3.1 last part) but it is proved | `Bretto/Chapter3/Basic.lean:360` defines theorem; TAGS `B3.1-lemma` = proved. |
| `docs/SOURCES.md` Ch2 trace rows | Says `IsSubtreeHypergraph.isHelly` / `.hasKonigProperty` Stated in `Chapter2/Statements.lean`; conflicts with actual proved declarations and TAGS/blueprint | `Bretto/Chapter2/Helly.lean` has `IsSubtreeHypergraph.isHelly`; `Bretto/Chapter2/Transversal.lean` has `hasKonigProperty`; no `sorry` in Ch2 source files. |
| `Bretto/Chapter2/Statements.lean` header | Says "These are in `sorry` form..." but file contains no deferred sorry statements | File has only comments; no theorem/lemma declarations. |
| `docs/SOURCES.md` Ch4 table coverage | Omits many current Ch4 items (Thm 4.9-4.13, Prop 4.9-4.12, Cor 4.2/4.3, Remark 4.2 proved forms, Thm 4.5 equiv2, etc.) and contains confusing old "Thm 4.2 subtree => Helly" context | Compare `docs/SOURCES.md` around 120-170 with `docs/TAGS.md` Ch4 entries and `Bretto/Chapter4/Statements.lean`. |
| `docs/TAGS.md` status granularity for `B3.4-thm` | Marked proved/corrected but can be misread as full book Thm 3.4 | `Chapter3/Basic.lean:1061-1194` proves trivial one-part partition only; note is honest but status is easy to overread. |
| `docs/TAGS.md` missing tags | No B5 tags; Ch6 missing tags for some defs/theorems (Prop 6.1, Thm 6.1/6.3, Lemma 6.2/6.3, Cor 6.1 etc.); Ch7 missing `forbiddenHypergraph`/`IsMinimalForbiddenSet`/`IsSolution` | `docs/TAGS.md` has no `B5.` entries; code contains corresponding declarations. |
| Blueprint/doc naming | `SOURCES.md` uses "Done/Stated/Deferred" while TAGS uses proved/stated/corrected/definition and this audit uses the requested taxonomy | Minor but causes reconciliation friction. |
| `docs/SOURCES.md` Prop 1.4 omission | Prop 1.4 proved in Lean but not traced in SOURCES; blueprint Ch1 also omits it | `Bretto/Chapter1/Algebra.lean:1452` defines `isomorphic_dual_iff`; no `B1.4-prop` tag/trace row found. |

## 6. Prioritised next steps

1. **Fix proof-fidelity overclaim for Ch3 Thm 3.4 (`B3.4-thm`).** Either prove the actual book decomposition (auxiliary-hypergraph components / vertex-transitive induced subhypergraphs + rank sum) or downgrade status/tag/docs to PARTIAL/CORRECTED with explicit "trivial partition only" wording.
2. **Repair Chapter 4 balanced/subtree chain (E1-sensitive).** Prove Lemma 4.3 for totally balanced hypergraphs, then Thm 4.8 (`IsTotallyBalanced.isSubtreeHypergraph`) and a clean Prop 4.8 route (Berge) without relying on the false balanced form.
3. **Prove the high-leverage Ch4 acyclicity equivalences after the subtree/chordal prerequisites.** Prioritize Thm 4.12 (a<=>(b)/(c)/(d)/(e)) and Thm 4.13 (a<=>(b)/(c)) because they unlock many dependent statements (Prop 4.10/4.11/Cor 4.3, co-arboreal relations).
4. **Close Ch4 normal/perfect equivalences in dependency order.** Start with Thm 4.11 / Prop 4.9 equivalence pieces (building on proved Helly direction), then Cor 4.2 and Thm 4.10; treat Thm 4.9 (Lovász PG theorem) as a major external-style proof milestone.
5. **Resolve Ch6 statement backlog with E8/E9-safe statements.** Prove Lemma 6.1 / Lemma 6.3 / Prop 6.5 / Cor 6.1 forward first (graph/acyclicity infrastructure), then Thm 6.1 / Lemma 6.2 / Prop 6.4 / Prop 6.3 / Thm 6.3.
6. **Tighten Ch5 to a faithful but explicit "reduction object" API.** Add a deduped/set-semantics view for `RE` and prove Lemma 5.1/Prop 5.5 at that level; keep Algorithms 6-9 executable stubs out-of-scope unless intentionally implemented.
7. **Fill small but easy definition/theorem gaps.** Lemma 4.2 (unimodular closure properties), Prop 4.2/4.6/4.7, Lemma 3.3 combined wrapper, Prop 2.7(ii) equivalence, and a named Prop 1.4 trace/tag.
8. **Doc hygiene pass (no math changes).** Update `docs/SOURCES.md` (Thm 4.4 proved, Lemma 3.1 last part proved, Ch2 Prop 2.4/2.8 rows, Ch4 coverage), fix `Chapter2/Statements.lean` header, and add missing B5/B6/B7 tags or document why omitted.

## 7. Open questions / ambiguities (not resolved mid-audit)

- Should `B3.4-thm` be renamed/retyped to reflect the trivial partition proof, or should the full book Thm 3.4 be implemented?
- For Ch5, is the intended long-term model set-valued `RE` (deduplicated) or indexed `RE` (current), given Prop 5.1's "without repeated hyperedge" claim?
- For Ch4 planarity, should the project keep Thm 4.14(iii) as definition (current convention) or add a topological API and prove (i)-(iii)?
- For Prop 2.3, should Lean expose only the corrected intersection lemma (current) or also a corrected "dual is linear under no-true-twins" theorem?
- For Ch6 strong connectivity (`IsStronglyConnected`) and Lemma 6.1 hypotheses, are the added standing assumptions (nonempty limbs, no isolated vertex, simple/disjoint where used) the intended project-wide conventions?

*End of audit.*
