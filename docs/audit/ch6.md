> **Historical snapshot (2026-12-19).** This audit predates later proof
> and documentation commits; some statuses below were fixed afterwards.
> See [`../STATUS.md`](../STATUS.md), [`../TAGS.md`](../TAGS.md), and
> [`README.md`](README.md) in this directory for current status.

# Chapter 6 Audit — *Dirhypergraphs: Basic Concepts* (pp. 95–110)

**Book pages:** printed pp. 95–110 (`latex/bretto/pages/page-105.tex`–`page-120.tex`).  
**Lean files:** `Bretto/Chapter6/{Basic,Statements,Examples}.lean` (**10 `sorry`s** in `Statements.lean`).  
**Docs checked:** `blueprint/src/ch6.tex`, `docs/TAGS.md`, `docs/SOURCES.md`, `docs/ERRATA.md` (E8, E9), `docs/GAPS.md` (§23), `README.md`.

> **Critical truth gaps:**  
> 1. `isEulerian_iff_lineDigraph_isHamiltonian` (Lemma 6.2, `Statements.lean:103-106`) is **FALSE** in Lean because `IsHamiltonian` (`Basic.lean:797-801`) allows `len = 0` (`singleArcDir` counterexample).  
> 2. `lineDigraph_isEulerian_of_linear` (Prop. 6.4, `Statements.lean:115-119`) is **FALSE** as stated because it omits connectedness (disjoint union of two directed 3-cycles).

## Summary Counts (40 rows)

| Status | Count |
|---|---:|
| `PROVED` | 2 |
| `STATED` | 8 |
| `DEFINED` | 19 |
| `PARTIAL` | 3 |
| `CORRECTED` | 3 |
| `MISSING` | 1 |
| `OUT-OF-SCOPE` | 4 |
| `UNVERIFIED` | 0 |
| **Total** | **40** |

*(Note: Prop. 6.2 is `CORRECTED` and proved; Cor. 6.1 is `CORRECTED` and stated with `sorry`; Lemma 6.1 is 1 row representing 2 `sorry` theorems.)*

## Main Audit Table

| Book item | Page | Book statement (paraphrase) | Lean declaration(s) | Status | Evidence (book:line, lean:line) | Notes |
|---|---:|---|---|---|---|---|
| Ch. 6 intro open problems | 95 | 3 open problems (min-cost hyperflow, strong conn., Robbins). | — | `OUT-OF-SCOPE` | `page-105.tex:34-38`; `Statements.lean:24-25` | Prose/open problems. |
| §6.1 Dirhypergraph & hyperarc | 95–96 | `(V; E⃗)` with indexed limbs. | `DirHypergraph`, `order`, `size`, `hyperarc` | `DEFINED` | `page-105.tex:52-60`, `page-106.tex:30-31`; `Basic.lean:41-60` | `B6.1-def`. |
| §6.1 Underlying hypergraph | 96 | `H = (V; E)` underlying `H⃗`. | `underlying` | `DEFINED` | `page-106.tex:41-42`; `Basic.lean:63-67` | — |
| §6.1 Tail, head, limb | 96 | Terminology for limbs. | `tail`, `head` | `DEFINED` | `page-106.tex:42-49`; `Basic.lean:43-44` | — |
| §6.1 Standing grey box | 96 | `e⁺ ∩ e⁻ = ∅`, both nonempty. | `HasNonemptyLimbs`, `HasDisjointLimbs`, `SatisfiesStandingAssumptions` | `DEFINED` | `page-106.tex:51-54`; `Basic.lean:92-104` | Predicates, not fields. |
| §6.1 `V(E±)`, isolated vertex | 96 | Unions of heads/tails; isolated vertex. | `tailUnion`, `headUnion`, `edgeUnion`, `IsIsolatedVertex`, `IsWithoutIsolatedVertex` | `DEFINED` | `page-106.tex:56-57`; `Basic.lean:70-87` | — |
| §6.1 Simple dirhypergraph | 96 | (1) `eᵢ⊆eⱼ⇒i=j`; (2)-(3) limb disjointness. | `IsSimple` | `CORRECTED` | `page-106.tex:58-63`; `Basic.lean:116-122` | Restricts (2)-(3) to `i ≠ j` (`GAPS.md` §23). `B6.1-def-simple`. |
| §6.1 Induced/sub/partial | 96 | Undirected-style definitions. | `inducedDir*`, `subDir*`, `partialDir` | `DEFINED` | `page-106.tex:70-72`; `Basic.lean:313-364` | — |
| §6.1 Stars and degrees | 96–97 | `H±(x)`, `H⃗±(x)`, `d±(x)`, `d(x)`. | `tailStar`, `headStar`, `star`, `star_eq`, `limbStar`, `posDeg`, `negDeg`, `degree` | `DEFINED` | `page-106.tex:73-76`, `page-107.tex:31-43`; `Basic.lean:128-163` | `star_eq` proved. |
| §6.1 `2k`-uniform | 97 | `∃ k ≥ 1, ∀ i, \|eᵢ⁺\| = \|eᵢ⁻\| = k`. | `IsTwoKUniform` | `PARTIAL` | `page-107.tex:44-45`; `Basic.lean:185-186` | Omits `1 ≤ k`. |
| §6.1 Directed paths & hypercycles | 97 | Walks, simple, semi-elementary, elementary, hypercycle-free. | `DirWalkIn`, `DirPathData`, `HasDirectedPathOfLength`, `IsSimplePath`, `IsSemiElementary`, `IsElementary`, `IsElementaryHypercycle`, `HasHypercycle`, `HasNoHypercycle` | `PARTIAL` | `page-107.tex:46-79`; `Basic.lean:213-284` | Path-level "hypercycle free" missing (`GAPS.md` §23). |
| §6.1 Connected, strongly conn., symmetric | 98 | Underlying connected; directed path between pairs; reverse arcs. | `IsConnected`, `IsStronglyConnected`, `IsSymmetric` | `DEFINED` | `page-108.tex:33-37`; `Basic.lean:289-304` | — |
| §6.2 Line digraph `L(H⃗)` | 98 | Arc `(eᵢ,eⱼ)` iff `eᵢ⁻ ∩ eⱼ⁺ ≠ ∅`. | `lineDigraph` | `DEFINED` | `page-108.tex:41-46`; `Basic.lean:371-379` | — |
| **Lemma 6.1** | 98 | `H⃗` (strongly) connected ⇔ `L(H⃗)` (strongly) connected. | `isConnected_iff_lineDigraph_isConnected`, `isStronglyConnected_iff_lineDigraph_isStronglyConnected` | `STATED` | `page-108.tex:49-52`; `Statements.lean:44-47,59-64` | 2 `sorry`s; extra hyps (`TAGS.md:85-86`). |
| §6.2 Incidence digraph `Γ` | 98 | Bipartite digraph on `V ⊔ E⃗`. | `incidenceDigraph` | `DEFINED` | `page-108.tex:54-63`; `Basic.lean:384-415` | — |
| §6.2 Dual `H*⃗` | 98 | `(E; (H⃗⁺(x); H⃗⁻(x)))`. | `dualDir` | `DEFINED` | `page-108.tex:66-70`; `Basic.lean:421-426` | — |
| §6.2 2-section `[H⃗]₂` | 98 | Arc `(x,y)` iff `∃ e, x ∈ e⁺ ∧ y ∈ e⁻`. | `twoSection` | `DEFINED` | `page-108.tex:72-78`; `Basic.lean:440-454` | — |
| §6.2 Hyperarc degrees | 98 | `d(e) = \|e⁺\| + \|e⁻\| = \|e\|`. | `limbCard`, `hyperarcDegree`, `hyperarcDegree_eq_card` | `PROVED` | `page-108.tex:80-81`; `Basic.lean:166-178` | Under `HasDisjointLimbs`. |
| **Prop. 6.1** | 99–100 | `2k`-uniform degree sums (`2km`, `km`, `km`). | `twoKUniform_degree_sums` (+ helpers) | `PROVED` | `page-109.tex:36-44`, `page-110.tex:43-54`; `Basic.lean:462-522` | `B6.1-prop`. |
| **Prop. 6.2** | 100 | `L(H⃗) ≃ [H*⃗]₂`. | `lineDigraph_isomorphic_twoSection_dualDir_reverse` | `CORRECTED` | `page-110.tex:56-67`; `Basic.lean:660-696` | **PROVED** for reversed dual (**E8**, `Examples.lean:85-93`). |
| §6.2 Linear, digraph, pending, `t/h`, non-trivial | 100 | Digraph & linearity notions. | `IsLinear`, `IsDigraph`, `HasNoSymmetricArc`, `IsPendingVertex` | `PARTIAL` | `page-110.tex:69-81`; `Basic.lean:190-205` | Missing `t(a)`/`h(a)` & `IsNonTrivialDigraph`. |
| **Prop. 6.3** | 100–101 | Non-trivial digraph is `L(H⃗)` of linear `H⃗`. | `exists_linear_lineDigraph_isomorphic` | `STATED` | `page-110.tex:83-86`; `Statements.lean:76-82` | `sorry`; adds `∀ v, v ∈ Γ.verts`. |
| §6.3 Eulerian | 101 | Hypercycle using each hyperarc once. | `IsEulerian` | `DEFINED` | `page-111.tex:62-63`; `Basic.lean:790-792` | — |
| **Thm. 6.1** | 101–102 | Connected digraph Eulerian ⇔ `∀ x, d⁺(x) = d⁻(x)`. | `isEulerian_iff_posDeg_eq_negDeg` | `STATED` | `page-111.tex:66-69`; `Statements.lean:91-94` | `sorry`; `B6.1-thm`. |
| **Remark 6.1** | 102 | Thm. 6.1 condition neither suff. nor nec. for dirhypergraphs. | — | `MISSING` | `page-112.tex:58-61` | Fig. 6.4 example not formalised. |
| §6.3 Hamiltonian | 102 | Cycle through all vertices once. | `IsHamiltonian` | `DEFINED` | `page-112.tex:64-65`; `Basic.lean:797-801` | **BUG:** allows `len = 0`. |
| §6.3 Arc contraction `Γ/a⃗` | 102 | Remove `a⃗` and identify endpoints. | `contractArc` | `DEFINED` | `page-112.tex:66-70`; `Basic.lean:753-784` | — |
| §6.3 Hyperarc contraction `H⃗/(e,e')` | 102–103 | Via arc contraction in `[H⃗*]₂`. | `contractPair` | `DEFINED` | `page-112.tex:72-73`, `page-113.tex:33-35`; `Basic.lean:719-747` | — |
| **Lemma 6.2** | 103 | `H⃗` Eulerian ⇔ `L(H⃗)` Hamiltonian. | `isEulerian_iff_lineDigraph_isHamiltonian` | `STATED` | `page-113.tex:68-71`; `Statements.lean:103-106` | `sorry`; **FALSE** in Lean (`len = 0` bug). |
| §6.3 Poly-reducibility / Ham. NPC | 103–104 | Complexity defs. | — | `OUT-OF-SCOPE` | `page-113.tex:73-77`, `page-114.tex:45-59` | Out of scope. |
| **Thm. 6.2** | 104 | Eulerian hypercycle is NP-complete. | — | `OUT-OF-SCOPE` | `page-114.tex:61-67`; `Statements.lean:20-23` | Out of scope. |
| **Prop. 6.4** | 104–105 | Linear `H⃗` with balanced limb sums ⇒ `L(H⃗)` Eulerian. | `lineDigraph_isEulerian_of_linear` | `STATED` | `page-114.tex:92-99`; `Statements.lean:115-119` | `sorry`; **FALSE** (missing connectedness). |
| §6.3 Hypersource, hypersink | 105 | Boundary limb sets. | `IsHypersource`, `IsHypersink` | `DEFINED` | `page-115.tex:55-65`; `Basic.lean:702-710` | — |
| **Lemma 6.3** | 105 | Acyclic digraph has `d⁻=0` and `d⁺=0` vertices. | `exists_negDeg_eq_zero_and_posDeg_eq_zero` | `STATED` | `page-115.tex:67-70`; `Statements.lean:128-132` | `sorry`; adds `verts.Nonempty`. |
| **Prop. 6.5** | 105–106 | `H⃗` no hypercycle ⇔ `L(H⃗)` no circuit. | `hasNoHypercycle_iff_lineDigraph` | `STATED` | `page-115.tex:84-88`, `page-116.tex:21-24`; `Statements.lean:139-141` | `sorry`; `B6.5-prop`. |
| **Cor. 6.1** | 106 | No hypercycle ⇔ hypersource and hypersink. | `exists_hypersource_and_hypersink_of_hasNoHypercycle` | `CORRECTED` | `page-116.tex:28-35`; `Statements.lean:150-153` | `sorry`; forward only (**E9**, `Examples.lean:119-130`). |
| §6.4.1 Dirhypergraph iso | 107–108 | Bijections intertwining limbs. | `DirIso`, `IsomorphicDir` | `DEFINED` | `page-117.tex:36-70`, `page-118.tex:32-40`; `Basic.lean:593-603` | `B6.4.1-iso`. |
| §6.4.2 Algebraic representation | 108 | Vector spaces, lin. indep. bases, linear maps. | `AlgebraicRepresentation` | `DEFINED` | `page-118.tex:44-61`; `Basic.lean:815-825` | `B6.4.2-rep`. |
| **Remark 6.2** | 108 | Partial maps motivation. | — | `OUT-OF-SCOPE` | `page-118.tex:63-66` | Explanatory remark. |
| §6.4.3 Rep. iso & **Eq. (6.1)** | 108–109 | Commuting bijective linear maps mapping `B` to `B'`. | `AlgebraicRepresentationIso` | `DEFINED` | `page-118.tex:70-78`, `page-119.tex:41-62`; `Basic.lean:832-844` | `α_maps`/`β_maps` use `⊆` instead of `=`. |
| **Thm. 6.3** | 109–110 | Isomorphic `2k`-uniform ⇒ isomorphic reps `W, W'`. | `exists_isomorphic_representations` | `STATED` | `page-119.tex:64-68`; `Statements.lean:165-178` | `sorry`; `B6.4.3-thm`. |

## Gap Subsections

- **§6.1:** `IsSimple` (`CORRECTED`) — keep distinct-index form. `IsTwoKUniform` (`PARTIAL`) — add `1 ≤ k` where needed. Path-level hypercycle-free (`PARTIAL`) — add predicate only if needed.
- **§6.2:** Prop. 6.2 (`CORRECTED`, E8) — proved. Digraph helpers (`PARTIAL`) — add only if needed for Prop. 6.3.
- **§6.3:** Remark 6.1 (`MISSING`) — add small `decide` example in `Examples.lean`. Cor. 6.1 (`CORRECTED`, E9) — prove forward direction from Prop. 6.5 + Lemma 6.3. **Fix `IsHamiltonian` (`1 ≤ len`) and Prop. 6.4 (add connectedness).**

## Reverse Sweep & Documentation Drift

- **Orphans:** None.
- **Doc drift:** `SOURCES.md:231` attributes `∀ v ∈ verts` on Prop. 6.3 to `GAPS §23` (not there); `TAGS.md:89` (`B6.2-lemma`) and `TAGS.md:93` (`B6.4-prop`) don't flag false Lean statements; `GAPS.md:467` typo `"anti-counterexample"`; `ch6.tex` omits Remark 6.1.
- **Errata candidates:** **Prop. 6.4 missing connectedness (`page-114.tex:92-99`)**; `IsSimple` allows `e = a` (`page-106.tex:58-63`); semi-elementary cycle "all vertices distinct" (`page-107.tex:60`); Lemma 6.1 strong part needs simplicity; Thm. 6.3 unjustified bijection choice; minor typos/swapped refs (Fig. 6.1/6.2, `L(Γ)` for `L(H)`, etc.).
