# Design decisions

> **Status note (2026-12-26).** This file records the representation decisions
> as they were made. Several items marked "deferred" in the text below were
> completed later; the current statement-by-statement status is in
> `docs/TAGS.md` (generated) and the summary in `docs/STATUS.md`. The
> conventions listed here remain in force.

## Representation decision (written before Lean definitions)

Bretto §1.1 (printed p. 1) defines a hypergraph as a finite indexed family
`H = (V; E = (eᵢ)ᵢ∈I)` of subsets of a finite vertex set. Indices matter and
repetitions are allowed. The core representation is therefore:

```lean
structure MultiHypergraph (V ι : Type*) [Fintype ι] where
  verts : Finset V
  edge : ι → Finset V
  edge_subset_verts : ∀ i, edge i ⊆ verts
```

This is the recommended Step 5 representation, with no deviation:

- `verts` is explicit, so isolated vertices, the empty hypergraph, and the trivial
  hypergraph are representable without subtype contortions.
- `edge` is indexed by a finite type, so `size` counts indices and repeated edges
  retain multiplicity.
- The only structural invariant is `edge i ⊆ verts`.
- Bretto's standing assumptions (nonempty vertices, nonempty edge family, no
  empty hyperedge; p. 1) are separate predicates, never structure fields.
- `support : Finset (Finset V)` and `edgeMultiset : Multiset (Finset V)` are
  derived views. The support is not the core representation because it forgets
  multiplicity.
- `order = verts.card` and `size = Fintype.card ι`.
- `rank` and `coRank` return `Option ℕ`; an empty index type gives `none`.
  `IsKUniform k` requires both to be `some k`. This avoids inventing a maximum
  or minimum over the empty set.

### Module seam

`Bretto/Core.lean` contains the core structure and all §1.1–1.2 definitions,
including the constructors for induced, sub-, and partial hypergraphs, which
share the same invariant and finite-index reasoning.
`Bretto/Chapter1/Examples.lean` is the executable example/test surface for
§§1.1–1.3: empty, trivial, repeated-edge, loop, and Fano examples plus guarded
checks.

Module map (after the `Defs.lean` split; declaration names unchanged,
`Bretto/Defs.lean` is now an import shim):

| Module | Contents |
|---|---|
| `Bretto/Core.lean` | §1.1–1.2 core definitions |
| `Bretto/Meta/Tag.lean` | `@[bretto]` metadata attribute and report generator support |
| `Bretto/Chapter1/Algebra.lean` | §1.3 matrices, similarity/kernel, morphisms |
| `Bretto/Chapter1/Examples.lean` | §§1.1–1.3 executable examples |
| `Bretto/Chapter1/Statements.lean` | comment-only statement layer (all in-scope items proved) |
| `Bretto/Chapter2/Graphs.lean` | §2.1 graphs, line graphs, 2-sections |
| `Bretto/Chapter2/Helly.lean` | §§2.2–2.4 intersecting/Helly, subtree, conformal |
| `Bretto/Chapter2/Transversal.lean` | §§2.5–2.6 transversals, König, Lemma 2.2 |
| `Bretto/Chapter2/LinearSpaces.lean` | §2.7 linear spaces, Theorem 2.3 |
| `Bretto/Chapter2/Examples.lean` | §§2.1–2.2 executable examples |
| `Bretto/Chapter2/Statements.lean` | comment-only statement layer (all in-scope items proved) |
| `Bretto/Chapter3/Basic.lean` | Chapter 3 definitions and proved results |
| `Bretto/Chapter3/Examples.lean`, `Statements.lean` | executable examples; comment-only statement layer |
| `Bretto/Chapter4/Basic.lean` | §§4.1–4.6 definitions and most proved results |
| `Bretto/Chapter4/Faces.lean` | rotation-system (hypermap) model and the §4.6 Euler formula |
| `Bretto/Chapter4/Examples.lean`, `Statements.lean` | executable counterexamples; comment-only statement layer |
| `Bretto/Chapter5/Basic.lean` | §5.1–5.2 reduction–contraction definitions and results |
| `Bretto/Chapter5/Examples.lean`, `Statements.lean` | executable examples; comment-only statement layer |
| `Bretto/Chapter6/Basic.lean` | §§6.1–6.4 dirhypergraphs, derived constructions, Props. 6.1–6.5 |
| `Bretto/Chapter6/Examples.lean`, `Statements.lean` | executable counterexamples; comment-only statement layer |
| `Bretto/Chapter7/Basic.lean` | §7.1 modelling constructions (molecular, forbidden, CSP, image) |
| `Bretto/Chapter7/Examples.lean`, `Statements.lean` | executable examples; comment-only statement layer |

Chapters 3–7 use the `Basic` (definitions/proved results) / `Statements`
(retained empty/comment layer) / `Examples` layout; Chapter 4 adds `Faces`.

### §1.2 stretch decisions (added after the Chapter 1 MVP)

- **Dual** (`dual`): vertex type is the original edge index type `ι`, edges are
  stars `H(x)` over the subtype of vertices. This preserves multiplicity where
  Bretto's identification `V* = E` (pp. 6–7) does not; see `GAPS.md` §6 for the
  `Δ(H) = r(H*)` loop discrepancy this exposes.
- **Hereditary closure**: indexed by `Σ i, {s ⊆ eᵢ, s ≠ ∅}`, mirroring the
  book's `(𝒫(V(e)))_{e∈E} \ {∅}` (p. 6), so subsets arising from several edges
  retain multiplicity rather than collapsing to a support.
- **Complete**: `E = 𝒫(V) \ {∅}` (p. 6) is rendered as “every nonempty
  `s ⊆ V` is `∃!`-edge”, which also excludes repeated edges, matching the
  set-equality reading. `completeUniform` gives `K^k_n` (p. 6).
- **Steiner systems** `S(t;k;n)`: the book's bounds `2 ≤ t ≤ k < n` are explicit
  hypotheses; “exactly one hyperedge containing `T`” is `∃!` over *indices*, so
  a repeated edge would break uniqueness — the indexed reading. A small
  computable instance `decidableExistsUniqueFintype` (via
  `Fintype.existsUnique_iff_card_one`) supports `decide` examples.
- **Walks vs paths**: metric notions (connected, distance, components,
  diameter) use the inductive `WalkIn` (repeats allowed), which agree with
  Bretto's path-based notions at the level of existence and minima;
  `PathData` separately encodes Bretto's distinctness requirements verbatim.
  Distance lives in `ℕ∞`; components are quotient classes over `verts`.
  Equivalence of the two path notions is now proved
  (`exists_pathData_iff_exists_walkIn`, `GAPS.md` §10).

### §1.3 decisions

- Definitions for §§1.3.1–1.3.3 live in `Bretto/Chapter1/Algebra.lean`;
  executable examples in `Bretto/Chapter1/Examples.lean` (same module as the
  §§1.1–1.2 examples, for the shared Fig. 1.4/Fano/single-edge examples).
- **Incidence/adjacency/Laplacian matrices** are parametrized by explicit
  enumerations `ev : Fin n ≃ V`, `ei : Fin m ≃ ι` (Bretto fixes enumerations
  `V = {v₁,…,vₙ}`, `E = (e₁,…,e_m)`; our vertex *type* may be larger than
  `verts`, so the enumeration is data, with `hv : ∀ a, ev a ∈ H.verts`).
  `D(x)` of §1.3.1 is named `adjDegree` to avoid clashing with star `degree`.
- **Entropy** uses `Matrix.IsHermitian.eigenvalues` of the normalized
  Laplacian (proved Hermitian); the spectral bounds are proved
  (`B1.3.1-spectral`, `GAPS.md` §12).
- **Similarity** is formalised generally in an ambient finite type `γ`
  (Bretto's `f^𝒫(E) ⊆ 𝒫(V)`), with the touching maps as the canonical example
  and Proposition 1.1 proved for them. The kernel and metric theorems are
  proved (`B1.1-thm`, `B1.1-thm-pd`, `B1.3-prop`, `GAPS.md` §11); the book's
  Theorem 1.1 proof is invalid as written (ERRATA E5).
- **Proposition 1.4** is proved (`isomorphic_dual_iff`) under the book's
  no-isolated-vertex hypothesis, plus the explicit side conditions our
  representation needs (no empty hyperedge; every element of the vertex type
  is a vertex) — recorded in the docstring.

### §1.4 and Chapter 2 (§§2.1–2.2) decisions

- **§1.4**: `GenHypergraph` is a separate structure at `Bretto` level (edges
  over `V ⊕ ι`, `inl` = vertex, `inr` = hyperedge-as-element), with
  `inl_subset_verts` and the book's self-exclusion as fields. Its incidence
  matrix uses `finSumFinEquiv` columns `Fin (n + m)`, matching the book's
  `|E| × (|V| + |E|)` shape (p. 20).
- **Graphs stay hypergraphs**: §§2.1's multigraph/graph/clique/bipartite
  notions are predicates on `MultiHypergraph` (Bretto-sense simple +
  loop-free), not Mathlib `SimpleGraph` carriers. Derived graphs
  (`lineGraph`, `twoSection`, `genTwoSection`, `incidenceGraph`) are again
  `MultiHypergraph`s whose edge-index types are coe types of explicit
  finset filters (pairs `/` incidences), avoiding any `Fintype V` assumption
  and preserving multiplicity where Bretto does (`genTwoSection`).
- **Lemma 2.1** is proved via walk translation (`WalkIn.toLineGraph` /
  `ofLineGraph`) under explicit no-empty-edge/no-isolated hypotheses
  (`GAPS.md` §13). Examples live in `Bretto/Chapter2/Examples.lean`.

### §§2.3–2.7 decisions

- **Subtree hypergraphs** (§2.3): Bretto's form — a tree on the *same* vertex
  set whose induced subgraphs on hyperedges are subtrees. Formalised with a
  Mathlib `SimpleGraph` host on `↥H.verts` (`IsTree` + walk-staying-inside
  characterisation of induced connectedness; acyclicity is inherited).
  The path example transports `pathGraph 3` by comap along `Subtype.val`.
- **Numbers** `α, α', τ, ν, ρ`: all defined as `Finset.sup`/`min` over
  classically-filtered powersets (matching the book's extremal definitions);
  attainment lemmas (`exists_transversal_card_eq` etc.) make the
  `getD 0` convention for empty feasible sets harmless under the usual
  hypotheses (no empty edge / no isolated vertex).
- **Proposition 2.6** needs, beyond Bretto's statement, a no-isolated-vertex
  hypothesis (backward direction: singleton maximal cliques at isolated
  vertices) and nonempty edge index (forward direction, empty family) —
  both recorded at the theorem.

### Chapter 4 (§§4.1–4.3) decisions

- Chapter 4 definitions live in `Bretto/Chapter4/Basic.lean` (importing
  Chapter 3 for colorings), following the Chapter 3 layout. The retained
  `Bretto/Chapter4/Statements.lean` (like Chapter 2's) is now a comment-only
  layer: all its in-scope statements were later proved.
- Interval hypergraphs use a subtype enumeration `Fin |V| ≃ ↥verts` with
  `a < b` endpoints. Balancedness is stated over `PathData` cycles of length
  ≥ 3 (Remark 4.1's `M_l`, `l ≥ 3`), avoiding degenerate length-1 cycles.
- Total unimodularity is over `ℤ` submatrices with injective row/column
  selections; discrepancy signings are `Bool` colorings of `↥verts`.
  `HasStrongHellyProperty` quantifies over *nonempty* induced vertex sets
  (the empty induced subhypergraph would otherwise falsify it for every `H`).

### Chapter 6 (§§6.1–6.4) and Chapter 7 (§7.1) decisions

- **Dirhypergraphs** (§6.1): a separate `DirHypergraph` structure with
  indexed tail/head families sharing the index type (the limb-stored
  hyperarc number, p. 95). Standing assumptions (nonempty disjoint limbs;
  simple without isolated vertex) are predicates. Derived constructions
  (`lineDigraph`, `incidenceDigraph`, `dualDir`, `twoSection`) keep arc
  indices as subtypes, as in Chapter 2, so multiplicity is retained.
  The dual uses `↥H.verts` as index type (cf. undirected `dual`).
  Proposition 6.2 is proved with a reversed dual (ERRATA E8);
  Corollary 6.1's converse is false (E9). Strong connectivity uses
  positive-length directed walks (GAPS §23).
- **Algebraic representations** (§6.4.2): vector spaces are `ModuleCat`
  objects over the field (bundles the algebra instances; carriers in the
  field's universe), avoiding ∃-over-instances in Theorem 6.3's
  statement. Partial maps are read as linear maps.
- **Chapter 7** (§7.1): only constructions are formalised (molecular
  predicate, minimal-forbidden hypergraph, CSP hypergraph — which also
  covers database schemes §7.1.5 — and the image neighborhood hypergraph
  with `ℚ` distances). Algorithm 10 is out of scope and §7.1.7's unspecified
  partition property is not formalised (`Chapter7/Statements.lean`, GAPS §24).

### Terminology and conventions

- Bretto's `IsSimpleHypergraph` is the antichain condition from p. 3, not the
  common modern no-loops/no-repeats predicate.
- A loop index contributes 2 to degree; repeated loops each contribute 2.
- An induced hypergraph retains original indices and traces, but drops empty
  traces and singleton traces arising from non-loop edges.
- `IsLinearSpace` includes the book's no-empty/no-singleton-edge exclusion and
  unique containment of every pair of distinct vertices.
- The dual uses the original edge index type as its vertex type, preserving
  multiplicity rather than identifying vertices with the support.

## Mathlib v4.36.0 survey

Surveyed tag: `v4.36.0`, commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

Mathlib already has
[`Mathlib/Combinatorics/Hypergraph/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Hypergraph/Basic.lean).
Its carrier is set-based:

- `Hypergraph.vertexSet : Set α`
- `Hypergraph.edgeSet : Set (Set α)`
- `Hypergraph.subset_vertexSet_of_mem_edgeSet'`

Relevant declarations include `Hypergraph.Adj`, `EAdj`, `IsIsolated`, `IsLoop`,
`IsTrivial`, `IsComplete`, `IsLinear`, `image`, and `sUnion_edgeSet_subset_vertexSet`.
Because `edgeSet` is a `Set`, this carrier cannot retain repeated hyperedges and
has no explicit finite vertex finset.

Mathlib's indexed-block API in
[`Mathlib/Combinatorics/Design/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Design/Defs.lean)
is closer: `IncidenceSystem α β` has `block : β → Set α`, permits duplicate
blocks, and supplies `IsSimple` and `IsUniform`. However, it is set-based rather
than finset-based, does not provide Bretto's explicit `verts : Finset V` field,
and its `toHypergraph` conversion collapses duplicates. The dedicated
`Bretto.MultiHypergraph` is therefore retained for this source-faithful,
finite-index formalisation. Mathlib remains the only setup-phase dependency.

Mathlib is licensed under Apache-2.0; see its
[LICENSE](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/LICENSE)
and [citation guidance](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/CITATION.md).

## DeepMind Formal Papers / PaperLib survey

**Yes:** PaperLib has a substantial
[`PaperLib/Combinatorics/Hypergraph/`](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Hypergraph)
module family at the Lean-aligned `v4.36.0` tag (commit
`73c76b4ba5589d4214cc55baeacc7d3984d29c86`).

- `PaperLib.Combinatorics.Hypergraph.Defs` builds on TauCeti and Mathlib's
  set-based `Hypergraph`, adding order/size, degree, induced/subhypergraphs,
  trace, primal/line/Levi graphs, and related lemmas.
- `PaperLib/Combinatorics/Hypergraph/MultiHypergraph.lean` defines a finite
  edge-indexed `MultiHypergraph V E` with `verts : Finset V`, `edges : Finset E`,
  `inc : E → Finset V`, and `inc_subset_verts`. This is a strong future reuse
  candidate, but adding it now would pull TauCeti and other PaperLib dependencies
  into a setup phase explicitly restricted to Mathlib.
- Relevant later-phase modules include `TreeLike.lean`, `Hypertree.lean`,
  `Berge.lean`, `Linear.lean`, and regularity modules.
- PaperLib's annotations cite Bretto as related exposition for some definitions,
  but the defining sources are credited separately (for example Beeri–Fagin–
  Maier–Yannakakis and Gottlob–Leone–Scarcello for tree-like material). Reuse must
  preserve those scholarly attributions and must not be treated as a Bretto
  formalisation merely because Bretto is cited.
- PaperLib and TauCeti are Apache-2.0. Apache-2.0 requires licence delivery,
  retention of applicable notices, and marking modified files. PaperLib also
  asks users to cite Formal Papers/PaperLib and the linked original literature.
- Versioning: the root `google-deepmind/formal-papers` repository is PaperLib;
  formalised papers live in separate period repositories (`formal-papers-2013`,
  etc.), each independent Lake package pinning a PaperLib revision. No
  Bretto-titled formalisation was found in the surveyed `formal-papers-2013`
  metadata.

**Setup decision:** do not add PaperLib now. Revisit after the Chapter 1 API is
stable, especially for Chapter 2 graph conversions and Chapter 4 tree-like
notions, with an explicit dependency and attribution review.

Primary sources:

- <https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Hypergraph/Defs.lean>
- <https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Hypergraph/MultiHypergraph.lean>
- <https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/README.md>
- <https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/LICENSE>
