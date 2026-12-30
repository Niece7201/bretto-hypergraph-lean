> **Historical snapshot (2026-12-19).** This audit predates later proof
> and documentation commits; some statuses below were fixed afterwards.
> See [`../STATUS.md`](../STATUS.md), [`../TAGS.md`](../TAGS.md), and
> [`README.md`](README.md) in this directory for current status.

# Chapter 2 Audit — *Hypergraphs: First Properties* (pp. 23–42)

**Book pages:** printed pp. 23–42 (`latex/bretto/pages/page-033.tex`–`page-052.tex`).  
**Lean files:** `Bretto/Chapter2/{Graphs,Helly,Transversal,LinearSpaces,Statements,Examples}.lean` (`Statements.lean` has 0 declarations).  
**Docs checked:** `blueprint/src/ch2.tex`, `docs/TAGS.md`, `docs/SOURCES.md`, `docs/ERRATA.md` (E2, E3), `docs/GAPS.md` (§§13–16), `README.md`.

## Summary Counts (44 rows)

| Status | Count |
|---|---:|
| `PROVED` | 17 |
| `STATED` | 0 |
| `DEFINED` | 17 |
| `PARTIAL` | 0 |
| `CORRECTED` | 2 |
| `MISSING` | 5 |
| `OUT-OF-SCOPE` | 3 |
| `UNVERIFIED` | 0 |
| **Total** | **44** |

## Main Audit Table

| Book item | Page | Book statement (paraphrase) | Lean declaration(s) | Status | Evidence (book:line, lean:line) | Notes |
|---|---:|---|---|---|---|---|
| §2.1.1 Def: multigraph, edge, graph | 23 | Rank `≤ 2` hypergraph; simple loop-free multigraph is a graph | `IsMultigraph`, `IsGraph`, `IsGraph.card_eq_two` | `DEFINED` | `page-033.tex:28-30`, `Graphs.lean:30-46` | `IsGraph` adds `Nonempty` edges + Bretto-simple + loop-free. |
| §2.1.1 Def: `Γ(x)`, `Γ(A)`, `Γ^o(A)` | 23 | Neighborhood of vertex/set, open neighborhood `Γ(A)\A` | `neighborSet`, `neighborhood`, `openNeighborhood` | `DEFINED` | `page-033.tex:31-47`, `Graphs.lean:49-58` | `SOURCES.md:72`. |
| §2.1.1 Def: induced subgraph `Γ(V')` | 23 | Induced subgraph on `V' ⊆ V` | (reuses Ch. 1 `MultiHypergraph.induced`) | `DEFINED` | `page-033.tex:49-50` | No Ch. 2 alias. |
| §2.1.1 Def: bipartite graph | 23–24 | Partition `V = V₁ ⊔ V₂` with every edge between parts | `IsBipartite` | `DEFINED` | `page-033.tex:51`, `page-034.tex:12-15`, `Graphs.lean:75-78` | `SOURCES.md:74`. |
| §2.1.1 Remark: bipartite ⇔ no odd cycle | 24 | Well-known characterization of bipartite graphs | — | `MISSING` | `page-034.tex:16` | Noted deferred in `SOURCES.md:74`. |
| §2.1.1 Def: complete graph, clique, `ω(Γ)` | 24 | Every pair is an edge; complete subgraph; max clique size | `IsCompleteGraph`, `IsClique`, `cliqueNumber` | `DEFINED` | `page-034.tex:17-18`, `Graphs.lean:62-72` | `SOURCES.md:73`. |
| §2.1.1 Def: chordal graph, chord | 24 | Every cycle of `≥ 4` vertices has a chord | `IsChordal`, `SimpleGraph.IsChordal` | `DEFINED` | `page-034.tex:19`, `Helly.lean:867-870,1473` | Requires distinct witness vertices `a ≠ b` (F1). |
| §2.1.2 Def: line graph `L(H)` | 24 | Vertices `I` (or `E`); edges for intersecting pairs | `lineGraph` | `DEFINED` | `page-034.tex:24-28`, `Graphs.lean:88-95` | Always indexed by `ι` (`GAPS.md` §6). |
| **Lemma 2.1** | 24 | `H` connected ⇔ `L(H)` connected | `isConnected_lineGraph_iff` | `PROVED` | `page-034.tex:32-34`, `Graphs.lean:413-432` | Adds nonempty edges + no isolated vertex (`TAGS.md:17`). |
| **Prop. 2.1** | 24–25 | Every nontrivial graph `Γ` is `L(H)` for a linear `H` | `graphLinePreimage`, `graphLinePreimage_isLinear` | `PROVED` | `page-034.tex:36-38`, `Graphs.lean:229-330` | Private dummy point per star (`TAGS.md:18`). |
| §2.1.2 Def: 2-section `[H]₂` | 25 | Pairs of distinct vertices in a common hyperedge | `twoSection` | `DEFINED` | `page-035.tex:27`, `Graphs.lean:99-108` | `SOURCES.md:77`. |
| §2.1.2 Def: generalized 2-section `G[H]₂` | 25 | Labeled-edge multigraph with edges `(xy, e)` | `genTwoSection` | `DEFINED` | `page-035.tex:29-35`, `Graphs.lean:112-120` | `SOURCES.md:78`. |
| §2.1.2 Eq: edge count of `G[H]₂` | 25–26 | Total edges = `∑ \|eᵢ\|(\|eᵢ\|-1)/2` | `genTwoSection_size` | `PROVED` | `page-036.tex:20-22`, `Graphs.lean:124-140` | Untagged in `@[bretto]`. |
| §2.1.2 Remarks: `O(mr²)` and `Δ(G[H]₂) ≤ r(H)Δ(H)` | 26–27 | Asymptotic edge bound and max-degree bound | — | `MISSING` | `page-036.tex:23-26`, `page-037.tex:14-17` | Not formalised. |
| §2.1.2 Def: incidence graph `IG(H)` | 27 | Bipartite graph on `V ⊔ E` with `x ~ e ⇔ x ∈ e` | `incidenceGraph` | `DEFINED` | `page-037.tex:19`, `Graphs.lean:144-155` | `SOURCES.md:79`. |
| §2.1.2 Def: degree of hyperedge `d(e)` | 27 | `d(e) = \|e\|` | `edgeDegree` | `DEFINED` | `page-037.tex:21`, `Graphs.lean:81-82` | `SOURCES.md:75`. |
| **Prop. 2.2** | 27 | `∑ d(x) = ∑ d(e)` | `sum_star_card_eq_sum_edge_card` | `CORRECTED` | `page-037.tex:23-28`, `Graphs.lean:175-192` | **E2:** star-cardinality form (`TAGS.md:24`). |
| **Prop. 2.3** | 28 | Dual `H*` of linear `H` without isolated vertex is linear | `dual_star_inter_card_le_one` | `CORRECTED` | `page-038.tex:15-17`, `Graphs.lean:197-222` | **E3:** dual simplicity fails for true twins. Untagged. |
| §2.1.2 Def: neighborhood hypergraph `H_Γ` (indexed) | 28 | `H_Γ = (V, ({x} ∪ Γ(x))_{x ∈ V})` | `neighborhoodHypergraph` | `DEFINED` | `page-038.tex:23-26`, `Graphs.lean:160-169` | `SOURCES.md:82`. |
| §2.1.2 Def: deduplicated `H_Γ` | 28 | Without-repeated-hyperedge variant | — | `MISSING` | `page-038.tex:28-31` | Noted in `GAPS.md` §13. |
| §2.2.1 Def: intersecting family, `Δ₀`, star, `Δ`, triangle | 29–30 | Pairwise-intersecting subfamily, max size `Δ₀`, star `H(x)`, `Δ`, triangle | `IsIntersectingFamily`, `commonIntersection`, `intersectingNumber`, `maxStarCard` | `DEFINED` | `page-039.tex:22-25`, `page-040.tex:3-15`, `Helly.lean:31-58` | `triangle` not defined separately. |
| §2.2.1 Remark: `Δ₀(H) ≥ Δ(H)` | 30 | Star is an intersecting family, so `Δ₀(H) ≥ Δ(H)` | `star_isIntersectingFamily`, `maxStarCard_le_intersectingNumber` | `PROVED` | `page-040.tex:9-10`, `Helly.lean:61-75` | Untagged. |
| §2.2.2 Def: Helly & strong Helly | 30 | Every intersecting family has nonempty common intersection; same for partial induced | `IsHelly`, `HasStrongHellyProperty` | `DEFINED` | `page-040.tex:24-32`, `Helly.lean:40-47` | `SOURCES.md:87`. |
| §2.2.2 Remark: triangle ⇒ ¬Helly | 30 | Containing a triangle precludes Helly | — | `MISSING` | `page-040.tex:25-26` | Fano shows `¬IsHelly` in `Examples.lean:104-107`. |
| **Thm. 2.1** | 30–31 | Strong Helly ⇔ every triple `e_{xy}, e_{xz}, e_{yz}` meets in `{x,y,z}` | `hasStrongHellyProperty_iff_triple` | `PROVED` | `page-040.tex:41-48`, `Helly.lean:473-708` | Book induction proof (`TAGS.md:19`). |
| **Cor. 2.1 (Gilmore)** | 32 | Helly ⇔ for all `x,y,z`, edges containing `≥ 2` of them meet | `isHelly_iff_gilmore` | `PROVED` | `page-042.tex:8-12`, `Helly.lean:717-840` | Adds `hv : H.verts.Nonempty` (`TAGS.md:16`). |
| **Algorithm 2** (`StrongHelly`) | 32 | Checks strong Helly via `G[H]₂` | — | `OUT-OF-SCOPE` | `page-042.tex:16-33` | Executable algorithm out of scope. |
| **Algorithm 3** (`Helly`) | 32 | Checks Helly via `G[H]₂` | — | `OUT-OF-SCOPE` | `page-042.tex:37-60` | Executable algorithm out of scope. |
| §2.3 Def: subtree & dual subtree hypergraph | 33, 35 | Tree `Γ` on `V` where each hyperedge induces a subtree; dual thereof | `IsSubtreeHypergraph`, `IsDualSubtreeHypergraph` | `DEFINED` | `page-043.tex:9-14`, `Helly.lean:82-90` | `SOURCES.md:89`. |
| **Prop. 2.4** | 34 | Subtree hypergraph has the Helly property | `IsSubtreeHypergraph.isHelly` | `PROVED` | `page-044.tex:10-13`, `Helly.lean:306-465` | Adds `hv : H.verts.Nonempty` (`TAGS.md:27`). |
| **Prop. 2.5** | 34–35 | Line graph `L(H)` of a subtree hypergraph is chordal | `IsSubtreeHypergraph.isChordal_lineGraph` | `PROVED` | `page-044.tex:29-32`, `Helly.lean:1319-1447` | Via `no_cycle_of_subtrees` (`TAGS.md:28`). |
| **Thm. 2.2** | 35 | `H` subtree hypergraph ⇔ Helly and `L(H)` chordal | `isSubtreeHypergraph_iff_isHelly_and_isChordal_lineGraph` | `PROVED` | `page-045.tex:19-22`, `Helly.lean:2838-2850` | Adds nonempty edges (`TAGS.md:25`). |
| **Cor. 2.2** | 35 | `H*` conformal and its 2-section chordal ⇔ `H` subtree hypergraph | `isDualSubtreeHypergraph_iff_isConformal_and_isChordal_twoSection` | `PROVED` | `page-045.tex:28-31`, `Transversal.lean:754-780` | Dualized form; `TAGS.md:20` mislabels p. 36. |
| §2.4 Def: conformal hypergraph | 35 | Every maximal clique of `[H]₂` is a hyperedge of `H` | `IsTwoSectionClique`, `IsMaximalTwoSectionClique`, `IsConformal` | `DEFINED` | `page-045.tex:35-36`, `Helly.lean:95-107` | `SOURCES.md:92`. |
| **Prop. 2.6** | 36 | `H` conformal ⇔ `H*` has Helly property | `isConformal_iff_isHelly_dual` | `PROVED` | `page-046.tex:11-14`, `Transversal.lean:379-432` | Adds `[Nonempty ι]`, `hiso` (`TAGS.md:29`). |
| **Prop. 2.7 (iso)** | 36 | `L(H) ≃ [H*]₂` | `lineGraphIsoDualTwoSection` | `DEFINED` | `page-046.tex:49-53`, `Transversal.lean:437-468` | `TAGS.md:30`. |
| **Prop. 2.7 (i)⇔(ii)** | 36 | (`H` Helly ∧ `Γ = L(H)`) ⇔ max edges of `H*` are max cliques of `Γ` | — | `MISSING` | `page-046.tex:54-62` | Second part not formalised. |
| §2.5 Def: stable, strong stable, transversal, matching, cover & numbers | 37 | Definitions of `α, α', τ, ν, ρ` | `IsStableSet`, `IsStrongStableSet`, `IsTransversal`, `IsMatching`, `IsHyperedgeCover`, `stabilityNumber`, `strongStabilityNumber`, `transversalNumber`, `matchingNumber`, `coveringNumber` | `DEFINED` | `page-047.tex:11-39`, `Transversal.lean:30-78` | `τ`/`ρ` default to `0` via `.getD 0`. |
| §2.5.1 Examples (1)–(2) | 38 | Conference scheduling & factory hiring prose examples | — | `OUT-OF-SCOPE` | `page-048.tex:13-41` | Prose modelling examples. |
| **Lemma 2.2(i)** | 38 | `ν(H) ≤ τ(H)` | `matchingNumber_le_transversalNumber` | `PROVED` | `page-048.tex:47`, `Transversal.lean:161-170` | Adds `hne` (`TAGS.md:22`). |
| **Lemma 2.2(ii)** | 38 | `ρ(H) = τ(H*)` | `coveringNumber_eq_transversalNumber_dual` | `PROVED` | `page-048.tex:48`, `Transversal.lean:252-264` | Adds `hiso` (`TAGS.md:23`). |
| **Lemma 2.2(iii)** | 38 | `α'(H) = ν(H*)` | `strongStabilityNumber_eq_matchingNumber_dual` | `PROVED` | `page-048.tex:49`, `Transversal.lean:268-334` | `TAGS.md:21`. |
| **Lemma 2.2(iv)** | 38 | `α'(H) ≤ ρ(H)` | `strongStability_le_coveringNumber` | `PROVED` | `page-048.tex:50`, `Transversal.lean:338-343` | Adds `hiso`. Untagged. |
| §2.6 Def: König & dual König | 39 | `ν(H) = τ(H)` and `α'(H) = ρ(H)` | `HasKonigProperty`, `HasDualKonigProperty` | `DEFINED` | `page-049.tex:36-43`, `Transversal.lean:83-88` | Also `hasDualKonigProperty_iff`. |
| **Prop. 2.8** | 39–41 | Subtree hypergraph has the König property | `IsSubtreeHypergraph.hasKonigProperty` | `PROVED` | `page-049.tex:51-57`, `Transversal.lean:811-1317` | Leaf induction on host tree (`TAGS.md:31`). |
| §2.7 Def: linear space (reminder) | 41 | Every distinct pair in precisely one edge; trivial = 1 edge containing all | (Ch. 1 `IsLinearSpace`, `IsTrivialLinearSpace`) | `DEFINED` | `page-051.tex:41-44` | Reuses Ch. 1 definitions. |
| **Thm. 2.3** | 41–42 | Nontrivial, nonempty linear space has `m ≥ n` | `IsLinearSpace.order_le_size` | `PROVED` | `page-051.tex:46-49`, `LinearSpaces.lean:36-260` | Adds `hm : 2 ≤ H.size` (`TAGS.md:26`). |

## Gap Subsections

- **§2.1** — Bipartite odd-cycle char. (`MISSING`): bridge to Mathlib `SimpleGraph.colorable_two_iff`. `G[H]₂` bounds (`MISSING`): add algebraic lemmas. Prop 2.2 (`CORRECTED`, E2): keep star-cardinality form. Prop 2.3 (`CORRECTED`, E3): add `@[bretto]` tag. Deduplicated `H_Γ` (`MISSING`): mark out-of-scope or add variant.
- **§2.2** — Triangle ⇒ ¬Helly (`MISSING`): low priority helper.
- **§2.4** — Prop 2.7 (i)⇔(ii) (`MISSING`): ~20-line proof using `isConformal_iff_isHelly_dual` and `lineGraphIsoDualTwoSection`.

## Reverse Sweep & Documentation Drift

- **Orphans:** None (`Statements.lean` is empty). Missing `@[bretto]` tags: `genTwoSection_size`, `dual_star_inter_card_le_one`, `maxStarCard_le_intersectingNumber`, `strongStability_le_coveringNumber`.
- **Doc drift:** `README.md:51` and `docs/SOURCES.md:84,88,103,130,199,281-291` still mark Prop 2.1, Thm 2.1, Cor 2.1, Props 2.4–2.5/2.8, Thm 2.2 as deferred/stated; `SOURCES.md` places Ch. 2 rows under `## Chapter 1 declaration trace`; `GAPS.md` §16 omits Prop 2.8 proved; `TAGS.md:20` (`B2.2-cor`) cites p. 36 instead of p. 35; `TAGS.md:27` (`B2.4-prop`) uses `faithful` despite `hv : H.verts.Nonempty`.
- **Errata candidates:** Prop 2.1 proof admits `|E|=1` gives repeated edge; p. 26 unclosed `(`; p. 28 wrong Fig. 2.7 ref (should be 2.6); p. 30 greybox `e₁, e₃, e₃`; p. 35 Cor 2.2 ambiguous "its 2-section"; p. 36 Prop 2.6 proof writes `H` for `H*`; p. 38 Lemma 2.2 proof reversed `≤ 1` (needs `≥ 1`); p. 39 misnumbered `(ii)`/`(iii)`; pp. 40–41 Prop 2.8 typos; **pp. 41–42 Thm 2.3 proof sign error** (`(n-1)/n - (m-1)/m = 1/n - 1/m` instead of `1/m - 1/n`, deducing `n = m` from `1 = 1`).
