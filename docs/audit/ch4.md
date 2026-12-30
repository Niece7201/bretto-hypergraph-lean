> **Historical snapshot (2026-12-19).** This audit predates later proof
> and documentation commits; some statuses below were fixed afterwards.
> See [`../STATUS.md`](../STATUS.md), [`../TAGS.md`](../TAGS.md), and
> [`README.md`](README.md) in this directory for current status.

# Chapter 4 Audit — *Some Particular Hypergraphs* (pp. 57–82)

**Book pages:** printed pp. 57–82 (`latex/bretto/pages/page-067.tex`–`page-092.tex`).  
**Lean files:** `Bretto/Chapter4/{Basic,Statements,Examples}.lean` (+ cross-chapter chordality defs in `Bretto/Chapter2/Helly.lean`). **26 `sorry`s** in `Statements.lean`.  
**Docs checked:** `blueprint/src/ch4.tex`, `docs/TAGS.md`, `docs/SOURCES.md`, `docs/ERRATA.md` (E1, E10), `docs/GAPS.md` (§§18–21), `README.md`.

> **Critical truth gap:** `isAlphaAcyclic_iff_isChordalHypergraphGeThree` (`Statements.lean:240-244`, E10) appears **FALSE** as stated: `V={0,1,2,3,4}`, `e₀={0,1,2}`, `e₁={0,1,3}`, `e₂={0,2,4}` is simple, connected, no isolated vertex, nonempty edges, and `α`-acyclic, yet has a 3-cycle forbidden by `IsChordalGeThree`.

## Summary Counts (61 rows)

| Status | Count |
|---|---:|
| `PROVED` | 9 |
| `STATED` | 14 |
| `DEFINED` | 9 |
| `PARTIAL` | 5 |
| `CORRECTED` | 9 |
| `MISSING` | 12 |
| `OUT-OF-SCOPE` | 3 |
| `UNVERIFIED` | 0 |
| **Total** | **61** |

*(All 35 `@[bretto]` Ch. 4 tags in `TAGS.md` accounted for: 9 proved + 26 stated.)*

## Main Audit Table

| Book item | Page | Book statement (paraphrase) | Lean declaration(s) | Status | Evidence (book:line, lean:line) | Notes |
|---|---:|---|---|---|---|---|
| §4.1 def cluster | 57 | Closed interval `[x;y]`, ordered & interval hypergraph | `IsIntervalHypergraph` | `DEFINED` | `page-067.tex:32-45`; `Basic.lean:32` | Requires `a < b`, excludes loops (`GAPS.md` §18). |
| **Lemma 4.1 (Mantel 1907)** | 57 | Triangle-free simple graph satisfies `\|E\| ≤ \|V\|²/4` | `IsGraph.size_le` (`IsTriangleFree`) | `PROVED` | `page-067.tex:47-53`; `Basic.lean:324,351` | Untagged. |
| **Thm. 4.1(1)** | 59 | Connected ordered hypergraph is 2-colorable | `IsIntervalHypergraph.hasKColoring_two` | `PROVED` | `page-069.tex:26-29`; `Basic.lean:40` | `B4.1-thm1`. |
| **Thm. 4.1(2)** | 59 | `α(H) ≥ \|V(H)\|/2` for connected ordered `H` | `IsIntervalHypergraph.half_le_stabilityNumber` | `PROVED` | `page-069.tex:30`; `Basic.lean:84` | `B4.1-thm2`. |
| **Thm. 4.1(3)** | 59 | Triangle-free ordered `H` has `\|E\| ≤ \|V\|²/4` | — | `MISSING` | `page-069.tex:31`; `GAPS.md:252-254` | `Γ(H)` reduction absent. |
| **Thm. 4.2 (Helly)** | 59–60 | Convex sets in `ℝ^d` | — | `OUT-OF-SCOPE` | `page-069.tex:67-70`, `page-070.tex:19-21` | Convex geometry theorem. |
| **Thm. 4.3** | 60 | Ordered hypergraph has Helly property | `IsIntervalHypergraph.isHelly` | `PROVED` | `page-070.tex:23-26`; `Basic.lean:174` | Adds `verts.Nonempty`; `B4.3-thm`. |
| **Thm. 4.4** | 60 | Ordered hypergraph has König property | `IsIntervalHypergraph.hasKonigProperty` | `PROVED` | `page-070.tex:34-37`; `Basic.lean:206` | Via Prop 2.8; `B4.4-thm`. |
| §4.2.1.1 def cluster | 60 | Totally unimodular matrix; unimodular hypergraph | `IsTotallyUnimodular`, `incidenceMatrixInt`, `IsUnimodularHypergraph` | `DEFINED` | `page-070.tex:53-59`; `Basic.lean:496,503,511` | Existential over enumerations. |
| **Lemma 4.2** | 60 | Dual/sub/partial of unimodular are unimodular | — | `MISSING` | `page-070.tex:61-64` | Not stated or proved. |
| §4.2.1.2 def cluster | 61 | `disc(H,χ)`, `disc(H)`, `herdisc(H)` | `discrepancyOf`, `discrepancy`, `hereditaryDiscrepancy` | `DEFINED` | `page-071.tex:18-44`; `Basic.lean:517,523,528` | Signs encoded by `Bool`. |
| **Eq. (4.1)** | 61 | Ghouila-Houri partition inequality | — | `MISSING` | `page-071.tex:60-62` | Inside Thm 4.5 proof. |
| **Thm. 4.5 (1)⇔(2)** | 61 | Unimodular ⇔ all induced have equitable 2-coloring | `isUnimodularHypergraph_iff_forall_induced_hasEquitableColoring_two` | `STATED` | `page-071.tex:46-54`; `Statements.lean:47` | `sorry`; `B4.5-thm-equiv2`. |
| **Thm. 4.5 (1)⇔(3)** | 61 | Unimodular ⇔ `herdisc(H) ≤ 1` | `isUnimodularHypergraph_iff_hereditaryDiscrepancy_le_one` | `STATED` | `page-071.tex:46-54`; `Statements.lean:37` | `sorry`; `B4.5-thm`. |
| **Thm. 4.6 (Chernoff)** | 62 | `P(Y_n > λ) < exp(−λ²/(2n))` | — | `OUT-OF-SCOPE` | `page-072.tex:54-64`; `GAPS.md:256-257` | Probabilistic bound. |
| **Thm. 4.7** | 62 | `disc(H) ≤ √(2n ln(2m))` | `discrepancy_le` | `STATED` | `page-072.tex:68-71`; `Statements.lean:59` | `sorry`; `B4.7-thm`. |
| **Prop. 4.1** | 64 | Interval hypergraph is unimodular | `IsIntervalHypergraph.isUnimodularHypergraph` | `STATED` | `page-074.tex:21-23`; `Statements.lean:28` | `sorry`; `B4.1-prop`. |
| §4.3 def cluster | 64 | Balanced & totally balanced | `cycleVertexFinset`, `IsBalanced`, `IsTotallyBalanced` | `DEFINED` | `page-074.tex:39-44`; `Basic.lean:535,542,548` | — |
| **Remark 4.1** | 64 | Incidence-graph chord & `M_l` characterization | — | `MISSING` | `page-074.tex:46-64` | Not defined. |
| **Prop. 4.2** | 64 | Partial of (totally) balanced is (totally) balanced | — | `MISSING` | `page-074.tex:66-70` | Not stated or proved. |
| **Prop. 4.3 (bal)** | 65 | Balanced ⇔ all sub ⇔ all induced balanced | `IsBalanced.induced` (proved), `isBalanced_iff_induced` (stated) | `PARTIAL` | `page-075.tex:24-32`; `Basic.lean:739`, `Statements.lean:68` | `sorry`; clause (2) missing; `B4.3-prop`. |
| **Prop. 4.3 (tot)** | 65 | Totally balanced ⇔ all sub ⇔ all induced | `isTotallyBalanced_iff_induced` | `PARTIAL` | `page-075.tex:24-32`; `Statements.lean:79` | `sorry`; clause (2) missing; `B4.3-prop-totally`. |
| **Prop. 4.4 (bal)** | 66 | `H` balanced ⇔ `H*` balanced | `isBalanced_iff_isBalanced_dual` | `STATED` | `page-076.tex:16-19`; `Statements.lean:89` | `sorry`; `B4.4-prop`. |
| **Prop. 4.4 (tot)** | 66 | `H` totally balanced ⇔ `H*` totally balanced | `isTotallyBalanced_iff_isTotallyBalanced_dual` | `STATED` | `page-076.tex:16-19`; `Statements.lean:96` | `sorry`; `B4.4-prop-totally`. |
| **Prop. 4.5 (Helly)** | 66 | (Totally) balanced ⇒ Helly | `IsBalanced.isHelly` | `PROVED` | `page-076.tex:27-30`; `Basic.lean:555` | Adds `verts.Nonempty`; `B4.5-prop-helly`. |
| **Prop. 4.5 (conf.)** | 66 | (Totally) balanced ⇒ conformal | `IsBalanced.isConformal` | `CORRECTED` | `page-076.tex:27-30`; `Statements.lean:111` | `sorry`; adds `verts.Nonempty`, `IsWithoutIsolatedVertex`; `B4.5-prop-conformal`. |
| **Cor. 4.1** | 66 | (Totally) balanced ⇒ strong Helly | `IsBalanced.hasStrongHellyProperty` | `PROVED` | `page-076.tex:58-60`; `Basic.lean:790` | Adds `verts.Nonempty`; `B4.1-cor`. |
| **Lemma 4.3** | 66 | (Totally) balanced ⇒ `L(H)` chordal | — | `MISSING` | `page-076.tex:62-64`; `ERRATA.md:10-20` | False for plain balanced (`C₄`, E1). |
| **Thm. 4.8** | 66 | (Totally) balanced ⇒ subtree hypergraph | `IsTotallyBalanced.isSubtreeHypergraph` | `CORRECTED` | `page-076.tex:76-78`; `Statements.lean:125` | `sorry`; `IsTotallyBalanced` (E1) + standing hyps (F3); `B4.8-thm`. |
| **Prop. 4.6** | 67 | Totally balanced ⇒ all sub are subtree | — | `MISSING` | `page-077.tex:24-27` | Not stated or proved. |
| **Prop. 4.7** | 67 | All sub dual subtree ⇒ totally balanced | — | `MISSING` | `page-077.tex:37-40` | Not stated or proved. |
| **Prop. 4.8** | 68 | Balanced ⇔ induced `χ ≤ 2` | `isBalanced_iff_chromaticNumber_induced_le_two` | `CORRECTED` | `page-078.tex:17-20`; `Statements.lean:138` | `sorry`; book proof broken (E1); `B4.8-prop`. |
| §4.4 def cluster | 68 | Normal, perfect (`χ=ω`/`θ=α`), complement | `IsPerfectGraph`, `complementGraph`, `IsNormalHypergraph` | `PARTIAL` | `page-078.tex:41-62`; `Basic.lean:802,809,821` | `θ` not defined (`GAPS.md` §19). |
| **Thm. 4.9 (PGT)** | 68 | Graph perfect ⇔ complement perfect | `isPerfectGraph_iff_isPerfectGraph_complementGraph` | `CORRECTED` | `page-078.tex:66-69`; `Statements.lean:156` | `sorry`; adds `IsGraph`; `B4.9-thm`. |
| **Rem. 4.2 (chordal)** | 69 | Chordal graphs are perfect | `IsGraph.isPerfectGraph_of_isChordal` | `PROVED` | `page-079.tex:31-34`; `Basic.lean:1318` | Dirac simplicial vertex; `B4.2-remark-chordal`. |
| **Rem. 4.2 (bipartite)** | 69 | Bipartite graphs are perfect | `IsGraph.isPerfectGraph_of_isBipartite` | `PROVED` | `page-079.tex:31-34`; `Basic.lean:899` | Direct `ω ≤ 2`; `B4.2-remark-bipartite`. |
| **Thm. 4.10** | 69 | Normal hypergraph is bicolorable | `IsNormalHypergraph.isBicolorable` | `STATED` | `page-079.tex:38-40`; `Statements.lean:166` | `sorry`; `B4.10-thm`. |
| **Thm. 4.11** | 69 | Normal ⇔ every partial has König property | `isNormalHypergraph_iff_forall_partial_hasKonigProperty` | `STATED` | `page-079.tex:46-49`; `Statements.lean:175` | `sorry`; `B4.11-thm`. |
| **Prop. 4.9** | 69 | Normal ⇔ Helly ∧ `L(H)` perfect | `IsNormalHypergraph.isHelly` (proved), `isNormalHypergraph_iff_isHelly_and_isPerfectGraph_lineGraph` (stated) | `CORRECTED` | `page-079.tex:53-56`; `Basic.lean:831`, `Statements.lean:195` | `sorry`; adds `verts.Nonempty`, nonempty edges (F4). |
| **Cor. 4.2** | 70 | Every subtree hypergraph is normal | `IsSubtreeHypergraph.isNormalHypergraph` | `STATED` | `page-080.tex:56-58`; `Statements.lean:205` | `sorry`; `B4.2-cor`. |
| §4.5 def cluster | 71 | Articulation set, reduced, chordal (`len > 3`) | `IsArticulationSet`, `IsReducedHypergraph`, `IsChordal*` | `DEFINED` | `page-081.tex:39-59`; `Basic.lean:1587,1596`; `Chapter2/Helly.lean:867-895` | — |
| **Definition 4.1** | 72 | Dual subtree hypergraph | `IsDualSubtreeHypergraph` | `DEFINED` | `page-082.tex:22-28`; `Chapter2/Helly.lean:89` | — |
| §4.5.1 def cluster | 72–73 | `α`-acyclic, Graham GR1/GR2, `β`-cycle, `β`-acyclic | `IsAlphaAcyclic`, `grahamDelete*`, `GrahamReducible`, `IsBetaCycle`, `IsBetaAcyclic` | `DEFINED` | `page-082.tex:32-44`, `page-083.tex:36-43`; `Basic.lean:1610-1670` | `GAPS.md` §20. |
| **Thm. 4.12 (a)⇔(b/c)** | 72–73 | `α`-acyclic ⇔ dual subtree hypergraph | `isAlphaAcyclic_iff_isDualSubtreeHypergraph` | `CORRECTED` | `page-082.tex:48-53`, `page-083.tex:29-31`; `Statements.lean:221` | `sorry`; adds `verts.Nonempty` + standing hyps. |
| **Thm. 4.12 (a)⇔(d)** | 72–73 | `α`-acyclic ⇔ chordal hypergraph | `isAlphaAcyclic_iff_isChordalHypergraphGeThree` | `CORRECTED` | `page-082.tex:48-53`, `page-083.tex:32`; `Statements.lean:240` | `sorry`; **FALSE as stated** (see top note). |
| **Thm. 4.12 (a)⇔(e)** | 72–73 | `α`-acyclic ⇔ Graham terminates | `isAlphaAcyclic_iff_grahamReducible` | `STATED` | `page-082.tex:48-53`, `page-083.tex:33`; `Statements.lean:250` | `sorry`; `B4.12-thm-ae`. |
| **Thm. 4.13 (a)⇔(b)** | 73 | `β`-acyclic ⇔ totally balanced | `isBetaAcyclic_iff_isTotallyBalanced` | `STATED` | `page-083.tex:45-53`; `Statements.lean:261` | `sorry`; `B4.13-thm-ab`. |
| **Thm. 4.13 (a)⇔(c)** | 73 | `β`-acyclic ⇔ all sub `α`-acyclic | `isBetaAcyclic_iff_forall_subhypergraph_isAlphaAcyclic` | `PARTIAL` | `page-083.tex:45-53`; `Statements.lean:281` | `sorry`; maximal contained-edge family only (F10). |
| §4.5.2 def cluster | 75 | Arboreal, co-arboreal, `γ`-cycle, `γ`-acyclic | `IsGammaCycle`, `IsGammaAcyclic`, `IsArboreal`, `IsCoArboreal` | `DEFINED` | `page-085.tex:24-35,51-59`; `Basic.lean:1675-1710` | — |
| Co-arboreal char. | 75 | Co-arboreal ⇔ conformal ∧ every cycle ≥3 has 3 verts in 1 edge | `isCoArboreal_iff_isConformal_and_forall_cycle` | `CORRECTED` | `page-085.tex:31-35`; `Statements.lean:314` | `sorry`; adds nonempty edges, no isolated (F5). |
| **Prop. 4.10** | 75 | Arboreal ⇔ Helly ∧ `L(H)` chordal | `isArboreal_iff_isHelly_and_isChordal_lineGraph` | `STATED` | `page-085.tex:37-40`; `Statements.lean:295` | `sorry`; `B4.10-prop`. |
| §4.5.3 def cluster | 75–77 | Tree/hypertree decomposition, widths `w, tw, hw` | `TreeDecomposition`, `treewidth`, `HypertreeDecomposition`, `hypertreeWidth` | `DEFINED` | `page-085.tex:69-70`, `page-086.tex:19-51`, `page-087.tex:26-37`; `Basic.lean:1716-1780` | — |
| **Prop. 4.11** | 77 | `α`-acyclic ⇔ singleton-bag hypertree decomp. | `isAlphaAcyclic_iff_exists_hypertreeDecomposition_singleton` | `CORRECTED` | `page-087.tex:44-48`; `Statements.lean:333` | `sorry`; adds `verts.Nonempty` + standing hyps. |
| **Cor. 4.3** | 78 | `α`-acyclic ⇔ `hw(H) ≤ 1` | `isAlphaAcyclic_iff_hypertreeWidth_le_one` | `STATED` | `page-088.tex:38-40`; `Statements.lean:350` | `sorry`; `B4.3-cor`. |
| **Def. 4.2** | 79 | Planar embedding (disk regions & faces) | — | `MISSING` | `page-089.tex:23-34`; `GAPS.md:370-385` | No face API in Mathlib. |
| **Def. 4.3** | 79 | Graph planar embedding (black/white faces) | — | `MISSING` | `page-089.tex:41-54`; `GAPS.md:370-385` | No face API in Mathlib. |
| **Thm. 4.14** | 80 | (i) planar emb. ⇔ (ii) graph emb. ⇔ (iii) `I(H)` planar | `HasIncidencePlanarEmbedding`, `IsPlanarHypergraph` | `PARTIAL` | `page-090.tex:27-34`; `Basic.lean:1796,1812` | (iii) only. |
| **Prop. 4.12** | 80 | Simple `H` planar ⇔ `H*` planar | `isPlanarHypergraph_iff_isPlanarHypergraph_dual` | `STATED` | `page-090.tex:45-47`; `Statements.lean:366` | `sorry`; `B4.12-prop`. |
| **Rem. 4.3** | 80 | Cycles of planar `H` assumed face boundaries | — | `OUT-OF-SCOPE` | `page-090.tex:54-57` | Prose convention. |
| **Lemma 4.4** | 81 | `f' = f` for faces of planar `H` and `I(H)` | — | `MISSING` | `page-091.tex:29-31`; `GAPS.md:380-383` | Needs face API. |
| **Prop. 4.13** | 81 | Euler's formula for planar hypergraphs | — | `MISSING` | `page-091.tex:33-38`; `GAPS.md:380-383` | Needs face API + connectedness. |

## Gap Subsections

- **§4.1:** Thm 4.1(3) (`MISSING`) — define `Γ(H)` and apply `IsGraph.size_le`.
- **§4.2:** Lemma 4.2 (`MISSING`) — prove TU closure under transpose/submatrix. Eq. (4.1) (`MISSING`) — define Ghouila-Houri predicate.
- **§4.3:** Rem 4.1 (`MISSING`), Prop 4.2 (`MISSING` — 5-line proof), Prop 4.3 (`PARTIAL` — add clause (2) + `(⇐)`), Prop 4.5 conf. (`CORRECTED`), Lemma 4.3 (`MISSING` — `IsTotallyBalanced` only), Thm 4.8 (`CORRECTED` — E1/F3), Props 4.6–4.7 (`MISSING`), Prop 4.8 (`CORRECTED` — E1).
- **§4.4:** `θ` (`PARTIAL`), Thm 4.9 (`CORRECTED`), Prop 4.9 (`CORRECTED`).
- **§4.5:** **Thm 4.12(a)⇔(d) (`CORRECTED` — FALSE as stated; replace with BFM-Y `IsConformal ∧ H.twoSection.IsChordal`)**, Thm 4.12(a)⇔(b/c) (`CORRECTED`), Thm 4.13(a)⇔(c) (`PARTIAL` — quantify over arbitrary subfamilies), co-arboreal char. (`CORRECTED`), Prop 4.11 (`CORRECTED`).
- **§4.6:** Defs 4.2–4.3, Lemma 4.4, Prop 4.13 (`MISSING`), Thm 4.14 (`PARTIAL`) — deferred pending planar face API.

## Reverse Sweep & Documentation Drift

- **Orphans:** None. Untagged proved results: `IsGraph.size_le` (Lemma 4.1 Mantel), `IsBalanced.induced` (Prop 4.3 `(1)⇒(3)`).
- **Doc drift:** `README.md:52,54` misses proved Thm 4.4 and Rem 4.2; `docs/SOURCES.md:124,130,187-204` marks Thm 4.4/Props 2.4,2.8/Thm 2.2 as Stated and misplaces Ch. 4 §§4.4–4.6 rows inside the Ch. 5 table; `docs/GAPS.md:254-260,286-292` has stale/contradictory text on Thm 4.4 and Rem 4.2.
- **Errata candidates:** p. 71 (`page-081.tex:58-59`) `[H]₂` chordal ⇔ `H` chordal; p. 72 (`page-082.tex:42-44`) missing negation in GR2; p. 67 wrong forward refs (`Prop 4.8`, `Def 4.1`); pp. 77–78 `hw(H)` wording & `C_t = e`; p. 81 Prop 4.13 missing connectedness; p. 63 Thm 4.7 `χ(e)` & `m = 0`; p. 62 Thm 4.5 loop issue.
