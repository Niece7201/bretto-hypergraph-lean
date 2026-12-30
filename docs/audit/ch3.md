> **Historical snapshot (2026-12-19).** This audit predates later proof
> and documentation commits; some statuses below were fixed afterwards.
> See [`../STATUS.md`](../STATUS.md), [`../TAGS.md`](../TAGS.md), and
> [`README.md`](README.md) in this directory for current status.

# Chapter 3 Audit — *Hypergraph Colorings* (pp. 43–56)

**Book pages:** printed pp. 43–56 (`latex/bretto/pages/page-053.tex`–`page-066.tex`).  
**Lean files:** `Bretto/Chapter3/{Basic,Statements,Examples}.lean` (3 `sorry`s in `Statements.lean`: Thm 3.1, Thm 3.2, Thm 3.3).  
**Docs checked:** `blueprint/src/ch3.tex`, `docs/TAGS.md`, `docs/SOURCES.md`, `docs/ERRATA.md` (E11), `docs/GAPS.md` (§17), `README.md`.

## Summary Counts (37 rows)

| Status | Count |
|---|---:|
| `PROVED` | 13 |
| `STATED` | 2 |
| `DEFINED` | 12 |
| `PARTIAL` | 0 |
| `CORRECTED` | 2 |
| `MISSING` | 0 |
| `OUT-OF-SCOPE` | 8 |
| `UNVERIFIED` | 0 |
| **Total** | **37** |

*(Note: Thm 3.2 is `CORRECTED` and carries a `sorry`; Thm 3.4 is `CORRECTED` and proved.)*

## Main Audit Table

| Book item | Page | Book statement (paraphrase) | Lean declaration(s) | Status | Evidence (book:line, lean:line) | Notes |
|---|---:|---|---|---|---|---|
| Ch. 3 grey box | 43 | Hypergraphs without loop and isolated vertex. | *(explicit per-theorem hypotheses)* | `OUT-OF-SCOPE` | `page-053.tex:30-33`; `Basic.lean:15-18` | Project convention (`GAPS.md` §5, §17). |
| §3.1 def: `k`-coloring | 43 | Allocation of `k ≥ 2` colors; no edge `\|e\| > 1` monochromatic. | `IsKColoring`, `HasKColoring` | `DEFINED` | `page-053.tex:37-53`; `Basic.lean:50,54` | Omits `k ≥ 2` (`GAPS.md` §17). |
| §3.1 def: `χ(H)` | 44 | Smallest `k` such that `H` has a `k`-coloring. | `chromaticNumber` | `DEFINED` | `page-054.tex:21-27`; `Basic.lean:91` | Returns `0` iff `verts = ∅`. |
| §3.1 Example: chemical waste | 44 | Unnumbered factory waste modelling example. | — | `OUT-OF-SCOPE` | `page-054.tex:30-35` | Prose example. |
| **Prop. 3.1** | 44 | `χ(H) · α(H) ≥ n` | `chromaticNumber_mul_stabilityNumber_ge_order` | `PROVED` | `page-054.tex:37-40`; `Basic.lean:644` | Explicit `hne`, `hloop` (`TAGS.md:34`). |
| **Prop. 3.2** | 44–45 | `χ(H) + α(H) ≤ n + 1` | `chromaticNumber_add_stabilityNumber_le_order_add_one` | `PROVED` | `page-054.tex:55-60`, `page-055.tex:11-22`; `Basic.lean:711` | `TAGS.md:37`. |
| **Thm. 3.1 (Brooks 1941)** | 45 | Connected simple loop-free graph, neither complete nor odd cycle ⇒ `χ ≤ Δ`. | `colorable_maxDegree_of_connected_of_ne_top_of_not_isOddCycleGraph` | `STATED` | `page-055.tex:27-31`; `Statements.lean:93` | `sorry`; quoted without proof (`TAGS.md:35`). |
| **Thm. 3.2** | 45 | Linear loop-free `H` has `χ ≤ Δ` except `Δ=2` odd cycle, `Δ>2` `K_{Δ+1}`. | `chromaticNumber_le_maxStarCard_of_isConnected_of_isLinear` | `CORRECTED` | `page-055.tex:35-48`; `Statements.lean:46` | `sorry`; adds `Δ=1` exception (**E11**); connected case only (`TAGS.md:38`). |
| **Cor. 3.1** | 45 | Linear loop-free `H` has `χ ≤ Δ + 1`. | `chromaticNumber_le_maxStarCard_add_one` | `PROVED` | `page-055.tex:52-57`; `Basic.lean:822` | Direct greedy proof (`TAGS.md:32`). |
| §3.2.1 def: strong `k`-coloring & `χ'(H)` | 45–46 | `\|e ∩ Cᵢ\| ≤ 1`; `χ'(H)` smallest `k`. | `IsStrongKColoring`, `HasStrongKColoring`, `strongChromaticNumber` | `DEFINED` | `page-055.tex:63-68`, `page-056.tex:9-11`; `Basic.lean:129,133,146` | `SOURCES.md:147`. |
| **Lemma 3.1** | 46 | Strong is coloring; `χ' ≥ χ`; `χ'(H) = χ([H]₂)`. | `IsStrongKColoring.isKColoring`, `chromaticNumber_le_strongChromaticNumber`, `strongChromaticNumber_eq_chromaticNumber_twoSection` | `PROVED` | `page-056.tex:13-19`; `Basic.lean:338,345,360` | `TAGS.md:33`. |
| §3.2.2 def: equitable `k`-coloring | 47 | `⌊\|e\|/k⌋ ≤ \|e ∩ Cᵢ\| ≤ ⌈\|e\|/k⌉`. | `IsEquitableKColoring` | `DEFINED` | `page-057.tex:14-23`; `Basic.lean:184` | Takes `_hk : 0 < k`. |
| §3.2.2 remark: strong ⇒ equitable | 47 | A strong `k`-coloring is equitable. | `IsStrongKColoring.isEquitableKColoring` | `PROVED` | `page-057.tex:25-26`; `Basic.lean:418` | `TAGS.md:39`. |
| §3.2.3 def: good `k`-coloring | 47 | Every `e ∈ E` has `min{\|e\|, k}` distinct colors. | `IsGoodKColoring` | `DEFINED` | `page-057.tex:30-33`; `Basic.lean:192` | `SOURCES.md:152`. |
| §3.2.3 Example: mobile phone network | 47 | Frequency assignment example. | — | `OUT-OF-SCOPE` | `page-057.tex:35-46` | Prose example. |
| **Lemma 3.2** | 47 | Good `k`-coloring: `k ≤ cr ⇒` transversal classes; `k ≥ r ⇒` strong. | `IsGoodKColoring.isTransversal`, `IsGoodKColoring.isStrongKColoring` | `PROVED` | `page-057.tex:50-58`; `Basic.lean:622,609` | Untagged. |
| §3.2.4 def: uniform `k`-coloring | 48 | `⌊n/k⌋ ≤ \|Cᵢ\| ≤ ⌈n/k⌉`. | `IsUniformKColoring` | `DEFINED` | `page-058.tex:16-26`; `Basic.lean:198` | Takes `_hk : 0 < k`. |
| §3.2.4 Example: airplane manufacturer | 48 | Workshop scheduling example. | — | `OUT-OF-SCOPE` | `page-058.tex:28-59` | Prose example. |
| §3.2.5 def: hyperedge `k`-coloring & `q(H)` | 48–49 | Intersecting distinct edges differ; `q(H)` min `k`. | `IsHyperedgeKColoring`, `HasHyperedgeKColoring`, `chromaticIndex` | `DEFINED` | `page-058.tex:63-64`, `page-059.tex:14-20`; `Basic.lean:206,210,221` | `SOURCES.md:155`. |
| **Lemma 3.3** | 49 | `q(H) ≥ Δ₀(H) ≥ Δ(H)`. | `intersectingNumber_le_chromaticIndex` (+ Ch. 2 `maxStarCard_le_intersectingNumber`) | `PROVED` | `page-059.tex:22-29`; `Basic.lean:589` | Untagged. |
| §3.2.5 def: hyperedge coloring property | 49 | `q(H) = Δ(H)`. | `HasHyperedgeColoringProperty` | `DEFINED` | `page-059.tex:39-41`; `Basic.lean:245` | `SOURCES.md:155`. |
| **Lemma 3.4** | 49 | `q(H) = χ(L(H))` and `q(H) = χ([H*]₂)`. | `chromaticIndex_eq_chromaticNumber_lineGraph`, `chromaticIndex_eq_chromaticNumber_twoSection_dual` | `PROVED` | `page-059.tex:43-48`; `Basic.lean:472,524` | `TAGS.md:41-42`. |
| §3.2.5 Example: meeting scheduling | 49 | Meeting scheduling example. | — | `OUT-OF-SCOPE` | `page-059.tex:55-61` | Prose example. |
| §3.2.6 def: bicolorable | 49–50 | 2-colorable hypergraph. | `IsBicolorable` | `DEFINED` | `page-059.tex:65-70`, `page-060.tex:12-19`; `Basic.lean:249` | `SOURCES.md:158`. |
| §3.2.6 def: odd cycle & Sterboul cycle | 50 | Odd cycle with consecutive `\|eᵢ∩e_{i+1}\|=1`, non-consecutive disjoint. | `IsOddCyclePath`, `PathData.ConsecutiveEdges`, `IsSterboulCycle` | `DEFINED` | `page-060.tex:23-34`; `Basic.lean:291,298,309` | Enforces `3 ≤ len` (F6). |
| **Thm. 3.3** | 50 | No Sterboul cycle ⇒ bicolorable ([Déf08]). | `isBicolorable_of_forall_not_isSterboulCycle` | `STATED` | `page-060.tex:38-40`; `Statements.lean:78` | `sorry`; proof not in book (`TAGS.md:40`). |
| **Thm. 3.4** | 50–52 | Partition `(V₁,…,V_k)` with `∑ r(H(V_t)) = r(H)`, each transitive. | `exists_isKPartition_rank_sum_of_isEdgeTransitive` | `CORRECTED` | `page-060.tex:44-52`; `Basic.lean:1163` | Proved, but trivial `Fin 1` partition + `IsEdgeTransitive` (`TAGS.md:43`). |
| **Cor. 3.2** | 52 | Hyperedge-transitive, not vertex-transitive ⇒ bicolorable. | `isBicolorable_of_isEdgeTransitive_of_not_isVertexTransitive` | `PROVED` | `page-062.tex:42-45`; `Basic.lean:971` | Direct orbit coloring (`TAGS.md:36`). |
| **Thm. 3.5** | 53 | Subtree hypergraph is bicolorable. | `isBicolorable_of_isSubtreeHypergraph` | `PROVED` | `page-063.tex:12-15`; `Basic.lean:938` | `TAGS.md:44`. |
| §3.2.6 def: critical hypergraph | 53 | Not 2-colorable; every proper subhypergraph 2-colorable. | `IsCritical` | `DEFINED` | `page-063.tex:22-25`; `Basic.lean:327` | `GAPS.md` §17. |
| **Thm. 3.6** | 53 | Critical hypergraph has `\|E\| ≥ \|V\|`. | `order_le_size_of_isCritical` | `PROVED` | `page-063.tex:27-29`; `Basic.lean:1195` | Linear algebra kernel proof over `ℝ` (`TAGS.md:45`). |
| **Eq. (3.1)** | 53 | `∑_{j=1}^n u_{i,j} y_j = 0`. | `hsum0` (inside `order_le_size_of_isCritical`) | `PROVED` | `page-063.tex:40-42`; `Basic.lean:1263` | Inline step of Thm 3.6. |
| §3.2.6 def: `H(Γ)` | 53 | Minimal odd cycles of simple graph `Γ`. | `IsOddCycleSet`, `IsMinimalOddCycleSet`, `oddCycleHypergraph` | `DEFINED` | `page-063.tex:63-68`; `Basic.lean:1427,1432,1444` | `GAPS.md` §17. |
| **Thm. 3.7** | 53–54 | `Γ` 4-colorable ⇔ `H(Γ)` bicolorable. | `colorable_four_iff_isBicolorable_oddCycleHypergraph` | `PROVED` | `page-063.tex:72-75`, `page-064.tex:18-28`; `Basic.lean:1623` | `TAGS.md:46`. |
| **Algorithm 4** | 54 | `ColoringGraph` (greedy). | — | `OUT-OF-SCOPE` | `page-064.tex:43-58`; `Statements.lean:109-110` | Executable algorithm out of scope. |
| §3.3 prose: greedy/P/NP/NPC | 54–55 | Complexity definitions and NP-completeness remarks. | — | `OUT-OF-SCOPE` | `page-064.tex:60-73`, `page-065.tex:21-48` | Complexity prose. |
| **Algorithm 5** | 55 | `ColoringHypergraph` (greedy). | — | `OUT-OF-SCOPE` | `page-065.tex:56-66`; `Statements.lean:109-110` | Executable algorithm out of scope. |

## Gap Subsections

- **§3.1 — Theorem 3.2 (`CORRECTED`, `sorry`):** Retain `Δ = 1` exception (E11), optionally add componentwise wrapper and `χ = Δ + 1` equality in exceptions, and prove once Brooks' theorem (Thm 3.1) is proved.
- **§3.2.6 — Theorem 3.4 (`CORRECTED`):** Replace/augment the trivial `Fin 1` `IsEdgeTransitive` theorem with Bretto's auxiliary hypergraph `H'` construction yielding vertex-transitive component pieces.

## Reverse Sweep & Documentation Drift

- **Orphans:** None. Missing `@[bretto]` tags: Lemma 3.2 (`Basic.lean:609,622`), Lemma 3.3 (`Basic.lean:589`).
- **Doc drift:** `README.md:53,58,75-78` still lists Props 3.1–3.2, Cors 3.1–3.2, Thms 3.4–3.7 as deferred; `docs/SOURCES.md:149,151,157,293-299` marks Lemma 3.1/§3.2.2/Lemma 3.4 as Stated and omits Thms 3.1/3.2/3.4; `Basic.lean:11-13` docstring is stale.
- **Errata candidates:** **Thm 3.6 proof (`page-063.tex:59`)** prints `V^+ ∪ V₁` and `V^+ ∪ V₂` instead of `V^+ ∪ V₁` and `V^- ∪ V₂`; `page-063.tex:51` asserts `V^+, V^- ≠ ∅` without citing no isolated vertices; Thm 3.4 "transitive" ambiguity; minor indexing typos in Thm 3.4/Cor 3.2 proofs (`page-061.tex:32`, `page-062.tex:34-35,54`), Fig. 3.2 caption (`page-056.tex:40`), §3.2.2 `|e_i|` (`page-057.tex:17`).
