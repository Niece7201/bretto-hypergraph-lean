> **Historical snapshot (2026-12-19).** This audit predates later proof
> and documentation commits; some statuses below were fixed afterwards.
> See [`../STATUS.md`](../STATUS.md), [`../TAGS.md`](../TAGS.md), and
> [`README.md`](README.md) in this directory for current status.

# Chapter 5 Audit — *Reduction–Contraction of Hypergraph* (pp. 83–94)

**Book pages:** printed pp. 83–94 (`latex/bretto/pages/page-093.tex`–`page-104.tex`).  
**Lean files:** `Bretto/Chapter5/{Basic,Statements,Examples}.lean` (`Statements.lean` is comment-only; 0 `sorry`s; 0 `B5.*` tags in `TAGS.md`).  
**Docs checked:** `blueprint/src/ch5.tex`, `docs/TAGS.md`, `docs/SOURCES.md`, `docs/ERRATA.md` (E7), `docs/GAPS.md` (§22), `README.md`.

> **Critical finding:** **E7 (`docs/ERRATA.md:82-90`) is an OCR artifact, not a book erratum.** 600 dpi crops in `page-095.tex:15-18`, `page-097.tex:25,28,32,72`, and `page-100.tex:13-15` confirm the printed book has `≠ ∅` and `while E ≠ ∅`.

## Summary Counts (19 rows)

| Status | Count |
|---|---:|
| `PROVED` | 1 |
| `STATED` | 0 |
| `DEFINED` | 4 |
| `PARTIAL` | 2 |
| `CORRECTED` | 1 |
| `MISSING` | 8 |
| `OUT-OF-SCOPE` | 3 |
| `UNVERIFIED` | 0 |
| **Total** | **19** |

## Main Audit Table

| Book item | Page | Book statement (paraphrase) | Lean declaration(s) | Status | Evidence (book:line, lean:line) | Notes |
|---|---:|---|---|---|---|---|
| §5.1 Standing assumptions & isolated hyperedge | 83 | Loop-free except isolated loops; simple; no isolated vertex. | `IsIsolatedHyperedge` | `DEFINED` | `page-093.tex:33`, `Basic.lean:33-34` | `SOURCES.md:176`, `GAPS.md` §22. |
| §5.1 Eccentricity `ε(v)` | 83 | `sup{d(v,u) : u ∈ V} ∈ ℕ` if connected, `+∞` otherwise. | `eccentricity` (+ helper lemmas) | `DEFINED` | `page-093.tex:33-38`, `Basic.lean:272-289` | `SOURCES.md:185`. |
| §5.1 Ch. 5 morphism | 84 | `e₁ ∈ E₁ ⇒ f(e₁) ⊆ e₂ ∈ E₂` (distinct from Ch. 1). | `IsContainedMorphism` (+ `id`, `comp`, bridge) | `DEFINED` | `page-094.tex:26-31`, `Basic.lean:43-75` | `GAPS.md` §7. |
| §5.2.1 Basic Concepts (Steps 1–3) | 84 | Touching families `W_{eᵢ}`; cover `B`; simple `RH`. | `IsTouchingCover`, `reductionHypergraph`, `mem_reductionHypergraph_self` | `PARTIAL` | `page-094.tex:37-45`, `Basic.lean:81-96,113-118` | Indexed `RH` keeps duplicate edges (`GAPS.md` §22). |
| **Algorithm 6** (HR-IH) | 85 | Executable reduction algorithm (`≠ ∅`, `while E ≠ ∅`). | Comment only (`Statements.lean:48-51`) | `OUT-OF-SCOPE` | `page-095.tex:20-65`, `Statements.lean:48-51` | Executable algorithm out of scope. **E7 refuted.** |
| §5.2.1 Neighborhood hypergraph reminder | 86 | Without-repeated-edge `H` is neighborhood hypergraph iff `∃ Γ, H = H_Γ`. | — | `MISSING` | `page-096.tex:29-34` | No iff lemma in Ch. 5. |
| **Prop. 5.1** | 86–87 | Alg. 6 creates without-repeated-edge neighborhood hypergraph; `O(m²)`. | `reductionHypergraph_edge_eq_insert_neighborSet` | `PARTIAL` | `page-096.tex:36-53`, `page-097.tex:24-34`, `Basic.lean:126-172` | Neighborhood form proved for arbitrary `B`; no dedup or `O(m²)`. |
| §5.2.1 RAO & `V(W_{eᵢ})` | 87 | Linear order `≤_{RAO}` on `B`; `V(W_{eᵢ}) = ⋃ eⱼ`. | — | `MISSING` | `page-097.tex:36-44` | Needed only for Alg. 7's specific morphism. |
| **Prop. 5.2** | 87–88 | Exists Ch. 5 morphism `f : H → RH`. | `exists_isContainedMorphism_reductionHypergraph` | `CORRECTED` | `page-097.tex:46-77`, `page-098.tex:26-29`, `Basic.lean:179-210` | Proved using star-cover hypothesis `∀ v ∈ H.verts, ∃ b ∈ B, v ∈ H.edge b`; printed proof has a gap. |
| **Algorithm 7** | 88 | Computes morphism `f` of Prop. 5.2. | Comment only (`Statements.lean:48-51`) | `OUT-OF-SCOPE` | `page-098.tex:31-47`, `Statements.lean:48-51` | Executable algorithm. |
| **Lemma 5.1** | 88–89 | (i) `\|E\|=\|RE\| ⇔` all isolated; (ii) `\|E\|>\|RE\| ⇔ \|E\|>1` and component with `> 2` edges. | — | `MISSING` | `page-098.tex:49-57`, `page-099.tex:21-67`, `Statements.lean:32-35` | Needs set-valued `RE`. Statement says `> 2`, proof shows `≥ 2`. |
| **Algorithm 8** | 90 | Extracts simple graph `Γ=(RV;A)` from `RH`. | `reductionGraph` | `DEFINED` | `page-100.tex:20-35`, `Basic.lean:101-108` | `SOURCES.md:180` wrongly cites p. 87. |
| **Remark 5.1** | 91 | Alg. 6 Step 1 builds `H_{L(H)}`. | — | `MISSING` | `page-101.tex:25-29` | Not mentioned in docs/blueprint. |
| **Algorithm 9** (HR-MST) | 91 | MST/eccentricity-tier reduction algorithm. | Comment only (`Statements.lean:48-51`) | `OUT-OF-SCOPE` | `page-101.tex:41-75`, `Statements.lean:48-51` | Executable algorithm. |
| **Lemma 5.2** | 92 | `H` connected ⇔ `RH` (Alg. 9) connected. | — | `MISSING` | `page-102.tex:17-46`, `Statements.lean:36-41` | Blocked on spanning-tree bridge (`GAPS.md` §22). |
| §5.2.2 Iterated reduction `R^i H` | 92 | `R^0 H = H`, `R^{i+1} H = R R^i H`. | — | `MISSING` | `page-102.tex:48-54` | Prerequisite for Prop. 5.3. |
| **Prop. 5.3** | 92 | Component iff `∃ i ≥ 1`, `R^i H'` is an isolated hyperedge. | — | `MISSING` | `page-102.tex:56-70`, `Statements.lean:42-44` | Converse proves connectedness, not maximality. |
| **Prop. 5.4** | 93–94 | `H₁ ≃ H₂ ⇒ RH₁ ≃ RH₂`. | `HypergraphIso.reductionHypergraph_isomorphic` | `PROVED` | `page-103.tex:16-74`, `page-104.tex:27`, `Basic.lean:215-265` | Proved for arbitrary `B` transported along `edgeEquiv`. |
| **Prop. 5.5** | 94 | Partition of `RH` into induced subhypergraphs yields one of `H`. | — | `MISSING` | `page-104.tex:29-53`, `Statements.lean:45-47` | No partition-into-induced-subhypergraphs API. |

## Gap Subsections

- **§5.2.1:** Basic Concepts & Prop. 5.1 (`PARTIAL`) — add deduplicated/set-valued `RE` view. Neighborhood reminder (`MISSING`) — add iff lemma. RAO (`MISSING`) — leave out unless formalising Alg. 7. Prop. 5.2 (`CORRECTED`) — retain star-cover hypothesis. Lemma 5.1 (`MISSING`) — state for set-valued `RE`, fixing `> 2` to `≥ 2`.
- **§5.2.2:** Remark 5.1 (`MISSING`) — 1-line equality lemma. Lemma 5.2 & `R^i H` & Prop. 5.3 (`MISSING`) — need `SimpleGraph` spanning-tree bridge. Prop. 5.5 (`MISSING`) — define partition API and check edge preservation.

## Reverse Sweep & Documentation Drift

- **Orphans:** None. **Tags:** 0 `B5.*` tags in `docs/TAGS.md` (all Ch. 5 declarations untagged).
- **Doc drift:** Spurious E7 repeated in `ERRATA.md:82-90`, `GAPS.md:391-396`, `ch5.tex:10-11`, `SOURCES.md:179`, `Statements.lean:50`. `SOURCES.md:180` cites Alg. 8 as p. 87 (actually p. 90); `SOURCES.md:186` implies `sorry` declarations exist; `SOURCES.md:315` omits Prop. 5.5, Remark 5.1, `eccentricity`.
- **Errata candidates:** Retire E7; Lemma 5.1(ii) `> 2` vs `≥ 2` (`page-098.tex:54-55`); Prop. 5.2 proof `A_{e_i}` indexing (`page-097.tex:72`); Prop. 5.3 converse missing maximality (`page-102.tex:57-69`); Alg. 8 lead-in says `(Algorithm 6)` (`page-100.tex:17-18`); Alg. 9 pseudocode bugs (`page-101.tex:50-71`); Prop. 5.5 induced vs partial (`page-104.tex:36-53`).
