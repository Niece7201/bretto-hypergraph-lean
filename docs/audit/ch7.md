> **Historical snapshot (2026-12-19).** This audit predates later proof
> and documentation commits; some statuses below were fixed afterwards.
> See [`../STATUS.md`](../STATUS.md), [`../TAGS.md`](../TAGS.md), and
> [`README.md`](README.md) in this directory for current status.

# Chapter 7 Audit — *Applications of Hypergraph Theory: A Brief Overview* (pp. 111–116)

**Book pages:** printed pp. 111–116 (`latex/bretto/pages/page-121.tex`–`page-126.tex`).  
**Lean files:** `Bretto/Chapter7/{Basic,Statements,Examples}.lean` (`Statements.lean` is comment-only; 0 `sorry`s; 4 `B7.*` tags in `TAGS.md`).  
**Docs checked:** `blueprint/src/ch7.tex`, `docs/TAGS.md`, `docs/SOURCES.md`, `docs/ERRATA.md`, `docs/GAPS.md` (§24), `README.md`.

## Summary Counts (15 rows)

| Status | Count |
|---|---:|
| `PROVED` | 0 |
| `STATED` | 0 |
| `DEFINED` | 2 |
| `PARTIAL` | 2 |
| `CORRECTED` | 4 |
| `MISSING` | 3 |
| `OUT-OF-SCOPE` | 4 |
| `UNVERIFIED` | 0 |
| **Total** | **15** |

## Main Audit Table

| Book item | Page | Book statement (paraphrase) | Lean declaration(s) | Status | Evidence (book:line, lean:line) | Notes |
|---|---:|---|---|---|---|---|
| §7.1.1 Molecular hypergraph | 112 | Atoms = verts, bonds = edges (`deg(x) = 2` for simple covalent). | `IsMolecularHypergraph` | `CORRECTED` | `page-122.tex:27-30`; `Basic.lean:32-35` | Reads `deg(x)=2` as `\|e\|=2`; `B7.1.1-def` (`GAPS.md` §24). |
| §7.1.2 Cellular reuse-distance graph | 112 | Edge iff cell distance `< D`. | — | `MISSING` | `page-122.tex:38-47` | Geometry/distance not modelled. |
| §7.1.2 (Minimal) forbidden set | 112 | Minimal subset of cells that cannot share a channel. | `IsMinimalForbiddenSet` | `DEFINED` | `page-122.tex:49-51`; `Basic.lean:39-40` | Untagged helper. |
| §7.1.2 Minimal-forbidden-set hypergraph | 112 | Verts = cells, edges = minimal forbidden sets. | `minimalForbiddenHypergraph` | `DEFINED` | `page-122.tex:52-57`; `Basic.lean:54-60` | `B7.1.2-def`. Inlines `IsMinimalForbiddenSet`. |
| §7.1.3 Template hypergraph | 112–113 | Data elements / parallel templates. | Comment only (`Statements.lean:24-27`) | `MISSING` | `page-122.tex:61-64`, `page-123.tex:23-31` | No access model in book. |
| §7.1.4 CSP tuple | 113 | `P = (V, D, R₁(S₁), …, Rₖ(Sₖ))`. | `ConstraintSatisfactionProblem` | `PARTIAL` | `page-123.tex:35-48`; `Basic.lean:70-75` | Unordered `Finset` scopes; no domain or scope-locality check. |
| §7.1.4 CSP hypergraph | 113 | Verts = variables, edges = constraint scopes. | `cspHypergraph` | `CORRECTED` | `page-123.tex:49-55`; `Basic.lean:79-85` | `B7.1.4-def`. Order forgotten; duplicate scopes kept. |
| §7.1.5 Database-scheme hypergraph | 113–114 | Attributes/relations (cites §4.5 acyclicity). | Reuses `cspHypergraph` | `OUT-OF-SCOPE` | `page-123.tex:59-71`, `page-124.tex:27-30` | Deferred as identical to `cspHypergraph`. |
| §7.1.6 Digital image & pixel | 114 | `I : X ⊆ ℤᵐ → C ⊆ ℤⁿ` (`m ∈ {2,3}`). | Parameters `I : Pt → C` | `PARTIAL` | `page-124.tex:34-42`; `Basic.lean:95,101-103` | No standalone image type or `ℤᵐ`/`ℤⁿ` grid. |
| §7.1.6 `Γ_{α,β}(x)` & `Γ_β(x)` | 114 | Neighborhood relation (`< α`, `≤ β`). | `imageNeighborhood` | `CORRECTED` | `page-124.tex:43-49`; `Basic.lean:101-103` | Unaxiomatized `ℚ` distances; no separate `Γ_β(x)`. |
| §7.1.6 `H_{α,β}` (INH & IANH) | 114 | Hyperedges `{x} ∪ Γ_{α,β}(x)`. | `imageHypergraph` | `CORRECTED` | `page-124.tex:49-59`; `Basic.lean:109-115` | `B7.1.6-def`. Constant `α : ℚ` only (no adaptive `α(x)`). |
| §7.1.6 Named image apps | 114 | Segmentation, edge detection, denoising, compression. | Comment only (`Statements.lean:39-41`) | `OUT-OF-SCOPE` | `page-124.tex:60-67` | Named without definitions. |
| §7.1.6 **Algorithm 10** (IANH) | 115 | Adaptive `α` = std dev; uses `≤ α`. | Comment only (`Statements.lean:36-38`) | `MISSING` | `page-125.tex:13-31` | Docs call it a "stub", but no Lean `def` exists. |
| §7.1.7 Hypergraph partitioning | 115 | Partition `V` into `k` subsets satisfying `P₁,…,Pₖ`. | Comment only (`Statements.lean:33-35`) | `OUT-OF-SCOPE` | `page-125.tex:41-48` | `P₁,…,Pₖ` unspecified. |
| §7.1.7 Survey remarks | 115–116 | ML, VLSI, dirhypergraphs, scheduling. | — | `OUT-OF-SCOPE` | `page-125.tex:35-41,50-62`, `page-126.tex:23-24` | Pure survey prose. |

## Gap Subsections

- **§7.1.1:** Molecular hypergraph (`CORRECTED`) — log `deg(x)=2` vs `|e|=2` in `ERRATA.md`.
- **§7.1.2:** Reuse-distance graph (`MISSING`) — leave out of scope or add `ℚ`-distance helper.
- **§7.1.3:** Template hypergraph (`MISSING`) — explicitly mark out of scope.
- **§7.1.4:** CSP tuple (`PARTIAL`) — add domain check to `IsSolution` or document omission. CSP hypergraph (`CORRECTED`) — document finset/multiplicity convention.
- **§7.1.6:** Digital image (`PARTIAL`) & `Γ_{α,β}`/`H_{α,β}` (`CORRECTED`) — document `ℚ`/constant-`α` generalizations. Algorithm 10 (`MISSING`) — remove misleading "stub" wording from docs.

## Reverse Sweep & Documentation Drift

- **Orphans:** None. Extras: `forbiddenHypergraph` (`Basic.lean:46-50`), `IsSolution` (`Basic.lean:89-91`).
- **Doc drift:** `README.md:57`, `ch7.tex:7`, `SOURCES.md:263`, `Basic.lean:16` all claim Alg. 10 is a "stub" when no Lean `def` exists. `SOURCES.md:252-262` misstates namespace for CSP/image defs (`Bretto`, not `Bretto.MultiHypergraph`). `GAPS.md:499` says `< k` channels (should be `≤ k`).
- **Errata candidates:** **p. 114 (`< α`) vs p. 115 Alg. 10 (`≤ α`)**; **p. 112 `deg(x) = 2` vs `|e| = 2`**; p. 115 extra braces `{Γ_{α,β}(x) ∪ {x}}`; p. 113 ordered list vs set notation; p. 114 unquantified `α` & "two-dimensional" vs `m ∈ {2,3}`; minor typos (`Telecomunmications`, `foreach For each`, `distribued`, `partioned`).
