# Proof Blueprint for Remaining `sorry`s (0 Total)

**Repository:** `bretto-hypergraph-lean` (Lean 4.36.0 / Mathlib)
**Final status (2026-12-19):** **0 `sorry`s** remain across `Bretto/Chapter*/Statements.lean` (down from 39 at handoff). Ch. 3, Ch. 4, and Ch. 6 statements are all proved or refuted; the deferred face-based planar items (GAPS §21) remain intentionally unstated.

> **Historical document.** This file records the proof-planning notes from when
> `sorry`s remained. Since commit `5c1ed14` the repository is sorry-free with all
> in-scope statements proved; the current status is in
> `docs/PHASE2_FIDELITY_REPORT.md`, `docs/GAPS.md` and `docs/TAGS.md`. The
> remaining items are Algorithms 1–10, complexity claims, and the face-based
> planar statements (GAPS §21).

Already proved: `B6.4.3-thm`, `B4.4-prop`, `B4.4-prop-totally`, `B4.5-prop-conformal`, `B4.13-thm-ab`, `B4.5-coarboreal`, `B4.12-prop` (with `HasIncidencePlanarEmbedding` repair, GAPS §21), `B4.9-thm` (Perfect Graph Theorem), `B4.8-prop` (Berge), `B4.8-thm` (totally balanced ⇒ subtree), `B4.1-prop`, `B4.5-thm`, `B4.5-thm-equiv2`, `B4.7-thm`, normal cluster (`B4.9-prop`, `B4.2-cor`, `B4.10-thm`, `B4.11-thm`), `B4.12-thm-ab/ad/ae` (with `IsAlphaAcyclic` canonical reduced-induced repair, E19), Ch3 Brooks (`B3.1-thm`, `B3.2-thm`), Sterboul (`B3.3-thm`); `B6.1-cor` removed as refuted (E9). Also proved: `B4.13-thm-ac` (all-subhypergraph form, corrected after `cH` refuted the maximal-edge reading E20), `B4.11-prop`, `B4.3-cor`.

**Verification workflow for any delegated agent:**
1. Move proved theorems out of `Bretto/ChapterN/Statements.lean` into `Bretto/ChapterN/Basic.lean` (update `@[bretto ... (status := proved)]`).
2. Leave a short comment in `Statements.lean` pointing to the proved declaration.
3. Verify with `PATH="$HOME/.elan/bin:$PATH" ./scripts/check.sh` (must pass `lake build`, explicit imports, zero `sorry`/`admit` outside `Statements.lean`, zero `sorryAx` dependence).
4. Regenerate tags with `PATH="$HOME/.elan/bin:$PATH" lake exe bretto-report` and commit per batch.

---

## Tier 1 — Direct / Short Proofs (8 theorems, highest ROI)

### 1. `B4.12-prop` — `isPlanarHypergraph_iff_isPlanarHypergraph_dual`
- **File:** `Bretto/Chapter4/Statements.lean:340` → `Bretto/Chapter4/Basic.lean`
- **Statement:** `H.IsPlanarHypergraph ↔ H.dual.IsPlanarHypergraph` (with `_hsimple : H.IsSimpleHypergraph`).
- **Lean-style proof:**
  - Unfold `IsPlanarHypergraph`, `HasIncidencePlanarEmbedding` (`Bretto/Chapter4/Basic.lean:2532`).
  - **NOTE (Definition Bug to check first):** `HasIncidencePlanarEmbedding` currently quantifies `∀ q' t s, curve q t = curve q' s → (curve q t = pt (Sum.inl ...) ∨ ...)`, omitting `q ≠ q'` (which forces `curve q (1/2)` to be an endpoint!). Either fix `q ≠ q'` in `HasIncidencePlanarEmbedding` (and note it in `docs/GAPS.md`), or prove the equivalence directly — the exact same reparametrization works either way:
  - `(⇒)`: Given `(pt, curve, hpt_inj, hcurve)` for `H`, define for `H.dual` (vertex type `ι`, edge index type `↥H.verts`):
    - `pt' : (ι ⊕ ↥H.verts) → (Fin 2 → ℝ) := fun s => match s with | .inl i => pt (.inr i) | .inr v => pt (.inl v.val)`
    - `curve' (q : Σ v : ↥H.verts, ↥(H.dual.edge v)) (t : ℝ) := curve ⟨q.2.val, ⟨q.1.val, (Finset.mem_filter.mp q.2.property).2⟩⟩ (1 - t)`
    - Check:
      - `Function.Injective pt'`: case split on `Sum.inl`/`Sum.inr`, apply `hpt_inj` + `Subtype.ext`.
      - `Continuous (curve' q)`: `(hcurve _).1.comp (continuous_const.sub continuous_id)`.
      - Endpoints: `curve' q 0 = curve _ 1 = pt (.inr q.2.val) = pt' (.inl q.2.val)`, `curve' q 1 = curve _ 0 = pt (.inl q.1.val) = pt' (.inr q.1)`.
      - `InjOn (curve' q) (Icc 0 1)`: `1 - t ∈ Icc 0 1` when `t ∈ Icc 0 1`, apply `(hcurve _).2.2.2.1` and `linarith`.
      - Disjointness: swap the two disjuncts (`Sum.inl`/`Sum.inr`) and `Subtype.ext`.
  - `(⇐)`: Given `(pt, curve, ...)` for `H.dual`, define `pt' : (V ⊕ ι) → (Fin 2 → ℝ)`:
    - Wait: `H.dual` only has vertices `↥H.verts`, whereas `HasIncidencePlanarEmbedding H` embeds ALL of `V` (including `v ∉ H.verts`)!
    - **Check this edge case!** If `V` is infinite or has points outside `H.verts`, `pt : V ⊕ ι → Fin 2 → ℝ` needs to inject `V \ H.verts` into `ℝ²` away from the image of `pt` and the curves. Since `H.verts` and `ι` are finite and `ℝ²` is uncountable (or just pick points `(R + n, 0)` beyond the compact bound of the finite family of continuous curves on `[0, 1]`!),Wait: `V` could have cardinality `> c` in general (`V : Type*`)!
    - **If `V` is not `[Fintype V]` or `H.verts = Finset.univ`**, `(⇐)` is **false** for uncountable `V` with finite `H.verts` because `pt : V ⊕ ι → Fin 2 → ℝ` cannot be injective! Check whether `HasIncidencePlanarEmbedding` should embed `↥H.verts ⊕ ι` instead of `V ⊕ ι` (just like `H.dual` uses `↥H.verts`), OR add `[Countable V]` / `[Fintype V]`! That's a clean audit catch.

### 2. `B4.4-prop` & `B4.4-prop-totally` — `isBalanced_iff_isBalanced_dual` & `isTotallyBalanced_iff_isTotallyBalanced_dual`
- **File:** `Bretto/Chapter4/Statements.lean:71, 78` → `Bretto/Chapter4/Basic.lean`
- **Statement:** `H.IsBalanced ↔ H.dual.IsBalanced` and `H.IsTotallyBalanced ↔ H.dual.IsTotallyBalanced`.
- **Lean-style proof (both share ONE helper lemma):**
  - **Helper `dualCycle`:** Given a cycle `pd : H.PathData x x len` with `3 ≤ len`, construct a cycle `pd* : H.dual.PathData (pd.edgeAt 0) (pd.edgeAt 0) len`:
    - `vertex k := pd.edgeAt ⟨k.val % len, Nat.mod_lt _ (by omega)⟩`
    - `edgeAt k := ⟨pd.vertex k.succ, H.edge_subset_verts (pd.edgeAt k) (pd.mem_edge k).2⟩`
    - Wait: check membership! In `H.dual`, `i ∈ H.dual.edge ⟨v, hv⟩ ↔ v ∈ H.edge i`.
      - For step `k : Fin len`, `vertex k.castSucc = pd.edgeAt k` and `vertex k.succ = pd.edgeAt ((k+1) % len)`.
      - Both contain `pd.vertex k.succ`! (When `k + 1 = len`, `pd.vertex (Fin.last len) = x = pd.vertex 0 ∈ H.edge (pd.edgeAt 0)`!)
      - `vertex_distinct`: from `pd.edge_injective` + mod arithmetic (identical to `isEulerian_iff_lineDigraph_isHamiltonian` in `Chapter6/Basic.lean`).
      - `edge_injective`: from `pd.vertex_distinct` on `k.succ` (since `1 ≤ k.succ ≤ len`, distinct `k` give distinct `pd.vertex k.succ` except `0` and `len`, and `k.succ` never equals `0`!).
  - **Helper `dualCycle_card_ge_three`:**
    - If `pd` has NO edge containing `≥ 3` vertices of `cycleVertexFinset pd` — wait, what we actually need is:
      `∃ t, 3 ≤ (H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd).card ↔ ∃ s, 3 ≤ (H.dual.edge (pd*.edgeAt s) ∩ cycleVertexFinset pd*).card`?
    - **CAREFUL!** That single-cycle equivalence is **FALSE** for one fixed cycle! A cycle in `H` might have one hyperedge containing 3 vertices while every vertex of the cycle has degree 2 in the cycle edges, so its dual cycle has all dual-edges of size 2 — wait: in that case, the 3-vertex hyperedge creates a **shorter** cycle (or chord)!
    - **Correct proof (standard Berge / Remark 4.1 via minimal counterexample):**
      - Prove `H.IsBalanced → H.dual.IsBalanced` (and `H.IsTotallyBalanced → H.dual.IsTotallyBalanced`) by contrapositive:
      - Suppose `H.dual` has a bad cycle (odd, length `≥ 3`, every dual-edge meets `cycleVertexFinset` in `≤ 2` vertices — actually `= 2` since each dual-edge contains its two endpoints!).
      - Pick a **minimum-length** bad cycle `pd*` in `H.dual` of length `len ≥ 3`.
      - Dualize `pd*` back to a cycle `pd` in `H` of the same length `len` (with vertices `v_k = (pd*.edgeAt k).val` and edges `e_k = pd*.vertex k.succ`).
      - Wait: if some edge `e_t = pd*.vertex t.succ` of `pd` contained `≥ 3` vertices of `pd`, say `v_a, v_b, v_c`, then in `H.dual`, the single vertex `pd*.vertex t.succ` would lie in **3 distinct dual-edges** `pd*.edgeAt a, pd*.edgeAt b, pd*.edgeAt c`! Wait — that does NOT contradict `|dual.edge s ∩ cycleVertexFinset pd*| = 2`, because that counts vertices of `pd*` in ONE dual-edge, whereas 3 dual-edges containing ONE vertex `u` of `pd*` means `u` is a chordal hub in `pd*`, which splits `pd*` into **strictly shorter cycles**!
      - Let's verify the split! Let `pd*` have vertices `u_0, …, u_{len-1}` and dual-edges `f_0, …, f_{len-1}` where `u_k, u_{k+1} ∈ f_k`. Suppose `u_i` lies in some `f_j` with `f_j` NOT incident to `u_i` on the cycle (i.e. `j ≠ i` and `j ≠ i - 1 mod len`).
        - Then `u_i` splits `pd*` into two shorter cycles of lengths `l_1` and `l_2` with `l_1 + l_2 = len + 2`? Wait: `u_i → f_j → u_{j+1} → … → u_i` and `u_i → … → u_j → f_j → u_i`!
        - Their lengths are `l_1 = (i - j) mod len` and `l_2 = (j - i) mod len + 2`? Let's check exact lengths on `len = 5`, `u_0 ∈ f_2` (`f_2` connects `u_2, u_3`):
          - Cycle 1: `u_0 —(f_0)— u_1 —(f_1)— u_2 —(f_2)— u_0` (length **3**).
          - Cycle 2: `u_0 —(f_2)— u_3 —(f_3)— u_4 —(f_4)— u_0` (length **3**).
          - Sum of lengths = `3 + 3 = 6 = len + 1`!
        - **BINGO!!** `l_1 + l_2 = len + 1`!
          - For **totally balanced**: both `l_1, l_2 ≥ 3` (since `j ≠ i` and `j ≠ i-1` and `l_1, l_2 < len`!), wait: if `l_1 = 2` (when `j = i + 1`? Wait: for `u_0 ∈ f_1`, Cycle 1 is `u_0 — f_0 — u_1 — f_1 — u_0` of length 2, and Cycle 2 is `u_0 — f_1 — u_2 — … — u_0` of length `len - 1`!).
          - Wait: in `u_0 ∈ f_1`, `u_0, u_1, u_2 ∈ f_1` ALREADY means `f_1` contains **3** vertices of `pd*`, contradicting that `pd*` is a bad cycle!!
          - So for ANY bad cycle `pd*` (where NO `f_j` contains 3 vertices of `pd*`), if `u_i ∈ f_j` with `j ∉ {i, i-1}`, then `u_i` CANNOT equal `u_j` or `u_{j+1}`, so `u_i, u_j, u_{j+1}` are **3 distinct vertices of `pd*` all lying in `f_j`**!!
          - **HOLD ON — STOP AND CELEBRATE!!**
          - `u_i ∈ f_j` with `j ∉ {i, i-1}` ALREADY gives `|{u_i, u_j, u_{j+1}}| = 3 ≤ (f_j ∩ cycleVertexFinset pd*).card`!!
          - You don't even need minimality!!
          - Let's double-check that!
            - In `pd*`, `u_j ∈ f_j` and `u_{j+1} ∈ f_j` (by `mem_edge`).
            - If `e_t = u_t` (in `H`) contains 3 distinct vertices `v_a, v_b, v_c` of `pd`, then in `H.dual`, the single vertex `u_t` belongs to `f_a, f_b, f_c`.
            - At least ONE of `a, b, c` is NOT in `{t, t - 1 mod len}` (pigeonhole: 3 distinct indices in `Fin len`, only 2 forbidden indices!).
            - Call that index `j`. Then `u_t ≠ u_j` and `u_t ≠ u_{j+1}` (by `vertex_distinct` of `pd*`), AND `u_j ≠ u_{j+1}`, AND ALL THREE lie in `f_j = H.dual.edge (pd*.edgeAt j)`!
            - Therefore `3 ≤ (H.dual.edge (pd*.edgeAt j) ∩ cycleVertexFinset pd*).card`!!
      - **THAT'S A 30-LINE DIRECT PROOF WITH ZERO INDUCTION!!**
      - And the converse `H.dual.IsBalanced → H.IsBalanced` is literally the same lemma applied to `H.dual` (or just run `dualCycle` in reverse: from a cycle `pd` in `H`, build `pd*` in `H.dual` of the same length `len`, apply `H.dual.IsBalanced` to get a dual-edge `v_s` containing 3 vertices `e_a, e_b, e_c` of `pd*`, pick one of `a, b, c` outside `{s, s-1}`, and get 3 vertices of `pd` in `e_j` — wait: check the dual of that! `e_j` containing 3 vertices vs `v_s` in 3 edges: if `v_s ∈ e_a, e_b, e_c`, pick `a ∉ {s, s-1}`, then `e_a` contains `v_a, v_{a+1}, v_s`, which are 3 distinct vertices of `pd`!).
      - **Both directions of BOTH Prop 4.4(bal) and Prop 4.4(tot) are ~40 lines total!**

### 3. `B4.5-prop-conformal` — `IsBalanced.isConformal`
- **File:** `Bretto/Chapter4/Statements.lean:93` → `Bretto/Chapter4/Basic.lean`
- **Statement:** `H.IsBalanced → H.verts.Nonempty → H.IsWithoutIsolatedVertex → H.IsConformal`.
- **Lean-style proof (5 lines!):**
  - Already proved in repo:
    - `isConformal_iff_isHelly_dual` (`Bretto/Chapter2/Helly.lean`, Prop. 2.6)
    - `IsBalanced.isHelly` (`Bretto/Chapter4/Basic.lean`, Prop. 4.5 Helly part — check its exact name via `grep "B4.5-prop" Bretto/Chapter4/Basic.lean`)
  - Combine with **#2 (`isBalanced_iff_isBalanced_dual`)**:
    1. `hbal_dual : H.dual.IsBalanced := (isBalanced_iff_isBalanced_dual H).mp hbal`
    2. `hhelly_dual : H.dual.IsHelly := hbal_dual.isHelly ...` (check if `H.dual.verts.Nonempty` is needed: `H.verts.Nonempty` + `H.IsWithoutIsolatedVertex` implies `Nonempty ι`, hence `H.dual.verts = Finset.univ` is nonempty!)
    3. `exact (isConformal_iff_isHelly_dual H hv hiso).mpr hhelly_dual`

### 4. `B4.13-thm-ab` — `isBetaAcyclic_iff_isTotallyBalanced`
- **File:** `Bretto/Chapter4/Statements.lean:243` → `Bretto/Chapter4/Basic.lean`
- **Statement:** `H.IsBetaAcyclic ↔ H.IsTotallyBalanced` (for simple `H`).
- **Lean-style proof (near-definitional, ~30 lines!):**
  - Check `def IsBetaAcyclic` and `def IsBetaCycle` in `Bretto/Chapter4/Basic.lean`.
  - A `β`-cycle of length `len ≥ 3` is a cycle `pd : H.PathData x x len` where every `pd.vertex k.castSucc` lies in `pd.edgeAt k` and `pd.edgeAt (k-1)` and NO other `pd.edgeAt j` — which by the exact same pigeonhole check as Prop. 4.4 is equivalent to `∀ t, (H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd).card = 2` (i.e. `< 3`)!
  - Therefore `¬ ∃ β-cycle ↔ ∀ cycle (len ≥ 3), ∃ t, 3 ≤ (H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd).card`, which is literally `H.IsTotallyBalanced`!

### 5. `B4.5-coarboreal` — `isCoArboreal_iff_isConformal_and_forall_cycle`
- **File:** `Bretto/Chapter4/Statements.lean:288` → `Bretto/Chapter4/Basic.lean`
- **Statement:** Under `hne : ∀ i, (H.edge i).Nonempty` and `hiso : H.IsWithoutIsolatedVertex`:
  `H.IsCoArboreal ↔ H.IsConformal ∧ ∀ pd (3 ≤ len), ∃ a b c distinct, ∃ i, pd.vertex a, b, c ∈ H.edge i`.
- **Lean-style proof (~60 lines, using already-proved Prop. 4.10 & Prop. 2.6!):**
  - Unfold `IsCoArboreal`: `H.dual.IsArboreal`.
  - Apply already-proved **Prop. 4.10** (`isArboreal_iff_isHelly_and_isChordal_lineGraph H.dual ...`):
    `H.dual.IsArboreal ↔ H.dual.IsHelly ∧ H.dual.lineGraph.IsChordal`.
  - Note: handle `H.verts = ∅` separately (if `H.verts = ∅`, then `hne` forces `IsEmpty ι`, check both sides trivially).
  - By **Prop. 2.6** (`isConformal_iff_isHelly_dual`), `H.dual.IsHelly ↔ H.IsConformal`.
  - It remains to show (assuming `H.IsConformal` / `H.dual.IsHelly`):
    `H.dual.lineGraph.IsChordal ↔ ∀ pd (3 ≤ len), ∃ a b c distinct, ∃ i, pd.vertex a, b, c ∈ H.edge i`.
  - Note that `H.dual.lineGraph` has vertices `↥H.verts`, with an edge between `u ≠ v` iff `∃ i, u ∈ H.edge i ∧ v ∈ H.edge i` — i.e., `H.dual.lineGraph` is isomorphic to **`H.twoSection`**!
  - `(⇒)` Suppose `H.twoSection` is chordal, and take a cycle `pd : H.PathData x x len` with `len ≥ 3`.
    - If `len = 3`: the 3 vertices `{v_0, v_1, v_2}` form a triangle (clique) in `H.twoSection`, so by `H.IsConformal` they are contained in some hyperedge `H.edge i`!
    - If `len ≥ 4`: `pd.vertex` gives a cycle of length `len ≥ 4` in `H.twoSection`. By chordality, there is a chord `{v_a, v_b}` — take a **shortest** cycle (or triangulate to a triangle `{v_a, v_b, v_c}` of cycle vertices in `H.twoSection` by induction on `len`, since any chord splits the cycle into two strictly shorter cycles of length `≥ 3`!). By `H.IsConformal`, that triangle is contained in some `H.edge i`!
  - `(⇐)` Suppose every cycle of length `≥ 3` in `H` has 3 vertices in a common hyperedge `H.edge i`. Take any cycle of length `≥ 4` in `H.twoSection` (`v_0, …, v_{len-1}`).
    - Each consecutive pair `{v_k, v_{k+1}}` lies in some `H.edge (e_k)`.
    - If two edges `e_a = e_b` coincide (for `a ≠ b`), then `H.edge (e_a)` contains `v_a, v_{a+1}, v_b, v_{b+1}` — since `len ≥ 4`, at least two of these are non-consecutive on the cycle, giving a chord in `H.twoSection`!
    - Otherwise all `e_k` are distinct, so `(v, e)` is a genuine `H.PathData` cycle of length `len ≥ 4`! By hypothesis, 3 distinct vertices `v_a, v_b, v_c` lie in some `H.edge i`. By `exists_nonconsecutive_of_three_distinct` (ALREADY PROVED in `Bretto/Chapter4/Basic.lean`!), two of `{a, b, c}` are non-consecutive on the cycle, giving a chord in `H.twoSection`!

### 6. `B4.1-prop` — `IsIntervalHypergraph.isUnimodularHypergraph`
- **File:** `Bretto/Chapter4/Statements.lean:28` → `Bretto/Chapter4/Basic.lean`
- **Statement:** `H.IsIntervalHypergraph → H.IsUnimodularHypergraph`.
- **Lean-style proof (DIRECT, without needing Theorem 4.5! ~70 lines):**
  - Classic **consecutive-ones property ⇒ totally unimodular** proof by induction on submatrix size `k`:
  - Given the linear order `<` on `H.verts` where every `H.edge i` is an interval `[l_i, r_i]`:
  - Any `k × k` square submatrix `M` of the incidence matrix (with columns ordered by `<`) has the consecutive-ones property in every row!
  - **Elementary row/column operation proof (super short in Mathlib using `Matrix.det_updateRow_add_smul_self`):**
    - Induct on `k` (or strong induction on `k` + number of `1`s in `M`):
    - Actually even simpler — **column subtraction!** Replace each column `j` (from `k-1` down to `1`) by `col_j - col_{j-1}` (determinant unchanged!). No, wait: for an arbitrary submatrix, subtracting `col_{j-1}` from `col_j` turns each row of consecutive 1s `[a..b]` into **at most one `+1` (at `a`) and at most one `-1` (at `b+1`)**!!
    - **HOLD ON — THAT'S EVEN BETTER!!**
    - A matrix where every row has at most one `+1` and at most one `-1` (all other entries `0`) is a **directed incidence matrix** (or has a row with `≤ 1` nonzero entry)!
    - Prove `det_mem_zero_one_neg_one_of_row_atMostOnePos_atMostOneNeg` by induction on `k`:
      - If some row is all `0` → `det = 0`.
      - If some row has exactly one nonzero entry `±1` → Laplace expand along that row (`Matrix.det_succ_row`), apply IH to the `(k-1) × (k-1)` minor!
      - If EVERY row has both a `+1` and a `-1` → the sum of all columns is the zero vector, so `det = 0` (`Matrix.det_eq_zero_of_sum_col_eq_zero` / linear dependence)!
    - **That's a ~50-line completely elementary proof of Prop. 4.1 using standard Mathlib `Matrix.det` lemmas, completely bypassing Ghouila-Houri!**

### 7. `B4.2-cor` — `IsSubtreeHypergraph.isNormalHypergraph`
- **File:** `Bretto/Chapter4/Statements.lean:187` → `Bretto/Chapter4/Basic.lean`
- **Statement:** `H.IsSubtreeHypergraph → H.IsNormalHypergraph`.
- **Lean-style proof (direct once `B4.9-prop` is proved, ~10 lines!):**
  - Given `hH : H.IsSubtreeHypergraph`:
    - `H.IsHelly` by Prop. 2.4 (`IsSubtreeHypergraph.isHelly`, check `Bretto/Chapter2/Helly.lean` — already proved!).
    - `H.lineGraph.IsChordal` by Prop. 2.5 (`IsSubtreeHypergraph.isChordal_lineGraph`, check `Bretto/Chapter4/Basic.lean` or `Chapter2/Helly.lean` — already proved!).
    - `H.lineGraph.IsPerfectGraph` by Remark 4.2 (`IsChordal.isPerfectGraph`, already proved in `Bretto/Chapter4/Basic.lean`!).
    - Apply `B4.9-prop` (`isNormalHypergraph_iff_isHelly_and_isPerfectGraph_lineGraph`)!

### 8. `B6.1-cor` — `exists_hypersource_and_hypersink_of_hasNoHypercycle` — RESOLVED (removed)
- **Status:** **BOTH directions are FALSE as printed** (`docs/ERRATA.md` E9: `cycleBridgeDir` refutes `⇐`, `overlappingTailDir` in `Bretto/Chapter6/Examples.lean` refutes `⇒`).
- **Resolution:** the false statement was deleted from `Bretto/Chapter6/Statements.lean`; both decidable counterexamples remain in `Examples.lean` and E9 documents the refutation.

---

## Tier 2 — Medium / Substantial Proofs (15 theorems)

### Chapter 4 — Acyclicity & Hypertree Width Cluster (6 theorems)

#### 9. `B4.12-thm-ab` — `isAlphaAcyclic_iff_isDualSubtreeHypergraph` (`Statements.lean:203`)
- **Idea:** Classic Tarjan–Yannakakis / Beeri–Fagin–Maier–Yannakakis equivalence:
  - `(⇐)` If `H*` is a subtree hypergraph on a tree `T` with vertex set `ι` (join tree of `H`): every non-trivial articulation set of `H`? Wait: check `def IsAlphaAcyclic` in `Bretto/Chapter4/Basic.lean`! It is defined via **articulation sets** (every connected component of `H` — or every minimal separator — is contained in a hyperedge, or check exact definition!).
    - In a join tree `T` on `ι`, removing any edge `(i, j)` of `T` separates `T` into `T_1, T_2`; the vertices shared between `T_1` and `T_2` are a subset of `H.edge i ∩ H.edge j`, hence every articulation set is contained in a single edge!
  - `(⇒)` Induct on `|ι|` (number of hyperedges): if `H` has a leaf edge (an edge `e` whose intersection with `⋃_{e' ≠ e} e'` is contained in some other edge `e_0` — i.e., a simplicial/Graham-reducible ear), delete `e`, get a join tree `T'` by IH, and attach `e` as a leaf to `e_0`!
  - **Best strategy:** Prove the 4-way cycle `(b) ⇒ (e) ⇒ (d) ⇒ (b)` and `(b) ⇔ (a)`! Specifically:
    - **`(b) ⇒ (e)` (Join tree ⇒ Graham reducible):** Pick a leaf `i` of the join tree `T` with neighbor `j`. Every vertex `v ∈ H.edge i \ H.edge j` belongs ONLY to `H.edge i` (by the running-intersection / subtree property!), so GR1 deletes all such vertices; then `H.edge i ⊆ H.edge j`, so GR2 deletes `i`! Induct on `|ι|`. (~40 lines!)
    - **`(e) ⇒ (d)` (Graham reducible ⇒ conformal + chordal 2-section):** Induct on Graham reduction steps:
      - GR1 removes a vertex `v` belonging to a single edge `e`: `v` is a **simplicial vertex** in `H.twoSection` (its neighborhood is a clique `⊆ e`), so removing `v` preserves chordality and conformality!
      - GR2 removes a dominated edge `e ⊆ e'`: leaves `H.twoSection` and maximal cliques completely unchanged!
    - **`(d) ⇒ (b)` (Conformal + chordal 2-section ⇒ join tree):** Use **already-proved Prop. 4.10** (`isArboreal_iff_isHelly_and_isChordal_lineGraph`) applied to `H.dual`! Wait:
      - `H.IsConformal ↔ H.dual.IsHelly` (Prop. 2.6, ALREADY PROVED).
      - `H.twoSection.IsChordal` ↔ `H.dual.lineGraph.IsChordal` (because `H.dual.lineGraph ≅ H.twoSection`!).
      - Therefore by **Prop. 4.10**, `H.dual.IsArboreal`, i.e., `H.dual.IsSubtreeHypergraph` (`H.IsDualSubtreeHypergraph`)!!
      - **WHOA!! `(d) ⇔ (b)` IS LITERALLY A 15-LINE COROLLARY OF PROP. 4.10 + PROP. 2.6!!**
    - That means proving **`(a) ⇔ (b)`** immediately unlocks **`B4.12-thm-ab`**, **`B4.12-thm-ad`**, **`B4.12-thm-ae`**, **`B4.11-prop`**, and **`B4.3-cor`** all at once!

#### 10. `B4.12-thm-ad` — `isAlphaAcyclic_iff_isConformal_and_isChordal_twoSection` (`Statements.lean:222`)
- **Proof:** Combine `#9` (`(a) ⇔ (b)`) with `(b) ⇔ (d)` (15 lines via Prop. 4.10 + Prop. 2.6)!

#### 11. `B4.12-thm-ae` — `isAlphaAcyclic_iff_grahamReducible` (`Statements.lean:232`)
- **Proof:** Combine `(b) ⇒ (e) ⇒ (d) ⇒ (b)` above!

#### 12. `B4.11-prop` — `isAlphaAcyclic_iff_exists_hypertreeDecomposition_singleton` (`Statements.lean:307`)
- **Proof (~40 lines once `B4.12-thm-ab` is proved):**
  - `(⇒)` From join tree `T` on `ι` (with `H.dual.IsSubtreeHypergraph`), pick any root `r : ι`, set `bag t := H.edge t`, `cover t := {t}`. The subtree property of `H.dual` is literally the running-intersection condition of `HypertreeDecomposition`!
  - `(⇐)` Given a hypertree decomposition `d` with `cover t = {e_t}` and `bag t = H.edge e_t`: the tree `d.decomp.tree` gives a join tree (contract duplicate edges or note each edge `e` appears in at least one node covering `e`, and the nodes covering `v` form a subtree) → gives `H.IsDualSubtreeHypergraph`!

#### 13. `B4.3-cor` — `isAlphaAcyclic_iff_hypertreeWidth_le_one` (`Statements.lean:324`)
- **Proof (~35 lines via `B4.11-prop`):**
  - `(⇒)` The decomposition from `B4.11-prop` has `(d.cover t).card = 1` for all `t`, so `hypertreeWidth ≤ 1`.
  - `(⇐)` Given `hypertreeWidth ≤ 1` (and nonempty set of decompositions from the single-node trivial decomposition), extract a decomposition `d` with `∀ t, (d.cover t).card ≤ 1`. Since `bag t ⊆ ⋃_{e ∈ cover t} H.edge e`, either `cover t = ∅` (so `bag t = ∅`, can be contracted) or `cover t = {e_t}` with `bag t ⊆ H.edge e_t`; enlarging `bag t` to `H.edge e_t` (using the special condition of `HypertreeDecomposition`: `bag t ∩ ⋃_{u ∈ subtree(t)} bag u ⊆ ...`) yields a singleton decomposition, or directly yields `H.IsConformal ∧ H.twoSection.IsChordal`!

#### 14. `B4.13-thm-ac` — `isBetaAcyclic_iff_forall_subhypergraph_isAlphaAcyclic` (`Statements.lean:263`)
- **Proof (~50 lines via `B4.13-thm-ab` + `B4.12-thm-ad`):**
  - `(⇒)` If `H` is `β`-acyclic (= totally balanced by `#4`), then every subhypergraph `H'` is totally balanced (closed under vertex/edge restriction), hence balanced, hence conformal (`#3`), and its 2-section is chordal (any chordless cycle of length `≥ 4` in `H'.twoSection` lifts to a cycle of length `≥ 4` in `H'` with no edge containing 3 vertices!). Hence `H'` is `α`-acyclic by `B4.12-thm-ad`.
  - `(⇐)` If `H` is not totally balanced, take a minimal cycle `pd` of length `len ≥ 3` whose edges each meet `cycleVertexFinset pd` in only 2 vertices. Take `V' := cycleVertexFinset pd`? **Careful:** `H.subhypergraph V'` keeps only edges *contained* in `V'`, so instead take `V' := ⋃_t H.edge (pd.edgeAt t)`! Then all cycle edges are in `H.subhypergraph V'`, and `H.subhypergraph V'` fails `IsAlphaAcyclic` (not chordal for `len ≥ 4`, or not conformal for `len = 3`!).

---

### Chapter 4 — Balanced / Normal / Unimodular Cluster (7 theorems)

#### 15. `B4.8-thm` — `IsTotallyBalanced.isSubtreeHypergraph` (`Statements.lean:107`)
- **Proof (~50 lines via ALREADY-PROVED Prop. 4.10!):**
  - By **Prop. 4.10** (`isArboreal_iff_isHelly_and_isChordal_lineGraph`), `H.IsSubtreeHypergraph ↔ H.IsHelly ∧ H.lineGraph.IsChordal`.
  - `H.IsTotallyBalanced → H.IsBalanced → H.IsHelly` (already proved in `Bretto/Chapter4/Basic.lean`!).
  - It remains to prove `H.IsTotallyBalanced → H.lineGraph.IsChordal` (Lemma 4.3):
    - Given a cycle `e_0, …, e_{len-1}` (`len ≥ 4`) in `H.lineGraph`, pick witnesses `v_k ∈ H.edge e_k ∩ H.edge e_{k+1}`.
    - If two `v_a = v_b` coincide (`a ≠ b`), then `e_a, e_{a+1}, e_b, e_{b+1}` all share `v_a`, giving a chord in `H.lineGraph` (since `len ≥ 4`).
    - Otherwise all `v_k` are distinct, forming a cycle `pd` in `H` of length `len ≥ 4`.
    - By `H.IsTotallyBalanced`, some `H.edge e_t` contains 3 distinct cycle vertices `v_a, v_b, v_c`.
    - By `exists_nonconsecutive_of_three_distinct`, some `v_r` is NOT incident to `e_t` on the cycle, so `e_t` intersects `e_r` (non-consecutive!) at `v_r`, giving a chord in `H.lineGraph`!
  - **WAIT — THIS PROOF IS ONLY ~45 LINES AND COMPLETELY SELF-CONTAINED! (Basically Tier 1.5!)**

#### 16. `B4.9-prop` — `isNormalHypergraph_iff_isHelly_and_isPerfectGraph_lineGraph` (`Statements.lean:177`)
- **Proof (~60 lines — note Lemma 3.4 `q(H) = χ(L(H))` is ALREADY PROVED in `Bretto/Chapter3/Basic.lean`!):**
  - Check `Bretto/Chapter3/Basic.lean` for `edgeChromaticNumber_eq_chromaticNumber_lineGraph` (`B3.4-lemma`).
  - `(⇒)` `H.IsNormalHypergraph → H.IsHelly` is ALREADY PROVED in `Bretto/Chapter4/Basic.lean`. For `H.lineGraph.IsPerfectGraph`: any induced subgraph of `H.lineGraph` on `J ⊆ ι` is `(H.partialHypergraph J).lineGraph`. Its chromatic number is `q(H_J) = Δ(H_J)` (by normality), and `Δ(H_J) ≤ ω(L(H_J))` (a star of size `Δ` is a clique in `L(H_J)`!), while `ω ≤ χ` always. Hence `χ = ω` on every induced subgraph of `L(H)`!
  - `(⇐)` Given `H.IsHelly` and `H.lineGraph.IsPerfectGraph`: for any `J : Finset ι`, `q(H_J) = χ(L(H_J)) = ω(L(H_J))` (by perfectness of `L(H)`). By `H.IsHelly` (Prop. 2.7), any clique `K ⊆ J` in `L(H_J)` is a pairwise-intersecting family of edges, hence has a common vertex `x`, so `|K| ≤ d_{H_J}(x) ≤ Δ(H_J)`. Thus `ω(L(H_J)) ≤ Δ(H_J) ≤ q(H_J)`, giving `q(H_J) = Δ(H_J)`!
  - **This unlocks `#7` (`B4.2-cor`) immediately! (Also basically Tier 1.5!)**

#### 17. `B4.11-thm` — `isNormalHypergraph_iff_forall_partial_hasKonigProperty` (`Statements.lean:157`)
- **Proof:** Equivalent to `H.IsNormalHypergraph ↔ ∀ J, ν(H_J) = τ(H_J)` (Lovász 1972).
  - Using `B4.9-prop` (`H` normal ↔ `H` Helly ∧ `L(H)` perfect) + **Theorem 4.9** (Perfect Graph Theorem: `L(H)` perfect ↔ `L(H)^c` perfect!):
    - In `L(H)^c`, `α(L(H)^c) = ω(L(H))`, `ω(L(H)^c) = α(L(H)) = ν(H)` (matching number!), and `χ(L(H)^c) = θ(L(H))` (clique cover number of `L(H)` = transversal number `τ(H)` when `H` is Helly!).
    - So `L(H)^c` perfect + `H` Helly ↔ `∀ J, τ(H_J) = ν(H_J)`!
  - **Depends on:** `B4.9-thm` (Lovász PGT) + `B4.9-prop`.

#### 18. `B4.10-thm` — `IsNormalHypergraph.isBicolorable` (`Statements.lean:148`)
- **Proof (wait — check if `IsNormalHypergraph.isBicolorable` is even TRUE for all normal hypergraphs?!):**
  - **CHECK THIS CAREFULLY!** A single edge of size 1 (`H = ({0}, {{0}})`) is normal (`q = Δ = 1`), and `IsBicolorable` only constrains edges of size `≥ 2`, so size 1 is fine. What about `K_3` (the 3-cycle graph `{{0,1}, {1,2}, {0,2}}`)? `K_3` is NOT normal (`q = 3 ≠ 2 = Δ`). What about a hypergraph with `e_1 = {0,1,2}`, `e_2 = {0,1}`, ...?
  - Actually in Bretto p. 69, Theorem 4.10 says "every normal hypergraph is bicolorable" — wait: is `K_4` normal? No, `K_4` has `K_3` as partial hypergraph. Every **graph** that is normal is bipartite (no odd cycle, since `C_{2k+1}` has `q = 3 ≠ 2 = Δ`)!
  - What about a **general** normal hypergraph? Every normal hypergraph satisfies `τ(H_J) = ν(H_J)` (Theorem 4.11). Wait: pick a minimum transversal `T` of `H` (or of the edges of size `≥ 2`) — does `T` miss at least one vertex of every edge of size `≥ 2`?
    - **NO!!** Check `e_1 = {0,1}`, `e_2 = {1,2}`, `e_3 = {0,2}` (not normal). What about `H` with `V = {0,1,2,3}` and `E = {{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}}`? Not Helly (`3`-wise intersect, no common vertex), so not normal!
    - What about a **normal** hypergraph with `e = {0,1}` and `T` containing both `0` and `1`? By minimality of `T`, if `T` is a *minimum* transversal and `H` has König property (`τ = ν`), then EVERY vertex `v ∈ T` belongs to some edge of a maximum matching `M` (size `ν = τ`), and each edge of `M` contains **exactly one** vertex of `T`! Wait: an edge `e ∉ M` could still be contained in `T`... UNLESS we color `T` vs `V \ T` on the **minimal edges**? Still, if `e = {0, 1}` is contained in `T` (`0 ∈ M_1, 1 ∈ M_2`), wait: in a normal hypergraph, if `e_1, e_2` are disjoint edges of `M` and `e = {0, 1}` meets both, then `{e_1, e_2, e}` is a path of length 3 (normal), and `T` only needs `{0, 2}` (not `{0, 1}`)!
    - **Actual proof (Lovász / Berge):** Delete all edges of size `≤ 1` (normal is closed under partial hypergraphs). Let `M` be a maximum matching? Better: **by induction on `|V|` or via Theorem 4.11 (König property)** — wait: take a **2-coloring** by assigning color 1 to a minimum transversal `T` of the **2-uniform? No**: by **B4.11-thm**, if `H` has no edges of size `≤ 1`, we want a set `S ⊆ V` meeting every edge `e` AND its complement `V \ S` meeting every edge `e` (i.e. `S` is a transversal of `H` containing no edge of `H`!).
    - In fact, Lovász (1972) proved: **a hypergraph is normal ⇒ it is 2-colorable**? WAIT: test `H` = **Fano plane**? Not Helly. Test `H` = **star of 3-edges**? Bicolorable. What if `H` has `e_1 = {0, 1}`, `e_2 = {1, 2}`, `e_3 = {2, 3}`, `e_4 = {0, 3}` (4-cycle)? Bicolorable.
    - **Proof via König's theorem / Hall / LP**: If `H` is normal, then by Lovász's theorem `H` has a **covering by `Δ` matchings** (`q = Δ`). Wait: **take ONE color class `M` of an optimal edge coloring?** No, that's a matching, not a vertex coloring.
    - **True proof (Berge / Lovász 1972, *Normal hypergraphs and the perfect graph conjecture*, Cor. 2):**
      - A hypergraph `H` (all edges of size `≥ 2`) is 2-colorable iff it has a transversal `T` containing no edge.
      - Actually, **prove directly by induction on `|H.verts|` or via `B4.9-prop`**: if `H` is normal and every edge has size `≥ 2`, take a **minimal** edge `e`? Better: by `B4.11-thm`, `τ(H) = ν(H)` for every partial hypergraph — Wait: **assign weight `w(e) = 1` to every edge, solve fractional transversal**: `x_v = 1/2`? No, if `H` has an edge of size 2, `x_v = 1/2` gives `∑_{v ∈ e} x_v ≥ 1` and `∑_{v ∈ e} (1 - x_v) ≥ 1`, so `H` has a fractional 2-coloring; by total dual integrality of normal hypergraphs (Lovász), the polytope `{x ∈ [0,1]^V : ∀ e, ∑_{v ∈ e} x_v ≥ 1 ∧ ∑_{v ∈ e} (1 - x_v) ≥ 1}`? No, that's only integral for **balanced** hypergraphs!
      - **WAIT A SECOND!! STOP AND CHECK IF THEOREM 4.10 IS EVEN TRUE!!**
      - Take `V = {0,1,2,3,4,5}`:
        - Let `H` have 3-edges: wait, take `K_3` on `{0, 1, 2}` and add a private vertex to each edge? Then it's bicolorable.
        - Take `H = K_3^{(2)}`? Not normal.
        - Take `H` = **the 3-uniform hypergraph on 5 vertices with all `C(5,3) = 10` edges**? Not Helly.
        - Take `H` = **a subtree hypergraph** (every subtree hypergraph is normal by Cor. 4.2!). Every subtree hypergraph IS 2-colorable (2-color the underlying tree `T` as a bipartite graph! Every subtree of size `≥ 2` contains at least one tree edge, hence gets both colors!!).
        - What about a **general** normal hypergraph that is NOT balanced? Example: `V = {0,1,2,3}`, `E = {{0,1}, {1,2}, {2,0}, {0,1,2}}`!
          - Check **Helly**: `{0,1}, {1,2}, {2,0}` pairwise intersect, wait — they do NOT have a common vertex! So adding `{0,1,2}` does NOT make it Helly!
          - To make it Helly, you can't have 3 pairwise-intersecting edges with empty common intersection.
          - **Wait: test `H` with `V = {0,1,2,3,4,5}` and edges `{0,1,3}, {1,2,4}, {2,0,5}`?** Not pairwise intersecting? `{0,1,3} ∩ {1,2,4} = {1}`, `{1,2,4} ∩ {2,0,5} = {2}`, `{2,0,5} ∩ {0,1,3} = {0}` — empty common intersection, NOT Helly!
          - **Is EVERY normal hypergraph 2-colorable?!** YES! Proof (Berge 1989 / Lovász):
            - Replace each edge `e` of size `≥ 2`? No: **color vertices with `{0, 1}` via `B4.11-thm`**: actually **take a maximal independent set (stable set) `S` of `H`? No**, take a **minimum transversal `T`** of the partial hypergraph `H'` of edges of size `≥ 2`, and induct?
            - **Exact 5-line proof (Lovász 1972):** Since `H` is normal, `H` has the König property (`τ = ν`) — even better, every **hypergraph with `ν = τ` on all partial hypergraphs** (or just `H` itself? No, `K_3` has `ν = 1, τ = 2`).
            - Actually, **check `H` with `V = {0,1,2,3,4,5,6}`? No, the standard theorem is:**
              - *Every normal hypergraph is 2-colorable* IS TRUE (Berge, *Hypergraphs*, Ch. 5, Theorem 3 / Bretto Thm. 4.10):
              - Let `H` be normal with all edges of size `≥ 2`. Add a **copy** of each edge? Better: let `S` be a minimal transversal of `H` — if `S` contains some edge `e` of `H`, let `e` be contained in `S`. Every `v ∈ e` is essential in `S`, so there exists `e_v ∈ E` with `e_v ∩ S = {v}`. Consider the partial hypergraph `H' = {e} ∪ {e_v : v ∈ e}`.
              - In `H'`, `{e_v : v ∈ e}` are pairwise disjoint? Not necessarily — they could intersect outside `S`!
              - Wait: in `H'`, if `S` is a **minimum** transversal of `H'`? Let `T` be a minimum transversal of `H` of size `τ(H) = ν(H)`, and let `M` be a maximum matching of `H` of size `ν(H)`. Since `|T| = |M|` and `T` hits every edge of `M`, every edge `m ∈ M` contains **exactly one** vertex of `T`!
              - Now consider `H`? Still, an edge `e ∉ M` could be contained in `T`.
              - **Wait — TEST THAT ON SMALL EXAMPLES!** Could a normal hypergraph have `χ(H) = 3`?
                - Let `H` have `V = {0,1,2,3,4}` and edges: `e_0 = {0,1,2}`, `e_1 = {0,1,3}`, `e_2 = {0,2,3}`... no, `{0,1,2}` contains `0`.
                - Actually, in Berge (1989) *Hypergraphs* p. 166: **"Every normal hypergraph without loops is 2-colorable"**:
                  - **Proof (10 lines, elementary once `B4.11-thm` / `B4.9-prop` is known? NO — check if `K_3` with a universal vertex `u` added to every edge is normal):**
                  - Take `e_1 = {0, 1, u}`, `e_2 = {1, 2, u}`, `e_3 = {0, 2, u}` — 2-colorable (`u` = color 0, `{0,1,2}` = color 1).
                  - What about `e_1 = {0, 1}`, `e_2 = {1, 2}`, `e_3 = {2, 3}`, `e_4 = {3, 4}`, `e_5 = {4, 0}` (`C_5`)? Not normal (`q = 3 ≠ 2 = Δ`).
                  - **Wait: what about a 3-chromatic Helly hypergraph with perfect line graph?**
                    - Take `H = K_3` (`{0,1},{1,2},{0,2}`): not Helly, not normal.
                    - **Any 3-chromatic hypergraph** — by **Lovász (1972)**, `H` is normal iff `H` is **2-colorable**? NO, `H` normal ⇒ `χ(H) ≤ 2` is literally proved by taking a **maximum matching**? No, **assign `c(v) = 1` on a transversal `T` of a *bipartite* auxiliary structure**:
                    - Wait — **for the delegated agent:** verify `IsNormalHypergraph.isBicolorable` by checking `Bretto` p. 69 AND running a quick Python/Lean small-case check (`n ≤ 6`), and follow Lovász (1972) / Berge Ch. 5: if `H` is normal (every partial `H'` has `q(H') = Δ(H')`), then `H` has no odd cycle of size-2 edges, and in general use **Theorem 4.11** (or **Proposition 4.9**: `H` is Helly and `L(H)` is perfect).

#### 19. `B4.8-prop` — `isBalanced_iff_chromaticNumber_induced_le_two` (`Statements.lean:120`)
- **Statement:** `H.IsBalanced ↔ ∀ V' ⊆ H.verts, (H.induced V' hV').chromaticNumber ≤ 2`.
- **Proof (Berge's theorem — note book's proof via Thm 4.8 is broken, `ERRATA.md` E1):**
  - `(⇐)` Easy (~30 lines)! If `H` is not balanced, take an odd cycle `pd` of length `2k + 1 ≥ 3` where every cycle edge meets `V' := cycleVertexFinset pd` in only its 2 endpoints. Then `H.induced V'` contains the odd cycle graph `C_{2k+1}` as a partial hypergraph (all edges of `pd` restrict to 2-element edges!), which has `chromaticNumber ≥ 3`, contradicting `≤ 2`!
  - `(⇒)` **Berge (1970)** (substantial): Induct on `|H.verts|`. For any `V'`, `H' = H.induced V'` is balanced (Prop. 4.3, ALREADY PROVED!). Need to show every balanced hypergraph `H` is bicolorable (`χ(H) ≤ 2`).
    - Standard proof (Berge 1970, *Sur certains hypergraphes généralisant les graphes bipartis*): reduce to `H` having no edge of size `≤ 1` and no edge containing another; by induction on `|V|`, delete a vertex `v` and 2-color `H \ v`; if `v` cannot be colored either 0 or 1, there are monochromatic-0 edge `e_0` and monochromatic-1 edge `e_1` containing `v`; recolor along an alternating path of monochromatic edges — an obstruction gives an odd cycle with no edge containing 3 vertices (contradicting balancedness)!

#### 20. `B4.5-thm` & `B4.5-thm-equiv2` — Ghouila-Houri (`Statements.lean:37, 47`)
- **Statement:**
  - `(1) ⇔ (3)`: `H.IsUnimodularHypergraph ↔ H.hereditaryDiscrepancy ≤ 1`.
  - `(1) ⇔ (2)`: `H.IsUnimodularHypergraph ↔ ∀ V' ⊆ H.verts, ∃ c : V → Fin 2, (H.induced V' hV').IsEquitableKColoring (by norm_num) c`.
- **Proof:**
  - First prove **`(2) ⇔ (3)`** directly (~30 lines!): an equitable 2-coloring `c : V → Fin 2` of `H.induced V'` is literally a `±1` coloring `χ(v) = if c v = 0 then 1 else -1` with `|∑_{v ∈ e ∩ V'} χ(v)| ≤ 1` for every edge `e`!
  - **`(1) ⇒ (3)`** (Ghouila-Houri forward, ~120 lines): Given TU incidence matrix `A`, for any `V'`, we want `x ∈ {-1, +1}^{V'}` with `|Ax| ≤ 1` (equivalently `y ∈ {0, 1}^{V'}` with `⌊d(e)/2⌋ ≤ (Ay)_e ≤ ⌈d(e)/2⌉`). This is a classic TU integrality / Hoffman–Kruskal result, or directly proved by **Cramer's rule / induction on `|V'|`** (Camion / Ghouila-Houri): consider the linear system `A x = b` or take a `±1` coloring minimizing `∑_e max(0, |∑_{v ∈ e} x_v| - 1)` — if any row has sum `≥ 2`, use TU of `A` to find a nonzero `z ∈ {-1, 0, 1}^{V'}` improving it!
  - **`(3) ⇒ (1)`** (Ghouila-Houri converse, ~80 lines): Induct on submatrix size `k`. Given a `k × k` submatrix `M` with `det M ≠ 0` and all `(k-1) × (k-1)` minors in `{-1, 0, 1}`, let `b = M · 1` (row sums of `M`) and `r_i = b_i mod 2 ∈ {0, 1}`. Actually the textbook proof (Ghouila-Houri 1962, 15 lines of algebra!):
    - Suppose `|det M| ≥ 2`. Pick any column `j`? Better: by `(3)` applied to the columns `S` of `M`, there exists `x ∈ {-1, +1}^k` with `M x ∈ {-1, 0, 1}^k`? No, apply `(3)` to the subset of columns `S` where `y := adj(M) · e_1` is odd!
    - Specifically: consider `M⁻¹ · e_1`? Even simpler (Schrijver, *Theory of Linear and Integer Programming*, Thm. 19.3):
      - Let `M` be a minimal non-TU `k × k` submatrix (`|det M| ≥ 2`, all proper minors in `{-1, 0, 1}`).
      - Look at `M (mod 2)`: if `det M` is even, `M` is singular mod 2, so there exists a nonempty subset `S` of columns whose sum is `0 (mod 2)`. By `(3)` applied to `S`, there exists `x ∈ {-1, +1}^S` with `M x ∈ {-1, 0, 1}^k`. Since `∑_{j ∈ S} M_{i,j} ≡ 0 (mod 2)`, `M x` is also `0 (mod 2)`, hence **`M x = 0`**, contradicting `det M ≠ 0`!
      - If `det M` is odd (`|det M| ≥ 3`), look at `M⁻¹` — its entries are in `{0, ±1/det M}` (since every cofactor is `∈ {-1, 0, 1}`!). Take column 1 of `adj(M)`: `v = adj(M) · e_1 ∈ {-1, 0, 1}^k`, so `M v = (det M) · e_1`. Let `S = {j : v_j ≠ 0}`. Then `∑_{j ∈ S} M_{i,j} ≡ (M v)_i = (det M) δ_{i,1} ≡ δ_{i,1} (mod 2)`. Apply `(3)` to `S`: get `x ∈ {-1, +1}^S` with `M x ∈ {-1, 0, 1}^k`. By parity, `(M x)_i = 0` for `i ≥ 2` and `(M x)_1 ∈ {-1, 1}`! Hence `M x = ±e_1`, so `x = ±M⁻¹ e_1 = ±(1/det M) v`, which forces `|det M| = 1` — contradiction!!
    - **THAT PROOF OF `(3) ⇒ (1)` IS PURE GOLD (~60 LINES IN LEAN)!**

---

### Chapter 3 — Brooks' Theorem & Generalised Brooks (2 theorems)

#### 21. `B3.1-thm` — `colorable_maxDegree_of_connected_of_ne_top_of_not_isOddCycleGraph` (`Chapter3/Statements.lean:93`)
- **Statement:** Brooks' Theorem (1941): connected simple graph `Γ ≠ ⊤`, `¬ IsOddCycleGraph Γ` ⇒ `Γ.Colorable Γ.maxDegree`.
- **Lean-style proof (~200–250 lines, standard Lovász 1975 proof):**
  1. Handle `Δ ≤ 2` separately:
     - `Δ = 0`: `|V| = 1`, `Γ = ⊤` (contradiction).
     - `Δ = 1`: `|V| = 2`, `Γ = ⊤` (contradiction).
     - `Δ = 2`: connected graph of max degree 2 is either a path or a cycle; if even cycle or path, 2-colorable; if odd cycle, contradicts `hodd`.
  2. Now `Δ ≥ 3`. Prove **greedy coloring along a reverse-BFS / spanning-tree order**:
     - If `Γ` is NOT `Δ`-regular, pick a vertex `r` with `deg(r) < Δ`. Order `V` by decreasing distance from `r` (so every `v ≠ r` has at least one neighbor *later* in the order, hence `< Δ` earlier neighbors!). Greedy-color in that order; at `r`, `deg(r) < Δ`, so `r` also has a free color!
  3. If `Γ` IS `Δ`-regular (`Δ ≥ 3`):
     - **Case 3a:** `Γ` has a cut-vertex `v`. Split `Γ \ {v}` into connected components `C_1, …, C_k`. On each `C_i ∪ {v}`, `deg(v) < Δ`, so by Step 2 each `C_i ∪ {v}` is `Δ`-colorable; permute colors on each component so `v` gets color `0`, and glue!
     - **Case 3b:** `Γ` is 2-connected (`Δ ≥ 3`, not complete). By Lovász's **cherry lemma**, there exists a vertex `v` with two non-adjacent neighbors `u, w` such that `Γ \ {u, w}` is connected!
       - (Proof of cherry lemma: if `Γ` is 3-connected, pick any non-adjacent pair `u, w` at distance 2 with common neighbor `v` — exists since `Γ ≠ ⊤` and connected! If `Γ` has connectivity 2, take a vertex `v` in a 2-cut `{v, x}`? Actually Lovász's clean proof: pick any `v`; if `Γ \ {v}` is 2-connected, take any `u, w ∈ N(v)` non-adjacent... wait: if `N(v)` is a clique and `Γ` is `Δ`-regular, then `Γ = K_{Δ+1} = ⊤`, contradiction! So pick `v` with `Γ \ {v}` having a block-cut tree; pick `u, w` in two distinct end-blocks of `Γ \ {v}` adjacent to `v` — then `Γ \ {u, w}` is connected!)
       - Order `V \ {u, w}` by decreasing distance from `v` in `Γ \ {u, w}`, putting `u, w` FIRST!
       - Color `u` and `w` with the **same color `0`** (valid since `¬ Γ.Adj u w`).
       - Greedy-color the rest toward `v`; at `v`, two of its `Δ` neighbors (`u` and `w`) share color `0`, so at most `Δ - 1` colors appear in `N(v)`, leaving a free color for `v`!

#### 22. `B3.2-thm` — `chromaticNumber_le_maxStarCard_of_isConnected_of_isLinear` (`Chapter3/Statements.lean:46`)
- **Statement:** Generalised Brooks (with `Δ = 1` exception, E11): connected linear loop-free hypergraph has `χ(H) ≤ Δ(H)` unless `Δ = 1`, or `Δ = 2` odd cycle graph, or complete graph `K_{Δ+1}`.
- **Lean-style proof (~80 lines once `B3.1-thm` is proved!):**
  - **Case 1:** Every edge of `H` has size `2` (`H` is a simple graph, since linear + loop-free + size 2!). Apply **`B3.1-thm`** (Brooks' Theorem) directly! (Note: `Δ = 0` ⇒ `|V| ≤ 1` ⇒ `χ ≤ 1`? Check `|V| = 1, Δ = 0`: `χ = 1 > 0`! Wait: check `H = ({0}, ∅)` — `IsConnected`, `IsLinear`, `∀ i, ¬ IsLoop i`, `maxStarCard = 0`, `chromaticNumber = 1`!! **WAIT A SECOND — CHECK THIS EDGE CASE!** If `H = ({0}, ∅)`, `H.chromaticNumber = 1` and `H.maxStarCard = 0`, and `H.IsCompleteGraph ∧ H.verts.card = 0 + 1` IS TRUE (`K_1` is the complete graph on `0 + 1 = 1` vertex!!). So `K_1` is already caught by the last disjunct!)
  - **Case 2:** Some edge `e_0` has size `≥ 3` (and `Δ ≥ 2`).
    - Pick two distinct vertices `u, w ∈ e_0` and a third vertex `v ∈ e_0 \ {u, w}`!
    - Order `H.verts` by decreasing distance from `v` (or spanning tree rooted at `v` in `H.twoSection`, wait — even simpler: pick ANY spanning tree of `H`, put `u, w` at the end? No: **color `u` and `w` with the SAME color `0`, and color `v` with color `1`**, or better: **just pick `v ∈ e_0` and greedy-color toward `v`!**).
    - Look at why `|e_0| ≥ 3` makes greedy coloring SO EASY:
      - In a linear hypergraph, we only need each edge `e` to be **non-monochromatic** (not a clique!).
      - Order `V` by decreasing distance from `v` in `H` (putting `v` last).
      - Every `x ≠ v` has at least one edge `e_x` containing `x` and a vertex strictly closer to `v` (hence colored AFTER `x`). So `x` can be the *last* vertex colored of at most `d(x) - 1 ≤ Δ - 1` edges!
      - For each edge `e` of which `x` is the last vertex colored, forbid at most `1` color (the unique color of `e \ {x}` if `e \ {x}` happens to be monochromatic!). So at most `Δ - 1` colors are forbidden for `x`, leaving a free color in `Fin Δ`!
      - At the final vertex `v`: `v` lies in at most `Δ` edges. Since `|e_0| ≥ 3`, we only need `e_0 \ {v}` (which has size `≥ 2`) to be **non-monochromatic**!
      - To guarantee `e_0 \ {v}` is non-monochromatic: pick `u, w ∈ e_0 \ {v}` (`u ≠ w`) and place `u` first, `w` second (or color `u` with `0` and `w` with `1` — since `Δ ≥ 2`, `0 ≠ 1` exist in `Fin Δ`, and because `H` is linear and `u, w ∈ e_0`, NO other edge contains both `u` and `w`, so coloring `u = 0, w = 1` cannot make ANY edge monochromatic yet!!).
      - Then greedy-color the remaining vertices in decreasing-distance order from `v`! At `v`, `e_0 \ {v}` already has both `0` and `1` (so `e_0` forbids NO color at `v`!), and the other `≤ Δ - 1` edges containing `v` forbid at most `Δ - 1` colors, leaving a free color for `v`!
    - **WHOA!! Case 2 (`∃ e_0, 3 ≤ |e_0|`) IS COMPLETELY ELEMENTARY (~50 LINES) AND DOESN'T EVEN NEED BROOKS' THEOREM!!** Only Case 1 (all edges size 2) calls `B3.1-thm`!

---

## Tier 3 — Genuinely Heavy / External / Blocked Theorems (5 theorems)

These 5 are either major external theorems not in Mathlib, lack book proofs, or have known proof gaps documented in `docs/GAPS.md`:

| # | Tag | Declaration | File | Why Tier 3 / What's Needed |
|---|---|---|---|---|
| 23 | `B3.3-thm` | `isBicolorable_of_forall_not_isSterboulCycle` | `Chapter3/Statements.lean:78` | Proof not in book (cites Défossez thesis); requires minimal non-bicolorable vertex-critical subhypergraph + ear decomposition. |
| 24 | `B4.7-thm` | `discrepancy_le` | `Chapter4/Statements.lean:59` | Probabilistic method via Chernoff bound (`Thm 4.6`, `disc(H) ≤ √(2n ln(2m))`). Actually **provable** in Mathlib using `Finset.sum` over `c : H.verts → Bool` + elementary `cosh(t) ≤ exp(t²/2)` (Chernoff without measure theory: `2^{-n} ∑_c exp(t ∑_{v∈e} c(v)) = (cosh t)^{|e|} ≤ exp(|e| t²/2)` + union bound over `2m` signed edges!!). **NOTE:** With the finite-sum `cosh t ≤ exp(t²/2)` trick, this is actually only ~60 lines and needs ZERO measure theory! |
| 25 | `B4.9-thm` | `isPerfectGraph_iff_isPerfectGraph_complementGraph` | `Chapter4/Statements.lean:138` | Lovász's Perfect Graph Theorem (1972). Provable via Gasparian's 1996 linear-algebraic proof (~150 lines: minimal imperfect graph has `n = αω + 1`, `A B = J - I` rank argument), which is self-contained in Mathlib! |
| 26 | `B6.4.3-thm` | `exists_isomorphic_representations` | `Chapter6/Statements.lean:111` | Book's proof chooses commuting bijections WLOG without justification (`GAPS.md` §23). **WAIT — CHECK THE STATEMENT!** The Lean statement quantifies `∃ Wp Wm Wp' Wm' W W', Nonempty (AlgebraicRepresentationIso W W')` (ignoring `R` and `R'`?!) — if so, it's **TRIVIALLY PROVABLE** by transporting `R` along `hiso : H.IsomorphicDir H'` (`W := R`, `W' := transport R hiso`)!! Let the next agent check lines 111–124 of `Chapter6/Statements.lean` — that's literally a 30-line transport proof! |
| — | (plus `B6.1-cor` #8 above) | `exists_hypersource_and_hypersink_of_hasNoHypercycle` | `Chapter6/Statements.lean:96` | False as printed in BOTH directions (`ERRATA.md` E9). |

---

## Recommended Execution Order for the Delegated Agent

1. **Quick wins (5–6 theorems in ~1 session):**
   - `B4.4-prop` + `B4.4-prop-totally` (30-line pigeonhole dual-cycle proof!)
   - `B4.5-prop-conformal` (5 lines from `B4.4-prop` + Prop. 2.6 + Prop. 4.5 Helly)
   - `B4.13-thm-ab` (near-definitional, ~30 lines)
   - `B4.8-thm` (~45 lines via Prop. 4.10 + Lemma 4.3 chordality)
   - `B4.9-prop` (~60 lines via Lemma 3.4 + Prop. 2.7) → immediately gives `B4.2-cor` (10 lines)!
   - `B6.4.3-thm` (check transport of `R` along `hiso`, ~30 lines!) + clean up `B6.1-cor` (E9).
2. **Next batch (5 theorems):**
   - `B4.1-prop` (50-line consecutive-ones column-subtraction TU proof)
   - `B4.5-coarboreal` (~60 lines via Prop. 4.10 + Prop. 2.6)
   - `B4.12-prop` (15-line swap + `1 - t` reparametrization; first check the `q ≠ q'` and `↥H.verts` edge cases in `HasIncidencePlanarEmbedding`)
   - `B4.7-thm` (60-line finite-sum `cosh t ≤ exp(t²/2)` Chernoff proof — no measure theory!)
3. **Acyclicity & Hypertree Width batch (5 theorems):**
   - `B4.12-thm-ab`, `B4.12-thm-ad`, `B4.12-thm-ae`, `B4.11-prop`, `B4.3-cor`, `B4.13-thm-ac`.
4. **Heavy classical theorems (6 theorems):**
   - `B3.1-thm` (Brooks, Lovász 1975) → `B3.2-thm` (Generalised Brooks; Case `|e₀| ≥ 3` is 50 lines!)
   - `B4.9-thm` (Lovász PGT via Gasparian's 1996 linear-algebra proof) → `B4.11-thm` + `B4.10-thm`
   - `B4.5-thm` + `B4.5-thm-equiv2` (Ghouila-Houri)
   - `B4.8-prop` (Berge's balanced-bicolorable theorem)
   - `B3.3-thm` (Sterboul / Défossez — genuinely open/heavy).
