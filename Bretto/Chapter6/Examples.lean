import Bretto.Chapter6.Basic
import Bretto.Chapter5.Examples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000

/-!
# Chapter 6 examples (§§6.1–6.4)

Guards: a two-arc path dirhypergraph (degrees, uniformity, line-digraph
arc, the Prop. 6.2 sign audit E8), a 2-cycle digraph (symmetric, Eulerian
via explicit `DirPathData`), a single arc (hypersource/hypersink), and
the bridged 3-cycle refuting the converse of Corollary 6.1 (E9).
-/

namespace Bretto.Examples

open DirHypergraph

/-- A single arc `0 → 1` (§6.2 digraph case). -/
def singleArcDir : DirHypergraph (Fin 2) (Fin 1) where
  verts := Finset.univ
  tail := fun _ => {0}
  head := fun _ => {1}
  tail_subset_verts := fun _ => Finset.subset_univ _
  head_subset_verts := fun _ => Finset.subset_univ _

/-- The two-arc path `0 → 1 → 2` (§6.2). -/
def twoArcPathDir : DirHypergraph (Fin 3) (Fin 2) where
  verts := Finset.univ
  tail := fun i => if i = 0 then {0} else {1}
  head := fun i => if i = 0 then {1} else {2}
  tail_subset_verts := fun _ => Finset.subset_univ _
  head_subset_verts := fun _ => Finset.subset_univ _

/-- The directed 2-cycle `0 ⇄ 1` as a digraph (§6.2–6.3). -/
def cycle2Dir : DirHypergraph (Fin 2) (Fin 2) where
  verts := Finset.univ
  tail := fun i => {i}
  head := fun i => if i = 0 then {1} else {0}
  tail_subset_verts := fun _ => Finset.subset_univ _
  head_subset_verts := fun _ => Finset.subset_univ _

/-- A 3-cycle `3 → 4 → 5 → 3` bridged to a source arc: hyperarcs
`0→1`, `0→2`, `2→3`, `3→4`, `4→5`, `5→3`. It is simple, has hypersource
and hypersink `0`, and has a hypercycle — refuting the converse of
Corollary 6.1 as printed (E9). -/
def cycleBridgeDir : DirHypergraph (Fin 6) (Fin 6) where
  verts := Finset.univ
  tail := fun i => if i = 0 then {0} else if i = 1 then {0}
    else if i = 2 then {2} else if i = 3 then {3} else if i = 4 then {4} else {5}
  head := fun i => if i = 0 then {1} else if i = 1 then {2}
    else if i = 2 then {3} else if i = 3 then {4} else if i = 4 then {5} else {3}
  tail_subset_verts := fun _ => Finset.subset_univ _
  head_subset_verts := fun _ => Finset.subset_univ _

/-! ## §6.1: stars, degrees, uniformity -/

example : twoArcPathDir.posDeg 0 = 1 := by decide

example : twoArcPathDir.negDeg 0 = 0 := by decide

example : twoArcPathDir.degree 1 = 2 := by decide

example : ∀ i, (twoArcPathDir.tail i).card = 1 ∧ (twoArcPathDir.head i).card = 1 := by
  decide

example : twoArcPathDir.IsTwoKUniform 1 := by
  intro i
  fin_cases i <;> decide

example : twoArcPathDir.IsDigraph := by
  intro i
  fin_cases i <;> decide

/-! ## §6.2: line digraph and the Prop. 6.2 sign audit (E8) -/

example : (twoArcPathDir.head 0 ∩ twoArcPathDir.tail 1).Nonempty := by decide

example : (twoArcPathDir.lineDigraph).size = 1 := by decide

-- The printed Prop. 6.2 fails for the dual as defined on p. 98: `(0, 1)`
-- is an arc of `L(H)` but not of `[H*]₂`.
example : ¬ ∃ x : ↥twoArcPathDir.verts,
    (0 : Fin 2) ∈ twoArcPathDir.dualDir.tail x ∧
      (1 : Fin 2) ∈ twoArcPathDir.dualDir.head x := by
  decide

example : ∃ x : ↥twoArcPathDir.verts,
    (0 : Fin 2) ∈ twoArcPathDir.dualDir.reverseDir.tail x ∧
      (1 : Fin 2) ∈ twoArcPathDir.dualDir.reverseDir.head x := by
  decide

/-! ## §6.1–6.3: symmetry, Eulerian cycle, hypersource/hypersink -/

example : cycle2Dir.IsSymmetric := by
  intro i
  fin_cases i
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

example : cycle2Dir.IsEulerian :=
  ⟨0, 2,
    { vertex := ![0, 1, 0]
      arcAt := ![0, 1]
      vertex_zero := by decide
      vertex_last := by decide
      mem_tail := by decide
      mem_head := by decide },
    by decide, by decide⟩

example : singleArcDir.IsHypersource 0 := by unfold IsHypersource; decide

example : singleArcDir.IsHypersink 0 := by unfold IsHypersink; decide

/-! ## §6.3: Corollary 6.1 converse counterexample (E9) -/

example : cycleBridgeDir.IsSimple := by unfold IsSimple; decide

example : cycleBridgeDir.IsHypersource 0 := by unfold IsHypersource; decide

example : cycleBridgeDir.IsHypersink 0 := by unfold IsHypersink; decide

example : cycleBridgeDir.HasHypercycle := by
  refine ⟨3, 3, by norm_num, ?_⟩
  refine DirWalkIn.succ (y := (4 : Fin 6)) ⟨3, by decide, by decide⟩ ?_
  refine DirWalkIn.succ (y := (5 : Fin 6)) ⟨4, by decide, by decide⟩ ?_
  exact DirWalkIn.succ (y := (3 : Fin 6)) ⟨5, by decide, by decide⟩
    (DirWalkIn.zero 3)

/-! ## §6.3: Lemma 6.2 regression guard (`IsHamiltonian` requires `1 ≤ len`) -/

example : ¬ singleArcDir.IsEulerian := by
  rintro ⟨x, len, pd, hinj, hsurj⟩
  have hle : Fintype.card (Fin 1) ≤ Fintype.card (Fin len) :=
    Fintype.card_le_of_surjective pd.arcAt hsurj
  have hge : Fintype.card (Fin len) ≤ Fintype.card (Fin 1) :=
    Fintype.card_le_of_injective pd.arcAt hinj
  simp only [Fintype.card_fin] at hle hge
  have hlen : len = 1 := by omega
  subst hlen
  have h0 : pd.vertex 0 = 0 := by
    have := pd.mem_tail 0
    have hidx : pd.arcAt 0 = 0 := Subsingleton.elim _ _
    rw [hidx] at this
    simpa [singleArcDir] using this
  have h1 : pd.vertex 1 = 1 := by
    have := pd.mem_head 0
    have hidx : pd.arcAt 0 = 0 := Subsingleton.elim _ _
    rw [hidx] at this
    simpa [singleArcDir] using this
  have heq : pd.vertex 0 = pd.vertex 1 := by
    calc pd.vertex 0 = x := pd.vertex_zero
      _ = pd.vertex (Fin.last 1) := pd.vertex_last.symm
      _ = pd.vertex 1 := rfl
  rw [h0, h1] at heq
  exact absurd heq (by decide)

example : ¬ singleArcDir.lineDigraph.IsHamiltonian := by
  rintro ⟨x, len, hlen, pd, _, _⟩
  have hprop := (Finset.mem_filter.mp (pd.arcAt ⟨0, by omega⟩).property).2
  have h1 : (pd.arcAt ⟨0, by omega⟩).val.1 = 0 := Subsingleton.elim _ _
  have h2 : (pd.arcAt ⟨0, by omega⟩).val.2 = 0 := Subsingleton.elim _ _
  rw [h1, h2] at hprop
  exact absurd hprop (by decide)

/-! ## §6.3: Corollary 6.1 forward direction counterexample (E9 audit) -/

/-- Simple acyclic dirhypergraph with nonempty disjoint limbs and no isolated
vertices, yet NO hypersource: `e₀ = {0} → {1}`, `e₁ = {0, 2} → {3}`. Their
tails overlap at `0` without being equal, so neither hyperarc absorbs the
other. -/
def overlappingTailDir : DirHypergraph (Fin 4) (Fin 2) where
  verts := Finset.univ
  tail
    | 0 => {0}
    | 1 => {0, 2}
  head
    | 0 => {1}
    | 1 => {3}
  tail_subset_verts := fun _ => Finset.subset_univ _
  head_subset_verts := fun _ => Finset.subset_univ _

example : overlappingTailDir.IsSimple := by unfold IsSimple; decide

example : overlappingTailDir.HasNonemptyLimbs := by
  exact ⟨fun i => by fin_cases i <;> decide, fun i => by fin_cases i <;> decide⟩

example : overlappingTailDir.HasDisjointLimbs := by
  intro i; fin_cases i <;> decide

example : overlappingTailDir.HasNoHypercycle := by
  rintro ⟨x, n, hn, hw⟩
  cases hw with
  | zero => omega
  | succ h1 hrest =>
      obtain ⟨i, hx, hy⟩ := h1
      have hhead : ∀ v : Fin 4, (∃ k : Fin 2, v ∈ overlappingTailDir.head k) →
          ¬ ∃ k : Fin 2, v ∈ overlappingTailDir.tail k := by decide
      have hno : ∀ {m : ℕ} {a b : Fin 4}, overlappingTailDir.DirWalkIn m a b →
          (∃ k : Fin 2, a ∈ overlappingTailDir.head k) → a = b := by
        intro m a b hw'
        cases hw' with
        | zero => intro _; rfl
        | succ hstep _ =>
            intro ha
            obtain ⟨j, hjt, _⟩ := hstep
            exact absurd ⟨j, hjt⟩ (hhead a ha)
      have heq := hno hrest ⟨i, hy⟩
      exact hhead _ (heq ▸ ⟨i, hy⟩) ⟨i, hx⟩

example : ¬ ∃ i, overlappingTailDir.IsHypersource i := by
  rintro ⟨i, _, hdom⟩
  fin_cases i
  · exact absurd (hdom 1 (by decide)) (by decide)
  · exact absurd (hdom 0 (by decide)) (by decide)

/-! ## §6.2: Lemma 6.1 counterexamples (E18 audit) -/

/-- Simple V-shape dirhypergraph `e₀ = {0}→{1}`, `e₁ = {2}→{1}`: connected,
nonempty disjoint limbs, no isolated vertices, yet `L(H)` is disconnected. -/
def vShapeDir : DirHypergraph (Fin 3) (Fin 2) where
  verts := Finset.univ
  tail
    | 0 => {0}
    | 1 => {2}
  head
    | 0 => {1}
    | 1 => {1}
  tail_subset_verts := fun _ => Finset.subset_univ _
  head_subset_verts := fun _ => Finset.subset_univ _

example : vShapeDir.IsSimple := by unfold IsSimple; decide

example : vShapeDir.HasNonemptyLimbs :=
  ⟨fun i => by fin_cases i <;> decide, fun i => by fin_cases i <;> decide⟩

example : vShapeDir.HasDisjointLimbs := fun i => by fin_cases i <;> decide

example : vShapeDir.IsConnected := by
  intro x _ y _
  fin_cases x <;> fin_cases y
  · exact ⟨0, MultiHypergraph.WalkIn.zero _⟩
  · exact ⟨1, MultiHypergraph.WalkIn.succ ⟨0, by decide, by decide⟩ (MultiHypergraph.WalkIn.zero _)⟩
  · exact ⟨2, MultiHypergraph.WalkIn.succ (y := 1) ⟨0, by decide, by decide⟩
      (MultiHypergraph.WalkIn.succ ⟨1, by decide, by decide⟩ (MultiHypergraph.WalkIn.zero _))⟩
  · exact ⟨1, MultiHypergraph.WalkIn.succ ⟨0, by decide, by decide⟩ (MultiHypergraph.WalkIn.zero _)⟩
  · exact ⟨0, MultiHypergraph.WalkIn.zero _⟩
  · exact ⟨1, MultiHypergraph.WalkIn.succ ⟨1, by decide, by decide⟩ (MultiHypergraph.WalkIn.zero _)⟩
  · exact ⟨2, MultiHypergraph.WalkIn.succ (y := 1) ⟨1, by decide, by decide⟩
      (MultiHypergraph.WalkIn.succ ⟨0, by decide, by decide⟩ (MultiHypergraph.WalkIn.zero _))⟩
  · exact ⟨1, MultiHypergraph.WalkIn.succ ⟨1, by decide, by decide⟩ (MultiHypergraph.WalkIn.zero _)⟩
  · exact ⟨0, MultiHypergraph.WalkIn.zero _⟩

example : ¬ vShapeDir.lineDigraph.IsConnected := by
  intro hconn
  obtain ⟨n, hw⟩ := hconn 0 (Finset.mem_univ 0) 1 (Finset.mem_univ 1)
  cases hw with
  | succ hadj _ =>
      obtain ⟨e, _, _⟩ := hadj
      have hprop := (Finset.mem_filter.mp e.property).2
      have := e.val.1; have := e.val.2
      revert hprop
      generalize e.val = p
      rcases p with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> decide

/-- Simple dirhypergraph `e₀ = {0}→{1,2}`, `e₁ = {1}→{3}`, `e₂ = {3}→{0}`:
nonempty disjoint limbs, no isolated vertices, `L(H)` strongly connected (a
3-cycle), yet `H` is not strongly connected (`posDeg 2 = 0`). -/
def sinkTailDir : DirHypergraph (Fin 4) (Fin 3) where
  verts := Finset.univ
  tail
    | 0 => {0}
    | 1 => {1}
    | 2 => {3}
  head
    | 0 => {1, 2}
    | 1 => {3}
    | 2 => {0}
  tail_subset_verts := fun _ => Finset.subset_univ _
  head_subset_verts := fun _ => Finset.subset_univ _

example : sinkTailDir.IsSimple := by unfold IsSimple; decide

example : sinkTailDir.HasNonemptyLimbs :=
  ⟨fun i => by fin_cases i <;> decide, fun i => by fin_cases i <;> decide⟩

example : sinkTailDir.HasDisjointLimbs := fun i => by fin_cases i <;> decide

example : sinkTailDir.lineDigraph.IsStronglyConnected := by
  have h01 : ∃ e, (0 : Fin 3) ∈ sinkTailDir.lineDigraph.tail e ∧
      (1 : Fin 3) ∈ sinkTailDir.lineDigraph.head e :=
    ⟨⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩, by decide, by decide⟩
  have h12 : ∃ e, (1 : Fin 3) ∈ sinkTailDir.lineDigraph.tail e ∧
      (2 : Fin 3) ∈ sinkTailDir.lineDigraph.head e :=
    ⟨⟨(1, 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩, by decide, by decide⟩
  have h20 : ∃ e, (2 : Fin 3) ∈ sinkTailDir.lineDigraph.tail e ∧
      (0 : Fin 3) ∈ sinkTailDir.lineDigraph.head e :=
    ⟨⟨(2, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩, by decide, by decide⟩
  intro i _ j _
  fin_cases i <;> fin_cases j
  · exact ⟨3, by omega, DirWalkIn.succ h01 (DirWalkIn.succ h12 (DirWalkIn.succ h20 (DirWalkIn.zero _)))⟩
  · exact ⟨1, by omega, DirWalkIn.succ h01 (DirWalkIn.zero _)⟩
  · exact ⟨2, by omega, DirWalkIn.succ h01 (DirWalkIn.succ h12 (DirWalkIn.zero _))⟩
  · exact ⟨2, by omega, DirWalkIn.succ h12 (DirWalkIn.succ h20 (DirWalkIn.zero _))⟩
  · exact ⟨3, by omega, DirWalkIn.succ h12 (DirWalkIn.succ h20 (DirWalkIn.succ h01 (DirWalkIn.zero _)))⟩
  · exact ⟨1, by omega, DirWalkIn.succ h12 (DirWalkIn.zero _)⟩
  · exact ⟨1, by omega, DirWalkIn.succ h20 (DirWalkIn.zero _)⟩
  · exact ⟨2, by omega, DirWalkIn.succ h20 (DirWalkIn.succ h01 (DirWalkIn.zero _))⟩
  · exact ⟨3, by omega, DirWalkIn.succ h20 (DirWalkIn.succ h01 (DirWalkIn.succ h12 (DirWalkIn.zero _)))⟩

example : ¬ sinkTailDir.IsStronglyConnected := by
  intro hsc
  obtain ⟨n, hn, hw⟩ := hsc 2 (Finset.mem_univ 2) 0 (Finset.mem_univ 0)
  cases hw with
  | succ hstep _ =>
      obtain ⟨i, hi, _⟩ := hstep
      fin_cases i <;> exact absurd hi (by decide)

/-! ## Remark 6.1 / Fig. 6.4: degree balance is neither necessary nor sufficient -/

/-- An Eulerian dirhypergraph whose degree balance fails: hyperarcs
`e₀ = {0,1} → {2,3}` and `e₁ = {2,4} → {0,1}`. The closed hypercycle
`0 → 2 → 0` uses both hyperarcs once, while `posDeg 3 = 0 ≠ 1 = negDeg 3`
(and `posDeg 4 = 1 ≠ 0 = negDeg 4`). -/
def unbalancedEulerDir : DirHypergraph (Fin 5) (Fin 2) where
  verts := Finset.univ
  tail := fun i => if i = 0 then {0, 1} else {2, 4}
  head := fun i => if i = 0 then {2, 3} else {0, 1}
  tail_subset_verts := fun _ => Finset.subset_univ _
  head_subset_verts := fun _ => Finset.subset_univ _

theorem unbalancedEulerDir_isEulerian : unbalancedEulerDir.IsEulerian := by
  refine ⟨0, 2,
    { vertex := ![0, 2, 0]
      arcAt := ![0, 1]
      vertex_zero := by decide
      vertex_last := by decide
      mem_tail := by decide
      mem_head := by decide },
    by decide, by decide⟩

theorem unbalancedEulerDir_not_balanced :
    ∃ x ∈ unbalancedEulerDir.verts,
      unbalancedEulerDir.posDeg x ≠ unbalancedEulerDir.negDeg x := by
  refine ⟨3, by decide, by decide⟩

theorem unbalancedEulerDir_disjoint :
    unbalancedEulerDir.HasNonemptyLimbs ∧ unbalancedEulerDir.HasDisjointLimbs :=
  ⟨⟨fun i => by fin_cases i <;> decide, fun i => by fin_cases i <;> decide⟩,
   fun i => by fin_cases i <;> decide⟩

/-- A connected simple dirhypergraph satisfying `d⁺(x) = d⁻(x)` at every
vertex that is **not** Eulerian. Hyperarcs on `Fin 5`:
`e₀: {2}→{0}`, `e₁: {3}→{2,4}`, `e₂: {0,1}→{3}`, `e₃: {4}→{1}`. -/
def balancedNotEulerDir : DirHypergraph (Fin 5) (Fin 4) where
  verts := Finset.univ
  tail
    | 0 => {2}
    | 1 => {3}
    | 2 => {0, 1}
    | 3 => {4}
  head
    | 0 => {0}
    | 1 => {2, 4}
    | 2 => {3}
    | 3 => {1}
  tail_subset_verts := fun _ => Finset.subset_univ _
  head_subset_verts := fun _ => Finset.subset_univ _

theorem balancedNotEulerDir_balanced :
    ∀ x ∈ balancedNotEulerDir.verts,
      balancedNotEulerDir.posDeg x = balancedNotEulerDir.negDeg x := by
  intro x _
  fin_cases x <;> decide

theorem balancedNotEulerDir_isSimple : balancedNotEulerDir.IsSimple := by
  unfold IsSimple; decide

theorem balancedNotEulerDir_disjoint :
    balancedNotEulerDir.HasNonemptyLimbs ∧ balancedNotEulerDir.HasDisjointLimbs :=
  ⟨⟨fun i => by fin_cases i <;> decide, fun i => by fin_cases i <;> decide⟩,
   fun i => by fin_cases i <;> decide⟩

theorem balancedNotEulerDir_underlying_isConnected :
    balancedNotEulerDir.underlying.IsConnected := by
  have h02 : balancedNotEulerDir.underlying.WalkIn 1 (0 : Fin 5) 2 :=
    MultiHypergraph.WalkIn.succ ⟨0, by decide, by decide⟩ (MultiHypergraph.WalkIn.zero _)
  have h01 : balancedNotEulerDir.underlying.WalkIn 1 (0 : Fin 5) 1 :=
    MultiHypergraph.WalkIn.succ ⟨2, by decide, by decide⟩ (MultiHypergraph.WalkIn.zero _)
  have h03 : balancedNotEulerDir.underlying.WalkIn 1 (0 : Fin 5) 3 :=
    MultiHypergraph.WalkIn.succ ⟨2, by decide, by decide⟩ (MultiHypergraph.WalkIn.zero _)
  have h14 : balancedNotEulerDir.underlying.WalkIn 1 (1 : Fin 5) 4 :=
    MultiHypergraph.WalkIn.succ ⟨3, by decide, by decide⟩ (MultiHypergraph.WalkIn.zero _)
  have h04 : balancedNotEulerDir.underlying.WalkIn 2 (0 : Fin 5) 4 := h01.append h14
  have hub : ∀ x ∈ balancedNotEulerDir.underlying.verts,
      ∃ n, balancedNotEulerDir.underlying.WalkIn n x 0 := by
    intro x _
    fin_cases x
    · exact ⟨0, MultiHypergraph.WalkIn.zero _⟩
    · exact ⟨1, h01.symm⟩
    · exact ⟨1, h02.symm⟩
    · exact ⟨1, h03.symm⟩
    · exact ⟨2, h04.symm⟩
  intro x hx y hy
  obtain ⟨n, hn⟩ := hub x hx
  obtain ⟨m, hm⟩ := hub y hy
  exact ⟨n + m, hn.append hm.symm⟩

theorem balancedNotEulerDir_not_isEulerian :
    ¬ balancedNotEulerDir.IsEulerian := by
  rintro ⟨x, len, pd, hinj, hsurj⟩
  have hcard1 : Fintype.card (Fin len) ≤ Fintype.card (Fin 4) :=
    Fintype.card_le_of_injective pd.arcAt hinj
  have hcard2 : Fintype.card (Fin 4) ≤ Fintype.card (Fin len) :=
    Fintype.card_le_of_surjective pd.arcAt hsurj
  simp only [Fintype.card_fin] at hcard1 hcard2
  have hlen : len = 4 := by omega
  subst hlen
  have htrans : ∀ k : Fin 4,
      (balancedNotEulerDir.head (pd.arcAt k) ∩
        balancedNotEulerDir.tail (pd.arcAt ⟨(k.val + 1) % 4, by omega⟩)).Nonempty := by
    intro k
    fin_cases k
    · refine ⟨pd.vertex 1, Finset.mem_inter.mpr ⟨pd.mem_head 0, ?_⟩⟩
      have h := pd.mem_tail 1
      simpa using h
    · refine ⟨pd.vertex 2, Finset.mem_inter.mpr ⟨pd.mem_head 1, ?_⟩⟩
      have h := pd.mem_tail 2
      simpa using h
    · refine ⟨pd.vertex 3, Finset.mem_inter.mpr ⟨pd.mem_head 2, ?_⟩⟩
      have h := pd.mem_tail 3
      simpa using h
    · refine ⟨pd.vertex 0, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · have h := pd.mem_head 3
        have hlast : pd.vertex (3 : Fin 4).succ = pd.vertex 0 := by
          have hf : (3 : Fin 4).succ = Fin.last 4 := Fin.ext rfl
          rw [hf, pd.vertex_last, pd.vertex_zero]
        rw [hlast] at h
        exact h
      · have h := pd.mem_tail 0
        simpa using h
  have hno : ¬ ∃ f : Fin 4 → Fin 4, Function.Bijective f ∧
      ∀ k : Fin 4,
        (balancedNotEulerDir.head (f k) ∩
          balancedNotEulerDir.tail (f ⟨(k.val + 1) % 4, by omega⟩)).Nonempty := by
    decide
  exact hno ⟨pd.arcAt, ⟨hinj, hsurj⟩, htrans⟩

/-! ## §6.4.3: fixed representations `R`, `R'` need not be isomorphic (Theorem 6.3) -/

/-- Single hyperarc `0 → 1` on `Fin 2`, a `2`-uniform (`k = 1`) dirhypergraph. -/
def repCounterDir : DirHypergraph (Fin 2) (Fin 1) where
  verts := Finset.univ
  tail := fun _ => {0}
  head := fun _ => {1}
  tail_subset_verts := fun _ => Finset.subset_univ _
  head_subset_verts := fun _ => Finset.subset_univ _

theorem repCounterDir_twoK : repCounterDir.IsTwoKUniform 1 := by
  intro i
  fin_cases i
  decide

/-- One-dimensional `ℚ`-vector space, used for both limbs at each hyperarc. -/
abbrev QVec : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

def repFamily : Fin 1 → ModuleCat.{0} ℚ := fun _ => QVec

def basisOneQ : Finset QVec := {(1 : QVec)}

theorem basisOneQ_card : basisOneQ.card = 1 := by
  simp [basisOneQ]

theorem basisOneQ_independent :
    LinearIndependent ℚ (fun x : ↥basisOneQ => (x : QVec)) := by
  have : Subsingleton ↥basisOneQ := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha : (a : QVec) = 1 := Finset.mem_singleton.mp a.property
    have hb : (b : QVec) = 1 := Finset.mem_singleton.mp b.property
    exact ha.trans hb.symm
  exact LinearIndependent.of_subsingleton
    (v := fun x : ↥basisOneQ => (x : QVec))
    ⟨(1 : QVec), Finset.mem_singleton_self _⟩ (by
      intro h
      have h' : (1 : ℚ) = 0 := congrArg (fun z : QVec => (z : ℚ)) h
      norm_num at h')

def repId : AlgebraicRepresentation repCounterDir repFamily repFamily where
  basisTail := fun _ => basisOneQ
  basisHead := fun _ => basisOneQ
  basisTail_card := fun i => by
    change basisOneQ.card = (repCounterDir.tail i).card
    rw [basisOneQ_card]
    fin_cases i
    decide
  basisHead_card := fun i => by
    change basisOneQ.card = (repCounterDir.head i).card
    rw [basisOneQ_card]
    fin_cases i
    decide
  basisTail_independent := fun _ => basisOneQ_independent
  basisHead_independent := fun _ => basisOneQ_independent
  map := fun _ => LinearMap.id

def repZero : AlgebraicRepresentation repCounterDir repFamily repFamily where
  basisTail := fun _ => basisOneQ
  basisHead := fun _ => basisOneQ
  basisTail_card := fun i => by
    change basisOneQ.card = (repCounterDir.tail i).card
    rw [basisOneQ_card]
    fin_cases i
    decide
  basisHead_card := fun i => by
    change basisOneQ.card = (repCounterDir.head i).card
    rw [basisOneQ_card]
    fin_cases i
    decide
  basisTail_independent := fun _ => basisOneQ_independent
  basisHead_independent := fun _ => basisOneQ_independent
  map := fun _ => 0

/-- The fixed representations `repId` (identity map) and `repZero` (zero map)
of the same `2`-uniform dirhypergraph are **not** isomorphic: any
representation isomorphism forces the identity map and the zero map to be
conjugate, impossible by injectivity of the linear bijection `β`. This
refutes the printed proof's "without loss of generality we can choose the
bijections so that diagram 6.1 commutes" for given `R`, `R'`. -/
theorem repId_not_iso_repZero :
    ¬ Nonempty (AlgebraicRepresentationIso repId repZero) := by
  classical
  rintro ⟨iso⟩
  have hcomm := iso.commutes 0
  have hβ0 : (iso.β 0).toLinearMap (1 : QVec) = 0 := by
    have hfun : ∀ x : QVec,
        (iso.β 0).toLinearMap x = (0 : ↑(repFamily (iso.π 0))) := by
      intro x
      have h := congrArg (fun f : ↑(repFamily 0) →ₗ[ℚ] ↑(repFamily (iso.π 0)) =>
        f x) hcomm
      simp only [repId, repZero] at h
      exact h
    exact hfun 1
  have hβ1 : (iso.β 0).toLinearMap (0 : QVec) = 0 := map_zero _
  have h10 : (1 : QVec) = 0 := (iso.β 0).injective (hβ0.trans hβ1.symm)
  have h' : (1 : ℚ) = 0 := congrArg (fun z : QVec => (z : ℚ)) h10
  norm_num at h'

/-- The printed existential of Theorem 6.3 still holds for this instance (by
transporting `repId` along the identity isomorphism). -/
theorem repId_repZero_exists_isomorphic :
    ∃ (Wp : Fin 1 → ModuleCat.{0} ℚ) (Wm : Fin 1 → ModuleCat.{0} ℚ)
      (Wp' : Fin 1 → ModuleCat.{0} ℚ) (Wm' : Fin 1 → ModuleCat.{0} ℚ)
      (W : AlgebraicRepresentation repCounterDir Wp Wm)
      (W' : AlgebraicRepresentation repCounterDir Wp' Wm'),
      Nonempty (AlgebraicRepresentationIso W W') :=
  exists_isomorphic_representations repCounterDir_twoK repCounterDir_twoK
    ⟨DirIso.refl _⟩ repId repZero

end Bretto.Examples
