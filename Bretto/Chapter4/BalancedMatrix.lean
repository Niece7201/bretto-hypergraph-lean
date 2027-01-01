import Bretto.Chapter4.Basic
import Bretto.Meta.Tag

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chapter 4, §4.3 Remark 4.1: matrix and incidence-graph characterizations of balanced hypergraphs

Bretto's Remark 4.1 (p. 64) states two classical characterizations of balanced
and totally balanced hypergraphs (Berge 1989; Lehel 1985):

1. **Forbidden cycle submatrix `M_l`:** `H` is balanced (resp. totally balanced)
   iff its incidence matrix contains no `l × l` cycle matrix `M_l` (up to row
   and column permutations) for odd `l ≥ 3` (resp. any `l ≥ 3`).
2. **Chord in the incidence graph `IG(H)`:** `H` is balanced (resp. totally
   balanced) iff every cycle of length `2l` in `IG(H)` with odd `l ≥ 3` (i.e.
   `C_{4k+2}`, `k ≥ 1`) (resp. any `l ≥ 3`, i.e. `C_{2l}`) has a chord.

Both equivalences are proved here without extra hypotheses.
-/

namespace Bretto

universe u v

namespace MultiHypergraph

variable {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]

/-! ## Forbidden cycle matrix `M_l` -/

/-- The `l × l` cycle incidence matrix `M_l` of Remark 4.1 (p. 64):
row `r` has `1` in columns `r` and `(r + 1) % l`, and `0` elsewhere. -/
def cycleMatrix (l : ℕ) : Matrix (Fin l) (Fin l) ℤ :=
  fun r c => if c.val = r.val ∨ c.val = (r.val + 1) % l then 1 else 0

/-- `H` contains `M_l` as a submatrix of its canonical incidence matrix (up to
row and column permutations). -/
def HasCycleSubmatrix (H : MultiHypergraph V ι) (l : ℕ) : Prop :=
  ∃ (rows : Fin l → ↥H.verts) (cols : Fin l → ι),
    Function.Injective rows ∧ Function.Injective cols ∧
      H.incidenceMatrixIntCanon.submatrix rows cols = cycleMatrix l

private lemma cycle_mod_solutions {l : ℕ} (hl : 3 ≤ l) (c r : Fin l)
    (h : c.val = r.val ∨ c.val = (r.val + 1) % l) :
    r.val = c.val ∨ r.val = (c.val + l - 1) % l := by
  rcases h with h1 | h2
  · left; exact h1.symm
  · right
    have hr := r.isLt
    have hc := c.isLt
    by_cases hlast : r.val + 1 = l
    · have hc0 : c.val = 0 := by rw [h2, hlast, Nat.mod_self]
      rw [hc0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : l - 1 < l)]
      omega
    · have hlt : r.val + 1 < l := by omega
      have hcr : c.val = r.val + 1 := by rw [h2, Nat.mod_eq_of_lt hlt]
      rw [hcr]
      have : r.val + 1 + l - 1 = r.val + l := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

private lemma pathData_castSucc_injective {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (pd : H.PathData x x len) :
    Function.Injective (fun k : Fin len => pd.vertex k.castSucc) := by
  intro a b hab
  rcases pd.vertex_distinct a.castSucc b.castSucc hab with h | ⟨_, h⟩ | ⟨h, _⟩
  · exact Fin.ext (by simpa using congrArg Fin.val h)
  · exact absurd h (Fin.castSucc_ne_last b)
  · exact absurd h (Fin.castSucc_ne_last a)

private lemma exists_cycle_no_triple_iff_hasCycleSubmatrix
    (H : MultiHypergraph V ι) {l : ℕ} (hl : 3 ≤ l) :
    (∃ (x : V) (pd : H.PathData x x l),
      ∀ t : Fin l, (H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd).card < 3) ↔
    H.HasCycleSubmatrix l := by
  constructor
  · rintro ⟨x, pd, hlt3⟩
    have hlpos : 0 < l := by omega
    have hverts : ∀ r : Fin l, pd.vertex r.castSucc ∈ H.verts := fun r =>
      H.edge_subset_verts (pd.edgeAt r) (pd.mem_edge r).1
    let rows : Fin l → ↥H.verts := fun r => ⟨pd.vertex r.castSucc, hverts r⟩
    let cols : Fin l → ι := fun c => pd.edgeAt ⟨(c.val + l - 1) % l, Nat.mod_lt _ hlpos⟩
    have hrows_inj : Function.Injective rows := fun a b hab =>
      pathData_castSucc_injective pd (congrArg Subtype.val hab)
    have hshift_inj : Function.Injective
        (fun c : Fin l => (⟨(c.val + l - 1) % l, Nat.mod_lt _ hlpos⟩ : Fin l)) := by
      intro a b hab
      have hval : (a.val + l - 1) % l = (b.val + l - 1) % l := congrArg Fin.val hab
      apply Fin.ext
      have ha := a.isLt; have hb := b.isLt
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · omega
      · have h1 : (a.val + l - 1) % l = l - 1 := by
          rw [ha0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : l - 1 < l)]
        have h2 : (b.val + l - 1) % l = b.val - 1 := by
          have : b.val + l - 1 = (b.val - 1) + l := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (b.val + l - 1) % l = l - 1 := by
          rw [hb0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : l - 1 < l)]
        have h2 : (a.val + l - 1) % l = a.val - 1 := by
          have : a.val + l - 1 = (a.val - 1) + l := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (a.val + l - 1) % l = a.val - 1 := by
          have : a.val + l - 1 = (a.val - 1) + l := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (b.val + l - 1) % l = b.val - 1 := by
          have : b.val + l - 1 = (b.val - 1) + l := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    have hcols_inj : Function.Injective cols := pd.edge_injective.comp hshift_inj
    refine ⟨rows, cols, hrows_inj, hcols_inj, ?_⟩
    ext r c
    simp only [Matrix.submatrix_apply, incidenceMatrixIntCanon, cycleMatrix]
    let t : Fin l := ⟨(c.val + l - 1) % l, Nat.mod_lt _ hlpos⟩
    have hsucc_eq : pd.vertex t.succ = pd.vertex c.castSucc := by
      have hc := c.isLt
      by_cases hc0 : c.val = 0
      · have ht : t.val = l - 1 := by
          change (c.val + l - 1) % l = l - 1
          rw [hc0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : l - 1 < l)]
        have hts : t.succ = Fin.last l := Fin.ext (by simp [Fin.succ, Fin.last]; omega)
        have hc0' : c.castSucc = 0 := Fin.ext (by simp [hc0])
        rw [hts, hc0', pd.vertex_last, pd.vertex_zero]
      · have ht : t.val = c.val - 1 := by
          change (c.val + l - 1) % l = c.val - 1
          have : c.val + l - 1 = (c.val - 1) + l := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact congrArg pd.vertex (Fin.ext (by simp [Fin.succ, Fin.castSucc]; omega))
    have hmem_iff : (rows r).val ∈ H.edge (cols c) ↔
        c.val = r.val ∨ c.val = (r.val + 1) % l := by
      constructor
      · intro hmem
        have ht_ne_c : pd.vertex t.castSucc ≠ pd.vertex c.castSucc := by
          have htne : t ≠ c := by
            intro htc
            have htv : t.val = c.val := congrArg Fin.val htc
            change (c.val + l - 1) % l = c.val at htv
            have hc := c.isLt
            by_cases hc0 : c.val = 0
            · rw [hc0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : l - 1 < l)] at htv; omega
            · have : c.val + l - 1 = (c.val - 1) + l := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at htv; omega
          exact fun heq => htne (hrows_inj (Subtype.ext heq))
        have hmem_t : pd.vertex t.castSucc ∈ H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd := by
          refine Finset.mem_inter.mpr ⟨(pd.mem_edge t).1, ?_⟩
          exact Finset.mem_image.mpr ⟨t.castSucc,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_ne_last t⟩, rfl⟩
        have hmem_c : pd.vertex c.castSucc ∈ H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd := by
          refine Finset.mem_inter.mpr ⟨hsucc_eq ▸ (pd.mem_edge t).2, ?_⟩
          exact Finset.mem_image.mpr ⟨c.castSucc,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_ne_last c⟩, rfl⟩
        have hmem_r : pd.vertex r.castSucc ∈ H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd := by
          refine Finset.mem_inter.mpr ⟨hmem, ?_⟩
          exact Finset.mem_image.mpr ⟨r.castSucc,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_ne_last r⟩, rfl⟩
        by_contra hnot
        have hnot1 : c.val ≠ r.val := fun h => hnot (Or.inl h)
        have hnot2 : c.val ≠ (r.val + 1) % l := fun h => hnot (Or.inr h)
        have hr_ne_c : pd.vertex r.castSucc ≠ pd.vertex c.castSucc :=
          fun heq => hnot1 (congrArg Fin.val (hrows_inj (Subtype.ext heq))).symm
        have hr_ne_t : pd.vertex r.castSucc ≠ pd.vertex t.castSucc := by
          intro heq
          have hrt : r = t := hrows_inj (Subtype.ext heq)
          have hrv : r.val = (c.val + l - 1) % l := congrArg Fin.val hrt
          have hc := c.isLt
          by_cases hc0 : c.val = 0
          · have hrl : r.val = l - 1 := by
              rw [hc0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : l - 1 < l)] at hrv; exact hrv
            exact hnot2 (by rw [hc0, hrl, Nat.sub_add_cancel (by omega : 1 ≤ l), Nat.mod_self])
          · have hrc : r.val = c.val - 1 := by
              have : c.val + l - 1 = (c.val - 1) + l := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hrv; exact hrv
            exact hnot2 (by rw [hrc, Nat.sub_add_cancel (by omega : 1 ≤ c.val), Nat.mod_eq_of_lt hc])
        have hsub : ({pd.vertex t.castSucc, pd.vertex c.castSucc, pd.vertex r.castSucc} : Finset V) ⊆
            H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> assumption
        have hcard3 : ({pd.vertex t.castSucc, pd.vertex c.castSucc, pd.vertex r.castSucc} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hr_ne_c.symm]
          simp [ht_ne_c, hr_ne_t.symm]
        have hle := Finset.card_le_card hsub
        rw [hcard3] at hle
        exact absurd hle (not_le_of_gt (hlt3 t))
      · intro hor
        rcases cycle_mod_solutions hl c r hor with hrc | hrt
        · have hre : r = c := Fin.ext hrc
          rw [hre]
          change pd.vertex c.castSucc ∈ H.edge (pd.edgeAt t)
          rw [← hsucc_eq]
          exact (pd.mem_edge t).2
        · have hre : r = t := Fin.ext hrt
          rw [hre]
          exact (pd.mem_edge t).1
    by_cases hcond : c.val = r.val ∨ c.val = (r.val + 1) % l
    · rw [if_pos (hmem_iff.mpr hcond), if_pos hcond]
    · rw [if_neg (fun hm => hcond (hmem_iff.mp hm)), if_neg hcond]
  · rintro ⟨rows, cols, hrows_inj, hcols_inj, hsub⟩
    have hlpos : 0 < l := by omega
    let vertex : Fin (l + 1) → V := fun k => (rows ⟨k.val % l, Nat.mod_lt _ hlpos⟩).val
    let edgeAt : Fin l → ι := fun t => cols ⟨(t.val + 1) % l, Nat.mod_lt _ hlpos⟩
    have hentry : ∀ r c : Fin l, (rows r).val ∈ H.edge (cols c) ↔
        c.val = r.val ∨ c.val = (r.val + 1) % l := by
      intro r c
      have hrc := congrFun (congrFun hsub r) c
      simp only [Matrix.submatrix_apply, incidenceMatrixIntCanon, cycleMatrix] at hrc
      by_cases h1 : (rows r).val ∈ H.edge (cols c) <;>
        by_cases h2 : c.val = r.val ∨ c.val = (r.val + 1) % l
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · rw [if_pos h1, if_neg h2] at hrc; exact absurd hrc (by decide)
      · rw [if_neg h1, if_pos h2] at hrc; exact absurd hrc (by decide)
      · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    let pd : H.PathData (rows ⟨0, hlpos⟩).val (rows ⟨0, hlpos⟩).val l :=
      { vertex := vertex
        edgeAt := edgeAt
        vertex_zero := by simp [vertex]
        vertex_last := by simp [vertex]
        mem_edge := fun t => by
          constructor
          · change (rows ⟨t.val % l, _⟩).val ∈ H.edge (cols ⟨(t.val + 1) % l, _⟩)
            rw [hentry]
            right
            simp [Nat.mod_eq_of_lt t.isLt]
          · change (rows ⟨(t.val + 1) % l, _⟩).val ∈ H.edge (cols ⟨(t.val + 1) % l, _⟩)
            rw [hentry]
            left
            rfl
        vertex_distinct := fun i j heq => by
          have hfin := hrows_inj (Subtype.ext heq)
          have hmod : i.val % l = j.val % l := congrArg Fin.val hfin
          have hi := i.isLt; have hj := j.isLt
          by_cases hil : i.val = l <;> by_cases hjl : j.val = l
          · left; exact Fin.ext (by omega)
          · rw [hil, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
            right; right
            exact ⟨Fin.ext hil, Fin.ext hmod.symm⟩
          · rw [hjl, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
            right; left
            exact ⟨Fin.ext hmod, Fin.ext hjl⟩
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
            left; exact Fin.ext hmod
        edge_injective := fun a b hab => by
          have hfin := hcols_inj hab
          have hval : (a.val + 1) % l = (b.val + 1) % l := congrArg Fin.val hfin
          apply Fin.ext
          have ha := a.isLt; have hb := b.isLt
          by_cases ha1 : a.val + 1 = l <;> by_cases hb1 : b.val + 1 = l
          · omega
          · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
          · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega }
    refine ⟨(rows ⟨0, hlpos⟩).val, pd, ?_⟩
    intro t
    let c : Fin l := ⟨(t.val + 1) % l, Nat.mod_lt _ hlpos⟩
    have hsub2 : H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd ⊆
        {(rows c).val, (rows ⟨(c.val + l - 1) % l, Nat.mod_lt _ hlpos⟩).val} := by
      intro v hv
      obtain ⟨hve, hvcyc⟩ := Finset.mem_inter.mp hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hvcyc
      let r : Fin l := ⟨k.val % l, Nat.mod_lt _ hlpos⟩
      have hmem : (rows r).val ∈ H.edge (cols c) := hve
      have hsol := cycle_mod_solutions hl c r ((hentry r c).mp hmem)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hsol with h1 | h2
      · left; exact congrArg (fun x => (rows x).val) (Fin.ext h1)
      · right; exact congrArg (fun x => (rows x).val) (Fin.ext h2)
    have hle := Finset.card_le_card hsub2
    have hle2 : ({(rows c).val,
        (rows ⟨(c.val + l - 1) % l, Nat.mod_lt _ hlpos⟩).val} : Finset V).card ≤ 2 :=
      Finset.card_le_two
    omega

/-- Remark 4.1 (§4.3, p. 64), matrix characterization of balanced hypergraphs:
`H` is balanced iff its incidence matrix contains no odd cycle matrix `M_l`
(`l ≥ 3` odd) as a submatrix up to row and column permutations. -/
@[bretto "B4.1-remark-balanced-matrix" (page := 64) (status := proved) (fidelity := faithful)
  (note := "Remark 4.1 forbidden cycle-matrix M_l characterization for balanced hypergraphs")]
theorem isBalanced_iff_forall_odd_not_hasCycleSubmatrix (H : MultiHypergraph V ι) :
    H.IsBalanced ↔ ∀ l, Odd l → 3 ≤ l → ¬ H.HasCycleSubmatrix l := by
  constructor
  · intro hbal l hodd hl hsub
    obtain ⟨x, pd, hlt3⟩ := (exists_cycle_no_triple_iff_hasCycleSubmatrix H hl).mpr hsub
    obtain ⟨t, ht⟩ := hbal pd hodd hl
    exact absurd ht (not_le_of_gt (hlt3 t))
  · intro hno x l pd hodd hl
    by_contra hnot
    have hlt : ∀ t : Fin l, (H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd).card < 3 := by
      intro t
      by_contra hge
      exact hnot ⟨t, Nat.le_of_not_lt hge⟩
    exact hno l hodd hl ((exists_cycle_no_triple_iff_hasCycleSubmatrix H hl).mp ⟨x, pd, hlt⟩)

/-- Remark 4.1 (§4.3, p. 64), matrix characterization of totally balanced
hypergraphs: `H` is totally balanced iff its incidence matrix contains no
cycle matrix `M_l` (`l ≥ 3`) as a submatrix up to row and column permutations. -/
@[bretto "B4.1-remark-totally-balanced-matrix" (page := 64) (status := proved) (fidelity := faithful)
  (note := "Remark 4.1 forbidden cycle-matrix M_l characterization for totally balanced hypergraphs")]
theorem isTotallyBalanced_iff_forall_not_hasCycleSubmatrix (H : MultiHypergraph V ι) :
    H.IsTotallyBalanced ↔ ∀ l, 3 ≤ l → ¬ H.HasCycleSubmatrix l := by
  constructor
  · intro hbal l hl hsub
    obtain ⟨x, pd, hlt3⟩ := (exists_cycle_no_triple_iff_hasCycleSubmatrix H hl).mpr hsub
    obtain ⟨t, ht⟩ := hbal pd hl
    exact absurd ht (not_le_of_gt (hlt3 t))
  · intro hno x l pd hl
    by_contra hnot
    have hlt : ∀ t : Fin l, (H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd).card < 3 := by
      intro t
      by_contra hge
      exact hnot ⟨t, Nat.le_of_not_lt hge⟩
    exact hno l hl ((exists_cycle_no_triple_iff_hasCycleSubmatrix H hl).mp ⟨x, pd, hlt⟩)

/-! ## Chord characterization in the incidence graph `IG(H)` -/

/-- A cycle `pd` of length `m` in `H.incidenceGraph` has a chord: two
nonconsecutive cycle vertices are adjacent in `H.incidenceGraph`. -/
def HasIncidenceCycleChord [DecidableEq ι] (H : MultiHypergraph V ι)
    {w : V ⊕ ι} {m : ℕ} (pd : H.incidenceGraph.PathData w w m) : Prop :=
  ∃ a b : Fin m, a ≠ b ∧ (a.val + 1) % m ≠ b.val ∧ (b.val + 1) % m ≠ a.val ∧
    H.incidenceGraph.Adjacent (pd.vertex a.castSucc) (pd.vertex b.castSucc)

private lemma incidenceGraph_adjacent_ne_iff [DecidableEq ι] (H : MultiHypergraph V ι)
    {u v : V ⊕ ι} (hne : u ≠ v) :
    H.incidenceGraph.Adjacent u v ↔
      (∃ x i, (u = Sum.inl x ∧ v = Sum.inr i ∨ u = Sum.inr i ∧ v = Sum.inl x) ∧
        x ∈ H.edge i) := by
  constructor
  · rintro ⟨q, hu, hv⟩
    change u ∈ ({Sum.inl q.2.val, Sum.inr q.1} : Finset (V ⊕ ι)) at hu
    change v ∈ ({Sum.inl q.2.val, Sum.inr q.1} : Finset (V ⊕ ι)) at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨q.2.val, q.1, Or.inl ⟨rfl, rfl⟩, q.2.property⟩
    · exact ⟨q.2.val, q.1, Or.inr ⟨rfl, rfl⟩, q.2.property⟩
    · exact absurd rfl hne
  · rintro ⟨x, i, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hmem⟩
    · exact ⟨⟨i, ⟨x, hmem⟩⟩, by simp [incidenceGraph], by simp [incidenceGraph]⟩
    · exact ⟨⟨i, ⟨x, hmem⟩⟩, by simp [incidenceGraph], by simp [incidenceGraph]⟩

private lemma exists_chordless_incidence_cycle_iff_hasCycleSubmatrix [DecidableEq ι]
    (H : MultiHypergraph V ι) {l : ℕ} (hl : 3 ≤ l) :
    (∃ (w : V ⊕ ι) (pd : H.incidenceGraph.PathData w w (2 * l)),
      ¬ H.HasIncidenceCycleChord pd) ↔
    H.HasCycleSubmatrix l := by
  have hlpos : 0 < l := by omega
  have h2lpos : 0 < 2 * l := by omega
  constructor
  · rintro ⟨w, pd, hnochord⟩
    have hpd_inj : Function.Injective (fun k : Fin (2 * l) => pd.vertex k.castSucc) :=
      pathData_castSucc_injective pd
    have hstep_ne : ∀ k : Fin (2 * l), pd.vertex k.castSucc ≠ pd.vertex k.succ := by
      intro k heq
      rcases pd.vertex_distinct k.castSucc k.succ heq with h | ⟨h0, hlast⟩ | ⟨hlast, _⟩
      · have := congrArg Fin.val h; simp at this
      · have h1 := congrArg Fin.val h0
        have h2 := congrArg Fin.val hlast
        simp [Fin.last] at h1 h2; omega
      · exact absurd hlast (Fin.castSucc_ne_last k)
    have hstep_adj : ∀ k : Fin (2 * l),
        ∃ x i, (pd.vertex k.castSucc = Sum.inl x ∧ pd.vertex k.succ = Sum.inr i ∨
                pd.vertex k.castSucc = Sum.inr i ∧ pd.vertex k.succ = Sum.inl x) ∧
          x ∈ H.edge i := fun k =>
      (incidenceGraph_adjacent_ne_iff H (hstep_ne k)).mp
        ⟨pd.edgeAt k, (pd.mem_edge k).1, (pd.mem_edge k).2⟩
    have hstep_flip : ∀ k : Fin (2 * l),
        (pd.vertex k.succ).isLeft = !(pd.vertex k.castSucc).isLeft := by
      intro k
      obtain ⟨x, i, (⟨h1, h2⟩ | ⟨h1, h2⟩), -⟩ := hstep_adj k
      · rw [h1, h2]; rfl
      · rw [h1, h2]; rfl
    have hparity : ∀ k : Fin (2 * l + 1),
        (pd.vertex k).isLeft = if k.val % 2 = 0 then w.isLeft else !w.isLeft := by
      intro ⟨n, hn⟩
      induction n with
      | zero =>
          have h0 : (⟨0, hn⟩ : Fin (2 * l + 1)) = 0 := Fin.ext rfl
          rw [h0, pd.vertex_zero]; simp
      | succ n ih =>
          have hlt : n < 2 * l := by omega
          have hstep := hstep_flip ⟨n, hlt⟩
          have hprev := ih (by omega)
          have hsucc_eq : (⟨n, hlt⟩ : Fin (2 * l)).succ = ⟨n + 1, hn⟩ := Fin.ext rfl
          have hcast_eq : (⟨n, hlt⟩ : Fin (2 * l)).castSucc = ⟨n, by omega⟩ := Fin.ext rfl
          change (pd.vertex ⟨n + 1, hn⟩).isLeft =
            if (n + 1) % 2 = 0 then w.isLeft else !w.isLeft
          rw [← hsucc_eq, hstep, hcast_eq, hprev]
          by_cases hev : n % 2 = 0
          · have hodd : (n + 1) % 2 ≠ 0 := by omega
            simp [hev, hodd]
          · have hev' : (n + 1) % 2 = 0 := by omega
            simp [hev, hev']
    let idxV : Fin l → Fin (2 * l) := fun r =>
      if w.isLeft then ⟨2 * r.val, by omega⟩ else ⟨2 * r.val + 1, by omega⟩
    let idxE : Fin l → Fin (2 * l) := fun c =>
      if w.isLeft then ⟨(2 * c.val + 2 * l - 1) % (2 * l), Nat.mod_lt _ h2lpos⟩
      else ⟨2 * c.val, by omega⟩
    have hidxV_left : ∀ r : Fin l, (pd.vertex (idxV r).castSucc).isLeft = true := by
      intro r
      rw [hparity]
      by_cases hw : w.isLeft = true
      · have hval : ((idxV r).castSucc : Fin (2 * l + 1)).val = 2 * r.val := by
          simp [idxV, hw]
        rw [hval, hw]; simp
      · have hwf : w.isLeft = false := Bool.eq_false_iff.mpr hw
        have hval : ((idxV r).castSucc : Fin (2 * l + 1)).val = 2 * r.val + 1 := by
          simp [idxV, hwf]
        rw [hval, hwf]
        have hodd : (2 * r.val + 1) % 2 ≠ 0 := by omega
        simp [if_neg hodd]
    have hidxE_right : ∀ c : Fin l, (pd.vertex (idxE c).castSucc).isLeft = false := by
      intro c
      rw [hparity]
      by_cases hw : w.isLeft = true
      · have hval : ((idxE c).castSucc : Fin (2 * l + 1)).val =
            (2 * c.val + 2 * l - 1) % (2 * l) := by
          simp [idxE, hw]
        rw [hval, hw]
        have hodd : (2 * c.val + 2 * l - 1) % (2 * l) % 2 ≠ 0 := by
          have hc := c.isLt
          by_cases hc0 : c.val = 0
          · have h1 : (2 * c.val + 2 * l - 1) % (2 * l) = 2 * l - 1 := by
              rw [hc0, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 2 * l - 1 < 2 * l)]
            rw [h1]; omega
          · have hmod : (2 * c.val + 2 * l - 1) % (2 * l) = 2 * c.val - 1 := by
              have h1 : 2 * c.val + 2 * l - 1 = (2 * c.val - 1) + 2 * l := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]; omega
        rw [if_neg hodd]; rfl
      · have hwf : w.isLeft = false := Bool.eq_false_iff.mpr hw
        have hval : ((idxE c).castSucc : Fin (2 * l + 1)).val = 2 * c.val := by
          simp [idxE, hwf]
        rw [hval, hwf]; simp
    have hV_ex : ∀ r : Fin l, ∃ x : V, pd.vertex (idxV r).castSucc = Sum.inl x := fun r => by
      cases hv : pd.vertex (idxV r).castSucc with
      | inl x => exact ⟨x, rfl⟩
      | inr i =>
          have := hidxV_left r
          rw [hv] at this; simp at this
    have hE_ex : ∀ c : Fin l, ∃ i : ι, pd.vertex (idxE c).castSucc = Sum.inr i := fun c => by
      cases he : pd.vertex (idxE c).castSucc with
      | inr i => exact ⟨i, rfl⟩
      | inl x =>
          have := hidxE_right c
          rw [he] at this; simp at this
    choose vFun hvFun using hV_ex
    choose eFun heFun using hE_ex
    have hidxV_inj : Function.Injective idxV := by
      intro a b hab
      apply Fin.ext
      have hval := congrArg Fin.val hab
      by_cases hw : w.isLeft = true
      · simp [idxV, hw] at hval; omega
      · have hwf : w.isLeft = false := Bool.eq_false_iff.mpr hw
        simp [idxV, hwf] at hval; omega
    have hidxE_inj : Function.Injective idxE := by
      intro a b hab
      apply Fin.ext
      have hval := congrArg Fin.val hab
      by_cases hw : w.isLeft = true
      · simp [idxE, hw] at hval
        have ha := a.isLt; have hb := b.isLt
        by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
        · omega
        · rw [ha0] at hval
          have h1 : (2 * 0 + 2 * l - 1) % (2 * l) = 2 * l - 1 := by
            simp [Nat.mod_eq_of_lt (by omega : 2 * l - 1 < 2 * l)]
          have h2 : (2 * b.val + 2 * l - 1) % (2 * l) = 2 * b.val - 1 := by
            have : 2 * b.val + 2 * l - 1 = (2 * b.val - 1) + 2 * l := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [hb0] at hval
          have h1 : (2 * 0 + 2 * l - 1) % (2 * l) = 2 * l - 1 := by
            simp [Nat.mod_eq_of_lt (by omega : 2 * l - 1 < 2 * l)]
          have h2 : (2 * a.val + 2 * l - 1) % (2 * l) = 2 * a.val - 1 := by
            have : 2 * a.val + 2 * l - 1 = (2 * a.val - 1) + 2 * l := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have h1 : (2 * a.val + 2 * l - 1) % (2 * l) = 2 * a.val - 1 := by
            have : 2 * a.val + 2 * l - 1 = (2 * a.val - 1) + 2 * l := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (2 * b.val + 2 * l - 1) % (2 * l) = 2 * b.val - 1 := by
            have : 2 * b.val + 2 * l - 1 = (2 * b.val - 1) + 2 * l := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      · have hwf : w.isLeft = false := Bool.eq_false_iff.mpr hw
        simp [idxE, hwf] at hval; omega
    have hv_inj : Function.Injective vFun := by
      intro a b hab
      apply hidxV_inj
      apply hpd_inj
      change pd.vertex (idxV a).castSucc = pd.vertex (idxV b).castSucc
      rw [hvFun a, hvFun b, hab]
    have he_inj : Function.Injective eFun := by
      intro a b hab
      apply hidxE_inj
      apply hpd_inj
      change pd.vertex (idxE a).castSucc = pd.vertex (idxE b).castSucc
      rw [heFun a, heFun b, hab]
    have hconsec_iff : ∀ r c : Fin l,
        ((idxV r).val + 1) % (2 * l) = (idxE c).val ∨
        ((idxE c).val + 1) % (2 * l) = (idxV r).val ↔
        c.val = r.val ∨ c.val = (r.val + 1) % l := by
      intro r c
      have hr := r.isLt; have hc := c.isLt
      by_cases hw : w.isLeft = true
      · have hVval : (idxV r).val = 2 * r.val := by simp [idxV, hw]
        have hEval : (idxE c).val = if c.val = 0 then 2 * l - 1 else 2 * c.val - 1 := by
          have h0 : (idxE c).val = (2 * c.val + 2 * l - 1) % (2 * l) := by simp [idxE, hw]
          rw [h0]
          by_cases hc0 : c.val = 0
          · rw [hc0, if_pos rfl]; simp [Nat.mod_eq_of_lt (by omega : 2 * l - 1 < 2 * l)]
          · rw [if_neg hc0]
            have : 2 * c.val + 2 * l - 1 = (2 * c.val - 1) + 2 * l := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hVval, hEval]
        constructor
        · rintro (h1 | h2)
          · right
            rw [Nat.mod_eq_of_lt (by omega)] at h1
            by_cases hc0 : c.val = 0
            · rw [if_pos hc0] at h1
              have hrl : r.val + 1 = l := by omega
              rw [hc0, hrl, Nat.mod_self]
            · rw [if_neg hc0] at h1
              have hlt : r.val + 1 < l := by omega
              rw [Nat.mod_eq_of_lt hlt]; omega
          · left
            by_cases hc0 : c.val = 0
            · rw [if_pos hc0] at h2
              have : 2 * l - 1 + 1 = 2 * l := by omega
              rw [this, Nat.mod_self] at h2; omega
            · rw [if_neg hc0] at h2
              rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
        · rintro (h1 | h2)
          · right
            by_cases hc0 : c.val = 0
            · rw [if_pos hc0]
              have : 2 * l - 1 + 1 = 2 * l := by omega
              rw [this, Nat.mod_self]; omega
            · rw [if_neg hc0, Nat.mod_eq_of_lt (by omega)]; omega
          · left
            rw [Nat.mod_eq_of_lt (by omega)]
            by_cases hc0 : c.val = 0
            · rw [if_pos hc0]
              rw [hc0] at h2
              by_cases hrl : r.val + 1 = l
              · omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
            · rw [if_neg hc0]
              by_cases hrl : r.val + 1 = l
              · rw [hrl, Nat.mod_self] at h2; exact absurd h2 hc0
              · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
      · have hwf : w.isLeft = false := Bool.eq_false_iff.mpr hw
        have hVval : (idxV r).val = 2 * r.val + 1 := by simp [idxV, hwf]
        have hEval : (idxE c).val = 2 * c.val := by simp [idxE, hwf]
        rw [hVval, hEval]
        constructor
        · rintro (h1 | h2)
          · right
            by_cases hrl : r.val + 1 = l
            · have : 2 * r.val + 1 + 1 = 2 * l := by omega
              rw [this, Nat.mod_self] at h1
              rw [hrl, Nat.mod_self]; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h1
              rw [Nat.mod_eq_of_lt (by omega)]; omega
          · left
            rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
        · rintro (h1 | h2)
          · right; rw [h1, Nat.mod_eq_of_lt (by omega)]
          · left
            by_cases hrl : r.val + 1 = l
            · rw [hrl, Nat.mod_self] at h2
              have : 2 * r.val + 1 + 1 = 2 * l := by omega
              rw [this, Nat.mod_self, h2]
            · rw [Nat.mod_eq_of_lt (by omega)] at h2
              rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hcycle_adj : ∀ k : Fin (2 * l),
        H.incidenceGraph.Adjacent (pd.vertex k.castSucc)
          (pd.vertex (⟨(k.val + 1) % (2 * l), Nat.mod_lt _ h2lpos⟩ : Fin (2 * l)).castSucc) := by
      intro k
      have hk := k.isLt
      by_cases hlast : k.val + 1 = 2 * l
      · have hmod : (k.val + 1) % (2 * l) = 0 := by rw [hlast, Nat.mod_self]
        have h0 : (⟨(k.val + 1) % (2 * l), Nat.mod_lt _ h2lpos⟩ : Fin (2 * l)).castSucc = 0 :=
          Fin.ext (by simp [hmod])
        have hks : k.succ = Fin.last (2 * l) := Fin.ext (by simp [Fin.succ, Fin.last]; omega)
        have hv0 : pd.vertex (⟨(k.val + 1) % (2 * l), Nat.mod_lt _ h2lpos⟩ : Fin (2 * l)).castSucc =
            pd.vertex k.succ := by
          rw [h0, hks, pd.vertex_zero, pd.vertex_last]
        rw [hv0]
        exact ⟨pd.edgeAt k, (pd.mem_edge k).1, (pd.mem_edge k).2⟩
      · have heq : (⟨(k.val + 1) % (2 * l), Nat.mod_lt _ h2lpos⟩ : Fin (2 * l)).castSucc = k.succ :=
          Fin.ext (by simp [Fin.succ, Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * l)])
        rw [heq]
        exact ⟨pd.edgeAt k, (pd.mem_edge k).1, (pd.mem_edge k).2⟩
    have hv_mem_verts : ∀ r : Fin l, vFun r ∈ H.verts := by
      intro r
      have hc := (hconsec_iff r r).mpr (Or.inl rfl)
      have hadj : H.incidenceGraph.Adjacent (Sum.inl (vFun r)) (Sum.inr (eFun r)) := by
        rw [← hvFun r, ← heFun r]
        rcases hc with h1 | h2
        · have heq : idxE r = ⟨((idxV r).val + 1) % (2 * l), Nat.mod_lt _ h2lpos⟩ := Fin.ext h1.symm
          rw [heq]; exact hcycle_adj (idxV r)
        · have heq : idxV r = ⟨((idxE r).val + 1) % (2 * l), Nat.mod_lt _ h2lpos⟩ := Fin.ext h2.symm
          rw [heq]
          obtain ⟨q, hq1, hq2⟩ := hcycle_adj (idxE r)
          exact ⟨q, hq2, hq1⟩
      obtain ⟨x, j, (⟨h1, h2⟩ | ⟨h1, h2⟩), hmem⟩ :=
        (incidenceGraph_adjacent_ne_iff H (by simp)).mp hadj
      · cases h1; cases h2; exact H.edge_subset_verts _ hmem
      · cases h1
    let rows : Fin l → ↥H.verts := fun r => ⟨vFun r, hv_mem_verts r⟩
    refine ⟨rows, eFun, fun a b h => hv_inj (congrArg Subtype.val h), he_inj, ?_⟩
    ext r c
    simp only [Matrix.submatrix_apply, incidenceMatrixIntCanon, cycleMatrix]
    have hmem_iff : (rows r).val ∈ H.edge (eFun c) ↔
        c.val = r.val ∨ c.val = (r.val + 1) % l := by
      constructor
      · intro hmem
        have hadj : H.incidenceGraph.Adjacent (pd.vertex (idxV r).castSucc)
            (pd.vertex (idxE c).castSucc) := by
          rw [hvFun r, heFun c]
          exact (incidenceGraph_adjacent_ne_iff H (by simp)).mpr
            ⟨vFun r, eFun c, Or.inl ⟨rfl, rfl⟩, hmem⟩
        have hne : idxV r ≠ idxE c := by
          intro h
          have h1 := hidxV_left r
          have h2 := hidxE_right c
          rw [h] at h1; rw [h1] at h2; exact absurd h2 (by decide)
        by_contra hnot
        have hnc := (mt (hconsec_iff r c).mp) hnot
        have hnc1 : ((idxV r).val + 1) % (2 * l) ≠ (idxE c).val := fun h => hnc (Or.inl h)
        have hnc2 : ((idxE c).val + 1) % (2 * l) ≠ (idxV r).val := fun h => hnc (Or.inr h)
        exact hnochord ⟨idxV r, idxE c, hne, hnc1, hnc2, hadj⟩
      · intro hor
        have hc := (hconsec_iff r c).mpr hor
        have hadj : H.incidenceGraph.Adjacent (Sum.inl (vFun r)) (Sum.inr (eFun c)) := by
          rw [← hvFun r, ← heFun c]
          rcases hc with h1 | h2
          · have heq : idxE c = ⟨((idxV r).val + 1) % (2 * l), Nat.mod_lt _ h2lpos⟩ := Fin.ext h1.symm
            rw [heq]; exact hcycle_adj (idxV r)
          · have heq : idxV r = ⟨((idxE c).val + 1) % (2 * l), Nat.mod_lt _ h2lpos⟩ := Fin.ext h2.symm
            rw [heq]
            obtain ⟨q, hq1, hq2⟩ := hcycle_adj (idxE c)
            exact ⟨q, hq2, hq1⟩
        obtain ⟨x, j, (⟨h1, h2⟩ | ⟨h1, h2⟩), hmem⟩ :=
          (incidenceGraph_adjacent_ne_iff H (by simp)).mp hadj
        · cases h1; cases h2; exact hmem
        · cases h1
    by_cases hcond : c.val = r.val ∨ c.val = (r.val + 1) % l
    · rw [if_pos (hmem_iff.mpr hcond), if_pos hcond]
    · rw [if_neg (fun hm => hcond (hmem_iff.mp hm)), if_neg hcond]
  · rintro ⟨rows, cols, hrows_inj, hcols_inj, hsub⟩
    have hentry : ∀ r c : Fin l, (rows r).val ∈ H.edge (cols c) ↔
        c.val = r.val ∨ c.val = (r.val + 1) % l := by
      intro r c
      have hrc := congrFun (congrFun hsub r) c
      simp only [Matrix.submatrix_apply, incidenceMatrixIntCanon, cycleMatrix] at hrc
      by_cases h1 : (rows r).val ∈ H.edge (cols c) <;>
        by_cases h2 : c.val = r.val ∨ c.val = (r.val + 1) % l
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · rw [if_pos h1, if_neg h2] at hrc; exact absurd hrc (by decide)
      · rw [if_neg h1, if_pos h2] at hrc; exact absurd hrc (by decide)
      · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    let vertex : Fin (2 * l + 1) → V ⊕ ι := fun k =>
      if k.val % 2 = 0 then
        Sum.inl (rows ⟨(k.val / 2) % l, Nat.mod_lt _ hlpos⟩).val
      else
        Sum.inr (cols ⟨((k.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩)
    let edgeAt : Fin (2 * l) → Σ i : ι, ↥(H.edge i) := fun k =>
      if h : k.val % 2 = 0 then
        ⟨cols ⟨((k.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩,
         ⟨(rows ⟨(k.val / 2) % l, Nat.mod_lt _ hlpos⟩).val,
          (hentry _ _).mpr (Or.inr (by simp [Nat.mod_eq_of_lt (by omega : k.val / 2 < l)]))⟩⟩
      else
        ⟨cols ⟨((k.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩,
         ⟨(rows ⟨((k.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩).val,
          (hentry _ _).mpr (Or.inl rfl)⟩⟩
    let w0 : V ⊕ ι := Sum.inl (rows ⟨0, hlpos⟩).val
    let pd : H.incidenceGraph.PathData w0 w0 (2 * l) :=
      { vertex := vertex
        edgeAt := edgeAt
        vertex_zero := by simp [vertex, w0]
        vertex_last := by simp [vertex, w0]
        mem_edge := fun k => by
          have hk := k.isLt
          by_cases hev : k.val % 2 = 0
          · have hodd : (k.val + 1) % 2 ≠ 0 := by omega
            have hdiv : (k.val + 1) / 2 = k.val / 2 := by omega
            have hv1 : vertex k.castSucc =
                Sum.inl (rows ⟨(k.val / 2) % l, Nat.mod_lt _ hlpos⟩).val := by
              simp [vertex, hev]
            have hv2 : vertex k.succ =
                Sum.inr (cols ⟨((k.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩) := by
              simp [vertex, hodd, hdiv]
            have he : edgeAt k =
                ⟨cols ⟨((k.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩,
                 ⟨(rows ⟨(k.val / 2) % l, Nat.mod_lt _ hlpos⟩).val,
                  (hentry _ _).mpr (Or.inr (by simp [Nat.mod_eq_of_lt (by omega : k.val / 2 < l)]))⟩⟩ := by
              simp [edgeAt, hev]
            rw [hv1, hv2, he]
            simp [incidenceGraph]
          · have hev' : (k.val + 1) % 2 = 0 := by omega
            have hdiv : (k.val + 1) / 2 = k.val / 2 + 1 := by omega
            have hv1 : vertex k.castSucc =
                Sum.inr (cols ⟨((k.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩) := by
              simp [vertex, hev]
            have hv2 : vertex k.succ =
                Sum.inl (rows ⟨((k.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩).val := by
              simp [vertex, hev', hdiv]
            have he : edgeAt k =
                ⟨cols ⟨((k.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩,
                 ⟨(rows ⟨((k.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩).val,
                  (hentry _ _).mpr (Or.inl rfl)⟩⟩ := by
              simp [edgeAt, hev]
            rw [hv1, hv2, he]
            simp [incidenceGraph]
        vertex_distinct := fun a b heq => by
          have ha := a.isLt; have hb := b.isLt
          by_cases hae : a.val % 2 = 0 <;> by_cases hbe : b.val % 2 = 0
          · have ha' : vertex a = Sum.inl (rows ⟨(a.val / 2) % l, Nat.mod_lt _ hlpos⟩).val := by
              simp [vertex, hae]
            have hb' : vertex b = Sum.inl (rows ⟨(b.val / 2) % l, Nat.mod_lt _ hlpos⟩).val := by
              simp [vertex, hbe]
            rw [ha', hb'] at heq
            have hfin := hrows_inj (Subtype.ext (Sum.inl.inj heq))
            have hval : (a.val / 2) % l = (b.val / 2) % l := congrArg Fin.val hfin
            by_cases hal : a.val = 2 * l <;> by_cases hbl : b.val = 2 * l
            · left; exact Fin.ext (by omega)
            · rw [hal] at hval
              have h1 : (2 * l / 2) % l = 0 := by simp
              rw [h1, Nat.mod_eq_of_lt (by omega : b.val / 2 < l)] at hval
              right; right
              exact ⟨Fin.ext hal, Fin.ext (show b.val = 0 by omega)⟩
            · rw [hbl] at hval
              have h1 : (2 * l / 2) % l = 0 := by simp
              rw [h1, Nat.mod_eq_of_lt (by omega : a.val / 2 < l)] at hval
              right; left
              exact ⟨Fin.ext (show a.val = 0 by omega), Fin.ext hbl⟩
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
              left; exact Fin.ext (by omega)
          · have ha' : vertex a = Sum.inl (rows ⟨(a.val / 2) % l, Nat.mod_lt _ hlpos⟩).val := by
              simp [vertex, hae]
            have hb' : vertex b = Sum.inr (cols ⟨((b.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩) := by
              simp [vertex, hbe]
            rw [ha', hb'] at heq; exact absurd heq (by simp)
          · have ha' : vertex a = Sum.inr (cols ⟨((a.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩) := by
              simp [vertex, hae]
            have hb' : vertex b = Sum.inl (rows ⟨(b.val / 2) % l, Nat.mod_lt _ hlpos⟩).val := by
              simp [vertex, hbe]
            rw [ha', hb'] at heq; exact absurd heq (by simp)
          · have ha' : vertex a = Sum.inr (cols ⟨((a.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩) := by
              simp [vertex, hae]
            have hb' : vertex b = Sum.inr (cols ⟨((b.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩) := by
              simp [vertex, hbe]
            rw [ha', hb'] at heq
            have hfin := hcols_inj (Sum.inr.inj heq)
            have hval : (a.val / 2 + 1) % l = (b.val / 2 + 1) % l := congrArg Fin.val hfin
            have ha'lt : a.val / 2 < l := by omega
            have hb'lt : b.val / 2 < l := by omega
            left; apply Fin.ext
            by_cases ha1 : a.val / 2 + 1 = l <;> by_cases hb1 : b.val / 2 + 1 = l
            · omega
            · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
            · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
        edge_injective := fun a b hab => by
          have ha := a.isLt; have hb := b.isLt
          have hfst : (edgeAt a).1 = (edgeAt b).1 := congrArg Sigma.fst hab
          have hsnd : (edgeAt a).2.val = (edgeAt b).2.val :=
            congrArg (fun q => q.2.val) hab
          have hfst_eq : cols ⟨((a.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩ =
              cols ⟨((b.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩ := by
            by_cases hae : a.val % 2 = 0 <;> by_cases hbe : b.val % 2 = 0 <;>
              simpa [edgeAt, hae, hbe] using hfst
          have hcol : (a.val / 2 + 1) % l = (b.val / 2 + 1) % l :=
            congrArg Fin.val (hcols_inj hfst_eq)
          have hdiv_eq : a.val / 2 = b.val / 2 := by
            by_cases ha1 : a.val / 2 + 1 = l <;> by_cases hb1 : b.val / 2 + 1 = l
            · omega
            · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hcol; omega
            · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hcol; omega
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcol; omega
          by_cases hae : a.val % 2 = 0 <;> by_cases hbe : b.val % 2 = 0
          · exact Fin.ext (by omega)
          · have hae' : (edgeAt a).2.val = (rows ⟨(a.val / 2) % l, Nat.mod_lt _ hlpos⟩).val := by
              unfold edgeAt; rw [dif_pos hae]
            have hbe' : (edgeAt b).2.val = (rows ⟨((b.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩).val := by
              unfold edgeAt; rw [dif_neg hbe]
            have hsnd' : (rows ⟨(a.val / 2) % l, Nat.mod_lt _ hlpos⟩).val =
                (rows ⟨((b.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩).val :=
              hae'.symm.trans (hsnd.trans hbe')
            have hr : (a.val / 2) % l = (b.val / 2 + 1) % l :=
              congrArg Fin.val (hrows_inj (Subtype.ext hsnd'))
            rw [← hdiv_eq, Nat.mod_eq_of_lt (by omega : a.val / 2 < l)] at hr
            by_cases ha1 : a.val / 2 + 1 = l
            · rw [ha1, Nat.mod_self] at hr; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hr; omega
          · have hae' : (edgeAt a).2.val = (rows ⟨((a.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩).val := by
              unfold edgeAt; rw [dif_neg hae]
            have hbe' : (edgeAt b).2.val = (rows ⟨(b.val / 2) % l, Nat.mod_lt _ hlpos⟩).val := by
              unfold edgeAt; rw [dif_pos hbe]
            have hsnd' : (rows ⟨((a.val / 2) + 1) % l, Nat.mod_lt _ hlpos⟩).val =
                (rows ⟨(b.val / 2) % l, Nat.mod_lt _ hlpos⟩).val :=
              hae'.symm.trans (hsnd.trans hbe')
            have hr : (a.val / 2 + 1) % l = (b.val / 2) % l :=
              congrArg Fin.val (hrows_inj (Subtype.ext hsnd'))
            rw [hdiv_eq, Nat.mod_eq_of_lt (by omega : b.val / 2 < l)] at hr
            by_cases hb1 : b.val / 2 + 1 = l
            · rw [hb1, Nat.mod_self] at hr; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hr; omega
          · exact Fin.ext (by omega) }
    refine ⟨w0, pd, ?_⟩
    rintro ⟨a, b, hab, hnc1, hnc2, hadj⟩
    have hvne : pd.vertex a.castSucc ≠ pd.vertex b.castSucc :=
      fun heq => hab (pathData_castSucc_injective pd heq)
    obtain ⟨x, i, (⟨haeq, hbeq⟩ | ⟨haeq, hbeq⟩), hmem⟩ :=
      (incidenceGraph_adjacent_ne_iff H hvne).mp hadj
    · have hae : a.val % 2 = 0 := by
        by_contra h; simp [pd, vertex, h] at haeq
      have hbo : b.val % 2 ≠ 0 := by
        intro h; simp [pd, vertex, h] at hbeq
      simp only [pd, vertex, Fin.val_castSucc, hae, hbo, ite_true, ite_false] at haeq hbeq
      have hx := Sum.inl.inj haeq
      have hi := Sum.inr.inj hbeq
      rw [← hx, ← hi] at hmem
      have hor := (hentry _ _).mp hmem
      have ha := a.isLt; have hb := b.isLt
      simp only [Nat.mod_eq_of_lt (by omega : a.val / 2 < l)] at hor
      rcases hor with h1 | h2
      · apply hnc2
        by_cases hb1 : b.val / 2 + 1 = l
        · rw [hb1, Nat.mod_self] at h1
          have : b.val + 1 = 2 * l := by omega
          rw [this, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h1
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      · apply hnc1
        by_cases ha1 : a.val / 2 + 1 = l <;> by_cases hb1 : b.val / 2 + 1 = l
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h2; omega
        · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h2; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
          rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hao : a.val % 2 ≠ 0 := by
        intro h; simp [pd, vertex, h] at haeq
      have hbe : b.val % 2 = 0 := by
        by_contra h; simp [pd, vertex, h] at hbeq
      simp only [pd, vertex, Fin.val_castSucc, hao, hbe, ite_true, ite_false] at haeq hbeq
      have hi := Sum.inr.inj haeq
      have hx := Sum.inl.inj hbeq
      rw [← hx, ← hi] at hmem
      have hor := (hentry _ _).mp hmem
      have ha := a.isLt; have hb := b.isLt
      simp only [Nat.mod_eq_of_lt (by omega : b.val / 2 < l)] at hor
      rcases hor with h1 | h2
      · apply hnc1
        by_cases ha1 : a.val / 2 + 1 = l
        · rw [ha1, Nat.mod_self] at h1
          have : a.val + 1 = 2 * l := by omega
          rw [this, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h1
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      · apply hnc2
        by_cases ha1 : a.val / 2 + 1 = l <;> by_cases hb1 : b.val / 2 + 1 = l
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h2; omega
        · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h2; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
          rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Remark 4.1 (§4.3, p. 64), incidence-graph chord characterization of
balanced hypergraphs: `H` is balanced iff every cycle of length `2l` with
odd `l ≥ 3` (i.e. `C_{4k+2}`, `k ≥ 1`) in `H.incidenceGraph` has a chord. -/
@[bretto "B4.1-remark-balanced-chord" (page := 64) (status := proved) (fidelity := faithful)
  (note := "Remark 4.1 incidence-graph C_{4k+2} chord characterization for balanced hypergraphs")]
theorem isBalanced_iff_incidenceGraph_odd_cycles_have_chord [DecidableEq ι]
    (H : MultiHypergraph V ι) :
    H.IsBalanced ↔
      ∀ {w : V ⊕ ι} {l : ℕ}, Odd l → 3 ≤ l →
        ∀ (pd : H.incidenceGraph.PathData w w (2 * l)), H.HasIncidenceCycleChord pd := by
  rw [isBalanced_iff_forall_odd_not_hasCycleSubmatrix]
  constructor
  · intro hno w l hodd hl pd
    by_contra hnc
    exact hno l hodd hl
      ((exists_chordless_incidence_cycle_iff_hasCycleSubmatrix H hl).mp ⟨w, pd, hnc⟩)
  · intro hchord l hodd hl hsub
    obtain ⟨w, pd, hnc⟩ :=
      (exists_chordless_incidence_cycle_iff_hasCycleSubmatrix H hl).mpr hsub
    exact hnc (hchord hodd hl pd)

/-- Remark 4.1 (§4.3, p. 64), incidence-graph chord characterization of
totally balanced hypergraphs: `H` is totally balanced iff every cycle of
length `2l` (`l ≥ 3`) in `H.incidenceGraph` has a chord. -/
@[bretto "B4.1-remark-totally-balanced-chord" (page := 64) (status := proved) (fidelity := faithful)
  (note := "Remark 4.1 incidence-graph C_{2l} chord characterization for totally balanced hypergraphs")]
theorem isTotallyBalanced_iff_incidenceGraph_cycles_have_chord [DecidableEq ι]
    (H : MultiHypergraph V ι) :
    H.IsTotallyBalanced ↔
      ∀ {w : V ⊕ ι} {l : ℕ}, 3 ≤ l →
        ∀ (pd : H.incidenceGraph.PathData w w (2 * l)), H.HasIncidenceCycleChord pd := by
  rw [isTotallyBalanced_iff_forall_not_hasCycleSubmatrix]
  constructor
  · intro hno w l hl pd
    by_contra hnc
    exact hno l hl
      ((exists_chordless_incidence_cycle_iff_hasCycleSubmatrix H hl).mp ⟨w, pd, hnc⟩)
  · intro hchord l hl hsub
    obtain ⟨w, pd, hnc⟩ :=
      (exists_chordless_incidence_cycle_iff_hasCycleSubmatrix H hl).mpr hsub
    exact hnc (hchord hl pd)

end MultiHypergraph

end Bretto
