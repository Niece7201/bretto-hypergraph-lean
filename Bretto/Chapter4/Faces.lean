import Bretto.Chapter4.Basic
import Bretto.Meta.Tag

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chapter 4, §4.6: combinatorial embeddings (hypermaps), faces, genus, and Euler's formula

A combinatorial embedding (hypermap) of a hypergraph: cyclic orders `rotV` and
`rotE` of the incidences (darts) at every vertex and at every hyperedge
(Walsh 1975; Cori 1975). Faces are the orbits of the face permutation
`rotE * rotV`; this is the rotation-system model behind Bretto's Proposition
4.13, where the faces of `H` are the faces of the incidence graph embedding
(Lemma 4.4).

Beyond the sphere-embedding rearrangement for Proposition 4.13, this file proves
the **combinatorial Euler–Poincaré inequality and genus theorem** for arbitrary
pairs of permutations `(σ, α)` on a finite dart set (Jacques 1968; Cori 1975;
Walsh 1975):

  `z(σ) + z(α) + z(α * σ) ≤ |D| + 2 * c(σ, α)`

with `|D| + 2 * c(σ, α) - (z(σ) + z(α) + z(α * σ))` always a nonnegative even
integer `2 * g` (defining the combinatorial genus `g : ℕ`). It also constructs
the dual hypermap `M.dual : Hypermap H.dual` and proves invariance of face
count, Euler characteristic, and genus under duality.

Extracting a rotation system from a continuous-curve planar drawing
`HasIncidencePlanarEmbedding` remains open (`docs/GAPS.md` §21).
-/

namespace Bretto

universe u v

namespace MultiHypergraph

variable {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]

/-- The incidence (half-edge / dart) set of a hypergraph: one dart per
vertex-hyperedge incidence. -/
abbrev Incidence (H : MultiHypergraph V ι) := Σ i : ι, ↥(H.edge i)

omit [DecidableEq V] in
/-- The incidence set is the sum of the hyperedge sizes. -/
theorem card_incidence (H : MultiHypergraph V ι) :
    Fintype.card H.Incidence = ∑ i, (H.edge i).card := by
  simp [Incidence]

/-- A combinatorial embedding (hypermap) of a hypergraph: cyclic orders of
the incidences at every vertex and at every hyperedge. This is the hypermap
`(σ, α, τ)` of the incidence graph, with the edge-involution collapsed. -/
structure Hypermap (H : MultiHypergraph V ι) where
  rotV : Equiv.Perm H.Incidence
  rotE : Equiv.Perm H.Incidence
  rotV_fiber : ∀ d, (rotV d).2.1 = d.2.1
  rotE_fiber : ∀ d, (rotE d).1 = d.1
  rotV_isCycle : ∀ v, rotV.IsCycleOn {d : H.Incidence | d.2.1 = v}
  rotE_isCycle : ∀ i, rotE.IsCycleOn {d : H.Incidence | d.1 = i}

/-- Number of orbits (cycles, including fixed points) of a permutation. -/
noncomputable def orbitCount {α : Type*} [Fintype α] (p : Equiv.Perm α) : ℕ := by
  classical
  exact Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p))

/-- An orbit count is positive as soon as the underlying type is nonempty. -/
theorem orbitCount_pos {α : Type*} [Fintype α] (p : Equiv.Perm α) [Nonempty α] :
    0 < orbitCount p := by
  classical
  unfold orbitCount
  have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid p)) :=
    ⟨Quotient.mk _ (Classical.arbitrary α)⟩
  exact Nat.card_pos

/-! ## Combinatorial Euler–Poincaré inequality and genus for permutation pairs -/

section PermEuler

variable {D : Type*} [Fintype D]

private lemma perm_zpow_add_one (p : Equiv.Perm D) (k : ℤ) (u : D) :
    (p ^ (k + 1)) u = p ((p ^ k) u) := by
  rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]

private lemma perm_zpow_sub_one (p : Equiv.Perm D) (k : ℤ) (u : D) :
    p ((p ^ (k - 1)) u) = (p ^ k) u := by
  rw [← perm_zpow_add_one, sub_add_cancel]

private lemma sameCycle_exists_nat_pow (p : Equiv.Perm D) {u v : D}
    (h : p.SameCycle u v) : ∃ r : ℕ, (p ^ r) u = v := by
  obtain ⟨m, hm⟩ := h
  have hpos : (0 : ℤ) < (orderOf p : ℤ) := Int.natCast_pos.mpr (orderOf_pos p)
  let r : ℕ := (m % (orderOf p : ℤ)).toNat
  have hnonneg : 0 ≤ m % (orderOf p : ℤ) := Int.emod_nonneg m (ne_of_gt hpos)
  refine ⟨r, ?_⟩
  have h1 : p ^ m = p ^ (m % (orderOf p : ℤ)) := by
    have hdiv := Int.mul_ediv_add_emod m (orderOf p : ℤ)
    conv_lhs =>
      rw [← hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
  rw [← hm, h1, ← Int.toNat_of_nonneg hnonneg, zpow_natCast]

private lemma sameCycle_of_nat_pow (p : Equiv.Perm D) {u v : D} {r : ℕ}
    (h : (p ^ r) u = v) : p.SameCycle u v :=
  ⟨(r : ℤ), by simpa [zpow_natCast] using h⟩

/-- Two darts lie in the same connected component of the permutation pair
`(σ, α)` if one is reachable from the other under `σ`, `σ⁻¹`, `α`, `α⁻¹`. -/
def PermSameComp (σ α : Equiv.Perm D) : D → D → Prop :=
  Relation.EqvGen (fun u v => σ u = v ∨ α u = v)

private def permCompSetoid (σ α : Equiv.Perm D) : Setoid D where
  r := PermSameComp σ α
  iseqv := Relation.EqvGen.is_equivalence _

/-- Number of connected components (orbits of `⟨σ, α⟩`) of a permutation pair. -/
noncomputable def permComponentCount (σ α : Equiv.Perm D) : ℕ := by
  classical
  exact Nat.card (Quotient (permCompSetoid σ α))

private lemma permSameComp_of_sameCycle_left {σ α : Equiv.Perm D} {u v : D}
    (h : σ.SameCycle u v) : PermSameComp σ α u v := by
  obtain ⟨r, rfl⟩ := sameCycle_exists_nat_pow σ h
  clear h
  induction r with
  | zero => exact Relation.EqvGen.refl _
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl rfl))

private lemma permSameComp_of_sameCycle_right {σ α : Equiv.Perm D} {u v : D}
    (h : α.SameCycle u v) : PermSameComp σ α u v := by
  obtain ⟨r, rfl⟩ := sameCycle_exists_nat_pow α h
  clear h
  induction r with
  | zero => exact Relation.EqvGen.refl _
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inr rfl))

private lemma permSameComp_of_sameCycle_mul {σ α : Equiv.Perm D} {u v : D}
    (h : (α * σ).SameCycle u v) : PermSameComp σ α u v := by
  obtain ⟨r, rfl⟩ := sameCycle_exists_nat_pow (α * σ) h
  clear h
  induction r with
  | zero => exact Relation.EqvGen.refl _
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hstep : PermSameComp σ α (((α * σ) ^ n) u) ((α * σ) (((α * σ) ^ n) u)) :=
        Relation.EqvGen.trans _ (σ (((α * σ) ^ n) u)) _
          (Relation.EqvGen.rel _ _ (Or.inl rfl))
          (Relation.EqvGen.rel _ _ (Or.inr rfl))
      exact Relation.EqvGen.trans _ _ _ ih hstep

/-- Merging exactly two distinct equivalence classes `x` and `y` decreases the
quotient cardinality by `1`. -/
private lemma nat_card_quotient_merge {α : Type*} [Fintype α]
    (R₁ R₂ : Setoid α) (x y : α) (hxy : ¬ R₁.r x y)
    (hmerge : ∀ u v, R₂.r u v ↔ R₁.r u v ∨ (R₁.r u x ∧ R₁.r v y) ∨ (R₁.r u y ∧ R₁.r v x)) :
    Nat.card (Quotient R₂) + 1 = Nat.card (Quotient R₁) := by
  classical
  let qy : Quotient R₁ := Quotient.mk R₁ y
  let qx : Quotient R₁ := Quotient.mk R₁ x
  have hqx_ne_qy : qx ≠ qy := fun h => hxy (Quotient.exact h)
  let f : {c : Quotient R₁ // c ≠ qy} → Quotient R₂ := fun c =>
    Quotient.liftOn c.1 (fun u => Quotient.mk R₂ u)
      (fun u v huv => Quotient.sound ((hmerge u v).mpr (Or.inl huv)))
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
      induction c₁ using Quotient.ind with | _ u =>
      induction c₂ using Quotient.ind with | _ v =>
      have h2 : R₂.r u v := Quotient.exact heq
      rcases (hmerge u v).mp h2 with h1 | ⟨_, hvy⟩ | ⟨huy, _⟩
      · exact Subtype.ext (Quotient.sound h1)
      · exact absurd (Quotient.sound hvy) hc₂
      · exact absurd (Quotient.sound huy) hc₁
    · intro b
      induction b using Quotient.ind with | _ u =>
      by_cases hu : Quotient.mk R₁ u = qy
      · refine ⟨⟨qx, hqx_ne_qy⟩, ?_⟩
        apply Quotient.sound
        exact (hmerge x u).mpr (Or.inr (Or.inl ⟨R₁.refl x, Quotient.exact hu⟩))
      · exact ⟨⟨Quotient.mk R₁ u, hu⟩, rfl⟩
  have hcard_eq : Nat.card {c : Quotient R₁ // c ≠ qy} = Nat.card (Quotient R₂) :=
    Nat.card_congr (Equiv.ofBijective f hf_bij)
  have hsub : Nat.card {c : Quotient R₁ // c ≠ qy} + 1 = Nat.card (Quotient R₁) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have h1 : Fintype.card {c : Quotient R₁ // c ≠ qy} =
        Fintype.card (Quotient R₁) - Fintype.card {c : Quotient R₁ // c = qy} :=
      Fintype.card_subtype_compl (fun c : Quotient R₁ => c = qy)
    have h2 : Fintype.card {c : Quotient R₁ // c = qy} = 1 := Fintype.card_unique
    have hpos : 0 < Fintype.card (Quotient R₁) := Fintype.card_pos_iff.mpr ⟨qy⟩
    omega
  rw [← hcard_eq, hsub]

variable [DecidableEq D]

/-- If `x` and `y` lie in the same cycle of `p` with `x ≠ y`, then `swap x y * p`
splits that cycle so `x` and `y` are no longer in the same cycle. -/
private lemma not_sameCycle_swap_mul_of_sameCycle (p : Equiv.Perm D) {x y : D}
    (hxy : p.SameCycle x y) (hne : x ≠ y) :
    ¬ (Equiv.swap x y * p).SameCycle x y := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ (p ^ k) x = y := by
    obtain ⟨r, hr⟩ := sameCycle_exists_nat_pow p hxy
    by_cases hr0 : r = 0
    · rw [hr0, pow_zero, Equiv.Perm.one_apply] at hr; exact absurd hr hne
    · exact ⟨r, Nat.pos_of_ne_zero hr0, hr⟩
  let k := Nat.find hex
  have hk_spec : 0 < k ∧ (p ^ k) x = y := Nat.find_spec hex
  have hk_min : ∀ j, 0 < j → j < k → (p ^ j) x ≠ y := fun j hjpos hjlt h =>
    Nat.find_min hex hjlt ⟨hjpos, h⟩
  let q := Equiv.swap x y * p
  let S : Set D := {z | ∃ j < k, (p ^ j) x = z}
  have hxS : x ∈ S := ⟨0, hk_spec.1, rfl⟩
  have hyS : y ∉ S := by
    rintro ⟨j, hjlt, hj⟩
    by_cases hj0 : j = 0
    · rw [hj0, pow_zero, Equiv.Perm.one_apply] at hj; exact hne hj
    · exact hk_min j (Nat.pos_of_ne_zero hj0) hjlt hj
  have hS_inv : ∀ z ∈ S, q z ∈ S := by
    rintro z ⟨j, hjlt, rfl⟩
    by_cases hlast : j + 1 = k
    · have hp : p ((p ^ j) x) = y := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', hlast, hk_spec.2]
      change Equiv.swap x y (p ((p ^ j) x)) ∈ S
      rw [hp, Equiv.swap_apply_right]
      exact hxS
    · have hj1lt : j + 1 < k := by omega
      have hp_eq : p ((p ^ j) x) = (p ^ (j + 1)) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
      have hp_ne_y : p ((p ^ j) x) ≠ y := by
        rw [hp_eq]; exact hk_min (j + 1) (by omega) hj1lt
      have hp_ne_x : p ((p ^ j) x) ≠ x := by
        intro hpx
        rw [hp_eq] at hpx
        have hper : ∀ m : ℕ, (p ^ (m * (j + 1))) x = x := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
              rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hpx, ih]
        have hrem : (p ^ (k % (j + 1))) x = y := by
          have hdiv := Nat.div_add_mod k (j + 1)
          have h1 : (p ^ k) x = (p ^ (k % (j + 1))) ((p ^ ((k / (j + 1)) * (j + 1))) x) := by
            conv_lhs => rw [← hdiv, Nat.mul_comm (j + 1), add_comm, pow_add, Equiv.Perm.mul_apply]
          rw [hper, hk_spec.2] at h1
          exact h1.symm
        have hmodlt : k % (j + 1) < j + 1 := Nat.mod_lt k (by omega)
        by_cases hmod0 : k % (j + 1) = 0
        · rw [hmod0, pow_zero, Equiv.Perm.one_apply] at hrem; exact hne hrem
        · exact hk_min (k % (j + 1)) (Nat.pos_of_ne_zero hmod0) (by omega) hrem
      change Equiv.swap x y (p ((p ^ j) x)) ∈ S
      rw [Equiv.swap_apply_of_ne_of_ne hp_ne_x hp_ne_y, hp_eq]
      exact ⟨j + 1, hj1lt, rfl⟩
  have hS_pow : ∀ n : ℕ, (q ^ n) x ∈ S := by
    intro n
    induction n with
    | zero => exact hxS
    | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hS_inv _ ih
  intro hqxy
  obtain ⟨r, hr⟩ := sameCycle_exists_nat_pow q hqxy
  exact hyS (hr ▸ hS_pow r)

/-- If `x` and `y` lie in distinct cycles of `p`, then multiplying by `swap x y`
merges precisely those two cycles and leaves every other cycle unchanged. -/
private lemma sameCycle_swap_mul_iff_of_not_sameCycle (p : Equiv.Perm D) {x y : D}
    (hxy : ¬ p.SameCycle x y) (u v : D) :
    (Equiv.swap x y * p).SameCycle u v ↔
      p.SameCycle u v ∨ (p.SameCycle u x ∧ p.SameCycle v y) ∨ (p.SameCycle u y ∧ p.SameCycle v x) := by
  classical
  let q := Equiv.swap x y * p
  have hstep_outside : ∀ z, ¬ p.SameCycle z x → ¬ p.SameCycle z y → q z = p z := by
    intro z hzx hzy
    change Equiv.swap x y (p z) = p z
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; exact hzx (sameCycle_of_nat_pow p (r := 1) (by simpa using h))
    · intro h; exact hzy (sameCycle_of_nat_pow p (r := 1) (by simpa using h))
  have hpow_outside : ∀ z, ¬ p.SameCycle z x → ¬ p.SameCycle z y →
      ∀ n : ℕ, (q ^ n) z = (p ^ n) z := by
    intro z hzx hzy n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        apply hstep_outside
        · intro h; exact hzx ((sameCycle_of_nat_pow p rfl).trans h)
        · intro h; exact hzy ((sameCycle_of_nat_pow p rfl).trans h)
  have hreach_from : ∀ a b : D, ¬ p.SameCycle a b →
      (∀ z, p.SameCycle a z → (Equiv.swap a b * p).SameCycle a z) ∧
      (Equiv.swap a b * p).SameCycle a b := by
    intro a b hab
    let qa := Equiv.swap a b * p
    have hper_ex : ∃ k : ℕ, 0 < k ∧ (p ^ k) a = a :=
      ⟨orderOf p, orderOf_pos p, by simp⟩
    let k := Nat.find hper_ex
    have hk_spec : 0 < k ∧ (p ^ k) a = a := Nat.find_spec hper_ex
    have hk_min : ∀ j, 0 < j → j < k → (p ^ j) a ≠ a := fun j hjpos hjlt h =>
      Nat.find_min hper_ex hjlt ⟨hjpos, h⟩
    have hagree : ∀ j ≤ k - 1, (qa ^ j) a = (p ^ j) a := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (by omega)]
          have hp_eq : p ((p ^ j) a) = (p ^ (j + 1)) a := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ']
          change Equiv.swap a b (p ((p ^ j) a)) = p ((p ^ j) a)
          apply Equiv.swap_apply_of_ne_of_ne
          · rw [hp_eq]; exact hk_min (j + 1) (by omega) (by omega)
          · intro hpb; exact hab (sameCycle_of_nat_pow p (r := j + 1) (hp_eq ▸ hpb))
    have hqa_b : (qa ^ k) a = b := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ', Equiv.Perm.mul_apply]
      rw [hagree (k - 1) le_rfl]
      have hp : p ((p ^ (k - 1)) a) = a := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hk1, hk_spec.2]
      change Equiv.swap a b (p ((p ^ (k - 1)) a)) = b
      rw [hp, Equiv.swap_apply_left]
    refine ⟨?_, sameCycle_of_nat_pow qa hqa_b⟩
    intro z haz
    obtain ⟨n, hn⟩ := sameCycle_exists_nat_pow p haz
    have hper : ∀ m : ℕ, (p ^ (m * k)) a = a := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hk_spec.2, ih]
    have hrem : (p ^ (n % k)) a = z := by
      have hdiv := Nat.div_add_mod n k
      have h1 : (p ^ n) a = (p ^ (n % k)) ((p ^ ((n / k) * k)) a) := by
        conv_lhs => rw [← hdiv, Nat.mul_comm k, add_comm, pow_add, Equiv.Perm.mul_apply]
      rw [hper, hn] at h1
      exact h1.symm
    have hrlt : n % k < k := Nat.mod_lt n hk_spec.1
    exact sameCycle_of_nat_pow qa (by rw [hagree (n % k) (by omega), hrem])
  have hrx := hreach_from x y hxy
  have hry := hreach_from y x (fun h => hxy h.symm)
  have hqxy : q.SameCycle x y := hrx.2
  have hq_of_px : ∀ z, p.SameCycle z x → q.SameCycle z x := fun z hz =>
    (hrx.1 z hz.symm).symm
  have hq_of_py : ∀ z, p.SameCycle z y → q.SameCycle z y := fun z hz => by
    have h := hry.1 z hz.symm
    rw [Equiv.swap_comm] at h
    exact h.symm
  constructor
  · intro hquv
    by_cases hux : p.SameCycle u x
    · by_cases hvx : p.SameCycle v x
      · exact Or.inl (hux.trans hvx.symm)
      · by_cases hvy : p.SameCycle v y
        · exact Or.inr (Or.inl ⟨hux, hvy⟩)
        · exfalso
          have hqvx : q.SameCycle v x := hquv.symm.trans (hq_of_px u hux)
          obtain ⟨r, hr⟩ := sameCycle_exists_nat_pow q hqvx
          rw [hpow_outside v hvx hvy r] at hr
          exact hvx (sameCycle_of_nat_pow p hr)
    · by_cases huy : p.SameCycle u y
      · by_cases hvy : p.SameCycle v y
        · exact Or.inl (huy.trans hvy.symm)
        · by_cases hvx : p.SameCycle v x
          · exact Or.inr (Or.inr ⟨huy, hvx⟩)
          · exfalso
            have hqvy : q.SameCycle v y := hquv.symm.trans (hq_of_py u huy)
            obtain ⟨r, hr⟩ := sameCycle_exists_nat_pow q hqvy
            rw [hpow_outside v hvx hvy r] at hr
            exact hvy (sameCycle_of_nat_pow p hr)
      · left
        obtain ⟨r, hr⟩ := sameCycle_exists_nat_pow q hquv
        rw [hpow_outside u hux huy r] at hr
        exact sameCycle_of_nat_pow p hr
  · rintro (hpuv | ⟨hux, hvy⟩ | ⟨huy, hvx⟩)
    · by_cases hux : p.SameCycle u x
      · exact (hq_of_px u hux).trans (hq_of_px v (hpuv.symm.trans hux)).symm
      · by_cases huy : p.SameCycle u y
        · exact (hq_of_py u huy).trans (hq_of_py v (hpuv.symm.trans huy)).symm
        · obtain ⟨r, hr⟩ := sameCycle_exists_nat_pow p hpuv
          rw [← hpow_outside u hux huy r] at hr
          exact sameCycle_of_nat_pow q hr
    · exact (hq_of_px u hux).trans (hqxy.trans (hq_of_py v hvy).symm)
    · exact (hq_of_py u huy).trans (hqxy.symm.trans (hq_of_px v hvx).symm)

/-- Transposition-orbit lemma (merge case): if `x` and `y` lie in different
cycles of `p`, then `orbitCount (swap x y * p) + 1 = orbitCount p`. -/
theorem orbitCount_swap_mul_of_not_sameCycle (p : Equiv.Perm D) {x y : D}
    (hxy : ¬ p.SameCycle x y) :
    orbitCount (Equiv.swap x y * p) + 1 = orbitCount p := by
  classical
  unfold orbitCount
  exact nat_card_quotient_merge
    (Equiv.Perm.SameCycle.setoid p)
    (Equiv.Perm.SameCycle.setoid (Equiv.swap x y * p))
    x y hxy (sameCycle_swap_mul_iff_of_not_sameCycle p hxy)

/-- Transposition-orbit lemma (split case): if `x ≠ y` lie in the same cycle
of `p`, then `orbitCount (swap x y * p) = orbitCount p + 1`. -/
theorem orbitCount_swap_mul_of_sameCycle (p : Equiv.Perm D) {x y : D}
    (hxy : p.SameCycle x y) (hne : x ≠ y) :
    orbitCount (Equiv.swap x y * p) = orbitCount p + 1 := by
  have hnot := not_sameCycle_swap_mul_of_sameCycle p hxy hne
  have hmerge := orbitCount_swap_mul_of_not_sameCycle (Equiv.swap x y * p) hnot
  have hcancel : Equiv.swap x y * (Equiv.swap x y * p) = p := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  rw [hcancel] at hmerge
  omega

omit [DecidableEq D] in
/-- Every permutation has at most `|D|` cycles. -/
theorem orbitCount_le_card (p : Equiv.Perm D) : orbitCount p ≤ Fintype.card D := by
  classical
  unfold orbitCount
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective (Quotient.mk (Equiv.Perm.SameCycle.setoid p))
    Quotient.mk_surjective

omit [DecidableEq D] in
/-- The identity permutation has `|D|` cycles. -/
theorem orbitCount_one : orbitCount (1 : Equiv.Perm D) = Fintype.card D := by
  classical
  unfold orbitCount
  rw [Nat.card_eq_fintype_card]
  symm
  apply Fintype.card_congr
  refine Equiv.ofBijective (Quotient.mk (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm D)))
    ⟨?_, Quotient.mk_surjective⟩
  intro a b hab
  have hsc : (1 : Equiv.Perm D).SameCycle a b := Quotient.exact hab
  obtain ⟨k, hk⟩ := hsc
  simpa using hk

/-- When `y = σ x ≠ x` and `σ' = swap x y * σ`, the components of `(σ, α)` are
obtained from those of `(σ', α)` by merging the components of `x` and `y`. -/
private lemma permSameComp_merge (σ α : Equiv.Perm D) {x : D} (hx : σ x ≠ x) :
    let y := σ x
    let σ' := Equiv.swap x y * σ
    ∀ u v, PermSameComp σ α u v ↔
      PermSameComp σ' α u v ∨
        (PermSameComp σ' α u x ∧ PermSameComp σ' α v y) ∨
        (PermSameComp σ' α u y ∧ PermSameComp σ' α v x) := by
  intro y σ'
  have hσ'_step : ∀ z, PermSameComp σ α z (σ' z) := by
    intro z
    by_cases hzx : z = x
    · subst hzx
      have : σ' z = z := by simp [σ', y]
      rw [this]; exact Relation.EqvGen.refl _
    · by_cases hzpx : σ z = x
      · have : σ' z = y := by simp [σ', hzpx]
        rw [this]
        exact Relation.EqvGen.trans _ x _
          (Relation.EqvGen.rel _ _ (Or.inl hzpx))
          (Relation.EqvGen.rel _ _ (Or.inl rfl))
      · have hne_y : σ z ≠ y := fun h => hzx (σ.injective h)
        have : σ' z = σ z := by
          change Equiv.swap x y (σ z) = σ z
          exact Equiv.swap_apply_of_ne_of_ne hzpx hne_y
        rw [this]; exact Relation.EqvGen.rel _ _ (Or.inl rfl)
  have hsub : ∀ u v, PermSameComp σ' α u v → PermSameComp σ α u v := by
    intro u v h
    induction h with
    | rel a b hab =>
        rcases hab with rfl | rfl
        · exact hσ'_step a
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hR_trans : ∀ {a b c},
      (PermSameComp σ' α a b ∨ (PermSameComp σ' α a x ∧ PermSameComp σ' α b y) ∨
        (PermSameComp σ' α a y ∧ PermSameComp σ' α b x)) →
      (PermSameComp σ' α b c ∨ (PermSameComp σ' α b x ∧ PermSameComp σ' α c y) ∨
        (PermSameComp σ' α b y ∧ PermSameComp σ' α c x)) →
      (PermSameComp σ' α a c ∨ (PermSameComp σ' α a x ∧ PermSameComp σ' α c y) ∨
        (PermSameComp σ' α a y ∧ PermSameComp σ' α c x)) := by
    intro a b c h1 h2
    rcases h1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases h2 with h2 | ⟨h2b, h2c⟩ | ⟨h2b, h2c⟩
    · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
    · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h1 h2b, h2c⟩)
    · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h1 h2b, h2c⟩)
    · exact Or.inr (Or.inl ⟨h1a, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h1b⟩)
    · exact Or.inr (Or.inl ⟨h1a, h2c⟩)
    · exact Or.inl (Relation.EqvGen.trans _ x _ h1a (Relation.EqvGen.symm _ _ h2c))
    · exact Or.inr (Or.inr ⟨h1a, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h1b⟩)
    · exact Or.inl (Relation.EqvGen.trans _ y _ h1a (Relation.EqvGen.symm _ _ h2c))
    · exact Or.inr (Or.inr ⟨h1a, h2c⟩)
  intro u v
  constructor
  · intro h
    induction h with
    | rel a b hab =>
        rcases hab with rfl | rfl
        · by_cases hax : a = x
          · subst hax; exact Or.inr (Or.inl ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
          · by_cases hapx : σ a = x
            · have hσ'a : σ' a = y := by simp [σ', hapx]
              rw [hapx]
              exact Or.inr (Or.inr ⟨Relation.EqvGen.rel a y (Or.inl hσ'a), Relation.EqvGen.refl _⟩)
            · have hne_y : σ a ≠ y := fun h => hax (σ.injective h)
              have hσ'a : σ' a = σ a := by
                change Equiv.swap x y (σ a) = σ a
                exact Equiv.swap_apply_of_ne_of_ne hapx hne_y
              exact Or.inl (Relation.EqvGen.rel a (σ a) (Or.inl hσ'a))
        · exact Or.inl (Relation.EqvGen.rel a (α a) (Or.inr rfl))
    | refl a => exact Or.inl (Relation.EqvGen.refl a)
    | symm a b _ ih =>
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Relation.EqvGen.symm _ _ h)
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
    | trans a b c _ _ ih1 ih2 => exact hR_trans ih1 ih2
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hsub u v h
    · exact Relation.EqvGen.trans _ x _ (hsub u x h1)
        (Relation.EqvGen.trans _ y _ (Relation.EqvGen.rel x y (Or.inl rfl))
          (Relation.EqvGen.symm _ _ (hsub v y h2)))
    · exact Relation.EqvGen.trans _ y _ (hsub u y h1)
        (Relation.EqvGen.trans _ x _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel x y (Or.inl rfl)))
          (Relation.EqvGen.symm _ _ (hsub v x h2)))

/-- **Combinatorial Euler–Poincaré Theorem for Permutation Pairs**
(Jacques 1968; Cori 1975; Walsh 1975): for any two permutations `σ, α` on a
finite dart set `D`,
1. `z(σ) + z(α) + z(α * σ) ≤ |D| + 2 * c(σ, α)`, and
2. `|D| + 2 * c(σ, α) - (z(σ) + z(α) + z(α * σ))` is even. -/
theorem perm_euler_ineq_and_even (σ α : Equiv.Perm D) :
    orbitCount σ + orbitCount α + orbitCount (α * σ) ≤
      Fintype.card D + 2 * permComponentCount σ α ∧
    Even (Fintype.card D + 2 * permComponentCount σ α -
      (orbitCount σ + orbitCount α + orbitCount (α * σ))) := by
  classical
  suffices h : ∀ d : ℕ, ∀ σ : Equiv.Perm D, Fintype.card D - orbitCount σ = d →
      orbitCount σ + orbitCount α + orbitCount (α * σ) ≤
        Fintype.card D + 2 * permComponentCount σ α ∧
      Even (Fintype.card D + 2 * permComponentCount σ α -
        (orbitCount σ + orbitCount α + orbitCount (α * σ))) by
    exact h (Fintype.card D - orbitCount σ) σ rfl
  intro d
  induction d with
  | zero =>
      intro σ hd
      have hle := orbitCount_le_card σ
      have hcard_eq : orbitCount σ = Fintype.card D := by omega
      have hσ1 : σ = 1 := by
        ext x
        by_contra hne
        have hne' : x ≠ σ x := fun h => hne h.symm
        have hsplit := orbitCount_swap_mul_of_sameCycle σ
          (sameCycle_of_nat_pow σ (r := 1) (by rw [pow_one])) hne'
        have hle' := orbitCount_le_card (Equiv.swap x (σ x) * σ)
        omega
      subst hσ1
      rw [orbitCount_one, mul_one]
      have hcomp_eq : permComponentCount (1 : Equiv.Perm D) α = orbitCount α := by
        unfold permComponentCount orbitCount
        have hsetoid : permCompSetoid (1 : Equiv.Perm D) α = Equiv.Perm.SameCycle.setoid α := by
          ext u v
          constructor
          · intro h
            induction h with
            | rel a b hab =>
                rcases hab with h1 | rfl
                · rw [Equiv.Perm.one_apply] at h1; rw [h1]
                · exact sameCycle_of_nat_pow α (r := 1) (by simp)
            | refl a => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          · exact permSameComp_of_sameCycle_right
        rw [hsetoid]
      rw [hcomp_eq]
      refine ⟨by omega, ?_⟩
      have : Fintype.card D + 2 * orbitCount α - (Fintype.card D + orbitCount α + orbitCount α) = 0 := by
        omega
      rw [this]
      exact ⟨0, rfl⟩
  | succ d ih =>
      intro σ hd
      have hle := orbitCount_le_card σ
      have hex : ∃ x : D, σ x ≠ x := by
        by_contra hnot
        have hσ1 : σ = 1 := by
          ext x; by_contra hne; exact hnot ⟨x, hne⟩
        rw [hσ1, orbitCount_one] at hd; omega
      obtain ⟨x, hx⟩ := hex
      let y := σ x
      let σ' := Equiv.swap x y * σ
      have hσ'_orbit : orbitCount σ' = orbitCount σ + 1 :=
        orbitCount_swap_mul_of_sameCycle σ
          (sameCycle_of_nat_pow σ (r := 1) (by simp [y])) (Ne.symm hx)
      have hle' := orbitCount_le_card σ'
      have hd' : Fintype.card D - orbitCount σ' = d := by omega
      obtain ⟨hineq', heven'⟩ := ih σ' hd'
      have hα_mul' : α * σ = Equiv.swap (α x) (α y) * (α * σ') := by
        ext z
        simp only [Equiv.Perm.mul_apply, σ']
        by_cases hz : σ z = x
        · rw [hz, Equiv.swap_apply_left, Equiv.swap_apply_right]
        · by_cases hzy : σ z = y
          · rw [hzy, Equiv.swap_apply_right, Equiv.swap_apply_left]
          · rw [Equiv.swap_apply_of_ne_of_ne hz hzy,
              Equiv.swap_apply_of_ne_of_ne (fun h => hz (α.injective h)) (fun h => hzy (α.injective h))]
      have hαne : α x ≠ α y := fun h => hx (α.injective h).symm
      by_cases hcomp : PermSameComp σ' α x y
      · have hcomp_eq : permComponentCount σ α = permComponentCount σ' α := by
          unfold permComponentCount
          have hset : permCompSetoid σ α = permCompSetoid σ' α := by
            ext u v
            change PermSameComp σ α u v ↔ PermSameComp σ' α u v
            rw [permSameComp_merge σ α hx u v]
            constructor
            · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact h
              · exact Relation.EqvGen.trans _ x _ h1
                  (Relation.EqvGen.trans _ y _ hcomp (Relation.EqvGen.symm _ _ h2))
              · exact Relation.EqvGen.trans _ y _ h1
                  (Relation.EqvGen.trans _ x _ (Relation.EqvGen.symm _ _ hcomp)
                    (Relation.EqvGen.symm _ _ h2))
            · exact Or.inl
          rw [hset]
        by_cases hsc : (α * σ').SameCycle (α x) (α y)
        · have hface : orbitCount (α * σ) = orbitCount (α * σ') + 1 := by
            rw [hα_mul']
            exact orbitCount_swap_mul_of_sameCycle (α * σ') hsc hαne
          have hdiff : Fintype.card D + 2 * permComponentCount σ α -
              (orbitCount σ + orbitCount α + orbitCount (α * σ)) =
              Fintype.card D + 2 * permComponentCount σ' α -
              (orbitCount σ' + orbitCount α + orbitCount (α * σ')) := by
            omega
          exact ⟨by omega, hdiff ▸ heven'⟩
        · have hface : orbitCount (α * σ) + 1 = orbitCount (α * σ') := by
            rw [hα_mul']
            exact orbitCount_swap_mul_of_not_sameCycle (α * σ') hsc
          have hdiff : Fintype.card D + 2 * permComponentCount σ α -
              (orbitCount σ + orbitCount α + orbitCount (α * σ)) =
              (Fintype.card D + 2 * permComponentCount σ' α -
                (orbitCount σ' + orbitCount α + orbitCount (α * σ'))) + 2 := by
            omega
          refine ⟨by omega, ?_⟩
          rw [hdiff]
          exact heven'.add ⟨1, rfl⟩
      · have hcomp_merge : permComponentCount σ α + 1 = permComponentCount σ' α := by
          unfold permComponentCount
          exact nat_card_quotient_merge (permCompSetoid σ' α) (permCompSetoid σ α)
            x y hcomp (permSameComp_merge σ α hx)
        have hnot_sc : ¬ (α * σ').SameCycle (α x) (α y) := by
          intro hsc
          have h1 : PermSameComp σ' α (α x) (α y) := permSameComp_of_sameCycle_mul hsc
          have h2 : PermSameComp σ' α x (α x) := Relation.EqvGen.rel x (α x) (Or.inr rfl)
          have h3 : PermSameComp σ' α y (α y) := Relation.EqvGen.rel y (α y) (Or.inr rfl)
          exact hcomp (Relation.EqvGen.trans _ (α x) _ h2
            (Relation.EqvGen.trans _ (α y) _ h1 (Relation.EqvGen.symm _ _ h3)))
        have hface : orbitCount (α * σ) + 1 = orbitCount (α * σ') := by
          rw [hα_mul']
          exact orbitCount_swap_mul_of_not_sameCycle (α * σ') hnot_sc
        have hdiff : Fintype.card D + 2 * permComponentCount σ α -
            (orbitCount σ + orbitCount α + orbitCount (α * σ)) =
            Fintype.card D + 2 * permComponentCount σ' α -
            (orbitCount σ' + orbitCount α + orbitCount (α * σ')) := by
          omega
        exact ⟨by omega, hdiff ▸ heven'⟩

end PermEuler

/-! ## Hypermap faces, Euler characteristic, genus, and duality -/

/-- The face permutation of a combinatorial embedding: alternate the rotation
at a vertex and the rotation at a hyperedge. -/
def Hypermap.facePerm {H : MultiHypergraph V ι} (M : Hypermap H) : Equiv.Perm H.Incidence :=
  M.rotE * M.rotV

/-- The number of faces of the embedding. -/
noncomputable def Hypermap.faceCount {H : MultiHypergraph V ι} (M : Hypermap H) : ℕ :=
  orbitCount M.facePerm

/-- The number of dart-level connected components of the hypermap `M`
(orbits of `⟨rotV, rotE⟩` on `H.Incidence`). -/
noncomputable def Hypermap.dartComponentCount {H : MultiHypergraph V ι}
    (M : Hypermap H) : ℕ :=
  permComponentCount M.rotV M.rotE

/-- The intrinsic dart-level Euler characteristic of a hypermap:
`z(rotV) + z(rotE) - |D| + z(rotE * rotV)`. For a hypergraph without isolated
vertices or empty hyperedges, `z(rotV) = |V|` and `z(rotE) = |E|`, so this
coincides with `M.eulerChar`. -/
noncomputable def Hypermap.dartEulerChar {H : MultiHypergraph V ι} (M : Hypermap H) : ℤ :=
  (orbitCount M.rotV : ℤ) + (orbitCount M.rotE : ℤ) -
    (Fintype.card H.Incidence : ℤ) + (M.faceCount : ℤ)

/-- The combinatorial genus `g(M) : ℕ` of a hypermap, defined by
`2 * g(M) = 2 * c(M) - χ_dart(M)`. -/
noncomputable def Hypermap.genus {H : MultiHypergraph V ι} (M : Hypermap H) : ℕ :=
  (Fintype.card H.Incidence + 2 * M.dartComponentCount -
    (orbitCount M.rotV + orbitCount M.rotE + M.faceCount)) / 2

/-- **Combinatorial Euler–Poincaré Inequality for Hypermaps** (Walsh 1975):
for any hypermap `M` on `H`, `χ_dart(M) ≤ 2 * c(M)`. -/
@[bretto "B4.13-hypermap-euler-ineq" (page := 81) (status := proved) (fidelity := convention)
  (note := "combinatorial Euler-Poincaré inequality χ_dart(M) ≤ 2c(M) proved by transposition induction on permutation pairs (Walsh 1975 / Cori 1975)")]
theorem Hypermap.dartEulerChar_le {H : MultiHypergraph V ι} (M : Hypermap H) :
    M.dartEulerChar ≤ 2 * (M.dartComponentCount : ℤ) := by
  classical
  have h := (perm_euler_ineq_and_even M.rotV M.rotE).1
  unfold Hypermap.dartEulerChar Hypermap.faceCount Hypermap.facePerm Hypermap.dartComponentCount
  omega

/-- **Combinatorial Genus Identity for Hypermaps**: `2 * g(M) = 2 * c(M) - χ_dart(M)`,
so `χ_dart(M) = 2 * c(M) - 2 * g(M)` with `g(M) : ℕ`. -/
@[bretto "B4.13-hypermap-genus" (page := 81) (status := proved) (fidelity := convention)
  (note := "exact integer genus identity χ_dart(M) = 2c(M) - 2g(M) for combinatorial hypermaps")]
theorem Hypermap.dartEulerChar_eq_two_sub_two_genus {H : MultiHypergraph V ι}
    (M : Hypermap H) :
    M.dartEulerChar = 2 * (M.dartComponentCount : ℤ) - 2 * (M.genus : ℤ) := by
  classical
  obtain ⟨hineq, ⟨k, hk⟩⟩ := perm_euler_ineq_and_even M.rotV M.rotE
  have hgen : M.genus = k := by
    unfold Hypermap.genus Hypermap.faceCount Hypermap.facePerm Hypermap.dartComponentCount
    omega
  unfold Hypermap.dartEulerChar Hypermap.faceCount Hypermap.facePerm Hypermap.dartComponentCount
  rw [hgen]
  omega

/-- The Euler characteristic of the incidence graph embedding:
`(n + m) - ∑ |e_i| + f`. -/
noncomputable def Hypermap.eulerChar {H : MultiHypergraph V ι} (M : Hypermap H) : ℤ :=
  (H.verts.card : ℤ) + (H.size : ℤ) - (∑ i, ((H.edge i).card : ℤ)) +
    (M.faceCount : ℤ)

/-- Under Bretto's standing assumptions (no isolated vertices),
`orbitCount M.rotV = H.verts.card`. -/
theorem Hypermap.orbitCount_rotV_eq_verts_card {H : MultiHypergraph V ι}
    (M : Hypermap H) (hiso : H.IsWithoutIsolatedVertex) :
    orbitCount M.rotV = H.verts.card := by
  classical
  unfold orbitCount
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  apply Fintype.card_congr
  let f : Quotient (Equiv.Perm.SameCycle.setoid M.rotV) → ↥H.verts := fun q =>
    Quotient.liftOn q (fun d => (⟨d.2.1, H.edge_subset_verts d.1 d.2.2⟩ : ↥H.verts))
      (fun d₁ d₂ h => by
        obtain ⟨r, rfl⟩ := sameCycle_exists_nat_pow M.rotV h
        clear h
        apply Subtype.ext
        induction r with
        | zero => rfl
        | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, M.rotV_fiber, ih])
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro q₁ q₂ heq
    induction q₁ using Quotient.ind with | _ d₁ =>
    induction q₂ using Quotient.ind with | _ d₂ =>
    have hv : d₁.2.1 = d₂.2.1 := congrArg Subtype.val heq
    apply Quotient.sound
    exact (M.rotV_isCycle d₁.2.1).2 (by simp) (by simp [hv])
  · intro ⟨v, hv⟩
    have hv' : v ∈ H.edgeUnion := hiso.symm ▸ hv
    obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp hv'
    exact ⟨Quotient.mk _ ⟨i, ⟨v, hvi⟩⟩, Subtype.ext rfl⟩

/-- Under Bretto's standing assumptions (no empty edges),
`orbitCount M.rotE = H.size`. -/
theorem Hypermap.orbitCount_rotE_eq_size {H : MultiHypergraph V ι}
    (M : Hypermap H) (hne : ∀ i, (H.edge i).Nonempty) :
    orbitCount M.rotE = H.size := by
  classical
  unfold orbitCount MultiHypergraph.size
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_congr
  let f : Quotient (Equiv.Perm.SameCycle.setoid M.rotE) → ι := fun q =>
    Quotient.liftOn q (fun d => d.1)
      (fun d₁ d₂ h => by
        obtain ⟨r, rfl⟩ := sameCycle_exists_nat_pow M.rotE h
        clear h
        induction r with
        | zero => rfl
        | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, M.rotE_fiber, ih])
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro q₁ q₂ heq
    induction q₁ using Quotient.ind with | _ d₁ =>
    induction q₂ using Quotient.ind with | _ d₂ =>
    have hi : d₁.1 = d₂.1 := heq
    apply Quotient.sound
    exact (M.rotE_isCycle d₁.1).2 (by simp) (by simp [hi])
  · intro i
    obtain ⟨v, hvi⟩ := hne i
    exact ⟨Quotient.mk _ ⟨i, ⟨v, hvi⟩⟩, rfl⟩

/-- Under Bretto's standing assumptions (no isolated vertices, no empty edges),
the dart-level Euler characteristic equals `M.eulerChar`, so
`M.eulerChar ≤ 2 * M.dartComponentCount` and `M.eulerChar = 2 * c - 2 * g`. -/
theorem Hypermap.dartEulerChar_eq_eulerChar {H : MultiHypergraph V ι}
    (M : Hypermap H) (hiso : H.IsWithoutIsolatedVertex) (hne : ∀ i, (H.edge i).Nonempty) :
    M.dartEulerChar = M.eulerChar := by
  unfold Hypermap.dartEulerChar Hypermap.eulerChar
  rw [M.orbitCount_rotV_eq_verts_card hiso, M.orbitCount_rotE_eq_size hne, card_incidence]
  push_cast
  rfl

/-- Helper: conjugating a permutation `p : Equiv.Perm β` along `e : α ≃ β`. -/
private def conjPerm {α β : Type*} (e : α ≃ β) (p : Equiv.Perm β) : Equiv.Perm α :=
  e.trans (p.trans e.symm)

private lemma conjPerm_pow {α β : Type*} (e : α ≃ β) (p : Equiv.Perm β) (n : ℕ) (x : α) :
    ((conjPerm e p) ^ n) x = e.symm ((p ^ n) (e x)) := by
  induction n with
  | zero => simp [conjPerm]
  | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      simp [conjPerm]

/-- Conjugating a permutation by a bijection preserves its orbit count. -/
private theorem orbitCount_conj {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : Equiv.Perm β) :
    orbitCount (conjPerm e p) = orbitCount p := by
  classical
  unfold orbitCount
  apply Nat.card_congr
  refine Equiv.ofBijective
    (Quotient.map' e (fun a b h => by
      obtain ⟨r, hr⟩ := sameCycle_exists_nat_pow (conjPerm e p) h
      have h1 := congrArg e hr
      rw [conjPerm_pow, Equiv.apply_symm_apply] at h1
      exact sameCycle_of_nat_pow p h1))
    ⟨?_, ?_⟩
  · intro q₁ q₂ h
    induction q₁ using Quotient.ind with | _ a =>
    induction q₂ using Quotient.ind with | _ b =>
    obtain ⟨r, hr⟩ := sameCycle_exists_nat_pow p (Quotient.exact h)
    apply Quotient.sound
    exact sameCycle_of_nat_pow (conjPerm e p) (by rw [conjPerm_pow, hr, Equiv.symm_apply_apply])
  · intro q
    induction q using Quotient.ind with | _ b =>
    exact ⟨Quotient.mk _ (e.symm b), Quotient.sound (by simp)⟩

/-- `orbitCount (p * q) = orbitCount (q * p)` (conjugacy by `q`). -/
private theorem orbitCount_mul_comm {α : Type*} [Fintype α] (p q : Equiv.Perm α) :
    orbitCount (p * q) = orbitCount (q * p) := by
  have hconj : q * p = conjPerm q.symm (p * q) := by
    ext x; simp [conjPerm, Equiv.Perm.mul_apply]
  rw [hconj]
  exact (orbitCount_conj q.symm (p * q)).symm

/-- Canonical dart equivalence between `H.dual` and `H`. -/
private def dualIncidenceEquiv [DecidableEq ι] (H : MultiHypergraph V ι) :
    H.dual.Incidence ≃ H.Incidence where
  toFun := fun d => ⟨d.2.1, ⟨d.1.1, by
    have h := d.2.2
    change d.2.1 ∈ H.star d.1.1 at h
    simpa [star] using h⟩⟩
  invFun := fun d => ⟨⟨d.2.1, H.edge_subset_verts d.1 d.2.2⟩, ⟨d.1, by
    change d.1 ∈ H.star d.2.1
    simpa [star] using d.2.2⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl

/-- **Combinatorial Hypermap Duality (Walsh 1975 / Prop. 4.12 combinatorial counterpart):**
swapping `rotV` and `rotE` along the canonical dart bijection produces a dual
hypermap `M.dual : Hypermap H.dual`. -/
def Hypermap.dual [DecidableEq ι] {H : MultiHypergraph V ι} (M : Hypermap H) :
    Hypermap H.dual :=
  let e := dualIncidenceEquiv H
  { rotV := conjPerm e M.rotE
    rotE := conjPerm e M.rotV
    rotV_fiber := fun d => M.rotE_fiber (e d)
    rotE_fiber := fun d => Subtype.ext (M.rotV_fiber (e d))
    rotV_isCycle := fun i => by
      have hc := M.rotE_isCycle i
      refine ⟨⟨?_, (conjPerm e M.rotE).injective.injOn, ?_⟩, ?_⟩
      · intro d hd
        exact (M.rotE_fiber (e d)).trans hd
      · intro d hd
        refine ⟨(conjPerm e M.rotE).symm d, ?_, Equiv.apply_symm_apply _ d⟩
        have hinv : M.rotE.symm (e d) = (M.rotE⁻¹) (e d) := rfl
        have hfib : (M.rotE⁻¹ (e d)).1 = (e d).1 := by
          have := M.rotE_fiber (M.rotE⁻¹ (e d))
          simpa using this.symm
        change (e.symm (M.rotE.symm (e d))).2.1 = i
        exact (hinv ▸ hfib).trans hd
      · intro d₁ hd₁ d₂ hd₂
        have hsc := hc.2 (show (e d₁).1 = i from hd₁) (show (e d₂).1 = i from hd₂)
        obtain ⟨r, hr⟩ := sameCycle_exists_nat_pow M.rotE hsc
        exact sameCycle_of_nat_pow (conjPerm e M.rotE)
          (by rw [conjPerm_pow, hr, Equiv.symm_apply_apply])
    rotE_isCycle := fun v => by
      have hc := M.rotV_isCycle v.1
      refine ⟨⟨?_, (conjPerm e M.rotV).injective.injOn, ?_⟩, ?_⟩
      · intro d hd
        exact Subtype.ext ((M.rotV_fiber (e d)).trans (congrArg Subtype.val hd))
      · intro d hd
        refine ⟨(conjPerm e M.rotV).symm d, ?_, Equiv.apply_symm_apply _ d⟩
        have hinv : M.rotV.symm (e d) = (M.rotV⁻¹) (e d) := rfl
        have hfib : (M.rotV⁻¹ (e d)).2.1 = (e d).2.1 := by
          have := M.rotV_fiber (M.rotV.symm (e d))
          rw [M.rotV.apply_symm_apply] at this
          exact this.symm
        apply Subtype.ext
        change (e.symm (M.rotV.symm (e d))).1.1 = v.1
        exact (hinv ▸ hfib).trans (congrArg Subtype.val hd)
      · intro d₁ hd₁ d₂ hd₂
        have hsc := hc.2
          (show (e d₁).2.1 = v.1 from congrArg Subtype.val hd₁)
          (show (e d₂).2.1 = v.1 from congrArg Subtype.val hd₂)
        obtain ⟨r, hr⟩ := sameCycle_exists_nat_pow M.rotV hsc
        exact sameCycle_of_nat_pow (conjPerm e M.rotV)
          (by rw [conjPerm_pow, hr, Equiv.symm_apply_apply]) }

/-- Duality preserves face count: `M.dual.faceCount = M.faceCount`. -/
@[bretto "B4.12-hypermap-dual-faces" (page := 80) (status := proved) (fidelity := convention)
  (note := "combinatorial hypermap duality preserves face count (Walsh 1975)")]
theorem Hypermap.dual_faceCount [DecidableEq ι] {H : MultiHypergraph V ι} (M : Hypermap H) :
    M.dual.faceCount = M.faceCount := by
  unfold Hypermap.faceCount Hypermap.facePerm Hypermap.dual
  have hprod : conjPerm (dualIncidenceEquiv H) M.rotV * conjPerm (dualIncidenceEquiv H) M.rotE =
      conjPerm (dualIncidenceEquiv H) (M.rotV * M.rotE) := by
    apply Equiv.ext
    intro d
    change (dualIncidenceEquiv H).symm
      (M.rotV ((dualIncidenceEquiv H) ((dualIncidenceEquiv H).symm (M.rotE ((dualIncidenceEquiv H) d))))) =
      (dualIncidenceEquiv H).symm (M.rotV (M.rotE ((dualIncidenceEquiv H) d)))
    rw [Equiv.apply_symm_apply]
  change orbitCount (conjPerm (dualIncidenceEquiv H) M.rotV *
    conjPerm (dualIncidenceEquiv H) M.rotE) = orbitCount (M.rotE * M.rotV)
  rw [hprod, orbitCount_conj, orbitCount_mul_comm]

/-- A cellular embedding of the incidence graph on the sphere: Euler
characteristic `2` in every connected component (genus `0`). -/
def Hypermap.IsSphereEmbedding {H : MultiHypergraph V ι} (M : Hypermap H) : Prop :=
  M.eulerChar = 2 * (H.components.card : ℤ)

/-- The number of faces of the plane embedding: in the plane the outer faces of
the components are identified, so `f_plane = f_sphere - c + 1`. -/
noncomputable def Hypermap.planeFaceCount {H : MultiHypergraph V ι} (M : Hypermap H) : ℕ :=
  M.faceCount - H.components.card + 1

omit [DecidableEq V] in
/-- Proposition 4.13 (§4.6, p. 81), first display, with the E14 correction:
for a hypergraph embedded in the plane with `f` faces,
`n - ∑ (|e_i| - 1) + f = 1 + c` where `c` is the number of components
(the book prints `= 2`, valid only when connected). Here faces are the
rotation-system faces of a combinatorial embedding; `hle` records that the
sphere faces cover the components. -/
@[bretto "B4.13-prop" (page := 81) (status := proved) (fidelity := corrected)
  (note := "E14: printed = 2 corrected to 1 + c; combinatorial rotation-system faces, topological extraction not formalised")]
theorem Hypermap.plane_euler {H : MultiHypergraph V ι} (M : Hypermap H) (h : M.IsSphereEmbedding)
    (hle : H.components.card ≤ M.faceCount) :
    (H.verts.card : ℤ) - (∑ i, ((H.edge i).card : ℤ) - (H.size : ℤ)) +
        (M.planeFaceCount : ℤ) = 1 + (H.components.card : ℤ) := by
  have hplane : (M.planeFaceCount : ℤ) =
      (M.faceCount : ℤ) - (H.components.card : ℤ) + 1 := by
    unfold Hypermap.planeFaceCount
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hle]
  have h' : (H.verts.card : ℤ) + (H.size : ℤ) -
      (∑ i, ((H.edge i).card : ℤ)) + (M.faceCount : ℤ) =
      2 * (H.components.card : ℤ) := h
  rw [hplane]
  linarith

/-- Proposition 4.13 (§4.6, p. 81), second display (E14-corrected): in terms of
the star cardinalities, `m - ∑ (|H(x_j)| - 1) + f = 1 + c`. -/
@[bretto "B4.13-prop-star" (page := 81) (status := proved) (fidelity := corrected)
  (note := "E14: printed = 2 corrected to 1 + c; equivalent to the first display by ∑|H(x)| = ∑|e_i|")]
theorem Hypermap.plane_euler_star {H : MultiHypergraph V ι} (M : Hypermap H) (h : M.IsSphereEmbedding)
    (hle : H.components.card ≤ M.faceCount) :
    (H.size : ℤ) - (∑ x ∈ H.verts, ((H.star x).card : ℤ) - (H.verts.card : ℤ)) +
        (M.planeFaceCount : ℤ) = 1 + (H.components.card : ℤ) := by
  have h1 := M.plane_euler h hle
  have hstar : (∑ x ∈ H.verts, ((H.star x).card : ℤ)) =
      ∑ i, ((H.edge i).card : ℤ) := by
    exact_mod_cast sum_star_card_eq_sum_edge_card H
  rw [← hstar] at h1
  linarith

omit [DecidableEq V] in
/-- Proposition 4.13 (§4.6, p. 81) for a connected hypergraph, in the book's
printed shape `= 2`. The book's standing assumptions (nonempty vertices,
nonempty edges, no isolated vertex) give the dart set and make the outer-face
bookkeeping of E14 trivial: `f_plane = f_sphere`. -/
@[bretto "B4.13-prop-connected" (page := 81) (status := proved) (fidelity := faithful)
  (note := "connected case: book prints = 2; E14 correction trivial here")]
theorem Hypermap.plane_euler_connected {H : MultiHypergraph V ι} (M : Hypermap H) (h : M.IsSphereEmbedding)
    (hconn : H.IsConnected) (hv : H.verts.Nonempty) (hd : Nonempty H.Incidence) :
    (H.verts.card : ℤ) - (∑ i, ((H.edge i).card : ℤ) - (H.size : ℤ)) +
        (M.faceCount : ℤ) = 2 := by
  classical
  let : DecidableEq (Quotient H.sameComponentSetoid) := Classical.decEq _
  have hc1 : H.components.card = 1 := by
    obtain ⟨x0, hx0⟩ := hv
    have himg : H.components = {Quotient.mk H.sameComponentSetoid x0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      constructor
      · exact Finset.mem_image.mpr ⟨x0, hx0, rfl⟩
      · intro q hq
        obtain ⟨x, hx, hq⟩ := Finset.mem_image.mp hq
        rw [← hq]
        exact Quotient.sound (hconn x hx x0 hx0)
    rw [himg, Finset.card_singleton]
  have hF1 : 1 ≤ M.faceCount := by
    have := hd
    exact orbitCount_pos M.facePerm
  have hplane : M.planeFaceCount = M.faceCount := by
    unfold Hypermap.planeFaceCount
    rw [hc1, Nat.sub_add_cancel hF1]
  have h1 := M.plane_euler h (by omega)
  rw [hc1, hplane] at h1
  push_cast at h1
  linarith

end MultiHypergraph

end Bretto
