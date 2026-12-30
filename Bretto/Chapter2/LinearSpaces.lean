import Bretto.Chapter2.Transversal

import Bretto.Meta.Tag
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Chapter 2: linear spaces (§2.7)

Theorem 2.3 (`m ≥ n` for linear spaces). Split out of the former
`Bretto/Defs.lean`. Declaration names are unchanged.
-/

namespace Bretto

universe u v w

namespace MultiHypergraph

variable {V : Type u} {ι : Type v} [Fintype ι]

section FinsetViews

variable [DecidableEq V]

/-! ### §2.7 Linear spaces: Theorem 2.3 -/

/-- Theorem 2.3 (§2.7, p. 41): a nontrivial linear space has at least as many
hyperedges as vertices (`m ≥ n`). Proof by Bretto's reciprocal counting:
for `x ∉ e`, the edges through `x` meeting `e` are distinct, so
`d(x) ≥ |e|`; summing `1/(n(m − d(x)))` and `1/(m(n − |e|))` over incident
non-membership pairs both give `1`, but termwise strict inequality (from
`m < n`) gives a contradiction. -/
@[bretto "B2.3-thm" (page := 41) (status := proved) (fidelity := faithful)]
theorem IsLinearSpace.order_le_size {H : MultiHypergraph V ι}
    (hH : H.IsLinearSpace) (hm : 2 ≤ H.size) : H.order ≤ H.size := by
  obtain ⟨hcard2, hunique⟩ := hH
  by_contra hlt
  push Not at hlt
  have hm' : 2 ≤ Fintype.card ι := hm
  have hmn : Fintype.card ι < H.order := hlt
  -- No hyperedge is the whole vertex finset (else `m = 1`).
  have hF3 : ∀ i, H.edge i ≠ H.verts := by
    intro i hi
    have hall : ∀ j, j = i := by
      intro j
      have h2 : 1 < (H.edge j).card := hcard2 j
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
      have hmem : u ∈ H.edge i ∧ v ∈ H.edge i := by
        rw [hi]
        exact ⟨H.edge_subset_verts j hu, H.edge_subset_verts j hv⟩
      exact (hunique u v (H.edge_subset_verts j hu)
        (H.edge_subset_verts j hv) huv).unique ⟨hu, hv⟩ hmem
    have hle : Fintype.card ι ≤ 1 :=
      Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
    omega
  -- Every vertex misses some hyperedge: `d(x) < m`.
  have hex_ne : ∀ (x : V) (i : ι), ∃ y ∈ H.edge i, y ≠ x := by
    intro x i
    by_contra hc
    push Not at hc
    have hsub : H.edge i ⊆ {x} :=
      fun y hy => Finset.mem_singleton.mpr (hc y hy)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    have h2 := hcard2 i
    omega
  have hF2 : ∀ x ∈ H.verts, (H.star x).card < Fintype.card ι := by
    intro x hx
    by_contra hge
    push Not at hge
    have hstar_univ : H.star x = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hge)
    have hallx : ∀ i, x ∈ H.edge i := by
      intro i
      have hmem : i ∈ H.star x := by
        rw [hstar_univ]
        exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hmem).2
    obtain ⟨i0⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨y, hy, hyx⟩ := hex_ne x i0
    have hyv : y ∈ H.verts := H.edge_subset_verts i0 hy
    obtain ⟨j0, hj0⟩ := (hunique x y hx hyv (Ne.symm hyx)).exists
    have hex_i1 : ∃ i1 ∈ H.star x, i1 ≠ j0 := by
      by_contra hc
      push Not at hc
      have hsub : H.star x ⊆ {j0} :=
        fun i hi => Finset.mem_singleton.mpr (hc i hi)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton, hstar_univ, Finset.card_univ] at hle
      omega
    obtain ⟨i1, hi1star, hi1ne⟩ := hex_i1
    have hx1 : x ∈ H.edge i1 := (Finset.mem_filter.mp hi1star).2
    obtain ⟨z, hz, hzx⟩ := hex_ne x i1
    have hzv : z ∈ H.verts := H.edge_subset_verts i1 hz
    have hzy : z ≠ y := by
      intro h
      have hy1 : y ∈ H.edge i1 := h ▸ hz
      exact hi1ne ((hunique x y hx hyv (Ne.symm hyx)).unique ⟨hx1, hy1⟩ hj0)
    obtain ⟨f, hf⟩ := (hunique y z hyv hzv (Ne.symm hzy)).exists
    have hfj0 : f = j0 :=
      (hunique x y hx hyv (Ne.symm hyx)).unique ⟨hallx f, hf.1⟩ hj0
    exact hi1ne ((hunique x z hx hzv (Ne.symm hzx)).unique
      ⟨hx1, hz⟩ ⟨hallx j0, hfj0 ▸ hf.2⟩)
  -- For `x ∉ e`, `|e| ≤ d(x)` by injectivity of `y ↦` edge through `x, y`.
  have hF1 : ∀ x ∈ H.verts, ∀ i, x ∉ H.edge i →
      (H.edge i).card ≤ (H.star x).card := by
    intro x hx i hxi
    have hex : ∀ y : ↥(H.edge i), ∃ j, x ∈ H.edge j ∧ y.val ∈ H.edge j := by
      intro y
      have hyv : y.val ∈ H.verts := H.edge_subset_verts i y.property
      have hxy : x ≠ y.val := fun h => hxi (h ▸ y.property)
      exact (hunique x y.val hx hyv hxy).exists
    choose f hf using hex
    have hle := Finset.card_le_card_of_injOn
      (s := (Finset.univ : Finset ↥(H.edge i))) (t := H.star x) f
      (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf y).1⟩) (by
        intro a _ b _ hEq
        by_contra hne
        have hvalne : a.val ≠ b.val := fun h => hne (Subtype.ext h)
        have h1 : a.val ∈ H.edge i ∧ b.val ∈ H.edge i :=
          ⟨a.property, b.property⟩
        have h2 : a.val ∈ H.edge (f a) ∧ b.val ∈ H.edge (f a) :=
          ⟨(hf a).2, hEq.symm ▸ (hf b).2⟩
        have hij : i = f a :=
          (hunique a.val b.val (H.edge_subset_verts i a.property)
            (H.edge_subset_verts i b.property) hvalne).unique h1 h2
        exact hxi (hij ▸ (hf a).1))
    rwa [Finset.card_univ, Fintype.card_coe] at hle
  -- Cardinality of the non-incidences.
  have hcardfilterX : ∀ x ∈ H.verts,
      (Finset.univ.filter (fun i => x ∉ H.edge i)).card =
        Fintype.card ι - (H.star x).card := by
    intro x _
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (p := fun i => x ∈ H.edge i)
    rw [Finset.card_univ] at h
    show (Finset.univ.filter (fun i => x ∉ H.edge i)).card =
      Fintype.card ι - (Finset.univ.filter (fun i => x ∈ H.edge i)).card
    omega
  have hn0 : (0 : ℝ) < (H.order : ℝ) := by
    obtain ⟨i0⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hle := Finset.card_le_card (H.edge_subset_verts i0)
    have h2i := hcard2 i0
    have hpos : 0 < H.verts.card := by omega
    show (0 : ℝ) < (H.verts.card : ℝ)
    exact_mod_cast hpos
  have hmnR : (Fintype.card ι : ℝ) < (H.order : ℝ) := by
    exact_mod_cast hmn
  have hmd : ∀ x ∈ H.verts, ((H.star x).card : ℝ) < (Fintype.card ι : ℝ) := by
    intro x hx
    exact_mod_cast hF2 x hx
  -- Both reciprocal sums equal `1`.
  have hA : (∑ x ∈ H.verts, ∑ i, if x ∉ H.edge i then
      (1 : ℝ) / ((H.order : ℝ) * ((Fintype.card ι : ℝ) - (H.star x).card))
      else 0) = 1 := by
    have hinner : ∀ x ∈ H.verts, (∑ i, if x ∉ H.edge i then
        (1 : ℝ) / ((H.order : ℝ) * ((Fintype.card ι : ℝ) - (H.star x).card))
        else 0) = 1 / (H.order : ℝ) := by
      intro x hx
      rw [← Finset.sum_filter, Finset.sum_const, hcardfilterX x hx,
        nsmul_eq_mul, Nat.cast_sub (le_of_lt (hF2 x hx))]
      have hd0 : ((Fintype.card ι : ℝ) - (H.star x).card) ≠ 0 :=
        ne_of_gt (sub_pos.mpr (hmd x hx))
      have hn0' : ((H.order : ℝ)) ≠ 0 := ne_of_gt hn0
      field_simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    show ((H.verts.card : ℝ)) * (1 / ((H.verts.card : ℝ))) = 1
    have hne : ((H.verts.card : ℝ)) ≠ 0 := by
      have hpos : 0 < H.verts.card := by
        obtain ⟨i0⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
        have hle := Finset.card_le_card (H.edge_subset_verts i0)
        have h2i := hcard2 i0
        omega
      exact_mod_cast ne_of_gt hpos
    field_simp
  have hB : (∑ x ∈ H.verts, ∑ i, if x ∉ H.edge i then
      (1 : ℝ) / ((Fintype.card ι : ℝ) * ((H.order : ℝ) - (H.edge i).card))
      else 0) = 1 := by
    rw [Finset.sum_comm]
    have hinner : ∀ i, (∑ x ∈ H.verts, if x ∉ H.edge i then
        (1 : ℝ) / ((Fintype.card ι : ℝ) * ((H.order : ℝ) - (H.edge i).card))
        else 0) = 1 / (Fintype.card ι : ℝ) := by
      intro i
      rw [← Finset.sum_filter, Finset.sum_const]
      have hfiltereq : H.verts.filter (fun x => x ∈ H.edge i) = H.edge i := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun hx => hx.2, fun hx => ⟨H.edge_subset_verts i hx, hx⟩⟩
      have hcardfilter : (H.verts.filter (fun x => x ∉ H.edge i)).card =
          H.order - (H.edge i).card := by
        have h := Finset.card_filter_add_card_filter_not
          (s := H.verts) (p := fun x => x ∈ H.edge i)
        rw [hfiltereq] at h
        show (H.verts.filter (fun x => x ∉ H.edge i)).card =
          H.verts.card - (H.edge i).card
        omega
      rw [hcardfilter, nsmul_eq_mul]
      have hssub : H.edge i ⊂ H.verts :=
        Finset.ssubset_iff_subset_ne.mpr ⟨H.edge_subset_verts i, hF3 i⟩
      have hcardlt : (H.edge i).card < H.order :=
        Finset.card_lt_card hssub
      have hcast : ((H.order - (H.edge i).card : ℕ) : ℝ) =
          (H.order : ℝ) - (H.edge i).card :=
        Nat.cast_sub (le_of_lt hcardlt)
      rw [hcast]
      have hd0 : ((H.order : ℝ) - (H.edge i).card) ≠ 0 :=
        ne_of_gt (sub_pos.mpr (by exact_mod_cast hcardlt))
      have hm0 : ((Fintype.card ι : ℝ)) ≠ 0 := by
        exact_mod_cast (by omega : (0 : ℕ) < Fintype.card ι).ne'
      field_simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hm0 : ((Fintype.card ι : ℝ)) ≠ 0 := by
      exact_mod_cast (by omega : (0 : ℕ) < Fintype.card ι).ne'
    field_simp
  -- Termwise strict inequality on non-incidences.
  have hterm : ∀ x ∈ H.verts, ∀ i, x ∉ H.edge i →
      (1 : ℝ) / ((Fintype.card ι : ℝ) * ((H.order : ℝ) - (H.edge i).card)) <
        (1 : ℝ) / ((H.order : ℝ) * ((Fintype.card ι : ℝ) - (H.star x).card)) := by
    intro x hx i hxi
    have hF1' : ((H.edge i).card : ℝ) ≤ (H.star x).card := by
      exact_mod_cast hF1 x hx i hxi
    have hden1 : (0 : ℝ) < (H.order : ℝ) *
        ((Fintype.card ι : ℝ) - (H.star x).card) :=
      mul_pos hn0 (sub_pos.mpr (hmd x hx))
    have hdenlt : (H.order : ℝ) * ((Fintype.card ι : ℝ) - (H.star x).card) <
        (Fintype.card ι : ℝ) * ((H.order : ℝ) - (H.edge i).card) := by
      have hpos2 : (0 : ℝ) < ((H.order : ℝ) - (Fintype.card ι : ℝ)) *
          (H.edge i).card :=
        mul_pos (sub_pos.mpr hmnR)
          (by exact_mod_cast (by have h2i := hcard2 i; omega :
            (0 : ℕ) < (H.edge i).card))
      have hnn : (0 : ℝ) ≤ (H.order : ℝ) *
          ((H.star x).card - (H.edge i).card) :=
        mul_nonneg (le_of_lt hn0) (sub_nonneg.mpr hF1')
      nlinarith [hpos2, hnn]
    exact one_div_lt_one_div_of_lt hden1 hdenlt
  have hAB : (∑ x ∈ H.verts, ∑ i, if x ∉ H.edge i then
        (1 : ℝ) / ((Fintype.card ι : ℝ) * ((H.order : ℝ) - (H.edge i).card))
        else 0) <
      (∑ x ∈ H.verts, ∑ i, if x ∉ H.edge i then
        (1 : ℝ) / ((H.order : ℝ) * ((Fintype.card ι : ℝ) - (H.star x).card))
        else 0) := by
    simp only [← Finset.sum_filter]
    apply Finset.sum_lt_sum_of_nonempty
    · obtain ⟨i0⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v, hv⟩ := Finset.card_pos.mp
        (show 0 < (H.edge i0).card by have h2i := hcard2 i0; omega)
      exact ⟨v, H.edge_subset_verts i0 hv⟩
    · intro x hx
      apply Finset.sum_lt_sum_of_nonempty
      · rw [← Finset.card_pos, hcardfilterX x hx]
        have h2 := hF2 x hx
        omega
      · intro i hi
        exact hterm x hx i (Finset.mem_filter.mp hi).2
  rw [hA, hB] at hAB
  exact (lt_irrefl (1 : ℝ)) hAB

end FinsetViews

end MultiHypergraph

end Bretto
