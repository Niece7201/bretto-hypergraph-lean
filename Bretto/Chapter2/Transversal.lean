import Bretto.Chapter2.Helly

import Bretto.Meta.Tag
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Chapter 2: transversals, matchings and the König property (§§2.5–2.6)

Includes Lemma 2.2 (`ν ≤ τ`, `ρ = τ(H*)`, `α' = ν(H*)`). Split out of the
former `Bretto/Defs.lean`. Declaration names are unchanged.
-/

namespace Bretto

universe u v w

namespace MultiHypergraph

variable {V : Type u} {ι : Type v} [Fintype ι]

section FinsetViews

variable [DecidableEq V]

/-! ### §2.5 Stable, transversal, matching -/

/-- A stable (independent) set (§2.5, p. 37): contains no hyperedge. -/
def IsStableSet (H : MultiHypergraph V ι) (A : Finset V) : Prop :=
  A ⊆ H.verts ∧ ∀ i, ¬ (H.edge i ⊆ A)

/-- A strong stable set (§2.5, p. 37): meets every hyperedge in at most one
vertex. -/
def IsStrongStableSet (H : MultiHypergraph V ι) (A : Finset V) : Prop :=
  A ⊆ H.verts ∧ ∀ i, (A ∩ H.edge i).card ≤ 1

/-- A transversal (§2.5, p. 37): meets every hyperedge. -/
def IsTransversal (H : MultiHypergraph V ι) (B : Finset V) : Prop :=
  ∀ i, (B ∩ H.edge i).Nonempty

/-- A matching (§2.5, p. 37): pairwise disjoint hyperedges. -/
def IsMatching (H : MultiHypergraph V ι) (M : Finset ι) : Prop :=
  ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (H.edge i) (H.edge j)

/-- A hyperedge cover (§2.5, p. 37): hyperedges whose union is the vertex
finset. -/
def IsHyperedgeCover (H : MultiHypergraph V ι) (J : Finset ι) : Prop :=
  J.biUnion H.edge = H.verts

/-- The stability number `α(H)` (§2.5, p. 37). -/
noncomputable def stabilityNumber (H : MultiHypergraph V ι) : ℕ :=
  (@Finset.filter (Finset V) (fun A => H.IsStableSet A)
    (fun _ => Classical.propDecidable _) H.verts.powerset).sup Finset.card

/-- The strong stability number `α'(H)` (§2.5, p. 37). -/
noncomputable def strongStabilityNumber (H : MultiHypergraph V ι) : ℕ :=
  (@Finset.filter (Finset V) (fun A => H.IsStrongStableSet A)
    (fun _ => Classical.propDecidable _) H.verts.powerset).sup Finset.card

/-- The transversal number `τ(H)` (§2.5, p. 37); `0` by convention when no
transversal exists (e.g. an empty hyperedge is present). -/
noncomputable def transversalNumber (H : MultiHypergraph V ι) : ℕ :=
  (((@Finset.filter (Finset V) (fun B => H.IsTransversal B)
    (fun _ => Classical.propDecidable _) H.verts.powerset).image
    Finset.card).min).getD 0

/-- The matching number `ν(H)` (§2.5, p. 37). -/
noncomputable def matchingNumber (H : MultiHypergraph V ι) : ℕ :=
  (@Finset.filter (Finset ι) (fun M => H.IsMatching M)
    (fun _ => Classical.propDecidable _) Finset.univ).sup Finset.card

/-- The hyperedge covering number `ρ(H)` (§2.5, p. 37); `0` by convention
when no cover exists. -/
noncomputable def coveringNumber (H : MultiHypergraph V ι) : ℕ :=
  (((@Finset.filter (Finset ι) (fun J => H.IsHyperedgeCover J)
    (fun _ => Classical.propDecidable _) Finset.univ).image
    Finset.card).min).getD 0

/-! ### §2.6 König property -/

/-- The König property (§2.6, p. 39): `ν(H) = τ(H)`. -/
def HasKonigProperty (H : MultiHypergraph V ι) : Prop :=
  H.matchingNumber = H.transversalNumber

/-- The dual König property (§2.6, p. 39): `α'(H) = ρ(H)`. -/
def HasDualKonigProperty (H : MultiHypergraph V ι) : Prop :=
  H.strongStabilityNumber = H.coveringNumber

/-! ### Lemma 2.2: `ν ≤ τ`, `ρ = τ(H*)`, `α'(H) = ν(H*)`, `α' ≤ ρ` -/

/-- A matching is no larger than any transversal (Lemma 2.2 proof, p. 38):
choose a point of the transversal in each matching edge; disjointness makes
the choice injective. -/
theorem matching_card_le_transversal_card {H : MultiHypergraph V ι}
    {M : Finset ι} {T : Finset V}
    (hM : H.IsMatching M) (hT : H.IsTransversal T) : M.card ≤ T.card := by
  classical
  have hex : ∀ i : ↥M, ∃ x, x ∈ T ∧ x ∈ H.edge i.val := by
    intro i
    obtain ⟨x, hx⟩ := hT i.val
    exact ⟨x, Finset.mem_inter.mp hx⟩
  choose f hfT hfe using hex
  have hle := Finset.card_le_card_of_injOn
    (s := (Finset.univ : Finset ↥M)) (t := T) f
    (fun i _ => hfT i) (by
      intro a _ b _ hEq
      by_contra hne
      have hvalne : a.val ≠ b.val := fun h => hne (Subtype.ext h)
      have hdisj := hM a.val a.property b.val b.property hvalne
      exact Finset.disjoint_left.mp hdisj (hfe a) (hEq.symm ▸ hfe b))
  rwa [Finset.card_univ, Fintype.card_coe] at hle

/-- The vertex finset itself is a transversal when no edge is empty. -/
theorem IsTransversal.verts_self {H : MultiHypergraph V ι}
    (hne : ∀ i, (H.edge i).Nonempty) : H.IsTransversal H.verts := by
  intro i
  obtain ⟨x, hx⟩ := hne i
  exact ⟨x, Finset.mem_inter.mpr ⟨H.edge_subset_verts i hx, hx⟩⟩

/-- The transversal number is attained (when no edge is empty). -/
theorem exists_transversal_card_eq {H : MultiHypergraph V ι}
    (hne : ∀ i, (H.edge i).Nonempty) :
    ∃ T, H.IsTransversal T ∧ T ⊆ H.verts ∧ T.card = H.transversalNumber := by
  classical
  have himgne : ((H.verts.powerset.filter fun T => H.IsTransversal T).image
      Finset.card).Nonempty :=
    ⟨H.verts.card, Finset.mem_image.mpr ⟨H.verts,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
        IsTransversal.verts_self hne⟩, rfl⟩⟩
  obtain ⟨T, hT, hTcard⟩ :=
    Finset.mem_image.mp (Finset.min'_mem _ himgne)
  refine ⟨T, (Finset.mem_filter.mp hT).2,
    Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1, ?_⟩
  unfold transversalNumber
  rw [hTcard, ← Finset.coe_min' himgne]
  rfl

/-- The transversal number bounds every transversal from below among subsets
of the vertex finset. -/
theorem transversalNumber_le_of_isTransversal {H : MultiHypergraph V ι}
    {T : Finset V} (hTsub : T ⊆ H.verts) (hT : H.IsTransversal T) :
    H.transversalNumber ≤ T.card := by
  classical
  have himgne : ((H.verts.powerset.filter fun T => H.IsTransversal T).image
      Finset.card).Nonempty :=
    ⟨T.card, Finset.mem_image.mpr ⟨T,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTsub, hT⟩, rfl⟩⟩
  have hτ : H.transversalNumber = ((H.verts.powerset.filter
      fun T => H.IsTransversal T).image Finset.card).min' himgne := by
    unfold transversalNumber
    rw [← Finset.coe_min' himgne]
    rfl
  rw [hτ]
  exact Finset.min'_le _ _
    (Finset.mem_image.mpr ⟨T,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTsub, hT⟩, rfl⟩)

/-- Lemma 2.2(i) (§2.5, p. 38): `ν(H) ≤ τ(H)` when no hyperedge is empty. -/
@[bretto "B2.2-lemma-nu-tau" (page := 38) (status := proved) (fidelity := faithful) (note := "Lemma 2.2 part 1")]
theorem matchingNumber_le_transversalNumber {H : MultiHypergraph V ι}
    (hne : ∀ i, (H.edge i).Nonempty) :
    H.matchingNumber ≤ H.transversalNumber := by
  classical
  obtain ⟨T, hT, -, hTcard⟩ := exists_transversal_card_eq hne
  unfold matchingNumber
  rw [← hTcard]
  apply Finset.sup_le
  intro M hM
  exact matching_card_le_transversal_card (Finset.mem_filter.mp hM).2 hT

/-- The full index finset is a cover iff there is no isolated vertex. -/
theorem IsHyperedgeCover.univ_iff {H : MultiHypergraph V ι} :
    H.IsHyperedgeCover Finset.univ ↔ H.IsWithoutIsolatedVertex := by
  unfold IsHyperedgeCover IsWithoutIsolatedVertex edgeUnion
  rfl

/-- The covering number is attained when there is no isolated vertex. -/
theorem exists_cover_card_eq {H : MultiHypergraph V ι}
    (hiso : H.IsWithoutIsolatedVertex) :
    ∃ J, H.IsHyperedgeCover J ∧ J.card = H.coveringNumber := by
  classical
  have hcov : H.IsHyperedgeCover Finset.univ :=
    IsHyperedgeCover.univ_iff.mpr hiso
  have himgne : ((Finset.univ.filter fun J => H.IsHyperedgeCover J).image
      Finset.card).Nonempty :=
    ⟨Finset.univ.card, Finset.mem_image.mpr ⟨Finset.univ,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov⟩, rfl⟩⟩
  obtain ⟨J, hJ, hJcard⟩ :=
    Finset.mem_image.mp (Finset.min'_mem _ himgne)
  refine ⟨J, (Finset.mem_filter.mp hJ).2, ?_⟩
  unfold coveringNumber
  rw [hJcard, ← Finset.coe_min' himgne]
  rfl

/-- The covering number bounds every cover from below. -/
theorem coveringNumber_le_of_isHyperedgeCover {H : MultiHypergraph V ι}
    {J : Finset ι} (hJ : H.IsHyperedgeCover J) :
    H.coveringNumber ≤ J.card := by
  classical
  have himgne : ((Finset.univ.filter fun J => H.IsHyperedgeCover J).image
      Finset.card).Nonempty :=
    ⟨J.card, Finset.mem_image.mpr ⟨J,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩, rfl⟩⟩
  have hρ : H.coveringNumber = ((Finset.univ.filter
      fun J => H.IsHyperedgeCover J).image Finset.card).min' himgne := by
    unfold coveringNumber
    rw [← Finset.coe_min' himgne]
    rfl
  rw [hρ]
  exact Finset.min'_le _ _
    (Finset.mem_image.mpr ⟨J,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩, rfl⟩)

/-- Covers of `H` are exactly transversals of the dual (§2.5, p. 38). -/
theorem isHyperedgeCover_iff_isTransversal_dual {H : MultiHypergraph V ι}
    [DecidableEq ι] (J : Finset ι) :
    H.IsHyperedgeCover J ↔ (H.dual).IsTransversal J := by
  constructor
  · intro hcov x
    have hx : x.val ∈ J.biUnion H.edge := by
      rw [hcov]
      exact x.property
    obtain ⟨j, hjJ, hjx⟩ := Finset.mem_biUnion.mp hx
    exact ⟨j, Finset.mem_inter.mpr ⟨hjJ,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjx⟩⟩⟩
  · intro htrans
    show J.biUnion H.edge = H.verts
    ext v
    constructor
    · intro hv
      obtain ⟨j, -, hjv⟩ := Finset.mem_biUnion.mp hv
      exact H.edge_subset_verts j hjv
    · intro hv
      obtain ⟨j, hj⟩ := htrans ⟨v, hv⟩
      have hj2 := Finset.mem_inter.mp hj
      exact Finset.mem_biUnion.mpr ⟨j, hj2.1, (Finset.mem_filter.mp hj2.2).2⟩

/-- Dual edges are nonempty when there is no isolated vertex. -/
theorem dual_edgeDegree_pos {H : MultiHypergraph V ι}
    (hiso : H.IsWithoutIsolatedVertex) (x : ↥H.verts) :
    (H.dual.edge x).Nonempty := by
  have hx : x.val ∈ H.edgeUnion := by
    rw [hiso]
    exact x.property
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Lemma 2.2(ii) (§2.5, p. 38): `ρ(H) = τ(H*)`, for `H` without isolated
vertex. -/
@[bretto "B2.2-lemma-rho" (page := 38) (status := proved) (fidelity := faithful) (note := "Lemma 2.2 part 2")]
theorem coveringNumber_eq_transversalNumber_dual (H : MultiHypergraph V ι)
    [DecidableEq ι] (hiso : H.IsWithoutIsolatedVertex) :
    H.coveringNumber = (H.dual).transversalNumber := by
  apply le_antisymm
  · obtain ⟨J, hJ, -, hJcard⟩ := exists_transversal_card_eq (H := H.dual)
      (fun x => dual_edgeDegree_pos hiso x)
    rw [← hJcard]
    exact coveringNumber_le_of_isHyperedgeCover
      ((isHyperedgeCover_iff_isTransversal_dual J).mpr hJ)
  · obtain ⟨J, hJ, hJcard⟩ := exists_cover_card_eq hiso
    rw [← hJcard]
    exact transversalNumber_le_of_isTransversal (Finset.subset_univ J)
      ((isHyperedgeCover_iff_isTransversal_dual J).mp hJ)

/-- Lemma 2.2(iii) (§2.5, p. 38): `α'(H) = ν(H*)`. -/
@[bretto "B2.2-lemma-alpha" (page := 38) (status := proved) (fidelity := faithful) (note := "Lemma 2.2 part 3")]
theorem strongStabilityNumber_eq_matchingNumber_dual (H : MultiHypergraph V ι)
    [DecidableEq ι] :
    H.strongStabilityNumber = (H.dual).matchingNumber := by
  classical
  apply le_antisymm
  · unfold strongStabilityNumber
    apply Finset.sup_le
    intro S hS
    obtain ⟨hSsub, hSstrong⟩ := (Finset.mem_filter.mp hS).2
    have hcard : (H.verts.attach.filter (fun x => x.val ∈ S)).card = S.card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      congr 1
      ext v
      simp only [Finset.mem_image, Finset.mem_attach, Finset.mem_filter, true_and]
      constructor
      · rintro ⟨x, hxS, rfl⟩
        exact hxS
      · intro hv
        exact ⟨⟨v, hSsub hv⟩, hv, rfl⟩
    have hmatch : (H.dual).IsMatching
        (H.verts.attach.filter (fun x => x.val ∈ S)) := by
      intro x hx y hy hxy
      rw [Finset.disjoint_left]
      intro i hi hj
      have hxS : x.val ∈ S := (Finset.mem_filter.mp hx).2
      have hyS : y.val ∈ S := (Finset.mem_filter.mp hy).2
      have hxi : x.val ∈ H.edge i := (Finset.mem_filter.mp hi).2
      have hyi : y.val ∈ H.edge i := (Finset.mem_filter.mp hj).2
      have hvalne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
      have h2 : 1 < (S ∩ H.edge i).card :=
        Finset.one_lt_card.mpr ⟨x.val, Finset.mem_inter.mpr ⟨hxS, hxi⟩,
          y.val, Finset.mem_inter.mpr ⟨hyS, hyi⟩, hvalne⟩
      have hle := hSstrong i
      omega
    unfold matchingNumber
    rw [← hcard]
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch⟩)
  · unfold matchingNumber
    apply Finset.sup_le
    intro J hJ
    have hmatch := (Finset.mem_filter.mp hJ).2
    have hcard : (J.image Subtype.val).card = J.card :=
      Finset.card_image_of_injective J Subtype.val_injective
    have hstrong : H.IsStrongStableSet (J.image Subtype.val) := by
      refine ⟨Finset.image_subset_iff.mpr (fun x _ => x.property), ?_⟩
      intro i
      by_contra hgt
      rw [not_le] at hgt
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
      obtain ⟨x, hxJ, hux⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).1
      obtain ⟨y, hyJ, hvy⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).1
      have hui : u ∈ H.edge i := (Finset.mem_inter.mp hu).2
      have hvi : v ∈ H.edge i := (Finset.mem_inter.mp hv).2
      have hxy : x ≠ y := by
        intro h
        apply huv
        rw [← hux, ← hvy, h]
      have hdisj := hmatch x hxJ y hyJ hxy
      have hxi : x.val ∈ H.edge i := hux.symm ▸ hui
      have hyi : y.val ∈ H.edge i := hvy.symm ▸ hvi
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyi⟩)
    rw [← hcard]
    unfold strongStabilityNumber
    exact Finset.le_sup (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hstrong.1, hstrong⟩)

/-- Lemma 2.2(iv) (§2.5, p. 38): `α'(H) ≤ ρ(H)`, for `H` without isolated
vertex. -/
@[bretto "B2.2-lemma-iv" (page := 38) (status := proved) (fidelity := strengthenedHyp)
  (note := "Lemma 2.2 part 4; adds no-isolated-vertex hypothesis")]
theorem strongStability_le_coveringNumber (H : MultiHypergraph V ι)
    [DecidableEq ι] (hiso : H.IsWithoutIsolatedVertex) :
    H.strongStabilityNumber ≤ H.coveringNumber := by
  rw [strongStabilityNumber_eq_matchingNumber_dual,
    coveringNumber_eq_transversalNumber_dual H hiso]
  exact matchingNumber_le_transversalNumber (fun x => dual_edgeDegree_pos hiso x)

/-- The dual König property is the König property of the dual (§2.6, p. 39,
via Lemma 2.2(ii)–(iii)). -/
theorem hasDualKonigProperty_iff (H : MultiHypergraph V ι) [DecidableEq ι]
    (hiso : H.IsWithoutIsolatedVertex) :
    H.HasDualKonigProperty ↔ (H.dual).HasKonigProperty := by
  unfold HasDualKonigProperty HasKonigProperty
  rw [strongStabilityNumber_eq_matchingNumber_dual,
    coveringNumber_eq_transversalNumber_dual H hiso]

/-- Every 2-section clique extends to a maximal one (finite extension). -/
theorem exists_isMaximalTwoSectionClique_sup {H : MultiHypergraph V ι}
    {C : Finset V} (hC : H.IsTwoSectionClique C) :
    ∃ K, H.IsMaximalTwoSectionClique K ∧ C ⊆ K := by
  classical
  have hSne : (H.verts.powerset.filter
      fun K => C ⊆ K ∧ H.IsTwoSectionClique K).Nonempty :=
    ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC.1,
      Finset.Subset.rfl, hC⟩⟩
  obtain ⟨K, hK, hKmaxcard⟩ :=
    Finset.exists_max_image _ Finset.card hSne
  obtain ⟨hCK, hKclique⟩ := (Finset.mem_filter.mp hK).2
  refine ⟨K, ⟨hKclique, ?_⟩, hCK⟩
  intro C' hC'clique hKC'
  have hC'mem : C' ∈ H.verts.powerset.filter
      (fun K => C ⊆ K ∧ H.IsTwoSectionClique K) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC'clique.1,
      hCK.trans hKC', hC'clique⟩
  exact (Finset.eq_of_subset_of_card_le hKC' (hKmaxcard C' hC'mem)).ge

omit [DecidableEq V] in
/-- Every hyperedge is a clique of the 2-section. -/
theorem IsTwoSectionClique.edge {H : MultiHypergraph V ι} (i : ι) :
    H.IsTwoSectionClique (H.edge i) :=
  ⟨H.edge_subset_verts i, fun _x hx _y hy _ => ⟨i, hx, hy⟩⟩

/-- A conformal hypergraph is exactly one whose maximal 2-section cliques are
the inclusion-maximal hyperedge values (equality of the two predicates). -/
theorem isConformal_iff_maximalClique_iff_maximalHyperedge
    (H : MultiHypergraph V ι) [DecidableEq ι] :
    H.IsConformal ↔
      ∀ C : Finset V,
        H.IsMaximalTwoSectionClique C ↔ IsMaximalHyperedge H C := by
  constructor
  · intro hconf C
    constructor
    · intro hC
      obtain ⟨i, hi⟩ := hconf C hC
      refine ⟨⟨i, hi⟩, ?_⟩
      intro j hsub
      have hclique : H.IsTwoSectionClique (H.edge j) := IsTwoSectionClique.edge j
      exact hC.2 (H.edge j) hclique hsub
    · intro hmax
      obtain ⟨⟨i, hi⟩, hmaxle⟩ := hmax
      have hclique : H.IsTwoSectionClique C := by
        rw [← hi]; exact IsTwoSectionClique.edge i
      refine ⟨hclique, ?_⟩
      intro C' hC' hsub
      obtain ⟨K, hKmax, hC'K⟩ := exists_isMaximalTwoSectionClique_sup hC'
      obtain ⟨k, hk⟩ := hconf K hKmax
      have hCK : C ⊆ H.edge k := by rw [hk]; exact hsub.trans hC'K
      have hle : H.edge k ⊆ C := hmaxle k hCK
      have hKC : K ⊆ C := by rw [← hk]; exact hle
      exact hC'K.trans hKC
  · intro heq C hC
    have hmax : IsMaximalHyperedge H C := (heq C).mp hC
    exact hmax.1

/-- A clique of the line graph `L(H)` is a pairwise-intersecting family of
edge indices. -/
theorem lineGraph_isTwoSectionClique_iff {H : MultiHypergraph V ι}
    [DecidableEq ι] (C : Finset ι) :
    H.lineGraph.IsTwoSectionClique C ↔
      ∀ i ∈ C, ∀ j ∈ C, i ≠ j → (H.edge i ∩ H.edge j).Nonempty := by
  constructor
  · intro hC i hi j hj hij
    obtain ⟨p, hip, hjp⟩ := hC.2 i hi j hj hij
    obtain ⟨hcard, a, b, hab, hpab, hinter⟩ :=
      (Finset.mem_filter.mp p.property).2
    have hpval : p.val = {a, b} := hpab
    have hi' : i ∈ ({a, b} : Finset ι) := by rw [← hpval]; exact hip
    have hj' : j ∈ ({a, b} : Finset ι) := by rw [← hpval]; exact hjp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact absurd rfl hij
    · exact hinter
    · rw [Finset.inter_comm]; exact hinter
    · exact absurd rfl hij
  · intro hpair
    refine ⟨Finset.subset_univ _, ?_⟩
    intro i hi j hj hij
    have hinter := hpair i hi j hj hij
    have hpairmem : ({i, j} : Finset ι) ∈
        Finset.univ.powerset.filter (fun p : Finset ι =>
          p.card = 2 ∧ ∃ a b, a ≠ b ∧ p = {a, b} ∧
            (H.edge a ∩ H.edge b).Nonempty) := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      exact ⟨Finset.card_pair hij, i, j, hij, rfl, hinter⟩
    refine ⟨⟨{i, j}, hpairmem⟩, ?_, ?_⟩
    · show i ∈ ({i, j} : Finset ι); simp
    · show j ∈ ({i, j} : Finset ι); simp

/-- Cliques of the line graph `L(H)` and of the dual 2-section `[H*]₂` are the
same families (the isomorphism of Proposition 2.7 is the identity on the edge
index set). -/
theorem dual_isTwoSectionClique_iff_lineGraph {H : MultiHypergraph V ι}
    [DecidableEq ι] (C : Finset ι) :
    (H.dual).IsTwoSectionClique C ↔ H.lineGraph.IsTwoSectionClique C := by
  rw [lineGraph_isTwoSectionClique_iff]
  constructor
  · intro hC i hi j hj hij
    obtain ⟨z, hzi, hzj⟩ := hC.2 i hi j hj hij
    exact ⟨z.val, Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp hzi).2, (Finset.mem_filter.mp hzj).2⟩⟩
  · intro hpair
    refine ⟨Finset.subset_univ _, ?_⟩
    intro i hi j hj hij
    obtain ⟨z, hz⟩ := hpair i hi j hj hij
    obtain ⟨hzi, hzj⟩ := Finset.mem_inter.mp hz
    refine ⟨⟨z, H.edge_subset_verts i hzi⟩, ?_, ?_⟩
    · show i ∈ H.star z
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩
    · show j ∈ H.star z
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzj⟩

/-- Maximal cliques of `L(H)` and of `[H*]₂` coincide (as subsets of the edge
index set). -/
theorem dual_isMaximalTwoSectionClique_iff_lineGraph {H : MultiHypergraph V ι}
    [DecidableEq ι] (C : Finset ι) :
    (H.dual).IsMaximalTwoSectionClique C ↔
      H.lineGraph.IsMaximalTwoSectionClique C := by
  unfold IsMaximalTwoSectionClique
  rw [dual_isTwoSectionClique_iff_lineGraph C]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro C' hC' hsub
    exact h.2 C' ((dual_isTwoSectionClique_iff_lineGraph C').mpr hC') hsub
  · intro h
    refine ⟨h.1, ?_⟩
    intro C' hC' hsub
    exact h.2 C' ((dual_isTwoSectionClique_iff_lineGraph C').mp hC') hsub

/-- Proposition 2.6 for Helly versus conformality of the dual, in the
clique/star form: for a hypergraph without empty hyperedges, `H` is Helly iff
`H*` is conformal. (The no-empty-edge hypothesis is needed: a single empty
edge on one vertex is Helly but its dual is not conformal.) -/
theorem isHelly_iff_isConformal_dual {H : MultiHypergraph V ι} [DecidableEq ι]
    (hne : ∀ i, (H.edge i).Nonempty) :
    H.IsHelly ↔ (H.dual).IsConformal := by
  constructor
  · intro hHelly C hCmax
    have hinter : H.IsIntersectingFamily C := by
      intro i hi j hj
      by_cases hij : i = j
      · subst hij
        obtain ⟨z, hz⟩ := hne i
        exact ⟨z, Finset.mem_inter.mpr ⟨hz, hz⟩⟩
      · have hCline : H.lineGraph.IsTwoSectionClique C :=
          (dual_isTwoSectionClique_iff_lineGraph C).mp hCmax.1
        exact (lineGraph_isTwoSectionClique_iff C).mp hCline i hi j hj hij
    obtain ⟨x, hx⟩ := hHelly C hinter
    have hxall : ∀ i ∈ C, x ∈ H.edge i := fun i hi =>
      (Finset.mem_filter.mp hx).2 ⟨i, hi⟩
    have hxverts : x ∈ H.verts := (Finset.mem_filter.mp hx).1
    refine ⟨⟨x, hxverts⟩, ?_⟩
    have hsub : C ⊆ H.star x := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxall i hi⟩
    have hstar_dual : (H.dual).IsTwoSectionClique (H.star x) := by
      rw [dual_isTwoSectionClique_iff_lineGraph, lineGraph_isTwoSectionClique_iff]
      intro i hi j hj _
      have hxi : x ∈ H.edge i := (Finset.mem_filter.mp hi).2
      have hxj : x ∈ H.edge j := (Finset.mem_filter.mp hj).2
      exact ⟨x, Finset.mem_inter.mpr ⟨hxi, hxj⟩⟩
    have hle := hCmax.2 (H.star x) hstar_dual hsub
    show H.dual.edge ⟨x, hxverts⟩ = C
    show H.star x = C
    exact Finset.Subset.antisymm hle hsub
  · intro hconf J hJ
    by_cases hJne : J.Nonempty
    · have hJclique : (H.dual).IsTwoSectionClique J := by
        rw [dual_isTwoSectionClique_iff_lineGraph, lineGraph_isTwoSectionClique_iff]
        intro i hi j hj hij
        exact hJ i hi j hj
      obtain ⟨K, hKmax, hJK⟩ := exists_isMaximalTwoSectionClique_sup hJclique
      obtain ⟨x, hxeq⟩ := hconf K hKmax
      have hJstar : J ⊆ H.star x.val := by
        change J ⊆ H.dual.edge x
        rw [hxeq]
        exact hJK
      refine ⟨x.val, Finset.mem_filter.mpr ⟨x.property, ?_⟩⟩
      intro j
      have hjstar : j.val ∈ H.star x.val := hJstar j.property
      exact (Finset.mem_filter.mp hjstar).2
    · have hJempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJne
      have hemptyclique : (H.dual).IsTwoSectionClique (∅ : Finset ι) := by
        refine ⟨Finset.empty_subset _, ?_⟩
        intro x hx
        exact absurd hx (Finset.notMem_empty _)
      obtain ⟨K, hKmax, _⟩ := exists_isMaximalTwoSectionClique_sup hemptyclique
      obtain ⟨x, _⟩ := hconf K hKmax
      refine ⟨x.val, Finset.mem_filter.mpr ⟨x.property, ?_⟩⟩
      intro j
      rw [hJempty] at j
      exact absurd j.property (Finset.notMem_empty _)

/-- Proposition 2.6 (§2.4, p. 36): `H` is conformal iff its dual has the Helly
property. Bretto's statement needs two side conditions in our generality:
nonempty edge index (forward, empty family) and no isolated vertex
(backward, singleton maximal cliques at isolated vertices). -/
@[bretto "B2.6-prop" (page := 36) (status := proved) (fidelity := strengthenedHyp) (note := "side conditions made explicit (GAPS 13/16)")]
theorem isConformal_iff_isHelly_dual {H : MultiHypergraph V ι} [DecidableEq ι]
    [Nonempty ι] (hiso : H.IsWithoutIsolatedVertex) :
    H.IsConformal ↔ (H.dual).IsHelly := by
  constructor
  · intro hconf J hJ
    by_cases hJne : J.Nonempty
    · have hCclique : H.IsTwoSectionClique (J.image Subtype.val) := by
        refine ⟨Finset.image_subset_iff.mpr (fun x _ => x.property), ?_⟩
        intro u hu v hv huv
        obtain ⟨x, hxJ, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨y, hyJ, rfl⟩ := Finset.mem_image.mp hv
        have hxy : x ≠ y := fun h => huv (by rw [h])
        obtain ⟨i, hi⟩ := hJ x hxJ y hyJ
        exact ⟨i, (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2,
          (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2⟩
      obtain ⟨K, hKmax, hCK⟩ := exists_isMaximalTwoSectionClique_sup hCclique
      obtain ⟨e, he⟩ := hconf K hKmax
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩⟩
      intro x
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
      have hmem : x.val.val ∈ K :=
        hCK (Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩)
      exact he.symm ▸ hmem
    · obtain ⟨i0⟩ := ‹Nonempty ι›
      refine ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, ?_⟩⟩
      intro x
      rw [Finset.not_nonempty_iff_eq_empty.mp hJne] at x
      exact absurd x.property (Finset.notMem_empty _)
  · intro hHelly C hCmax
    have hJint : (H.dual).IsIntersectingFamily
        (H.verts.attach.filter (fun x => x.val ∈ C)) := by
      intro x hx y hy
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨i, hi⟩ := dual_edgeDegree_pos hiso x
        exact ⟨i, Finset.mem_inter.mpr ⟨hi, hi⟩⟩
      · have hxC : x.val ∈ C := (Finset.mem_filter.mp hx).2
        have hyC : y.val ∈ C := (Finset.mem_filter.mp hy).2
        have hvalne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
        obtain ⟨i, hxi, hyi⟩ := hCmax.1.2 x.val hxC y.val hyC hvalne
        exact ⟨i, Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyi⟩⟩⟩
    obtain ⟨e, he⟩ := hHelly _ hJint
    have hKC : C ⊆ H.edge e := by
      intro v hv
      have hmem : e ∈ H.dual.edge ⟨v, hCmax.1.1 hv⟩ :=
        (Finset.mem_filter.mp he).2 ⟨⟨v, hCmax.1.1 hv⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv⟩⟩
      exact (Finset.mem_filter.mp hmem).2
    refine ⟨e, ?_⟩
    exact Finset.Subset.antisymm
      (hCmax.2 _ ⟨H.edge_subset_verts e, fun x hx y hy _ => ⟨e, hx, hy⟩⟩ hKC)
      hKC

/-- Proposition 2.7 (§2.4, p. 36): the line graph `L(H)` is isomorphic to the
2-section of the dual `[H*]₂`. -/
@[bretto "B2.7-iso" (page := 36) (status := defined) (fidelity := faithful)]
def lineGraphIsoDualTwoSection (H : MultiHypergraph V ι) [DecidableEq ι] :
    HypergraphIso (H.lineGraph) ((H.dual).twoSection) where
  vertEquiv := Equiv.refl _
  edgeEquiv :=
    ⟨fun p => ⟨p.val, by
      obtain ⟨hcard, i, j, hij, hp, hinter⟩ :=
        (Finset.mem_filter.mp p.property).2
      obtain ⟨v, hv⟩ := hinter
      obtain ⟨hvi, hvj⟩ := Finset.mem_inter.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        by rw [hp]; exact Finset.card_pair hij, ⟨v, H.edge_subset_verts i hvi⟩, ?_⟩
      rw [hp]
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩⟩,
     fun q => ⟨q.val, by
      obtain ⟨hcard, x, hxsub⟩ := (Finset.mem_filter.mp q.property).2
      obtain ⟨i, j, hij, hq⟩ := Finset.card_eq_two.mp hcard
      have hi : i ∈ H.star x.val :=
        hxsub (by rw [hq]; exact Finset.mem_insert_self i {j})
      have hj : j ∈ H.star x.val :=
        hxsub (by rw [hq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        by rw [hq]; exact Finset.card_pair hij, i, j, hij, hq,
        ⟨x.val, Finset.mem_inter.mpr
          ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩⟩⟩⟩,
     fun _ => rfl, fun _ => rfl⟩
  image_edge := fun p => by
    show p.val = (p.val).image id
    rw [Finset.image_id]

/-- Proposition 2.7(ii) (§2.4, p. 36): for a hypergraph without empty
hyperedge, `H` has the Helly property iff the inclusion-maximal hyperedges of
`H*` are exactly the maximal cliques of the line graph `L(H) ≃ [H*]₂`.
(Empty hyperedges break the equivalence: a single empty edge on a vertex is
Helly, while its dual's maximal clique `{e}` is not a maximal edge.) -/
@[bretto "B2.7-cliques" (page := 36) (status := proved) (fidelity := strengthenedHyp)
  (note := "Prop. 2.7(ii) second equivalence; no-empty-edge hypothesis explicit; ties to lineGraphIsoDualTwoSection (identity on vertices)")]
theorem isHelly_iff_forall_maximalHyperedge_dual_iff_maximalClique_lineGraph
    {H : MultiHypergraph V ι} [DecidableEq ι]
    (hne : ∀ i, (H.edge i).Nonempty) :
    H.IsHelly ↔
      ∀ C : Finset ι,
        IsMaximalHyperedge H.dual C ↔
          H.lineGraph.IsMaximalTwoSectionClique C := by
  rw [isHelly_iff_isConformal_dual hne,
    isConformal_iff_maximalClique_iff_maximalHyperedge H.dual]
  constructor
  · intro h C
    rw [← dual_isMaximalTwoSectionClique_iff_lineGraph]
    exact (h C).symm
  · intro h C
    exact (dual_isMaximalTwoSectionClique_iff_lineGraph C).trans (h C).symm

omit [DecidableEq V] in
/-- Chordality transfers along a vertex map `φV` and index map `φE` when
edges correspond by `φV`-image, `φV` is injective on the vertex finset,
`φE` is bijective, and every vertex of each `H'`-edge is hit by `φV` from
`H.verts`. This is the form needed for Corollary 2.2 (the two-section of
the double dual versus the two-section). -/
theorem IsChordal.of_maps {V' : Type*} [DecidableEq V'] {ι' : Type*} [Fintype ι']
    {H : MultiHypergraph V ι} {H' : MultiHypergraph V' ι'}
    (φV : V → V') (hφV : ∀ x ∈ H.verts, ∀ y ∈ H.verts, φV x = φV y → x = y)
    (φE : ι → ι') (_hφE : Function.Injective φE) (hφE_surj : Function.Surjective φE)
    (himage : ∀ i, (H.edge i).image φV = H'.edge (φE i))
    (hsurj : ∀ i', ∀ y ∈ H'.edge i', ∃ x ∈ H.verts, φV x = y)
    (hch : H.IsChordal) : H'.IsChordal := by
  classical
  intro x' len pd hlen
  have hlift_ex : ∀ s : Fin (len + 1), ∃ x ∈ H.verts, φV x = pd.vertex s := by
    intro s
    by_cases hs : s.val < len
    · have hmem : pd.vertex s ∈ H'.edge (pd.edgeAt ⟨s.val, hs⟩) :=
        (pd.mem_edge ⟨s.val, hs⟩).1
      exact hsurj _ _ hmem
    · have hslt := s.isLt
      have heq : (⟨len - 1, by omega⟩ : Fin len).succ = s :=
        Fin.ext (by show len - 1 + 1 = s.val; omega)
      have hmem0 := (pd.mem_edge ⟨len - 1, by omega⟩).2
      rw [heq] at hmem0
      exact hsurj _ _ hmem0
  choose lift hlift_mem hlift using hlift_ex
  have hexE : ∀ t : Fin len, ∃ i, φE i = pd.edgeAt t := fun t => hφE_surj _
  choose edgeAt' hedgeAtE using hexE
  have hend : lift (Fin.last len) = lift 0 :=
    hφV _ (hlift_mem _) _ (hlift_mem _)
      (by rw [hlift (Fin.last len), hlift 0, pd.vertex_last, pd.vertex_zero])
  set pdH : H.PathData (lift 0) (lift 0) len :=
    { vertex := lift
      edgeAt := edgeAt'
      vertex_zero := rfl
      vertex_last := hend
      mem_edge := by
        intro t
        have hmem_of : ∀ {s : Fin (len + 1)}, s = t.castSucc ∨ s = t.succ →
            pd.vertex s ∈ H'.edge (pd.edgeAt t) → lift s ∈ H.edge (edgeAt' t) := by
          intro s _ hs
          rw [← hedgeAtE t, ← himage (edgeAt' t)] at hs
          obtain ⟨w, hw, hw2⟩ := Finset.mem_image.mp hs
          have hw_eq : w = lift s :=
            hφV w (H.edge_subset_verts _ hw) _ (hlift_mem s)
              (hw2.trans (hlift s).symm)
          exact hw_eq ▸ hw
        exact ⟨hmem_of (Or.inl rfl) (pd.mem_edge t).1,
          hmem_of (Or.inr rfl) (pd.mem_edge t).2⟩
      vertex_distinct := by
        intro s t hst
        have hpd : pd.vertex s = pd.vertex t :=
          (hlift s).symm.trans ((congrArg φV hst).trans (hlift t))
        rcases pd.vertex_distinct s t hpd with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      edge_injective := by
        intro a b hab
        have h2 := congrArg φE hab
        rw [hedgeAtE a, hedgeAtE b] at h2
        exact pd.edge_injective h2 } with hpdHdef
  obtain ⟨a, b, hab, hnonconsec, hadjH⟩ := hch pdH hlen
  refine ⟨a, b, hab, hnonconsec, ?_⟩
  obtain ⟨i, hi1, hi2⟩ := hadjH
  refine ⟨φE i, ?_, ?_⟩
  · rw [← himage i]
    exact Finset.mem_image.mpr ⟨lift a.castSucc, hi1, hlift a.castSucc⟩
  · rw [← himage i]
    exact Finset.mem_image.mpr ⟨lift b.castSucc, hi2, hlift b.castSucc⟩

omit [DecidableEq V] in
/-- Chordality is invariant under hypergraph isomorphism. -/
theorem IsChordal.of_hypergraphIso {V' : Type*} [DecidableEq V'] {ι' : Type*}
    [Fintype ι'] {H : MultiHypergraph V ι} {H' : MultiHypergraph V' ι'}
    (e : HypergraphIso H H') (hch : H.IsChordal) : H'.IsChordal := by
  exact hch.of_maps ⇑e.vertEquiv (fun x _ y _ h => e.vertEquiv.injective h)
    ⇑e.edgeEquiv e.edgeEquiv.injective e.edgeEquiv.surjective
    (fun i => (e.image_edge i).symm) (by
      intro i' y hy
      have hy2 : y ∈ H'.edge (e.edgeEquiv (e.edgeEquiv.symm i')) := by
        rwa [Equiv.apply_symm_apply]
      rw [e.image_edge] at hy2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy2
      exact ⟨x, H.edge_subset_verts _ hx, rfl⟩)

/-- The edges of the double dual are the original edges, transported along
`Subtype.val`. -/
theorem dual_dual_edge_image_val [DecidableEq ι] (H : MultiHypergraph V ι)
    (j : ↥(Finset.univ : Finset ι)) :
    (H.dual.dual.edge j).image Subtype.val = H.edge j.val := by
  ext v
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [dual, star] using hx
  · intro hv
    exact ⟨⟨v, H.edge_subset_verts _ hv⟩, by simpa [dual, star] using hv, rfl⟩

/-- Chordality of `[H**]₂` implies chordality of `[H]₂` (Corollary 2.2). -/
theorem isChordal_twoSection_of_isChordal_twoSection_dualDual [DecidableEq ι]
    {H : MultiHypergraph V ι} (h : (H.dual.dual.twoSection).IsChordal) :
    H.twoSection.IsChordal := by
  classical
  refine h.of_maps Subtype.val (fun x _ y _ hxy => Subtype.ext hxy)
    (fun p => ⟨p.val.image Subtype.val, by
      obtain ⟨hcard, j, hjsub⟩ := (Finset.mem_filter.mp p.property).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
        by rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hcard,
        j.val, ?_⟩
      · intro v hv
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv
        exact x.property
      · rw [← dual_dual_edge_image_val H j]
        exact Finset.image_subset_image hjsub⟩) ?_ ?_ (fun p => rfl) ?_
  · intro p q hpq
    have himg : p.val.image Subtype.val = q.val.image Subtype.val :=
      congrArg Subtype.val hpq
    apply Subtype.ext
    apply Finset.Subset.antisymm
    · intro x hx
      have hmem : x.val ∈ q.val.image Subtype.val := by
        rw [← himg]
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hmem
      exact (Subtype.ext hxy) ▸ hy
    · intro x hx
      have hmem : x.val ∈ p.val.image Subtype.val := by
        rw [himg]
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hmem
      exact (Subtype.ext hxy) ▸ hy
  · intro q
    obtain ⟨hcard, i, hi⟩ := (Finset.mem_filter.mp q.property).2
    obtain ⟨x, y, hxy, hq⟩ := Finset.card_eq_two.mp hcard
    have hxq : x ∈ q.val := by
      rw [hq]
      exact Finset.mem_insert_self _ _
    have hyq : y ∈ q.val := by
      rw [hq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hxverts : x ∈ H.verts := H.edge_subset_verts i (hi hxq)
    have hyverts : y ∈ H.verts := H.edge_subset_verts i (hi hyq)
    refine ⟨⟨{⟨x, hxverts⟩, ⟨y, hyverts⟩}, ?_⟩, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.card_pair (fun h => hxy (congrArg Subtype.val h)),
        ⟨i, Finset.mem_univ i⟩, ?_⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzz | hzz
      · rw [hzz]
        simpa [dual, star] using hi hxq
      · rw [hzz]
        simpa [dual, star] using hi hyq
    · apply Subtype.ext
      show ({⟨x, hxverts⟩, ⟨y, hyverts⟩} : Finset ↥H.verts).image Subtype.val = q.val
      rw [hq]
      ext v
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases hz with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (h | h)
        · rw [h]
          exact ⟨⟨x, hxverts⟩, Or.inl rfl, rfl⟩
        · rw [h]
          exact ⟨⟨y, hyverts⟩, Or.inr rfl, rfl⟩
  · intro i' y hy
    obtain ⟨-, j, hj⟩ := (Finset.mem_filter.mp i'.property).2
    have hyverts : y ∈ H.verts := H.edge_subset_verts j (hj hy)
    exact ⟨⟨y, hyverts⟩, Finset.mem_univ _, rfl⟩

/-- Chordality of `[H]₂` implies chordality of `[H**]₂` (Corollary 2.2). -/
theorem isChordal_twoSection_dualDual_of_isChordal_twoSection [DecidableEq ι]
    {H : MultiHypergraph V ι} (hd : H.verts.Nonempty)
    (h : H.twoSection.IsChordal) : (H.dual.dual.twoSection).IsChordal := by
  classical
  obtain ⟨d, hd⟩ := hd
  set φV : V → ↥H.verts :=
    fun v => if h : v ∈ H.verts then ⟨v, h⟩ else ⟨d, hd⟩ with hφVdef
  have hφV_of_mem : ∀ {v : V} (hv : v ∈ H.verts), φV v = ⟨v, hv⟩ :=
    fun {v} hv => dite_eq_left hv
  have hinjOn : ∀ x ∈ H.verts, ∀ y ∈ H.verts, φV x = φV y → x = y := by
    intro x hx y hy hxy
    rw [hφV_of_mem hx, hφV_of_mem hy] at hxy
    exact congrArg Subtype.val hxy
  refine (h.of_maps (H := H.twoSection) (H' := H.dual.dual.twoSection) φV hinjOn
    (fun p => ⟨p.val.image φV, by
      obtain ⟨hcard, i, hisub⟩ := (Finset.mem_filter.mp p.property).2
      have hsubverts : p.val ⊆ H.verts :=
        fun v hv => H.edge_subset_verts i (hisub hv)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        by
          rw [Finset.card_image_of_injOn
            (fun a ha b hb hab => hinjOn a (hsubverts ha) b (hsubverts hb) hab)]
          exact hcard,
        ⟨⟨i, Finset.mem_univ i⟩, ?_⟩⟩
      intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      rw [hφV_of_mem (hsubverts hv)]
      simpa [dual, star] using hisub hv⟩) ?_ ?_ (fun p => rfl) ?_ :
    (H.dual.dual.twoSection).IsChordal)
  · intro p q hpq
    have himg : p.val.image φV = q.val.image φV := congrArg Subtype.val hpq
    obtain ⟨-, ip, hip⟩ := (Finset.mem_filter.mp p.property).2
    obtain ⟨-, iq, hiq⟩ := (Finset.mem_filter.mp q.property).2
    apply Subtype.ext
    apply Finset.Subset.antisymm
    · intro x hx
      have hmem : φV x ∈ q.val.image φV := by
        rw [← himg]
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
      have hyx2 : y = x := hinjOn y (H.edge_subset_verts iq (hiq hy)) x
        (H.edge_subset_verts ip (hip hx)) hyx
      exact hyx2 ▸ hy
    · intro x hx
      have hmem : φV x ∈ p.val.image φV := by
        rw [himg]
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
      have hyx2 : y = x := hinjOn y (H.edge_subset_verts ip (hip hy)) x
        (H.edge_subset_verts iq (hiq hx)) hyx
      exact hyx2 ▸ hy
  · intro q
    obtain ⟨hcard, j, hj⟩ := (Finset.mem_filter.mp q.property).2
    obtain ⟨a, b, hab, hq⟩ := Finset.card_eq_two.mp hcard
    have haq : a ∈ q.val := by
      rw [hq]
      exact Finset.mem_insert_self _ _
    have hbq : b ∈ q.val := by
      rw [hq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have haH : a.val ∈ H.edge j.val := by
      simpa [dual, star] using hj haq
    have hbH : b.val ∈ H.edge j.val := by
      simpa [dual, star] using hj hbq
    refine ⟨⟨{a.val, b.val}, ?_⟩, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
        Finset.card_pair (fun h => hab (Subtype.ext h)), j.val, ?_⟩
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with h | h
        · rw [h]
          exact a.property
        · rw [h]
          exact b.property
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with h | h
        · rw [h]
          exact haH
        · rw [h]
          exact hbH
    · apply Subtype.ext
      show ({a.val, b.val} : Finset V).image φV = q.val
      rw [hq]
      ext z
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨v, hv, hvz⟩
        rcases hv with rfl | rfl
        · rw [hφV_of_mem a.property] at hvz
          rw [← hvz]
          exact Or.inl rfl
        · rw [hφV_of_mem b.property] at hvz
          rw [← hvz]
          exact Or.inr rfl
      · rintro (h | h)
        · rw [h]
          exact ⟨a.val, Or.inl rfl, hφV_of_mem a.property⟩
        · rw [h]
          exact ⟨b.val, Or.inr rfl, hφV_of_mem b.property⟩
  · intro i' y _
    exact ⟨y.val, y.property, hφV_of_mem y.property⟩

/-- Corollary 2.2 (§2.4, p. 36): under Bretto's standing assumptions made
explicit (edge index nonempty, vertex set nonempty, no isolated vertex),
`H` is a dual subtree hypergraph iff it is conformal and its 2-section is
chordal. Via Theorem 2.2 applied to the dual, Proposition 2.6, and
Proposition 2.7. -/
@[bretto "B2.2-cor" (page := 35) (status := proved) (fidelity := strengthenedHyp) (note := "dualized statement; standing assumptions (Nonempty index, Nonempty verts, no isolated vertex) made explicit; chordality requires a != b (F1)")]
theorem isDualSubtreeHypergraph_iff_isConformal_and_isChordal_twoSection
    [DecidableEq ι] [Nonempty ι] {H : MultiHypergraph V ι}
    (hv : H.verts.Nonempty) (hiso : H.IsWithoutIsolatedVertex) :
    H.IsDualSubtreeHypergraph ↔ H.IsConformal ∧ H.twoSection.IsChordal := by
  classical
  have hne_dual : ∀ x : ↥H.verts, (H.dual.edge x).Nonempty := by
    intro x
    have hx : x.val ∈ H.edgeUnion := by
      rw [hiso]
      exact x.property
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  constructor
  · intro hsub
    obtain ⟨hhelly_dual, hchord_line⟩ :=
      (isSubtreeHypergraph_iff_isHelly_and_isChordal_lineGraph H.dual hne_dual).mp hsub
    refine ⟨(isConformal_iff_isHelly_dual hiso).mpr hhelly_dual, ?_⟩
    exact isChordal_twoSection_of_isChordal_twoSection_dualDual
      (hchord_line.of_hypergraphIso (lineGraphIsoDualTwoSection H.dual))
  · rintro ⟨hconf, hchord2⟩
    have hhelly_dual := (isConformal_iff_isHelly_dual hiso).mp hconf
    have hchord_dd : (H.dual.dual.twoSection).IsChordal :=
      isChordal_twoSection_dualDual_of_isChordal_twoSection hv hchord2
    have hchord_line : (H.dual.lineGraph).IsChordal :=
      hchord_dd.of_hypergraphIso (lineGraphIsoDualTwoSection H.dual).symm
    exact (isSubtreeHypergraph_iff_isHelly_and_isChordal_lineGraph H.dual
      hne_dual).mpr ⟨hhelly_dual, hchord_line⟩

/-- An edgeless-index hypergraph has the König property (`ν = τ = 0`). -/
theorem hasKonigProperty_of_isEmpty_index [DecidableEq ι]
    {H : MultiHypergraph V ι} (hι : ¬ Nonempty ι) : H.HasKonigProperty := by
  have hν : H.matchingNumber = 0 := by
    apply le_antisymm _ (Nat.zero_le _)
    unfold matchingNumber
    apply Finset.sup_le
    intro M _
    have hM : M = ∅ := Finset.eq_empty_of_forall_notMem (fun i _ => hι ⟨i⟩)
    rw [hM]
    simp
  have hτ : H.transversalNumber = 0 := by
    apply le_antisymm _ (Nat.zero_le _)
    have hle := transversalNumber_le_of_isTransversal (H := H)
      (T := (∅ : Finset V)) (Finset.empty_subset _) (fun i => (hι ⟨i⟩).elim)
    simpa using hle
  unfold HasKonigProperty
  rw [hν, hτ]

/-- Proposition 2.8 (§2.6, p. 39): a subtree hypergraph has the König
property. Leaf induction on the host tree (the book's argument): delete a
leaf `x` with neighbour `y`. If no hyperedge equals `{x}`, every hyperedge
through `x` also contains `y`, and `ν`/`τ` are unchanged by deleting `x`
(traces). If some hyperedge is `{x}`, then `x` lies in every transversal
and deleting all hyperedges through `x` gives `ν = ν'' + 1`,
`τ = τ'' + 1`. The incidence-graph König bridge does not apply here
(incidence matchings are transversal-matroid objects, not `ν`) — see
`docs/GAPS.md` §16. -/
@[bretto "B2.8-prop" (page := 39) (status := proved) (fidelity := faithful) (note := "leaf induction on host tree")]
theorem IsSubtreeHypergraph.hasKonigProperty [DecidableEq ι]
    {H : MultiHypergraph V ι} (hH : H.IsSubtreeHypergraph) :
    H.HasKonigProperty := by
  classical
  have key : ∀ n : ℕ, ∀ {W : Type u} {κ : Type v} [Fintype κ] [DecidableEq W]
      [DecidableEq κ] (Δ : MultiHypergraph W κ), Δ.verts.card = n →
      Δ.IsSubtreeHypergraph → Δ.HasKonigProperty := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W κ _ _ _ Δ hn hH
      obtain ⟨Γ, hΓ, hconn⟩ := hH
      by_cases hι : Nonempty κ
      · by_cases hcard0 : Δ.verts.card = 0
        · have h0 : Δ.verts = ∅ := Finset.card_eq_zero.mp hcard0
          obtain ⟨x⟩ := hΓ.connected.nonempty
          have hx0 : x.val ∈ (∅ : Finset W) := h0 ▸ x.property
          exact absurd hx0 (Finset.notMem_empty _)
        by_cases hcard1 : Δ.verts.card = 1
        · obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hcard1
          have hedge1 : ∀ i, Δ.edge i = {x0} := by
            intro i
            obtain ⟨z, hz⟩ := (hconn i).1
            have hzverts : z ∈ Δ.verts := Δ.edge_subset_verts i hz
            rw [hx0] at hzverts
            have hzx : z = x0 := Finset.mem_singleton.mp hzverts
            apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr (hzx ▸ hz))
            intro y hy
            have hyverts : y ∈ Δ.verts := Δ.edge_subset_verts i hy
            rw [hx0] at hyverts
            exact hyverts
          have hν : Δ.matchingNumber = 1 := by
            apply le_antisymm
            · unfold matchingNumber
              apply Finset.sup_le
              intro M hM
              have hmatch := (Finset.mem_filter.mp hM).2
              apply Finset.card_le_one.mpr
              intro a ha b hb
              by_contra hne
              have hdisj := hmatch a ha b hb hne
              rw [hedge1 a, hedge1 b] at hdisj
              exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self x0)
                (Finset.mem_singleton_self x0)
            · obtain ⟨i0⟩ := hι
              unfold matchingNumber
              have hmem : ({i0} : Finset κ) ∈ Finset.univ.filter
                  (fun M => Δ.IsMatching M) := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                intro a ha b hb hab
                rw [Finset.mem_singleton] at ha hb
                exact absurd (ha.trans hb.symm) hab
              have hle := Finset.le_sup (f := Finset.card) hmem
              rwa [Finset.card_singleton] at hle
          have hτ : Δ.transversalNumber = 1 := by
            apply le_antisymm
            · have hle := transversalNumber_le_of_isTransversal (H := Δ)
                (T := {x0}) (by rw [hx0]) (by
                  intro i
                  exact ⟨x0, Finset.mem_inter.mpr
                    ⟨Finset.mem_singleton_self x0, by
                      rw [hedge1 i]; exact Finset.mem_singleton_self x0⟩⟩)
              rwa [Finset.card_singleton] at hle
            · have hle := matchingNumber_le_transversalNumber (H := Δ)
                (fun i => (hconn i).1)
              omega
          unfold HasKonigProperty
          rw [hν, hτ]
        · -- At least two vertices: leaf induction.
          have hcard2 : 2 ≤ Δ.verts.card := by omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < Δ.verts.card by omega)
          have : Nontrivial ↥Δ.verts :=
            ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩⟩
          obtain ⟨ℓ, hℓdeg⟩ := hΓ.exists_vert_degree_one_of_nontrivial
          have hcardℓ : (Γ.neighborFinset ℓ).card = 1 := hℓdeg
          obtain ⟨nb, hnb⟩ := Finset.card_eq_one.mp hcardℓ
          have hleaf : ∀ w, Γ.Adj ℓ w → w = nb := by
            intro w hw
            have hmem : w ∈ Γ.neighborFinset ℓ :=
              (SimpleGraph.mem_neighborFinset Γ ℓ w).mpr hw
            rw [hnb] at hmem
            exact Finset.mem_singleton.mp hmem
          have hℓn : Γ.Adj ℓ nb :=
            (SimpleGraph.mem_neighborFinset Γ ℓ nb).mp (by
              rw [hnb]
              exact Finset.mem_singleton_self nb)
          have keyedge : ∀ i, ℓ.val ∈ Δ.edge i →
              Δ.edge i = {ℓ.val} ∨ nb.val ∈ Δ.edge i := by
            intro i hi
            by_cases hex : ∃ z ∈ Δ.edge i, z ≠ ℓ.val
            · obtain ⟨z, hz, hzne⟩ := hex
              right
              have hzverts : z ∈ Δ.verts := Δ.edge_subset_verts i hz
              have hpathmem := mem_edge_of_mem_treePath_of_isSubtree hΓ hconn i ℓ
                ⟨z, hzverts⟩ hi hz (w := (treePath Γ hΓ ℓ ⟨z, hzverts⟩).snd)
                (List.mem_of_mem_tail (SimpleGraph.Walk.snd_mem_tail_support
                  (SimpleGraph.Walk.not_nil_of_ne (by
                    intro h
                    exact hzne (congrArg Subtype.val h).symm))))
              have hsnd : (treePath Γ hΓ ℓ ⟨z, hzverts⟩).snd = nb :=
                hleaf _ ((treePath Γ hΓ ℓ ⟨z, hzverts⟩).adj_snd
                  (SimpleGraph.Walk.not_nil_of_ne (by
                    intro h
                    exact hzne (congrArg Subtype.val h).symm)))
              rw [hsnd] at hpathmem
              exact hpathmem
            · left
              push Not at hex
              apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hi)
              intro y hy
              exact Finset.mem_singleton.mpr (hex y hy)
          -- Restricting the host tree by deleting the leaf.
          have hrestrict : ∀ {κ' : Type v} [Fintype κ'] (e' : κ' → Finset W),
              (hsub : ∀ k, e' k ⊆ Δ.verts.erase ℓ.val) →
              (∀ k, (e' k).Nonempty ∧ ∀ u v, (hu : u ∈ e' k) → (hv : v ∈ e' k) →
                ∀ w ∈ (treePath Γ hΓ
                  (⟨u, Finset.erase_subset ℓ.val Δ.verts (hsub k hu)⟩ : ↥Δ.verts)
                  (⟨v, Finset.erase_subset ℓ.val Δ.verts (hsub k hv)⟩ :
                    ↥Δ.verts)).support, w.val ∈ e' k) →
              (⟨Δ.verts.erase ℓ.val, e', hsub⟩ : MultiHypergraph W κ').IsSubtreeHypergraph := by
            intro κ' _ e' hsub hconn'
            set φ : ↥(Δ.verts.erase ℓ.val) → ↥Δ.verts :=
              fun u => ⟨u.val, Finset.erase_subset _ _ u.property⟩ with hφdef
            have hφinj : Function.Injective φ := by
              intro a b h
              have h2 := congrArg Subtype.val h
              exact Subtype.ext h2
            have hrange : ∀ {a b : ↥(Δ.verts.erase ℓ.val)}
                (h : ∀ w ∈ (treePath Γ hΓ (φ a) (φ b)).support, w ≠ ℓ),
                ∀ w ∈ (treePath Γ hΓ (φ a) (φ b)).support, ∃ x, φ x = w := by
              intro a b h w hw
              refine ⟨⟨w.val, Finset.mem_erase.mpr
                ⟨fun hval => h w hw (Subtype.ext hval), w.property⟩⟩, ?_⟩
              exact Subtype.ext rfl
            have hΓ'tree : (Γ.comap φ).IsTree := by
              have hpre : (Γ.comap φ).Preconnected := by
                intro a b
                obtain ⟨q, -⟩ := exists_walk_comap_of_support_subset hφinj
                  (treePath Γ hΓ (φ a) (φ b)) (hrange (fun w hw hEq =>
                    notMem_treePath_support_of_leaf hΓ hleaf
                      (fun h => (Finset.mem_erase.mp a.property).1
                        (congrArg Subtype.val h))
                      (fun h => (Finset.mem_erase.mp b.property).1
                        (congrArg Subtype.val h)) (hEq ▸ hw))) rfl rfl
                exact ⟨q⟩
              have hnon : Nonempty ↥(Δ.verts.erase ℓ.val) :=
                ⟨⟨nb.val, Finset.mem_erase.mpr
                  ⟨fun hval => Γ.ne_of_adj hℓn (Subtype.ext hval).symm,
                    nb.property⟩⟩⟩
              have := hnon
              exact ⟨SimpleGraph.Connected.mk hpre,
                SimpleGraph.IsAcyclic.of_comap ⟨φ, hφinj⟩ hΓ.isAcyclic⟩
            refine ⟨Γ.comap φ, hΓ'tree, fun k => ⟨(hconn' k).1,
              fun u v hu hv => ?_⟩⟩
            obtain ⟨q, hq⟩ := exists_walk_comap_of_support_subset hφinj
              (treePath Γ hΓ (φ u) (φ v)) (hrange (fun w hw hEq =>
                notMem_treePath_support_of_leaf hΓ hleaf
                  (fun h => (Finset.mem_erase.mp u.property).1
                    (congrArg Subtype.val h))
                  (fun h => (Finset.mem_erase.mp v.property).1
                    (congrArg Subtype.val h)) (hEq ▸ hw))) rfl rfl
            exact ⟨q, fun w hw => (hconn' k).2 u.val v.val hu hv (φ w) (hq w hw)⟩
          have hlt_erase : (Δ.verts.erase ℓ.val).card < n := by
            have hpos : 1 ≤ Δ.verts.card :=
              Finset.card_pos.mpr ⟨ℓ.val, ℓ.property⟩
            rw [Finset.card_erase_of_mem ℓ.property, ← hn]
            omega
          by_cases hsingle : ∃ i, Δ.edge i = {ℓ.val}
          · -- Case B: a singleton hyperedge at the leaf.
            obtain ⟨i0, hi0⟩ := hsingle
            set H'' : MultiHypergraph W {k : κ // ℓ.val ∉ Δ.edge k} :=
              ⟨Δ.verts.erase ℓ.val, fun k => Δ.edge k.val, fun k z hz =>
                Finset.mem_erase.mpr ⟨fun hz2 => k.property (hz2 ▸ hz),
                  Δ.edge_subset_verts k.val hz⟩⟩ with hH''def
            have hH''sub : H''.IsSubtreeHypergraph := by
              refine hrestrict (κ' := {k : κ // ℓ.val ∉ Δ.edge k})
                (fun k => Δ.edge k.val)
                (fun k => fun z hz => Finset.mem_erase.mpr
                  ⟨fun hz2 => k.property (hz2 ▸ hz), Δ.edge_subset_verts k.val hz⟩)
                fun k => ⟨(hconn k.val).1, fun u v hu hv w hw =>
                  mem_edge_of_mem_treePath_of_isSubtree hΓ hconn k.val _ _ hu hv hw⟩
            have hIH : H''.matchingNumber = H''.transversalNumber :=
              ih _ hlt_erase H'' rfl hH''sub
            have hτeq : Δ.transversalNumber = H''.transversalNumber + 1 := by
              apply le_antisymm
              · obtain ⟨T'', hT'', hT''sub, hT''card⟩ := exists_transversal_card_eq
                  (H := H'') (fun k => (hconn k.val).1)
                have hle := transversalNumber_le_of_isTransversal (H := Δ)
                  (T := insert ℓ.val T'') (by
                    intro z hz
                    rcases Finset.mem_insert.mp hz with rfl | hz
                    · exact ℓ.property
                    · exact (Finset.mem_erase.mp (hT''sub hz)).2) (by
                    intro i
                    by_cases hi : ℓ.val ∈ Δ.edge i
                    · exact ⟨ℓ.val, Finset.mem_inter.mpr
                        ⟨Finset.mem_insert_self _ _, hi⟩⟩
                    · obtain ⟨z, hz⟩ := hT'' ⟨i, hi⟩
                      exact ⟨z, Finset.mem_inter.mpr
                        ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).1,
                          (Finset.mem_inter.mp hz).2⟩⟩)
                have hnotmem : ℓ.val ∉ T'' := by
                  intro hm
                  exact (Finset.mem_erase.mp (hT''sub hm)).1 rfl
                rw [Finset.card_insert_of_notMem hnotmem, hT''card] at hle
                exact hle
              · obtain ⟨T, hT, hTsub, hTcard⟩ := exists_transversal_card_eq
                  (H := Δ) (fun i => (hconn i).1)
                have hℓT : ℓ.val ∈ T := by
                  obtain ⟨z, hz⟩ := hT i0
                  have hzmem : z ∈ Δ.edge i0 := (Finset.mem_inter.mp hz).2
                  rw [hi0] at hzmem
                  have hzeq : z = ℓ.val := Finset.mem_singleton.mp hzmem
                  exact hzeq ▸ (Finset.mem_inter.mp hz).1
                have hle := transversalNumber_le_of_isTransversal (H := H'')
                  (T := T.erase ℓ.val) (by
                    intro z hz
                    exact Finset.mem_erase.mpr
                      ⟨(Finset.mem_erase.mp hz).1, hTsub (Finset.mem_erase.mp hz).2⟩) (by
                    intro k
                    obtain ⟨z, hz⟩ := hT k.val
                    have hzne : z ≠ ℓ.val := by
                      intro hzeq
                      exact k.property (hzeq ▸ (Finset.mem_inter.mp hz).2)
                    exact ⟨z, Finset.mem_inter.mpr
                      ⟨Finset.mem_erase.mpr ⟨hzne, (Finset.mem_inter.mp hz).1⟩,
                        (Finset.mem_inter.mp hz).2⟩⟩)
                rw [Finset.card_erase_of_mem hℓT, hTcard] at hle
                have hτpos : 1 ≤ Δ.transversalNumber := by
                  rw [← hTcard]
                  exact Finset.card_pos.mpr ⟨ℓ.val, hℓT⟩
                omega
            have hνeq : Δ.matchingNumber = H''.matchingNumber + 1 := by
              apply le_antisymm
              · unfold matchingNumber
                apply Finset.sup_le
                intro J hJ
                have hmatch := (Finset.mem_filter.mp hJ).2
                set J'' : Finset {k : κ // ℓ.val ∉ Δ.edge k} :=
                  Finset.univ.filter (fun k => k.val ∈ J) with hJ''def
                have hJ''match : H''.IsMatching J'' := by
                  intro a ha b hb hab
                  have haJ : a.val ∈ J := (Finset.mem_filter.mp ha).2
                  have hbJ : b.val ∈ J := (Finset.mem_filter.mp hb).2
                  exact hmatch a.val haJ b.val hbJ
                    (fun h => hab (Subtype.ext h))
                have hcardJ'' : J''.card ≤ H''.matchingNumber := by
                  unfold matchingNumber
                  exact Finset.le_sup (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, hJ''match⟩)
                have hcardeq : J''.card =
                    (J.filter (fun i => ℓ.val ∉ Δ.edge i)).card := by
                  have himg : J''.image Subtype.val =
                      J.filter (fun i => ℓ.val ∉ Δ.edge i) := by
                    ext i
                    simp only [hJ''def, Finset.mem_image, Finset.mem_filter,
                      Finset.mem_univ, true_and]
                    constructor
                    · rintro ⟨k, hkJ, rfl⟩
                      exact ⟨hkJ, k.property⟩
                    · rintro ⟨hiJ, hiℓ⟩
                      exact ⟨⟨i, hiℓ⟩, hiJ, rfl⟩
                  rw [← himg]
                  exact (Finset.card_image_of_injective _ Subtype.val_injective).symm
                have hpart := Finset.card_filter_add_card_filter_not
                  (s := J) (p := fun i => ℓ.val ∉ Δ.edge i)
                have hfilternot : J.filter (fun i => ¬ ℓ.val ∉ Δ.edge i) =
                    J.filter (fun i => ℓ.val ∈ Δ.edge i) := by
                  apply Finset.filter_congr
                  intro i _
                  simp
                have hle1 : (J.filter (fun i => ℓ.val ∈ Δ.edge i)).card ≤ 1 := by
                  apply Finset.card_le_one.mpr
                  intro a ha b hb
                  by_contra hne
                  have haJ : a ∈ J := (Finset.mem_filter.mp ha).1
                  have hbJ : b ∈ J := (Finset.mem_filter.mp hb).1
                  have haℓ : ℓ.val ∈ Δ.edge a := (Finset.mem_filter.mp ha).2
                  have hbℓ : ℓ.val ∈ Δ.edge b := (Finset.mem_filter.mp hb).2
                  exact Finset.disjoint_left.mp (hmatch a haJ b hbJ hne) haℓ hbℓ
                rw [hfilternot] at hpart
                calc J.card = (J.filter (fun i => ℓ.val ∉ Δ.edge i)).card +
                      (J.filter (fun i => ℓ.val ∈ Δ.edge i)).card := hpart.symm
                  _ = J''.card + (J.filter (fun i => ℓ.val ∈ Δ.edge i)).card := by
                      rw [hcardeq]
                  _ ≤ H''.matchingNumber + 1 :=
                      Nat.add_le_add hcardJ'' hle1
              · -- Attained maximum matching of `H''`, plus the singleton edge.
                have hne'' : (Finset.univ.filter (fun M => H''.IsMatching M)).Nonempty :=
                  ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha =>
                    absurd ha (Finset.notMem_empty a)⟩⟩
                obtain ⟨J'', hJ'', hJ''max⟩ :=
                  Finset.exists_max_image _ Finset.card hne''
                have hJ''match : H''.IsMatching J'' :=
                  (Finset.mem_filter.mp hJ'').2
                have hν'' : J''.card = H''.matchingNumber := by
                  unfold matchingNumber
                  exact le_antisymm (Finset.le_sup hJ'')
                    (Finset.sup_le fun A hA => hJ''max A hA)
                have hmatchJ : Δ.IsMatching (insert i0 (J''.image Subtype.val)) := by
                  intro a ha b hb hab
                  rcases Finset.mem_insert.mp ha with rfl | ha
                  · rcases Finset.mem_insert.mp hb with rfl | hb
                    · exact absurd rfl hab
                    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
                      rw [hi0, Finset.disjoint_singleton_left]
                      exact k.property
                  · rcases Finset.mem_insert.mp hb with hbi0 | hb
                    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
                      subst hbi0
                      rw [hi0, Finset.disjoint_singleton_right]
                      exact k.property
                    · obtain ⟨ka, hka, rfl⟩ := Finset.mem_image.mp ha
                      obtain ⟨kb, hkb, rfl⟩ := Finset.mem_image.mp hb
                      exact hJ''match ka hka kb hkb
                        (fun h => hab (congrArg Subtype.val h))
                have hnotmem : i0 ∉ J''.image Subtype.val := by
                  intro hm
                  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hm
                  have hℓedge : ℓ.val ∈ Δ.edge k.val := hk ▸ (hi0 ▸ Finset.mem_singleton_self ℓ.val)
                  exact k.property hℓedge
                have hle := Finset.le_sup (f := Finset.card)
                  (s := Finset.univ.filter (fun M => Δ.IsMatching M))
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatchJ⟩)
                rw [Finset.card_insert_of_notMem hnotmem,
                  Finset.card_image_of_injective _ Subtype.val_injective,
                  hν''] at hle
                unfold matchingNumber at hle ⊢
                exact hle
            unfold HasKonigProperty
            rw [hνeq, hτeq, hIH]
          · -- Case A: no singleton hyperedge at the leaf.
            set H' : MultiHypergraph W κ :=
              ⟨Δ.verts.erase ℓ.val, fun i => (Δ.edge i).erase ℓ.val,
                fun i => Finset.erase_subset_erase ℓ.val (Δ.edge_subset_verts i)⟩
              with hH'def
            have hsub' : ∀ i, (Δ.edge i).erase ℓ.val ⊆ Δ.verts.erase ℓ.val :=
              fun i => Finset.erase_subset_erase ℓ.val (Δ.edge_subset_verts i)
            have hne' : ∀ i, ((Δ.edge i).erase ℓ.val).Nonempty := by
              intro i
              by_cases hex : ∃ z ∈ Δ.edge i, z ≠ ℓ.val
              · obtain ⟨z, hz, hzne⟩ := hex
                exact ⟨z, Finset.mem_erase.mpr ⟨hzne, hz⟩⟩
              · exfalso
                push Not at hex
                apply hsingle
                refine ⟨i, ?_⟩
                apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr ?_)
                · intro y hy
                  exact Finset.mem_singleton.mpr (hex y hy)
                · obtain ⟨z, hz⟩ := (hconn i).1
                  have : z = ℓ.val := hex z hz
                  exact this ▸ hz
            have hH'sub : H'.IsSubtreeHypergraph := by
              refine hrestrict (κ' := κ) (fun i => (Δ.edge i).erase ℓ.val) hsub'
                fun i => ⟨hne' i, fun u v hu hv w hw => ?_⟩
              have huΔ : u ∈ Δ.edge i := (Finset.mem_erase.mp hu).2
              have hvΔ : v ∈ Δ.edge i := (Finset.mem_erase.mp hv).2
              have hwΔ : w.val ∈ Δ.edge i :=
                mem_edge_of_mem_treePath_of_isSubtree hΓ hconn i _ _ huΔ hvΔ hw
              have hwne : w ≠ ℓ := fun hEq =>
                notMem_treePath_support_of_leaf hΓ hleaf
                  (fun h => (Finset.mem_erase.mp (show u ∈ Δ.verts.erase ℓ.val from
                    hsub' i hu)).1 (congrArg Subtype.val h))
                  (fun h => (Finset.mem_erase.mp (show v ∈ Δ.verts.erase ℓ.val from
                    hsub' i hv)).1 (congrArg Subtype.val h)) (hEq ▸ hw)
              exact Finset.mem_erase.mpr
                ⟨fun hval => hwne (Subtype.ext hval), hwΔ⟩
            have hIH : H'.matchingNumber = H'.transversalNumber :=
              ih _ hlt_erase H' rfl hH'sub
            have hτeq : Δ.transversalNumber = H'.transversalNumber := by
              apply le_antisymm
              · obtain ⟨T', hT', hT'sub, hT'card⟩ := exists_transversal_card_eq
                  (H := H') hne'
                have hle := transversalNumber_le_of_isTransversal (H := Δ)
                  (T := T') (fun z hz => Finset.erase_subset _ _ (hT'sub hz)) (by
                    intro i
                    obtain ⟨z, hz⟩ := hT' i
                    exact ⟨z, Finset.mem_inter.mpr
                      ⟨(Finset.mem_inter.mp hz).1,
                        (Finset.mem_erase.mp (Finset.mem_inter.mp hz).2).2⟩⟩)
                rwa [hT'card] at hle
              · obtain ⟨T, hT, hTsub, hTcard⟩ := exists_transversal_card_eq
                  (H := Δ) (fun i => (hconn i).1)
                set T' := if ℓ.val ∈ T then insert nb.val (T.erase ℓ.val) else T with hT'def
                have hT'sub : T' ⊆ H'.verts := by
                  intro z hz
                  by_cases hℓT : ℓ.val ∈ T
                  · rw [hT'def, ite_eq_left hℓT] at hz
                    rcases Finset.mem_insert.mp hz with rfl | hz
                    · exact Finset.mem_erase.mpr
                        ⟨fun h => Γ.ne_of_adj hℓn (Subtype.ext h.symm), nb.property⟩
                    · exact Finset.mem_erase.mpr
                        ⟨(Finset.mem_erase.mp hz).1, hTsub (Finset.mem_erase.mp hz).2⟩
                  · have hzT : z ∈ T := by
                      have : T' = T := by rw [hT'def, ite_eq_right hℓT]
                      rwa [this] at hz
                    exact Finset.mem_erase.mpr
                      ⟨fun h => hℓT (h ▸ hzT), hTsub hzT⟩
                have hT'cardle : T'.card ≤ T.card := by
                  by_cases hℓT : ℓ.val ∈ T
                  · have h1 : T'.card ≤ (T.erase ℓ.val).card + 1 := by
                      rw [hT'def, ite_eq_left hℓT]
                      exact Finset.card_insert_le _ _
                    have h2 : (T.erase ℓ.val).card + 1 = T.card :=
                      Finset.card_erase_add_one hℓT
                    omega
                  · have : T' = T := by rw [hT'def, ite_eq_right hℓT]
                    rw [this]
                have hmemT' : ∀ z ∈ T, z ≠ ℓ.val → z ∈ T' := by
                  intro z hzT hzne
                  by_cases hℓT : ℓ.val ∈ T
                  · rw [hT'def, ite_eq_left hℓT]
                    exact Finset.mem_insert_of_mem
                      (Finset.mem_erase.mpr ⟨hzne, hzT⟩)
                  · have hTeq : T' = T := by rw [hT'def, ite_eq_right hℓT]
                    rw [hTeq]
                    exact hzT
                have hT'trans : H'.IsTransversal T' := by
                  intro i
                  by_cases hxi : ℓ.val ∈ Δ.edge i
                  · have hyi : nb.val ∈ Δ.edge i := by
                      rcases keyedge i hxi with h | h
                      · exact absurd ⟨i, h⟩ hsingle
                      · exact h
                    by_cases hℓT : ℓ.val ∈ T
                    · have hnT' : nb.val ∈ T' := by
                        rw [hT'def, ite_eq_left hℓT]
                        exact Finset.mem_insert_self _ _
                      exact ⟨nb.val, Finset.mem_inter.mpr ⟨hnT',
                        Finset.mem_erase.mpr
                          ⟨fun h => Γ.ne_of_adj hℓn (Subtype.ext h.symm), hyi⟩⟩⟩
                    · obtain ⟨z, hz⟩ := hT i
                      have hzedge : z ∈ Δ.edge i := (Finset.mem_inter.mp hz).2
                      have hzne : z ≠ ℓ.val := fun h => hℓT (h ▸ (Finset.mem_inter.mp hz).1)
                      exact ⟨z, Finset.mem_inter.mpr
                        ⟨hmemT' z (Finset.mem_inter.mp hz).1 hzne,
                          Finset.mem_erase.mpr ⟨hzne, hzedge⟩⟩⟩
                  · obtain ⟨z, hz⟩ := hT i
                    have hzedge : z ∈ Δ.edge i := (Finset.mem_inter.mp hz).2
                    have hzne : z ≠ ℓ.val := fun h => hxi (h ▸ hzedge)
                    exact ⟨z, Finset.mem_inter.mpr
                      ⟨hmemT' z (Finset.mem_inter.mp hz).1 hzne,
                        Finset.mem_erase.mpr ⟨hzne, hzedge⟩⟩⟩
                have hle := transversalNumber_le_of_isTransversal (H := H')
                  hT'sub hT'trans
                omega
            have hνeq : Δ.matchingNumber = H'.matchingNumber := by
              apply le_antisymm
              · unfold matchingNumber
                apply Finset.sup_le
                intro J hJ
                have hmatch := (Finset.mem_filter.mp hJ).2
                have hJ'match : H'.IsMatching J := by
                  intro a ha b hb hab
                  rw [Finset.disjoint_left]
                  intro z hz1 hz2
                  exact Finset.disjoint_left.mp (hmatch a ha b hb hab)
                    (Finset.mem_erase.mp hz1).2 (Finset.mem_erase.mp hz2).2
                exact Finset.le_sup (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hJ'match⟩)
              · unfold matchingNumber
                apply Finset.sup_le
                intro J hJ
                have hmatch' := (Finset.mem_filter.mp hJ).2
                have hJmatch : Δ.IsMatching J := by
                  intro a ha b hb hab
                  rw [Finset.disjoint_left]
                  intro z hz1 hz2
                  by_cases hzℓ : z = ℓ.val
                  · subst hzℓ
                    have hyia : nb.val ∈ Δ.edge a := by
                      rcases keyedge a hz1 with h | h
                      · exact absurd ⟨a, h⟩ hsingle
                      · exact h
                    have hyib : nb.val ∈ Δ.edge b := by
                      rcases keyedge b hz2 with h | h
                      · exact absurd ⟨b, h⟩ hsingle
                      · exact h
                    exact Finset.disjoint_left.mp (hmatch' a ha b hb hab)
                      (Finset.mem_erase.mpr
                        ⟨fun h => Γ.ne_of_adj hℓn (Subtype.ext h.symm), hyia⟩)
                      (Finset.mem_erase.mpr
                        ⟨fun h => Γ.ne_of_adj hℓn (Subtype.ext h.symm), hyib⟩)
                  · exact Finset.disjoint_left.mp (hmatch' a ha b hb hab)
                      (Finset.mem_erase.mpr ⟨hzℓ, hz1⟩)
                      (Finset.mem_erase.mpr ⟨hzℓ, hz2⟩)
                exact Finset.le_sup (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hJmatch⟩)
            unfold HasKonigProperty
            rw [hνeq, hτeq, hIH]
      · have hν : Δ.matchingNumber = 0 := by
          apply le_antisymm _ (Nat.zero_le _)
          unfold matchingNumber
          apply Finset.sup_le
          intro M _
          have hM : M = ∅ := Finset.eq_empty_of_forall_notMem (fun i _ => hι ⟨i⟩)
          rw [hM]
          simp
        have hτ : Δ.transversalNumber = 0 := by
          apply le_antisymm _ (Nat.zero_le _)
          have hle := transversalNumber_le_of_isTransversal (H := Δ)
            (T := (∅ : Finset W)) (Finset.empty_subset _) (fun i => (hι ⟨i⟩).elim)
          simpa using hle
        unfold HasKonigProperty
        rw [hν, hτ]
  exact key H.verts.card H rfl hH


end FinsetViews

end MultiHypergraph

end Bretto
