import Bretto.Chapter3.Basic

import Bretto.Meta.Tag
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped Matrix

/-!
# Chapter 4: particular hypergraphs (§§4.1–4.6)

Definitions and proved results for interval, unimodular/discrepancy, balanced,
normal, arboreal/acyclic, and planar hypergraphs. Deferred theorem statements
live in `Bretto/Chapter4/Statements.lean`.
-/

namespace Bretto

universe u v

namespace MultiHypergraph

variable {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]

/-! ## §4.1 Interval hypergraphs -/

/-- An interval hypergraph (§4.1, p. 57): the vertices can be enumerated so
that every hyperedge is a nontrivial interval (`a < b`) in the enumeration.
Bretto identifies these with ordered hypergraphs; the ordered variant
requires distinct endpoints, and loop-free is implicit there
(`docs/GAPS.md` §18). -/
def IsIntervalHypergraph (H : MultiHypergraph V ι) : Prop :=
  ∃ ev : Fin H.verts.card ≃ ↥H.verts,
    ∀ i, ∃ a b : Fin H.verts.card, a < b ∧
      ∀ k, (ev k).val ∈ H.edge i ↔ a ≤ k ∧ k ≤ b

/-- Theorem 4.1(1) (§4.1, p. 59): an interval hypergraph is 2-colorable, by
the parity coloring of the enumeration. -/
@[bretto "B4.1-thm1" (page := 59) (status := proved) (fidelity := faithful) (note := "Theorem 4.1(1)")]
theorem IsIntervalHypergraph.hasKColoring_two {H : MultiHypergraph V ι}
    (hH : H.IsIntervalHypergraph) : H.HasKColoring 2 := by
  obtain ⟨ev, hev⟩ := hH
  choose A B hAB hmem using hev
  classical
  set c : V → Fin 2 := fun x =>
    if h : x ∈ H.verts then (if Even (ev.symm ⟨x, h⟩).val then 0 else 1) else 0 with hc_def
  have hc_apply : ∀ (x : V) (hx : x ∈ H.verts),
      c x = (if Even (ev.symm ⟨x, hx⟩).val then (0 : Fin 2) else 1) := by
    intro x hx
    simp [hc_def, hx]
  have hcA : ∀ i, c (ev (A i)).val =
      (if Even (A i).val then (0 : Fin 2) else 1) := by
    intro i
    rw [hc_apply _ (ev (A i)).property]
    have hsub : (⟨(ev (A i)).val, (ev (A i)).property⟩ : ↥H.verts) = ev (A i) :=
      Subtype.ext rfl
    rw [hsub, Equiv.symm_apply_apply]
  refine ⟨c, ?_⟩
  intro i _
  have hlt : (A i).val < (B i).val := hAB i
  have hltcard : (A i).val + 1 < H.verts.card := by
    have hb := (B i).isLt
    omega
  set q : Fin H.verts.card := ⟨(A i).val + 1, hltcard⟩ with hq_def
  have hcB : c (ev q).val =
      (if Even q.val then (0 : Fin 2) else 1) := by
    rw [hc_apply _ (ev q).property]
    have hsub : (⟨(ev q).val, (ev q).property⟩ : ↥H.verts) = ev q :=
      Subtype.ext rfl
    rw [hsub, Equiv.symm_apply_apply]
  refine ⟨(ev (A i)).val, (hmem i (A i)).mpr ⟨le_rfl, le_of_lt (hAB i)⟩,
    (ev q).val, (hmem i q).mpr ⟨Nat.le_succ _, by
      show q.val ≤ (B i).val
      rw [hq_def]
      simp only
      omega⟩, ?_⟩
  rw [hcA i, hcB]
  have hqval : q.val = (A i).val + 1 := rfl
  by_cases hpar : Even (A i).val <;> simp [hpar, hqval, Nat.even_add_one]

/-- Theorem 4.1(2) (§4.1, p. 59): the stability number of an interval
hypergraph is at least half the order, by the parity classes. -/
@[bretto "B4.1-thm2" (page := 59) (status := proved) (fidelity := faithful) (note := "Theorem 4.1(2)")]
theorem IsIntervalHypergraph.half_le_stabilityNumber {H : MultiHypergraph V ι}
    (hH : H.IsIntervalHypergraph) : H.order / 2 ≤ H.stabilityNumber := by
  obtain ⟨ev, hev⟩ := hH
  choose A B hAB hmem using hev
  classical
  have hstable : ∀ (P : Fin H.verts.card → Prop) [DecidablePred P],
      (∀ a b : Fin H.verts.card, b.val = a.val + 1 → P a → ¬P b) →
      H.IsStableSet ((Finset.univ.filter P).image fun k => (ev k).val) := by
    intro P _ hP
    refine ⟨Finset.image_subset_iff.mpr (fun k _ => (ev k).property), ?_⟩
    intro i hsub
    have ha_mem : (ev (A i)).val ∈ H.edge i :=
      (hmem i (A i)).mpr ⟨le_rfl, le_of_lt (hAB i)⟩
    have haP : P (A i) := by
      have hmemE : (ev (A i)).val ∈ (Finset.univ.filter P).image
          (fun k => (ev k).val) :=
        hsub ha_mem
      obtain ⟨k, hk, hkk⟩ := Finset.mem_image.mp hmemE
      have hkP : P k := (Finset.mem_filter.mp hk).2
      have hkeq : k = A i := by
        apply ev.injective
        apply Subtype.ext
        exact hkk
      rwa [hkeq] at hkP
    have hlt : (A i).val < (B i).val := hAB i
    have hltcard : (A i).val + 1 < H.verts.card := by
      have hb := (B i).isLt
      omega
    set q : Fin H.verts.card := ⟨(A i).val + 1, hltcard⟩ with hq_def
    have hq_mem : (ev q).val ∈ H.edge i :=
      (hmem i q).mpr ⟨Nat.le_succ _, by
        show q.val ≤ (B i).val
        rw [hq_def]
        simp only
        omega⟩
    have hqP : P q := by
      have hmemE : (ev q).val ∈ (Finset.univ.filter P).image
          (fun k => (ev k).val) :=
        hsub hq_mem
      obtain ⟨k, hk, hkk⟩ := Finset.mem_image.mp hmemE
      have hkP : P k := (Finset.mem_filter.mp hk).2
      have hkeq : k = q := by
        apply ev.injective
        apply Subtype.ext
        exact hkk
      rwa [hkeq] at hkP
    exact hP (A i) q rfl haP hqP
  have hEven : ∀ a b : Fin H.verts.card, b.val = a.val + 1 →
      Even a.val → ¬Even b.val := by
    intro a b hb ha hc
    rw [hb, Nat.even_add_one] at hc
    exact hc ha
  have hOdd : ∀ a b : Fin H.verts.card, b.val = a.val + 1 →
      ¬Even a.val → Even b.val := by
    intro a b hb ha
    rw [hb, Nat.even_add_one]
    exact ha
  have hstabE := hstable (fun k => Even k.val) hEven
  have hstabO := hstable (fun k => ¬Even k.val)
    (fun a b hb ha hb' => hb' (hOdd a b hb ha))
  have hcardE : ((Finset.univ.filter (fun k : Fin H.verts.card => Even k.val)).image
      fun k => (ev k).val).card =
      (Finset.univ.filter (fun k : Fin H.verts.card => Even k.val)).card :=
    Finset.card_image_of_injective _ (Subtype.val_injective.comp ev.injective)
  have hcardO : ((Finset.univ.filter (fun k : Fin H.verts.card => ¬Even k.val)).image
      fun k => (ev k).val).card =
      (Finset.univ.filter (fun k : Fin H.verts.card => ¬Even k.val)).card :=
    Finset.card_image_of_injective _ (Subtype.val_injective.comp ev.injective)
  have hsum : (Finset.univ.filter (fun k : Fin H.verts.card => Even k.val)).card +
      (Finset.univ.filter (fun k : Fin H.verts.card => ¬Even k.val)).card =
      H.verts.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin H.verts.card)))
      (p := fun k => Even k.val)
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hleE := Finset.le_sup (f := Finset.card)
    (s := H.verts.powerset.filter (fun A => H.IsStableSet A))
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hstabE.1, hstabE⟩)
  have hleO := Finset.le_sup (f := Finset.card)
    (s := H.verts.powerset.filter (fun A => H.IsStableSet A))
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hstabO.1, hstabO⟩)
  rw [hcardE] at hleE
  rw [hcardO] at hleO
  unfold MultiHypergraph.order stabilityNumber
  omega

/-- Theorem 4.3 (§4.1, p. 60): an interval hypergraph has the Helly property.
(The nonempty-vertex hypothesis is Bretto's standing assumption of §4.1.) -/
@[bretto "B4.3-thm" (page := 60) (status := proved) (fidelity := faithful) (note := "Theorem 4.3")]
theorem IsIntervalHypergraph.isHelly {H : MultiHypergraph V ι}
    (hH : H.IsIntervalHypergraph) (hv : H.verts.Nonempty) : H.IsHelly := by
  obtain ⟨ev, hev⟩ := hH
  choose A B hAB hmem using hev
  intro J hJ
  by_cases hJne : J.Nonempty
  · obtain ⟨j0, hj0J, hj0max⟩ := Finset.exists_max_image J A hJne
    refine ⟨(ev (A j0)).val, Finset.mem_filter.mpr ⟨(ev (A j0)).property, ?_⟩⟩
    intro j
    rw [hmem j.val (A j0)]
    refine ⟨hj0max j.val j.property, ?_⟩
    obtain ⟨x, hx⟩ := hJ j0 hj0J j.val j.property
    obtain ⟨hx0, hxj⟩ := Finset.mem_inter.mp hx
    have hple : A j0 ≤ ev.symm ⟨x, H.edge_subset_verts j0 hx0⟩ :=
      ((hmem j0 _).mp (by
        rw [Equiv.apply_symm_apply]
        exact hx0)).1
    have hple2 : ev.symm ⟨x, H.edge_subset_verts j.val hxj⟩ ≤ B j.val :=
      ((hmem j.val _).mp (by
        rw [Equiv.apply_symm_apply]
        exact hxj)).2
    exact hple.trans hple2
  · refine ⟨(ev ⟨0, Finset.card_pos.mpr hv⟩).val,
      Finset.mem_filter.mpr ⟨(ev _).property, ?_⟩⟩
    intro j
    rw [Finset.not_nonempty_iff_eq_empty.mp hJne] at j
    exact absurd j.property (Finset.notMem_empty _)

/-- Theorem 4.4 (§4.1, p. 60): an interval (ordered) hypergraph has the
König property. The enumeration path is a host tree: hyperedges are
intervals, hence connected in the path graph, so this is Proposition 2.8. -/
@[bretto "B4.4-thm" (page := 60) (status := proved) (fidelity := faithful) (note := "via Prop 2.8 (interval = subtree on enumeration path)")]
theorem IsIntervalHypergraph.hasKonigProperty [DecidableEq ι]
    {H : MultiHypergraph V ι} (hH : H.IsIntervalHypergraph) :
    H.HasKonigProperty := by
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨ev, hev⟩ := hH
    choose A B hAB hmem using hev
    obtain ⟨i0⟩ := hι
    have hcardpos : 0 < H.verts.card := by
      have := (A i0).isLt
      omega
    -- Walking in the path graph between two positions stays between them.
    have hwalk : ∀ (d : ℕ) (p : Fin H.verts.card) (h : p.val + d < H.verts.card),
        ∃ W : (SimpleGraph.pathGraph H.verts.card).Walk p ⟨p.val + d, h⟩,
          ∀ w ∈ W.support, p.val ≤ w.val ∧ w.val ≤ p.val + d := by
      intro d
      induction d with
      | zero =>
          intro p h
          refine ⟨SimpleGraph.Walk.nil.copy rfl (Fin.ext (by simp)), ?_⟩
          intro w hw
          simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
            List.mem_singleton] at hw
          subst hw
          simp
      | succ d ih =>
          intro p h
          have h1 : p.val + 1 < H.verts.card := by omega
          obtain ⟨W, hW⟩ := ih ⟨p.val + 1, h1⟩ (by
            show p.val + 1 + d < H.verts.card
            omega)
          refine ⟨SimpleGraph.Walk.cons (by
            rw [SimpleGraph.pathGraph_adj]
            exact Or.inl rfl) (W.copy rfl (Fin.ext (by ring))), ?_⟩
          intro w hw
          rw [SimpleGraph.Walk.support_cons] at hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨le_rfl, by omega⟩
          · have hw' : w ∈ W.support := by
              rwa [SimpleGraph.Walk.support_copy] at hw
            have hb1 : p.val + 1 ≤ w.val := (hW w hw').1
            have hb2 : w.val ≤ p.val + 1 + d := (hW w hw').2
            omega
    set Γ : SimpleGraph ↥H.verts :=
      (SimpleGraph.pathGraph H.verts.card).comap (fun u => ev.symm u) with hΓdef
    have hΓtree : Γ.IsTree := by
      have hiso : Γ ≃g SimpleGraph.pathGraph H.verts.card :=
        ⟨ev.symm, by intro a b; simp [hΓdef]⟩
      exact hiso.isTree_iff.mpr
        (SimpleGraph.isTree_pathGraph.mpr (by omega))
    have hsubtree : H.IsSubtreeHypergraph := by
      refine ⟨Γ, hΓtree, fun i => ⟨⟨(ev (A i)).val,
        (hmem i (A i)).mpr ⟨le_rfl, le_of_lt (hAB i)⟩⟩, ?_⟩⟩
      intro u v hu hv
      have huI : (A i).val ≤ (ev.symm u).val ∧ (ev.symm u).val ≤ (B i).val := by
        have h := (hmem i (ev.symm u)).mp (by
          rw [Equiv.apply_symm_apply]
          exact hu)
        exact h
      have hvI : (A i).val ≤ (ev.symm v).val ∧ (ev.symm v).val ≤ (B i).val := by
        have h := (hmem i (ev.symm v)).mp (by
          rw [Equiv.apply_symm_apply]
          exact hv)
        exact h
      -- The path-graph walk between the two positions, transported to `Γ`.
      set hhom : (SimpleGraph.pathGraph H.verts.card) →g Γ :=
        ⟨ev, by
          intro x y hxy
          show Γ.Adj (ev x) (ev y)
          rw [hΓdef, SimpleGraph.comap_adj]
          simpa using hxy⟩
      have hmem_of_between : ∀ {t : Fin H.verts.card},
          (ev.symm u).val ≤ t.val → t.val ≤ (ev.symm v).val →
          (ev t).val ∈ H.edge i := by
        intro t ht1 ht2
        rw [hmem i t]
        constructor <;> omega
      have hmem_of_between' : ∀ {t : Fin H.verts.card},
          (ev.symm v).val ≤ t.val → t.val ≤ (ev.symm u).val →
          (ev t).val ∈ H.edge i := by
        intro t ht1 ht2
        rw [hmem i t]
        constructor <;> omega
      rcases le_total (ev.symm u).val (ev.symm v).val with hle | hle
      · obtain ⟨W, hW⟩ := hwalk ((ev.symm v).val - (ev.symm u).val) (ev.symm u) (by
          have := (ev.symm v).isLt
          omega)
        refine ⟨(W.map hhom).copy (Equiv.apply_symm_apply ev u) ?_, fun w hw => ?_⟩
        · exact (congrArg ev (Fin.ext (Nat.add_sub_cancel' hle))).trans
            (Equiv.apply_symm_apply ev v)
        · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hw
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
          have hb := hW t ht
          exact hmem_of_between (by omega) (by have := hb.2; omega)
      · obtain ⟨W, hW⟩ := hwalk ((ev.symm u).val - (ev.symm v).val) (ev.symm v) (by
          have := (ev.symm u).isLt
          omega)
        refine ⟨((W.map hhom).reverse).copy ?_ (Equiv.apply_symm_apply ev v),
          fun w hw => ?_⟩
        · have hfin : (⟨(ev.symm v).val + ((ev.symm u).val - (ev.symm v).val), by
              have := (ev.symm u).isLt
              omega⟩ : Fin H.verts.card) = ev.symm u :=
            Fin.ext (Nat.add_sub_cancel' hle)
          exact (congrArg ev hfin).trans (Equiv.apply_symm_apply ev u)
        · rw [SimpleGraph.Walk.support_copy] at hw
          have hw2 : w ∈ ((W.map hhom).reverse).support := hw
          rw [SimpleGraph.Walk.support_reverse] at hw2
          have hw3 : w ∈ (W.map hhom).support := by
            simpa using hw2
          rw [SimpleGraph.Walk.support_map] at hw3
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw3
          have hb := hW t ht
          exact hmem_of_between' (by omega) (by have := hb.2; omega)
    exact hsubtree.hasKonigProperty
  · exact hasKonigProperty_of_isEmpty_index hι

/-- Triangle-free, for a graph (§4.1, p. 57): no three distinct vertices are
pairwise joined by edges. -/
def IsTriangleFree (H : MultiHypergraph V ι) : Prop :=
  ∀ x ∈ H.verts, ∀ y ∈ H.verts, ∀ z ∈ H.verts, x ≠ y → x ≠ z → y ≠ z →
    ¬ ((∃ i, H.edge i = {x, y}) ∧ (∃ j, H.edge j = {x, z}) ∧
      (∃ k, H.edge k = {y, z}))

omit [DecidableEq V] in
/-- The stability number is attained by a stable set (when there are no
empty edges, so that `∅` is stable in the filter). -/
theorem exists_stable_card_eq {H : MultiHypergraph V ι}
    (hne : ∀ i, (H.edge i).Nonempty) :
    ∃ S, H.IsStableSet S ∧ S.card = H.stabilityNumber := by
  classical
  have hne' : (H.verts.powerset.filter fun A => H.IsStableSet A).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    refine ⟨Finset.empty_subset _, fun i hi => ?_⟩
    obtain ⟨x, hx⟩ := hne i
    exact Finset.notMem_empty x (hi hx)
  obtain ⟨S, hS, hSmax⟩ := Finset.exists_max_image _ Finset.card hne'
  refine ⟨S, (Finset.mem_filter.mp hS).2, ?_⟩
  unfold stabilityNumber
  apply le_antisymm
  · exact Finset.le_sup (f := Finset.card) hS
  · apply Finset.sup_le
    intro A hA
    exact hSmax A hA

/-- Lemma 4.1 (Mantel, §4.1, p. 57): a triangle-free graph on `n` vertices has
at most `n²/4` edges. -/
@[bretto "B4.1-lemma" (page := 57) (status := proved) (fidelity := faithful)
  (note := "Mantel's theorem (1907)")]
theorem IsGraph.size_le {H : MultiHypergraph V ι} (hΓ : H.IsGraph)
    (hTF : H.IsTriangleFree) : 4 * H.size ≤ H.order ^ 2 := by
  classical
  have hmulti := hΓ.1
  have hne := hΓ.2.1
  have hsimple := hΓ.2.2.2
  -- The neighborhood of a vertex is stable.
  have hNstable : ∀ x ∈ H.verts, H.IsStableSet (H.neighborSet x) := by
    intro x hx
    refine ⟨fun y hy => (Finset.mem_filter.mp hy).1, ?_⟩
    intro i hi
    obtain ⟨a, b, hab, hai⟩ := Finset.card_eq_two.mp (IsGraph.card_eq_two hΓ i)
    have haN : a ∈ H.neighborSet x := hi (hai.symm ▸ Finset.mem_insert_self a {b})
    have hbN : b ∈ H.neighborSet x := hi (hai.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self b))
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp haN).2
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hbN).2
    have hxa : x ≠ a := by
      intro h
      have h2 := IsGraph.card_eq_two hΓ j
      rw [hj, h] at h2
      simp at h2
    have hxb : x ≠ b := by
      intro h
      have h2 := IsGraph.card_eq_two hΓ k
      rw [hk, h] at h2
      simp at h2
    exact hTF x hx a ((Finset.mem_filter.mp haN).1) b
      ((Finset.mem_filter.mp hbN).1) hxa hxb hab ⟨⟨j, hj⟩, ⟨k, hk⟩, ⟨i, hai⟩⟩
  -- Degree bound: `d(x) ≤ α` for every vertex.
  have hdeg : ∀ x ∈ H.verts, (H.star x).card ≤ H.stabilityNumber := by
    intro x hx
    have hex : ∀ i : ↥(H.star x), ∃ y, H.edge i.val = {x, y} := by
      intro i
      have hi : x ∈ H.edge i.val := (Finset.mem_filter.mp i.property).2
      obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp (IsGraph.card_eq_two hΓ i.val)
      rcases Finset.mem_insert.mp (hab ▸ hi) with h | h
      · exact ⟨b, by rw [hab, ← h]⟩
      · rw [Finset.mem_singleton] at h
        exact ⟨a, by rw [hab, ← h, Finset.pair_comm]⟩
    choose f hf using hex
    have hcardle : (H.star x).card ≤ (H.neighborSet x).card := by
      have hle := Finset.card_le_card_of_injOn
        (s := (Finset.univ : Finset ↥(H.star x))) (t := H.neighborSet x) f
        (fun i _ => Finset.mem_filter.mpr ⟨H.edge_subset_verts i.val
          ((hf i).symm ▸ Finset.mem_insert_of_mem
            (Finset.mem_singleton_self (f i))), i.val, hf i⟩) (by
          intro a _ b _ hab
          exact Subtype.ext (hsimple _ _
            (le_of_eq (by rw [hf a, hf b, hab]))))
      rwa [Finset.card_univ, Fintype.card_coe] at hle
    refine hcardle.trans ?_
    unfold stabilityNumber
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hNstable x hx).1, hNstable x hx⟩)
  obtain ⟨S, hSstable, hScard⟩ := exists_stable_card_eq hne
  set T := H.verts \ S with hT_def
  have hTbound : (∑ x ∈ T, (H.star x).card) ≤ H.stabilityNumber * T.card := by
    have hdeg' : ∀ x ∈ T, (H.star x).card ≤ S.card := by
      intro x hx
      rw [hScard]
      exact hdeg x (Finset.mem_sdiff.mp hx).1
    calc (∑ x ∈ T, (H.star x).card) ≤ T.card • S.card :=
          Finset.sum_le_card_nsmul _ _ _ hdeg'
      _ = H.stabilityNumber * T.card := by
          rw [nsmul_eq_mul, Nat.cast_id, mul_comm, ← hScard]
  have hsum_eq : ∀ (U : Finset V), U ⊆ H.verts →
      (∑ x ∈ U, (H.star x).card) = ∑ i, (U ∩ H.edge i).card := by
    intro U _
    have h1 : ∀ x : V, (H.star x).card =
        ∑ i, if x ∈ H.edge i then 1 else 0 := fun x => Finset.card_filter _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  have hST : (∑ x ∈ S, (H.star x).card) ≤ (∑ x ∈ T, (H.star x).card) := by
    rw [hsum_eq S hSstable.1, hsum_eq T Finset.sdiff_subset]
    apply Finset.sum_le_sum
    intro i _
    have hpart : (S ∩ H.edge i).card + (T ∩ H.edge i).card = 2 := by
      have h := Finset.card_filter_add_card_filter_not
        (s := H.edge i) (p := fun x => x ∈ S)
      rw [IsGraph.card_eq_two hΓ i] at h
      have e1 : (H.edge i).filter (fun x => x ∈ S) = S ∩ H.edge i := by
        rw [Finset.filter_mem_eq_inter, Finset.inter_comm]
      have e2 : (H.edge i).filter (fun x => x ∉ S) = T ∩ H.edge i := by
        ext x
        simp only [hT_def, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro ⟨hx, hxS⟩
          exact ⟨⟨H.edge_subset_verts i hx, hxS⟩, hx⟩
        · rintro ⟨⟨-, hxS⟩, hx⟩
          exact ⟨hx, hxS⟩
      rw [e1, e2] at h
      exact h
    have hle1 : (S ∩ H.edge i).card ≤ 1 := by
      by_contra hc
      push Not at hc
      have hsub2 : H.edge i ⊆ S := by
        have hcardle : (H.edge i).card ≤ (S ∩ H.edge i).card := by
          rw [IsGraph.card_eq_two hΓ i]
          omega
        have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcardle
        intro x hx
        exact (Finset.mem_inter.mp (heq ▸ hx)).1
      exact hSstable.2 i hsub2
    omega
  have htotal : (2 : ℕ) * H.size =
      (∑ x ∈ S, (H.star x).card) + (∑ x ∈ T, (H.star x).card) := by
    have h1 : (∑ x ∈ H.verts, (H.star x).card) = 2 * H.size := by
      rw [sum_star_card_eq_sum_edge_card]
      simp_rw [IsGraph.card_eq_two hΓ]
      show (∑ _i : ι, (2 : ℕ)) = 2 * Fintype.card ι
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, mul_comm]
    have h2 : (∑ x ∈ H.verts, (H.star x).card) =
        (∑ x ∈ S, (H.star x).card) + (∑ x ∈ T, (H.star x).card) := by
      have h := Finset.sum_sdiff (f := fun x => (H.star x).card) hSstable.1
      rw [add_comm] at h
      exact h.symm
    rw [← h1]
    exact h2
  have hαle : H.stabilityNumber ≤ H.order := by
    rw [← hScard]
    exact Finset.card_le_card hSstable.1
  have hβ : T.card = H.order - H.stabilityNumber := by
    show (H.verts \ S).card = H.verts.card - H.stabilityNumber
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSstable.1, hScard]
  have hαβ : 4 * (H.stabilityNumber * T.card) ≤ H.order ^ 2 := by
    have hsum : H.stabilityNumber + T.card = H.order := by
      rw [hβ]
      omega
    have h4 : (4 : ℤ) * H.stabilityNumber * T.card ≤ (H.order : ℤ) ^ 2 := by
      have hsq : (0 : ℤ) ≤ ((H.stabilityNumber : ℤ) - T.card) ^ 2 := sq_nonneg _
      have hsumZ : (H.stabilityNumber : ℤ) + T.card = H.order := by
        exact_mod_cast hsum
      nlinarith [hsq, hsumZ]
    calc 4 * (H.stabilityNumber * T.card) = 4 * H.stabilityNumber * T.card := by ring
      _ ≤ H.order ^ 2 := by exact_mod_cast h4
  omega

/-! ## §4.1 Theorem 4.1(3): endpoint graph and Mantel bound -/

private noncomputable def intervalEv (H : MultiHypergraph V ι) (hH : H.IsIntervalHypergraph) :
    Fin H.verts.card ≃ ↥H.verts :=
  Classical.choose hH

private noncomputable def intervalA (H : MultiHypergraph V ι) (hH : H.IsIntervalHypergraph)
    (i : ι) : Fin H.verts.card :=
  Classical.choose (Classical.choose_spec hH i)

private noncomputable def intervalB (H : MultiHypergraph V ι) (hH : H.IsIntervalHypergraph)
    (i : ι) : Fin H.verts.card :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec hH i))

omit [DecidableEq V] in
private lemma intervalAB_spec (H : MultiHypergraph V ι) (hH : H.IsIntervalHypergraph) (i : ι) :
    intervalA H hH i < intervalB H hH i ∧
      ∀ k : Fin H.verts.card,
        (intervalEv H hH k).val ∈ H.edge i ↔
          intervalA H hH i ≤ k ∧ k ≤ intervalB H hH i :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hH i))

/-- The endpoint pair of a hyperedge of an interval hypergraph in the chosen
interval enumeration. -/
noncomputable def endpointEdge (H : MultiHypergraph V ι) (hH : H.IsIntervalHypergraph)
    (i : ι) : Finset V :=
  {(intervalEv H hH (intervalA H hH i)).val,
    (intervalEv H hH (intervalB H hH i)).val}

lemma endpointEdge_card (H : MultiHypergraph V ι) (hH : H.IsIntervalHypergraph) (i : ι) :
    (endpointEdge H hH i).card = 2 := by
  classical
  have hspec := intervalAB_spec H hH i
  have hne : (intervalEv H hH (intervalA H hH i)).val ≠
      (intervalEv H hH (intervalB H hH i)).val := by
    intro h
    have heq : intervalEv H hH (intervalA H hH i) =
        intervalEv H hH (intervalB H hH i) := Subtype.ext h
    have := (intervalEv H hH).injective heq
    have := congrArg Fin.val this
    omega
  unfold endpointEdge
  rw [Finset.card_pair hne]

lemma endpointEdge_subset (H : MultiHypergraph V ι) (hH : H.IsIntervalHypergraph) (i : ι) :
    endpointEdge H hH i ⊆ H.edge i := by
  classical
  have hspec := intervalAB_spec H hH i
  intro x hx
  unfold endpointEdge at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact (hspec.2 (intervalA H hH i)).mpr ⟨le_rfl, le_of_lt hspec.1⟩
  · exact (hspec.2 (intervalB H hH i)).mpr ⟨le_of_lt hspec.1, le_rfl⟩

/-- The endpoint graph `Γ(H)` of an interval hypergraph (§4.1, p. 59): same
vertex set, and one edge `{x, y}` per hyperedge, joining its two interval
endpoints. Edges are indexed by `ι` (with repetitions kept until simplicity is
checked). -/
noncomputable def intervalEndpointGraph (H : MultiHypergraph V ι)
    (hH : H.IsIntervalHypergraph) : MultiHypergraph V ι where
  verts := H.verts
  edge := endpointEdge H hH
  edge_subset_verts := fun i _x hx =>
    H.edge_subset_verts i (endpointEdge_subset H hH i hx)

@[simp] lemma intervalEndpointGraph_size (H : MultiHypergraph V ι)
    (hH : H.IsIntervalHypergraph) :
    (intervalEndpointGraph H hH).size = H.size := rfl

@[simp] lemma intervalEndpointGraph_order (H : MultiHypergraph V ι)
    (hH : H.IsIntervalHypergraph) :
    (intervalEndpointGraph H hH).order = H.order := rfl

lemma endpointEdge_injective_of_noRepeated (H : MultiHypergraph V ι)
    (hH : H.IsIntervalHypergraph) (hHE : H.HasNoRepeatedHyperedge)
    {i j : ι} (hij : endpointEdge H hH i = endpointEdge H hH j) : i = j := by
  classical
  have hspec_i := intervalAB_spec H hH i
  have hspec_j := intervalAB_spec H hH j
  have hEv_inj := (intervalEv H hH).injective
  have hpos : ({intervalA H hH i, intervalB H hH i} : Finset (Fin H.verts.card)) =
      {intervalA H hH j, intervalB H hH j} := by
    ext k
    have hmemI : k ∈ ({intervalA H hH i, intervalB H hH i} : Finset (Fin H.verts.card)) ↔
        (intervalEv H hH k).val ∈ endpointEdge H hH i := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · rw [endpointEdge]
          exact Finset.mem_insert_self _ _
        · rw [endpointEdge]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · intro hk
        simp only [Finset.mem_insert, Finset.mem_singleton, endpointEdge] at hk
        rcases hk with h | h
        · left
          have h' : intervalEv H hH k = intervalEv H hH (intervalA H hH i) :=
            Subtype.ext h
          exact hEv_inj h'
        · right
          have h' : intervalEv H hH k = intervalEv H hH (intervalB H hH i) :=
            Subtype.ext h
          exact hEv_inj h'
    have hmemJ : k ∈ ({intervalA H hH j, intervalB H hH j} : Finset (Fin H.verts.card)) ↔
        (intervalEv H hH k).val ∈ endpointEdge H hH j := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · rw [endpointEdge]
          exact Finset.mem_insert_self _ _
        · rw [endpointEdge]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · intro hk
        simp only [Finset.mem_insert, Finset.mem_singleton, endpointEdge] at hk
        rcases hk with h | h
        · left
          have h' : intervalEv H hH k = intervalEv H hH (intervalA H hH j) :=
            Subtype.ext h
          exact hEv_inj h'
        · right
          have h' : intervalEv H hH k = intervalEv H hH (intervalB H hH j) :=
            Subtype.ext h
          exact hEv_inj h'
    rw [hmemI, hmemJ, hij]
  have hAi : intervalA H hH i = intervalA H hH j ∨
      intervalA H hH i = intervalB H hH j := by
    have hmem : intervalA H hH i ∉ (∅ : Finset (Fin H.verts.card)) := by simp
    have : intervalA H hH i ∈ ({intervalA H hH j, intervalB H hH j} : Finset
        (Fin H.verts.card)) := by
      rw [← hpos]
      simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  have hBi : intervalB H hH i = intervalA H hH j ∨
      intervalB H hH i = intervalB H hH j := by
    have : intervalB H hH i ∈ ({intervalA H hH j, intervalB H hH j} : Finset
        (Fin H.verts.card)) := by
      rw [← hpos]
      simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  have hAeq : intervalA H hH i = intervalA H hH j := by
    rcases hAi with h | h
    · exact h
    · rcases hBi with hb | hb <;> omega
  have hBeq : intervalB H hH i = intervalB H hH j := by
    rcases hBi with hb | hb
    · rcases hAi with ha | ha <;> omega
    · exact hb
  have hedge_eq : H.edge i = H.edge j := by
    ext x
    by_cases hx : x ∈ H.verts
    · let k : Fin H.verts.card := (intervalEv H hH).symm ⟨x, hx⟩
      have hkx : (intervalEv H hH k).val = x := by
        simp [k]
      rw [← hkx, hspec_i.2 k, hspec_j.2 k, hAeq, hBeq]
    · constructor
      · intro hxi
        exact absurd (H.edge_subset_verts i hxi) hx
      · intro hxj
        exact absurd (H.edge_subset_verts j hxj) hx
  exact hHE hedge_eq

/-- For a simple (no repeated hyperedge) interval hypergraph, the endpoint
graph is a graph in the sense of §2.1.1. -/
theorem intervalEndpointGraph_isGraph (H : MultiHypergraph V ι)
    (hH : H.IsIntervalHypergraph) (hHE : H.HasNoRepeatedHyperedge) :
    (intervalEndpointGraph H hH).IsGraph := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact (endpointEdge_card H hH i).le
  · intro i
    apply Finset.card_pos.mp
    change 0 < (endpointEdge H hH i).card
    rw [endpointEdge_card H hH i]
    norm_num
  · intro i hi
    change (endpointEdge H hH i).card = 1 at hi
    have hcard : (endpointEdge H hH i).card = 2 := endpointEdge_card H hH i
    omega
  · intro i j hsub
    have hci := endpointEdge_card H hH i
    have hcj := endpointEdge_card H hH j
    have heq : endpointEdge H hH i = endpointEdge H hH j :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    exact endpointEdge_injective_of_noRepeated H hH hHE heq

/-- Theorem 4.1(3) (§4.1, p. 59): a triangle-free simple interval hypergraph
satisfies `|E| ≤ |V|²/4`, by Mantel's lemma applied to the endpoint graph. -/
@[bretto "B4.1-thm3" (page := 59) (status := proved) (fidelity := faithful)
  (note := "endpoint graph Γ(H) + Mantel; triangle-free via Γ(H); no-repeated-edge side condition explicit")]
theorem IsIntervalHypergraph.size_le_of_triangleFree (H : MultiHypergraph V ι)
    (hH : H.IsIntervalHypergraph) (hHE : H.HasNoRepeatedHyperedge)
    (hTF : (intervalEndpointGraph H hH).IsTriangleFree) :
    4 * H.size ≤ H.order ^ 2 := by
  have hΓ := intervalEndpointGraph_isGraph H hH hHE
  have hM := IsGraph.size_le hΓ hTF
  simpa [intervalEndpointGraph_size, intervalEndpointGraph_order] using hM

/-! ## §4.2 Unimodular hypergraphs and discrepancy -/

/-- Total unimodularity (§4.2.1.1, p. 60): every square submatrix has
determinant `0`, `1`, or `−1`. -/
def IsTotallyUnimodular {m n : Type*} (A : Matrix m n ℤ) : Prop :=
  ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n), Function.Injective r →
    Function.Injective c →
    (A.submatrix r c).det = 0 ∨ (A.submatrix r c).det = 1 ∨
      (A.submatrix r c).det = -1

/-- The incidence matrix over `ℤ`, with subtype enumerations (p. 60). -/
def incidenceMatrixInt (H : MultiHypergraph V ι)
    (ev : Fin H.verts.card ≃ ↥H.verts) (ei : Fin (Fintype.card ι) ≃ ι) :
    Matrix (Fin H.verts.card) (Fin (Fintype.card ι)) ℤ :=
  fun a b => if (ev a).val ∈ H.edge (ei b) then 1 else 0

/-- A unimodular hypergraph (§4.2.1.1, p. 60): its incidence matrix (for some
enumerations; any two differ by row/column permutations) is totally
unimodular. -/
def IsUnimodularHypergraph (H : MultiHypergraph V ι) : Prop :=
  ∃ (ev : Fin H.verts.card ≃ ↥H.verts) (ei : Fin (Fintype.card ι) ≃ ι),
    IsTotallyUnimodular (H.incidenceMatrixInt ev ei)

/-- Total unimodularity is preserved by submatrices along injective row/column
maps. -/
theorem IsTotallyUnimodular.submatrix {m n m' n' : Type*} {A : Matrix m n ℤ}
    (hA : IsTotallyUnimodular A) {f : m' → m} {g : n' → n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    IsTotallyUnimodular (A.submatrix f g) := by
  intro k r c hr hc
  have h := hA k (f ∘ r) (g ∘ c) (hf.comp hr) (hg.comp hc)
  simpa [Matrix.submatrix_apply, Function.comp_def] using h

/-- Total unimodularity is preserved by transposes. -/
theorem IsTotallyUnimodular.transpose {m n : Type*} {A : Matrix m n ℤ}
    (hA : IsTotallyUnimodular A) : IsTotallyUnimodular Aᵀ := by
  intro k r c hr hc
  have h := hA k c r hc hr
  have heq : (Aᵀ).submatrix r c = (A.submatrix c r)ᵀ := by
    ext i j
    rfl
  rw [heq, Matrix.det_transpose]
  exact h

/-- The canonical incidence matrix over `ℤ` with rows the vertex subtype and
columns the full edge index type. -/
def incidenceMatrixIntCanon (H : MultiHypergraph V ι) : Matrix ↥H.verts ι ℤ :=
  fun x y => if x.val ∈ H.edge y then 1 else 0

lemma incidenceMatrixInt_eq_submatrix (H : MultiHypergraph V ι)
    (ev : Fin H.verts.card ≃ ↥H.verts) (ei : Fin (Fintype.card ι) ≃ ι) :
    H.incidenceMatrixInt ev ei =
      (H.incidenceMatrixIntCanon).submatrix ev ei := by
  ext a b
  simp [incidenceMatrixInt, incidenceMatrixIntCanon, Matrix.submatrix_apply]

/-- Unimodularity is equivalent to total unimodularity of the canonical
incidence matrix (enumeration independence). -/
theorem isUnimodularHypergraph_iff_canonical (H : MultiHypergraph V ι) :
    H.IsUnimodularHypergraph ↔ IsTotallyUnimodular H.incidenceMatrixIntCanon := by
  constructor
  · rintro ⟨ev, ei, hTU⟩
    rw [incidenceMatrixInt_eq_submatrix] at hTU
    have h := hTU.submatrix (f := fun x : ↥H.verts => ev.symm x)
      (g := fun y : ι => ei.symm y) ev.symm.injective ei.symm.injective
    have heq : (H.incidenceMatrixIntCanon.submatrix ev ei).submatrix
        (fun x : ↥H.verts => ev.symm x) (fun y : ι => ei.symm y) =
        H.incidenceMatrixIntCanon := by
      ext x y
      simp [Matrix.submatrix_apply]
    rwa [heq] at h
  · intro h
    let ev : Fin H.verts.card ≃ ↥H.verts := H.verts.equivFin.symm
    let ei : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    refine ⟨ev, ei, ?_⟩
    rw [incidenceMatrixInt_eq_submatrix]
    exact h.submatrix ev.injective ei.injective

theorem IsUnimodularHypergraph.dual [DecidableEq ι] {H : MultiHypergraph V ι}
    (hH : H.IsUnimodularHypergraph) : H.dual.IsUnimodularHypergraph := by
  rw [isUnimodularHypergraph_iff_canonical] at hH ⊢
  have hmat : H.dual.incidenceMatrixIntCanon =
      (H.incidenceMatrixIntCanon).transpose.submatrix (fun x => x.val) id := by
    ext x y
    simp only [incidenceMatrixIntCanon, Matrix.submatrix_apply, Matrix.transpose_apply,
      id]
    have hmem : x.val ∈ H.dual.edge y ↔ y.val ∈ H.edge x.val := by
      change x.val ∈ H.star y.val ↔ y.val ∈ H.edge x.val
      simp [star]
    by_cases h : y.val ∈ H.edge x.val
    · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hm => h (hmem.mp hm)), ite_eq_right h]
  rw [hmat]
  exact hH.transpose.submatrix Subtype.val_injective Function.injective_id

theorem IsUnimodularHypergraph.induced [DecidableEq ι] {H : MultiHypergraph V ι}
    (hH : H.IsUnimodularHypergraph) (V' : Finset V) (hV' : V' ⊆ H.verts) :
    (H.induced V' hV').IsUnimodularHypergraph := by
  rw [isUnimodularHypergraph_iff_canonical] at hH ⊢
  let row : ↥(H.induced V' hV').verts → ↥H.verts :=
    fun x => ⟨x.val, hV' x.property⟩
  have hrowinj : Function.Injective row := by
    intro a b h
    have hval : a.val = b.val := congrArg (fun z : ↥H.verts => z.val) h
    exact Subtype.ext hval
  have hmat : (H.induced V' hV').incidenceMatrixIntCanon =
      H.incidenceMatrixIntCanon.submatrix row Subtype.val := by
    ext x y
    simp only [incidenceMatrixIntCanon, Matrix.submatrix_apply]
    change (if x.val ∈ H.edge y.val ∩ V' then (1 : ℤ) else 0) =
      if x.val ∈ H.edge y.val then 1 else 0
    have hmem : x.val ∈ H.edge y.val ∩ V' ↔ x.val ∈ H.edge y.val := by
      constructor
      · intro h
        exact (Finset.mem_inter.mp h).1
      · intro h
        exact Finset.mem_inter.mpr ⟨h, x.property⟩
    by_cases h : x.val ∈ H.edge y.val
    · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hm => h (hmem.mp hm)), ite_eq_right h]
  rw [hmat]
  exact hH.submatrix hrowinj Subtype.val_injective

theorem IsUnimodularHypergraph.subhypergraph [DecidableEq ι] {H : MultiHypergraph V ι}
    (hH : H.IsUnimodularHypergraph) (V' : Finset V) (hV' : V' ⊆ H.verts) :
    (H.subhypergraph V' hV').IsUnimodularHypergraph := by
  rw [isUnimodularHypergraph_iff_canonical] at hH ⊢
  let row : ↥(H.subhypergraph V' hV').verts → ↥H.verts :=
    fun x => ⟨x.val, hV' x.property⟩
  have hrowinj : Function.Injective row := by
    intro a b h
    have hval : a.val = b.val := congrArg (fun z : ↥H.verts => z.val) h
    exact Subtype.ext hval
  have hmat : (H.subhypergraph V' hV').incidenceMatrixIntCanon =
      H.incidenceMatrixIntCanon.submatrix row Subtype.val := by
    ext x y
    simp only [incidenceMatrixIntCanon, Matrix.submatrix_apply]
    change (if x.val ∈ H.edge y.val then (1 : ℤ) else 0) =
      if x.val ∈ H.edge y.val then 1 else 0
    rfl
  rw [hmat]
  exact hH.submatrix hrowinj Subtype.val_injective

theorem IsUnimodularHypergraph.partialHypergraph [DecidableEq ι] {H : MultiHypergraph V ι}
    (hH : H.IsUnimodularHypergraph) (J : Finset ι) :
    (H.partialHypergraph J).IsUnimodularHypergraph := by
  rw [isUnimodularHypergraph_iff_canonical] at hH ⊢
  have hJsub : J.biUnion H.edge ⊆ H.verts := by
    intro x hx
    obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hx
    exact H.edge_subset_verts i hxi
  let row : ↥(H.partialHypergraph J).verts → ↥H.verts :=
    fun x => ⟨x.val, hJsub x.property⟩
  have hrowinj : Function.Injective row := by
    intro a b h
    have hval : a.val = b.val := congrArg (fun z : ↥H.verts => z.val) h
    exact Subtype.ext hval
  have hmat : (H.partialHypergraph J).incidenceMatrixIntCanon =
      H.incidenceMatrixIntCanon.submatrix row Subtype.val := by
    ext x y
    simp only [incidenceMatrixIntCanon, Matrix.submatrix_apply]
    change (if x.val ∈ H.edge y.val then (1 : ℤ) else 0) =
      if x.val ∈ H.edge y.val then 1 else 0
    rfl
  rw [hmat]
  exact hH.submatrix hrowinj Subtype.val_injective

/-- Lemma 4.2 (§4.2.1.1, p. 60): the dual, induced subhypergraphs,
contained-edge subhypergraphs and partial hypergraphs of a unimodular
hypergraph are unimodular. -/
@[bretto "B4.2-lemma" (page := 60) (status := proved) (fidelity := faithful)
  (note := "dual, induced, contained-edge subhypergraph, partial hypergraph: transpose/submatrix closure")]
theorem IsUnimodularHypergraph.closure [DecidableEq ι] {H : MultiHypergraph V ι}
    (hH : H.IsUnimodularHypergraph) :
    H.dual.IsUnimodularHypergraph ∧
      (∀ (V' : Finset V) (hV' : V' ⊆ H.verts),
        (H.induced V' hV').IsUnimodularHypergraph) ∧
      (∀ (V' : Finset V) (hV' : V' ⊆ H.verts),
        (H.subhypergraph V' hV').IsUnimodularHypergraph) ∧
      (∀ J : Finset ι, (H.partialHypergraph J).IsUnimodularHypergraph) :=
  ⟨hH.dual, fun V' hV' => hH.induced V' hV',
   fun V' hV' => hH.subhypergraph V' hV',
   fun J => hH.partialHypergraph J⟩

/-- Discrepancy of a signing `χ` (§4.2.1.2, p. 61):
`disc(H, χ) = max_e |∑_{x∈e} χ(x)|`, signs encoded by `Bool`. -/
def discrepancyOf (H : MultiHypergraph V ι) (χ : ↥H.verts → Bool) : ℕ :=
  Finset.univ.sup fun i =>
    (∑ x ∈ (H.edge i).attach,
      (if χ ⟨x.val, H.edge_subset_verts i x.property⟩ then (1 : ℤ) else -1)).natAbs

/-- The discrepancy `disc(H)` (§4.2.1.2, p. 61): minimum over signings. -/
def discrepancy (H : MultiHypergraph V ι) : ℕ :=
  ((Finset.univ.image fun χ : ↥H.verts → Bool => H.discrepancyOf χ).min).getD 0

/-- The hereditary discrepancy (§4.2.1.2, p. 61): maximum discrepancy over
induced subhypergraphs. -/
def hereditaryDiscrepancy (H : MultiHypergraph V ι) : ℕ :=
  H.verts.powerset.attach.sup fun V' =>
    (H.induced V'.val (Finset.mem_powerset.mp V'.property)).discrepancy

private lemma mem_triple_int_iff {x : ℤ} :
    x ∈ ({-1, 0, 1} : Set ℤ) ↔ x = -1 ∨ x = 0 ∨ x = 1 := by simp

private theorem custom_tu_iff {m n : Type*} (A : Matrix m n ℤ) :
    IsTotallyUnimodular A ↔ Matrix.IsTotallyUnimodular A := by
  constructor
  · intro h k r c hr hc
    rcases h k r c hr hc with h0 | h1 | hm
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩
    · exact ⟨-1, by simp [hm]⟩
  · intro h k r c hr hc
    obtain ⟨s, hs⟩ := h k r c hr hc
    cases s <;> simp at hs ⊢ <;> omega

private def HasColBicoloring {m n : Type*} (A : Matrix m n ℤ) : Prop :=
  ∀ S : Finset n, ∃ σ : n → ℤ, (∀ j ∈ S, σ j = 1 ∨ σ j = -1) ∧
    ∀ i : m, ∑ j ∈ S, A i j * σ j ∈ ({-1, 0, 1} : Set ℤ)

private lemma HasColBicoloring.submatrix {m m' n n' : Type*} {A : Matrix m n ℤ}
    (hA : HasColBicoloring A) (f : m' → m) {g : n' → n} (hg : Function.Injective g) :
    HasColBicoloring (A.submatrix f g) := by
  classical
  intro S
  obtain ⟨σ, hσ_sign, hσ_sum⟩ := hA (S.image g)
  refine ⟨fun j => σ (g j), fun j hj => ?_, fun i => ?_⟩
  · exact hσ_sign (g j) (Finset.mem_image_of_mem g hj)
  · have hsum : (∑ j ∈ S, (A.submatrix f g) i j * σ (g j)) =
        ∑ k ∈ S.image g, A (f i) k * σ k := by
      rw [Finset.sum_image (fun a _ b _ hab => hg hab)]
      rfl
    rw [hsum]
    exact hσ_sum (f i)

set_option maxHeartbeats 800000 in
private lemma det_eq_zero_or_one_or_neg_one_of_hasColBicoloring :
    ∀ {k : ℕ} {B : Matrix (Fin k) (Fin k) ℤ},
      HasColBicoloring B → B.det = 0 ∨ B.det = 1 ∨ B.det = -1
  | 0, B, _ => by simp
  | k + 1, B, hB => by
    classical
    by_cases hdet : B.det = 0
    · exact Or.inl hdet
    · let y : Fin (k + 1) → ℤ := fun j => B.adjugate j 0
      have hy_mem : ∀ j : Fin (k + 1), y j = -1 ∨ y j = 0 ∨ y j = 1 := fun j => by
        dsimp only [y]
        rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
        simp only [Fin.succAbove_zero, Fin.val_zero, zero_add]
        have hminor := det_eq_zero_or_one_or_neg_one_of_hasColBicoloring
          (k := k) (B := B.submatrix Fin.succ j.succAbove)
          (hB.submatrix Fin.succ (Fin.succAbove_right_injective (p := j)))
        rcases neg_one_pow_eq_or ℤ (j : ℕ) with hp | hp <;>
          rcases hminor with hm | hm | hm <;> simp [hp, hm]
      have hBy : ∀ i : Fin (k + 1), (Matrix.mulVec B y) i = if i = 0 then B.det else 0 := fun i => by
        have hmul : (B * B.adjugate) i 0 = (B.det • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)) i 0 := by
          rw [Matrix.mul_adjugate]
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, y, Matrix.one_apply] using hmul
      let S : Finset (Fin (k + 1)) := Finset.univ.filter fun j => y j ≠ 0
      have hS_ne : S.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hS0
        have hy0 : y = 0 := funext fun j => by
          by_contra hj
          exact Finset.notMem_empty j (hS0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
        have h0 := hBy 0
        simp only [hy0, Matrix.mulVec_zero, Pi.zero_apply, ite_true] at h0
        exact hdet h0.symm
      obtain ⟨j₀, hj₀⟩ := hS_ne
      obtain ⟨σ', hσ'_sign, hσ'_sum⟩ := hB S
      let σ : Fin (k + 1) → ℤ := fun j => if j ∈ S then σ' j else 0
      have hBσ_mem : ∀ i : Fin (k + 1),
          (Matrix.mulVec B σ) i = -1 ∨ (Matrix.mulVec B σ) i = 0 ∨ (Matrix.mulVec B σ) i = 1 := fun i => by
        have heq : (Matrix.mulVec B σ) i = ∑ j ∈ S, B i j * σ' j := by
          simp [Matrix.mulVec, dotProduct, σ, mul_ite, Finset.sum_ite_mem]
        exact mem_triple_int_iff.mp (heq ▸ hσ'_sum i)
      have hdvd_coord : ∀ j : Fin (k + 1), (2 : ℤ) ∣ y j + σ j := fun j => by
        by_cases hj : j ∈ S
        · have hy_nz : y j ≠ 0 := (Finset.mem_filter.mp hj).2
          simp only [σ, hj, ite_true]
          rcases hy_mem j with hy1 | hy0 | hy1
          · rcases hσ'_sign j hj with hs | hs <;> omega
          · exact absurd hy0 hy_nz
          · rcases hσ'_sign j hj with hs | hs <;> omega
        · have hy0 : y j = 0 := by
            by_contra hne
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [σ, hj, hy0]
      have hdvd_vec : ∀ i : Fin (k + 1), (2 : ℤ) ∣ (Matrix.mulVec B y) i + (Matrix.mulVec B σ) i := fun i => by
        have hadd : (Matrix.mulVec B y) i + (Matrix.mulVec B σ) i =
            ∑ j : Fin (k + 1), B i j * (y j + σ j) := by
          rw [← Pi.add_apply, ← Matrix.mulVec_add]
          rfl
        rw [hadd]
        exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hdvd_coord j) (B i j)
      have hBσ_single : Matrix.mulVec B σ = (Matrix.mulVec B σ) 0 • Pi.single 0 1 := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp
        · have hd := hdvd_vec i
          rw [hBy i] at hd
          simp only [hi, ite_false, zero_add] at hd
          have hz : (Matrix.mulVec B σ) i = 0 := by rcases hBσ_mem i with h1 | h0 | h1 <;> omega
          simp [hi, hz]
      have hadj_eq : B.det * σ j₀ = (Matrix.mulVec B σ) 0 * y j₀ := by
        have h1 := congrFun (congrArg (fun v => Matrix.mulVec B.adjugate v) hBσ_single) j₀
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h1
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply, y] using h1
      have hy_j₀_nz : y j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
      have hσ_j₀ : σ j₀ = 1 ∨ σ j₀ = -1 := by simpa [σ, hj₀] using hσ'_sign j₀ hj₀
      rcases hy_mem j₀ with hy1 | hy0 | hy1
      · rcases hσ_j₀ with hs | hs <;> rcases hBσ_mem 0 with hw | hw | hw <;>
          (rw [hs, hy1, hw] at hadj_eq; omega)
      · exact absurd hy0 hy_j₀_nz
      · rcases hσ_j₀ with hs | hs <;> rcases hBσ_mem 0 with hw | hw | hw <;>
          (rw [hs, hy1, hw] at hadj_eq; omega)

private theorem matrix_isTotallyUnimodular_of_hasColBicoloring {m n : Type*}
    {A : Matrix m n ℤ} (h : HasColBicoloring A) : Matrix.IsTotallyUnimodular A := by
  rw [Matrix.isTotallyUnimodular_iff]
  intro k f g
  by_cases hg : Function.Injective g
  · have hB := h.submatrix f hg
    rcases det_eq_zero_or_one_or_neg_one_of_hasColBicoloring hB with h0 | h1 | hm
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩
    · exact ⟨-1, by simp [hm]⟩
  · rw [Function.Injective] at hg
    push Not at hg
    obtain ⟨a, b, hab, hne⟩ := hg
    have hzero : (A.submatrix f g).det = 0 := by
      refine Matrix.det_zero_of_column_eq hne ?_
      intro i
      simp [Matrix.submatrix, hab]
    rw [hzero]
    exact ⟨0, by simp⟩

private lemma HasColBicoloring.transpose_iff {m n : Type*} {A : Matrix m n ℤ} :
    HasColBicoloring Aᵀ ↔
      ∀ R : Finset m, ∃ ε : m → ℤ, (∀ i ∈ R, ε i = 1 ∨ ε i = -1) ∧
        ∀ j : n, ∑ i ∈ R, ε i * A i j ∈ ({-1, 0, 1} : Set ℤ) := by
  constructor
  · intro h R
    obtain ⟨σ, hσ, hsum⟩ := h R
    refine ⟨σ, hσ, fun j => ?_⟩
    have h' := hsum j
    simpa [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h'
  · intro h S
    obtain ⟨ε, hε, hsum⟩ := h S
    refine ⟨ε, hε, fun i => ?_⟩
    have h' := hsum i
    simpa [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h'

set_option maxHeartbeats 1600000 in
private theorem integral_of_mem_extremePoints_tu
    {κ P : Type*} [Fintype κ] [Fintype P] [DecidableEq P]
    {N : Matrix κ P ℤ} (hN : Matrix.IsTotallyUnimodular N) {b : κ → ℤ}
    {z : P → ℝ}
    (hz : z ∈ Set.extremePoints ℝ
      {x : P → ℝ | Matrix.mulVec (N.map (Int.cast : ℤ → ℝ)) x ≤ fun r => (b r : ℝ)}) :
    ∀ p : P, ∃ k : ℤ, z p = k := by
  classical
  let Nℝ : Matrix κ P ℝ := N.map (Int.cast : ℤ → ℝ)
  let Pset : Set (P → ℝ) := {x : P → ℝ | Matrix.mulVec Nℝ x ≤ fun r => (b r : ℝ)}
  have hzP' : Matrix.mulVec Nℝ z ≤ fun r => (b r : ℝ) := hz.1
  have htight : ∀ w : P → ℝ,
      (∀ r : κ, (Matrix.mulVec Nℝ z) r = (b r : ℝ) → (Matrix.mulVec Nℝ w) r = 0) → w = 0 := by
    intro w hw
    let S : ℝ := ∑ r : κ, |(Matrix.mulVec Nℝ w) r| /
      ((b r : ℝ) - (Matrix.mulVec Nℝ z) r)
    have hterm : ∀ r : κ, 0 ≤ |(Matrix.mulVec Nℝ w) r| /
        ((b r : ℝ) - (Matrix.mulVec Nℝ z) r) := fun r =>
      div_nonneg (abs_nonneg _) (sub_nonneg.mpr (hzP' r))
    have hS : 0 ≤ S := Finset.sum_nonneg fun r _ => hterm r
    let t : ℝ := (1 + S)⁻¹
    have ht : 0 < t := inv_pos.mpr (by linarith)
    have hmem : ∀ s : ℝ, |s| ≤ t → z + s • w ∈ Pset := by
      intro s hs r
      have hlin : (Matrix.mulVec Nℝ (z + s • w)) r =
          (Matrix.mulVec Nℝ z) r + s * (Matrix.mulVec Nℝ w) r := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        rfl
      rw [hlin]
      by_cases htightr : (Matrix.mulVec Nℝ z) r = (b r : ℝ)
      · rw [htightr, hw r htightr, mul_zero, add_zero]
      · have hlt : (Matrix.mulVec Nℝ z) r < (b r : ℝ) :=
          lt_of_le_of_ne (hzP' r) htightr
        let gap : ℝ := (b r : ℝ) - (Matrix.mulVec Nℝ z) r
        have hgap : 0 < gap := sub_pos.mpr hlt
        have hleS : |(Matrix.mulVec Nℝ w) r| / gap ≤ S := by
          change |(Matrix.mulVec Nℝ w) r| /
            ((b r : ℝ) - (Matrix.mulVec Nℝ z) r) ≤
              ∑ r' : κ, |(Matrix.mulVec Nℝ w) r'| /
                ((b r' : ℝ) - (Matrix.mulVec Nℝ z) r')
          exact Finset.single_le_sum (fun r' _ => hterm r') (Finset.mem_univ r)
        have hmul : |(Matrix.mulVec Nℝ w) r| ≤ S * gap := by
          rw [div_le_iff₀ hgap] at hleS
          linarith [mul_comm S gap]
        have ht1 : t * (1 + S) = 1 := by
          dsimp [t]
          rw [inv_mul_cancel₀ (by linarith : (1 + S) ≠ 0)]
        have hbound : t * |(Matrix.mulVec Nℝ w) r| ≤ gap := by
          have hle1 : |(Matrix.mulVec Nℝ w) r| ≤ (1 + S) * gap := by
            nlinarith [hmul, hgap, abs_nonneg ((Matrix.mulVec Nℝ w) r)]
          have hle2 : t * |(Matrix.mulVec Nℝ w) r| ≤ t * ((1 + S) * gap) :=
            mul_le_mul_of_nonneg_left hle1 ht.le
          calc t * |(Matrix.mulVec Nℝ w) r| ≤ t * ((1 + S) * gap) := hle2
            _ = (t * (1 + S)) * gap := by ring
            _ = gap := by rw [ht1, one_mul]
        have habs : |s * (Matrix.mulVec Nℝ w) r| ≤ t * |(Matrix.mulVec Nℝ w) r| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        have hle : s * (Matrix.mulVec Nℝ w) r ≤ gap :=
          (le_abs_self _).trans (habs.trans hbound)
        dsimp [gap] at hle
        linarith
    have hseg : z ∈ openSegment ℝ (z + t • w) (z + (-t) • w) := by
      refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
      ext p
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have htabs : |t| ≤ t := by rw [abs_of_pos ht]
    have hntabs : |-t| ≤ t := by rw [abs_neg, abs_of_pos ht]
    have hext := (mem_extremePoints.mp hz).2 (z + t • w) (hmem t htabs)
      (z + (-t) • w) (hmem (-t) hntabs) hseg
    have htw : t • w = 0 := by
      have h1 : z + t • w = z + 0 := by simpa using hext.1
      exact add_left_cancel h1
    rcases smul_eq_zero.mp htw with h | h
    · exact absurd h ht.ne'
    · exact h
  let T := {r : κ // (Matrix.mulVec Nℝ z) r = (b r : ℝ)}
  let N_T : Matrix T P ℝ := Nℝ.submatrix Subtype.val id
  have hMker : ∀ w : P → ℝ, Matrix.mulVec N_T w = 0 → w = 0 := by
    intro w hw
    apply htight w
    intro r hr
    have := congrFun hw ⟨r, hr⟩
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, N_T] at this
    exact this
  have hker_bot : LinearMap.ker (Matrix.mulVecLin N_T) = ⊥ := by
    rw [Matrix.ker_mulVecLin_eq_bot_iff]
    intro v hv
    exact hMker v hv
  have hinj : Function.Injective (Matrix.mulVecLin N_T) := by
    rw [← LinearMap.ker_eq_bot]
    exact hker_bot
  have hrank : N_T.rank = Fintype.card P := by
    change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin N_T)) = Fintype.card P
    rw [LinearMap.finrank_range_of_inj hinj]
    exact Module.finrank_fintype_fun_eq_card ℝ
  have hspan : Submodule.span ℝ (Set.range N_T.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row N_T, hrank]
    exact (Module.finrank_fintype_fun_eq_card ℝ).symm
  obtain ⟨κ', a, ha_inj, ha_span, ha_li⟩ :=
    exists_linearIndependent' (K := ℝ) N_T.row
  have : Finite κ' := ha_li.finite
  have : Fintype κ' := Fintype.ofFinite κ'
  have hspan' : Submodule.span ℝ (Set.range (N_T.row ∘ a)) = ⊤ := by
    rw [ha_span, hspan]
  have hcard : Fintype.card κ' = Fintype.card P := by
    have h1 := (linearIndependent_iff_card_eq_finrank_span
      (R := ℝ) (b := N_T.row ∘ a)).mp ha_li
    rw [h1]
    rw [Set.finrank, hspan', finrank_top, Module.finrank_fintype_fun_eq_card ℝ]
  let eCard : κ' ≃ P := (Fintype.equivFinOfCardEq hcard).trans (Fintype.equivFin P).symm
  let rsel : P → T := fun p => a (eCard.symm p)
  have hrowLI : LinearIndependent ℝ (fun p : P => N_T.row (rsel p)) := by
    have h := ha_li.comp eCard.symm eCard.symm.injective
    simpa [rsel, Function.comp_def] using h
  let Cℝ : Matrix P P ℝ := Nℝ.submatrix (fun p => (rsel p).val) id
  let C : Matrix P P ℤ := N.submatrix (fun p => (rsel p).val) id
  have hCmap : C.map (Int.cast : ℤ → ℝ) = Cℝ := by
    ext p q
    simp [C, Cℝ, Nℝ]
  have hrow : LinearIndependent ℝ Cℝ.row := by
    have hfun : Cℝ.row = fun p : P => N_T.row (rsel p) := by
      funext p q
      simp [Matrix.row, Cℝ, N_T]
    rw [hfun]
    exact hrowLI
  have hCℝdet : Cℝ.det ≠ 0 := by
    have hns : Cℝ.Nonsingular := Matrix.linearIndependent_row_iff.mp hrow
    exact Matrix.nonsingular_iff_det_ne_zero.mp hns
  have hCdet : C.det ≠ 0 := by
    intro h0
    apply hCℝdet
    have h1 := RingHom.map_det (Int.castRingHom ℝ) C
    rw [h0] at h1
    have hmap : (Int.castRingHom ℝ).mapMatrix C = Cℝ := by
      simp [RingHom.mapMatrix_apply, hCmap]
    rw [hmap] at h1
    exact h1.symm
  have hCmem := (Matrix.isTotallyUnimodular_iff_fintype N).mp hN P
    (fun p => (rsel p).val) id
  have hδ : C.det = 1 ∨ C.det = -1 := by
    obtain ⟨s, hs⟩ := hCmem
    have hsne : s ≠ 0 := by
      intro h
      apply hCdet
      rw [← hs]
      simp [h]
    cases s with
    | zero => exact absurd rfl hsne
    | neg => exact Or.inr (by simpa using hs.symm)
    | pos => exact Or.inl (by simpa using hs.symm)
  let b' : P → ℤ := fun p => b (rsel p).val
  have hCz : Matrix.mulVec (C.map (Int.cast : ℤ → ℝ)) z = fun p => (b' p : ℝ) := by
    ext p
    have htightp : (Matrix.mulVec Nℝ z) (rsel p).val = (b (rsel p).val : ℝ) :=
      (rsel p).property
    simpa [C, b', Nℝ, Matrix.mulVec, dotProduct] using htightp
  let y : P → ℤ := Matrix.mulVec C.adjugate b'
  have hmap_adj : C.adjugate.map (Int.cast : ℤ → ℝ) =
      (C.map (Int.cast : ℤ → ℝ)).adjugate := by
    simpa [RingHom.mapMatrix_apply] using
      RingHom.map_adjugate (Int.castRingHom ℝ) C
  have hdetmap : (C.map (Int.cast : ℤ → ℝ)).det = (C.det : ℝ) := by
    simpa [RingHom.mapMatrix_apply] using
      (RingHom.map_det (Int.castRingHom ℝ) C).symm
  have hcast_y : (fun p => (y p : ℝ)) =
      Matrix.mulVec (C.map (Int.cast : ℤ → ℝ)).adjugate (fun p => (b' p : ℝ)) := by
    rw [← hmap_adj]
    ext p
    simp [y, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  have h_adj_mulvec :
      Matrix.mulVec (C.map (Int.cast : ℤ → ℝ)).adjugate (fun p => (b' p : ℝ)) =
        (C.det : ℝ) • z := by
    have h1 := congrArg (fun M => Matrix.mulVec M z) (Matrix.adjugate_mul (C.map (Int.cast : ℤ → ℝ)))
    rw [← Matrix.mulVec_mulVec, hCz] at h1
    rw [hdetmap] at h1
    simpa [Matrix.smul_mulVec] using h1
  have hyz : ∀ p, (y p : ℝ) = (C.det : ℝ) * z p := by
    intro p
    have := congrFun (hcast_y.trans h_adj_mulvec) p
    simpa using this
  rcases hδ with h1 | hm1
  · intro p
    refine ⟨y p, ?_⟩
    have := hyz p
    rw [h1] at this
    norm_num at this
    exact this.symm
  · intro p
    refine ⟨-y p, ?_⟩
    have := hyz p
    rw [hm1] at this
    norm_num at this
    push_cast
    linarith

private theorem matrix_fromRows_neg {m n : Type*}
    {A : Matrix m n ℤ} (hA : Matrix.IsTotallyUnimodular A) :
    Matrix.IsTotallyUnimodular (Matrix.fromRows A (-A)) := by
  rw [Matrix.isTotallyUnimodular_iff] at hA ⊢
  intro k f g
  classical
  let s : Fin k → SignType := fun i => match f i with | Sum.inl _ => 1 | Sum.inr _ => -1
  let r : Fin k → m := fun i => match f i with | Sum.inl a => a | Sum.inr a => a
  have hsub : (Matrix.fromRows A (-A)).submatrix f g =
      Matrix.of (fun i j => (s i : ℤ) * (A.submatrix r g) i j) := by
    ext i j
    rcases hfi : f i with a | a
    · simp [Matrix.submatrix_apply, hfi, s, r]
    · simp [Matrix.submatrix_apply, hfi, s, r]
  rw [hsub, Matrix.det_mul_column]
  obtain ⟨t, ht⟩ := hA k r g
  refine ⟨(∏ i, s i) * t, ?_⟩
  have hprod : (∏ i, (s i : ℤ)) = (↑(∏ i, s i) : ℤ) := by
    have h := map_prod (g := (SignType.castHom (α := ℤ) : SignType →*₀ ℤ).toMonoidHom)
      (f := s) Finset.univ
    exact h.symm
  rw [hprod, ← ht]
  norm_cast

set_option maxHeartbeats 1600000 in
private theorem exists_zero_one_halving {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι κ ℤ} (hM : Matrix.IsTotallyUnimodular M) :
    ∃ y : ι → ℤ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      ∀ j, (∑ i, M i j) / 2 ≤ ∑ i, M i j * y i ∧
        ∑ i, M i j * y i ≤ (∑ i, M i j + 1) / 2 := by
  classical
  let N : Matrix ((κ ⊕ ι) ⊕ (κ ⊕ ι)) ι ℤ :=
    Matrix.fromRows (Matrix.fromRows Mᵀ (1 : Matrix ι ι ℤ))
      (-(Matrix.fromRows Mᵀ (1 : Matrix ι ι ℤ)))
  have hMT : Matrix.IsTotallyUnimodular Mᵀ := hM.transpose
  have hA : Matrix.IsTotallyUnimodular (Matrix.fromRows Mᵀ (1 : Matrix ι ι ℤ)) :=
    (Matrix.fromRows_one_isTotallyUnimodular_iff Mᵀ).mpr hMT
  have hNtu : Matrix.IsTotallyUnimodular N := matrix_fromRows_neg hA
  let b : (κ ⊕ ι) ⊕ (κ ⊕ ι) → ℤ :=
    Sum.elim (Sum.elim (fun j => (∑ i, M i j + 1) / 2) (fun _ => 1))
      (Sum.elim (fun j => -((∑ i, M i j) / 2)) (fun _ => 0))
  let Nℝ : Matrix ((κ ⊕ ι) ⊕ (κ ⊕ ι)) ι ℝ := N.map (Int.cast : ℤ → ℝ)
  let P : Set (ι → ℝ) := {x : ι → ℝ | Matrix.mulVec Nℝ x ≤ fun r => (b r : ℝ)}
  have hmem : ∀ x, x ∈ P ↔
      ((∀ j, ∑ i, (M i j : ℝ) * x i ≤ (((∑ i, M i j + 1) / 2 : ℤ) : ℝ)) ∧
        ∀ i, x i ≤ 1) ∧
      ((∀ j, (((∑ i, M i j) / 2 : ℤ) : ℝ) ≤ ∑ i, (M i j : ℝ) * x i) ∧
        ∀ i, 0 ≤ x i) := by
    intro x
    simp only [P, Set.mem_ofPred_eq, N, Nℝ, b, Matrix.mulVec_apply_eq_sum, Pi.le_def,
      Sum.forall, Matrix.map_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.neg_apply]
    simp [mul_comm]
  have hhalf : (fun _ : ι => (1 / 2 : ℝ)) ∈ P := by
    have hd : ∀ j, ∑ i, (M i j : ℝ) * (1 / 2) = ((∑ i, M i j : ℤ) : ℝ) / 2 := fun j => by
      rw [← Finset.sum_mul]
      push_cast
      ring
    refine (hmem _).2 ⟨⟨fun j => ?_, fun _ => by norm_num⟩, fun j => ?_, fun _ => by norm_num⟩
    · rw [hd j, div_le_iff₀ two_pos]
      exact_mod_cast (by omega : ∑ i, M i j ≤ (∑ i, M i j + 1) / 2 * 2)
    · rw [hd j, le_div_iff₀ two_pos]
      exact_mod_cast (by omega : (∑ i, M i j) / 2 * 2 ≤ ∑ i, M i j)
  have hclosed : IsClosed P :=
    isClosed_le (continuous_const.matrix_mulVec continuous_id) continuous_const
  have hcomp : IsCompact P := by
    have hbox : IsCompact (Set.Icc (fun _ : ι => (0 : ℝ)) (fun _ : ι => (1 : ℝ))) :=
      isCompact_Icc
    refine hbox.of_isClosed_subset hclosed ?_
    intro x hx
    have hx' := (hmem x).1 hx
    exact ⟨fun i => hx'.2.2 i, fun i => hx'.1.2 i⟩
  obtain ⟨z, hz⟩ := hcomp.extremePoints_nonempty ⟨fun _ => (1 / 2 : ℝ), hhalf⟩
  have hzint : ∀ p : ι, ∃ k : ℤ, z p = k := by
    apply integral_of_mem_extremePoints_tu hNtu
    exact hz
  choose y hy using hzint
  have hzP := (hmem z).1 hz.1
  simp only [hy] at hzP
  refine ⟨y, fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
  · exact_mod_cast hzP.2.2 i
  · exact_mod_cast hzP.1.2 i
  · exact_mod_cast hzP.2.1 j
  · exact_mod_cast hzP.1.1 j

private theorem exists_signs_of_finite_tu {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι κ ℤ} (hM : Matrix.IsTotallyUnimodular M) :
    ∃ ε : ι → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ j, ∑ i, ε i * M i j ∈ ({-1, 0, 1} : Set ℤ) := by
  obtain ⟨y, hy, hyM⟩ := exists_zero_one_halving hM
  refine ⟨fun i => 1 - 2 * y i, fun i => by
    obtain ⟨h0, h1⟩ := hy i
    change 1 - 2 * y i = 1 ∨ 1 - 2 * y i = -1
    omega, fun j => ?_⟩
  have hsum : ∑ i, (1 - 2 * y i) * M i j =
      ∑ i, M i j - 2 * ∑ i, M i j * y i := by
    have h1 : ∑ i, (1 - 2 * y i) * M i j = ∑ i, (M i j - 2 * (M i j * y i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
  have hbounds := hyM j
  have hmem : ∑ i, M i j - 2 * ∑ i, M i j * y i ∈ ({-1, 0, 1} : Set ℤ) := by
    rw [mem_triple_int_iff]
    omega
  rw [hsum]
  exact hmem

private def vertexSign {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq V]
    (H : MultiHypergraph V ι) (χ : ↥H.verts → Bool) (v : V) : ℤ :=
  if h : v ∈ H.verts then (if χ ⟨v, h⟩ then (1 : ℤ) else -1) else 0

private lemma discrepancyOf_eq_sum_vertexSign {V : Type*} {ι : Type*} [Fintype ι]
    [DecidableEq V] (H : MultiHypergraph V ι) (χ : ↥H.verts → Bool) :
    H.discrepancyOf χ = Finset.univ.sup fun i =>
      (∑ x ∈ H.edge i, vertexSign H χ x).natAbs := by
  classical
  unfold discrepancyOf
  apply Finset.sup_congr rfl
  intro i _
  have hsum : (∑ x ∈ (H.edge i).attach,
        (if χ ⟨x.val, H.edge_subset_verts i x.property⟩ then (1 : ℤ) else -1)) =
      ∑ x ∈ H.edge i, vertexSign H χ x := by
    rw [← Finset.sum_attach (H.edge i) (vertexSign H χ)]
    apply Finset.sum_congr rfl
    intro x _
    simp [vertexSign, H.edge_subset_verts i x.property]
  rw [hsum]

private lemma discrepancy_le_of_discrepancyOf_le {V : Type*} {ι : Type*} [Fintype ι]
    [DecidableEq V] {H : MultiHypergraph V ι} {χ : ↥H.verts → Bool} {k : ℕ}
    (h : H.discrepancyOf χ ≤ k) : H.discrepancy ≤ k := by
  classical
  set s : Finset ℕ := (Finset.univ : Finset (↥H.verts → Bool)).image fun χ => H.discrepancyOf χ
  have hne : s.Nonempty :=
    ⟨H.discrepancyOf (fun _ => false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hmin : s.min.getD 0 = s.min' hne := by
    rw [← Finset.coe_min' hne]
    rfl
  unfold discrepancy
  change s.min.getD 0 ≤ k
  rw [hmin]
  exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ χ))).trans h

private lemma exists_discrepancyOf_le_of_discrepancy_le {V : Type*} {ι : Type*} [Fintype ι]
    [DecidableEq V] {H : MultiHypergraph V ι} {k : ℕ}
    (h : H.discrepancy ≤ k) : ∃ χ : ↥H.verts → Bool, H.discrepancyOf χ ≤ k := by
  classical
  set s : Finset ℕ := (Finset.univ : Finset (↥H.verts → Bool)).image fun χ => H.discrepancyOf χ
  have hne : s.Nonempty :=
    ⟨H.discrepancyOf (fun _ => false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hmin : s.min.getD 0 = s.min' hne := by
    rw [← Finset.coe_min' hne]
    rfl
  unfold discrepancy at h
  change s.min.getD 0 ≤ k at h
  rw [hmin] at h
  obtain ⟨χ, hχmem, hχeq⟩ := Finset.mem_image.mp (Finset.min'_mem s hne)
  refine ⟨χ, ?_⟩
  rw [hχeq]
  exact h

private lemma sum_vertexSign_eq_two_count {V : Type*} {ι : Type*} [Fintype ι]
    [DecidableEq V] (H : MultiHypergraph V ι) (c : V → Fin 2) (i : ι) :
    (∑ x ∈ H.edge i,
        vertexSign H (fun v : ↥H.verts => decide (c v.val = 0)) x) =
      2 * (((H.edge i).filter fun x => c x = 0).card : ℤ) - (H.edge i).card := by
  classical
  have hper : ∀ x ∈ H.edge i,
      vertexSign H (fun v : ↥H.verts => decide (c v.val = 0)) x =
        2 * (if c x = 0 then (1 : ℤ) else 0) - 1 := by
    intro x hx
    have hv : x ∈ H.verts := H.edge_subset_verts i hx
    have hcx : c x = 0 ∨ c x = 1 := by
      by_cases h0 : c x = 0
      · exact Or.inl h0
      · exact Or.inr (Fin.eq_one_of_ne_zero _ h0)
    rcases hcx with h0 | h1
    · simp [vertexSign, hv, h0]
    · have hne : c x ≠ 0 := by rw [h1]; decide
      simp [vertexSign, hv, h1]
  calc
    (∑ x ∈ H.edge i, vertexSign H (fun v : ↥H.verts => decide (c v.val = 0)) x)
        = ∑ x ∈ H.edge i, (2 * (if c x = 0 then (1 : ℤ) else 0) - 1) :=
          Finset.sum_congr rfl hper
    _ = 2 * (∑ x ∈ H.edge i, if c x = 0 then (1 : ℤ) else 0) -
          ∑ x ∈ H.edge i, (1 : ℤ) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = 2 * (((H.edge i).filter fun x => c x = 0).card : ℤ) - (H.edge i).card := by
          rw [Finset.sum_boole (fun x => c x = 0) (H.edge i)]
          simp [Finset.sum_const]

private lemma card_filter_colors_two {V : Type*} {ι : Type*} [Fintype ι]
    [DecidableEq V] (H : MultiHypergraph V ι) (c : V → Fin 2) (i : ι) :
    (H.edge i).card =
      ((H.edge i).filter fun x => c x = 0).card + ((H.edge i).filter fun x => c x = 1).card := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := H.edge i) (p := fun x => c x = 0)]
  congr 1
  have hnot : (H.edge i).filter (fun x => ¬ c x = 0) =
      (H.edge i).filter fun x => c x = 1 := by
    apply Finset.filter_congr
    intro x _
    constructor
    · intro h
      have hcx : c x = 0 ∨ c x = 1 := by
        by_cases h0 : c x = 0
        · exact Or.inl h0
        · exact Or.inr (Fin.eq_one_of_ne_zero _ h0)
      rcases hcx with h0 | h1
      · exact absurd h0 h
      · exact h1
    · intro h h0
      rw [h] at h0
      exact absurd h0 (by decide)
  rw [hnot]

private lemma natAbs_le_one_iff_abs_le_one (z : ℤ) : z.natAbs ≤ 1 ↔ |z| ≤ 1 := by
  have hcast : ((z.natAbs : ℕ) : ℤ) = |z| := by
    simp
  constructor
  · intro h
    have h' : ((z.natAbs : ℕ) : ℤ) ≤ (1 : ℤ) := by exact_mod_cast h
    rwa [hcast] at h'
  · intro h
    have h' : ((z.natAbs : ℕ) : ℤ) ≤ (1 : ℤ) := by rwa [hcast]
    exact_mod_cast h'

private lemma sum_ite_color_zero_eq_two_count {V : Type*} [DecidableEq V]
    (e : Finset V) (c : V → Fin 2) :
    (∑ x ∈ e, (if c x = 0 then (1 : ℤ) else -1)) =
      2 * ((e.filter fun x => c x = 0).card : ℤ) - e.card := by
  classical
  calc
    (∑ x ∈ e, (if c x = 0 then (1 : ℤ) else -1))
        = ∑ x ∈ e, (2 * (if c x = 0 then (1 : ℤ) else 0) - 1) := by
          apply Finset.sum_congr rfl
          intro x _
          split_ifs <;> norm_num
    _ = 2 * (∑ x ∈ e, if c x = 0 then (1 : ℤ) else 0) - ∑ x ∈ e, (1 : ℤ) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = 2 * ((e.filter fun x => c x = 0).card : ℤ) - e.card := by
          rw [Finset.sum_boole (fun x => c x = 0) e]
          simp [Finset.sum_const]

private lemma nat_equitable_two_iff {k n0 n1 : ℕ} (hk : k = n0 + n1) :
    (k / 2 ≤ n0 ∧ n0 ≤ (k + 1) / 2 ∧ k / 2 ≤ n1 ∧ n1 ≤ (k + 1) / 2) ↔
      |(n0 : ℤ) - n1| ≤ 1 := by
  have h1 : k / 2 ≤ n0 ↔ k ≤ 2 * n0 + 1 := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by decide : (0:ℕ) < 2)]
    omega
  have h2 : n0 ≤ (k + 1) / 2 ↔ 2 * n0 ≤ k + 1 := by
    rw [Nat.le_div_iff_mul_le (by decide : (0:ℕ) < 2)]
    omega
  have h3 : k / 2 ≤ n1 ↔ k ≤ 2 * n1 + 1 := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by decide : (0:ℕ) < 2)]
    omega
  have h4 : n1 ≤ (k + 1) / 2 ↔ 2 * n1 ≤ k + 1 := by
    rw [Nat.le_div_iff_mul_le (by decide : (0:ℕ) < 2)]
    omega
  simp only [h1, h2, h3, h4]
  clear h1 h2 h3 h4
  rw [abs_le]
  omega

private lemma discrepancy_le_one_iff_exists_equitable_two {V : Type*} {ι : Type*}
    [Fintype ι] [DecidableEq V] (H : MultiHypergraph V ι) :
    H.discrepancy ≤ 1 ↔ ∃ c : V → Fin 2, H.IsEquitableKColoring (by norm_num) c := by
  classical
  constructor
  · intro hdisc
    obtain ⟨χ, hχ⟩ := exists_discrepancyOf_le_of_discrepancy_le hdisc
    rw [discrepancyOf_eq_sum_vertexSign] at hχ
    let c : V → Fin 2 := fun v =>
      if h : v ∈ H.verts then (if χ ⟨v, h⟩ then 0 else 1) else 0
    refine ⟨c, ?_⟩
    intro i t
    have hterm_le : (∑ x ∈ H.edge i, vertexSign H χ x).natAbs ≤ 1 := by
      have h1 := Finset.le_sup (s := Finset.univ)
        (f := fun j => (∑ x ∈ H.edge j, vertexSign H χ x).natAbs)
        (Finset.mem_univ i)
      exact h1.trans hχ
    have hsum_eq : (∑ x ∈ H.edge i, vertexSign H χ x) =
        ∑ x ∈ H.edge i, (if c x = 0 then (1 : ℤ) else -1) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hv : x ∈ H.verts := H.edge_subset_verts i hx
      by_cases hχx : χ ⟨x, hv⟩ <;> simp [vertexSign, c, hv, hχx]
    have hsum_non : (∑ x ∈ H.edge i, vertexSign H χ x) =
        2 * (((H.edge i).filter fun x => c x = 0).card : ℤ) - (H.edge i).card := by
      rw [hsum_eq]
      exact sum_ite_color_zero_eq_two_count (H.edge i) c
    have hk := card_filter_colors_two H c i
    set n0 := ((H.edge i).filter fun x => c x = 0).card
    set n1 := ((H.edge i).filter fun x => c x = 1).card
    have hdiff_abs : |(n0 : ℤ) - n1| ≤ 1 := by
      have hterm_nat := hterm_le
      rw [hsum_non] at hterm_nat
      have habs := (natAbs_le_one_iff_abs_le_one _).mp hterm_nat
      have hcase : (2 * (n0 : ℤ) - (H.edge i).card) = (n0 : ℤ) - n1 := by
        rw [hk]
        omega
      rw [← hcase]
      exact habs
    have harith := (nat_equitable_two_iff hk).mpr hdiff_abs
    have ht : t = 0 ∨ t = 1 := by
      by_cases h0 : t = 0
      · exact Or.inl h0
      · exact Or.inr (Fin.eq_one_of_ne_zero _ h0)
    rcases ht with rfl | rfl
    · exact ⟨harith.1, harith.2.1⟩
    · exact ⟨harith.2.2.1, harith.2.2.2⟩
  · rintro ⟨c, hc⟩
    let χ : ↥H.verts → Bool := fun v => decide (c v.val = 0)
    have hsum_le : ∀ i, (∑ x ∈ H.edge i, vertexSign H χ x).natAbs ≤ 1 := by
      intro i
      have hk := card_filter_colors_two H c i
      set n0 := ((H.edge i).filter fun x => c x = 0).card
      set n1 := ((H.edge i).filter fun x => c x = 1).card
      have hsum_eq : (∑ x ∈ H.edge i, vertexSign H χ x) =
          2 * (n0 : ℤ) - (H.edge i).card := by
        have h := sum_vertexSign_eq_two_count H c i
        simpa [χ, n0] using h
      have h0 := hc i 0
      have h1 := hc i 1
      have h0' : (H.edge i).card / 2 ≤ n0 ∧ n0 ≤ ((H.edge i).card + 1) / 2 := by
        simpa [n0] using h0
      have h1' : (H.edge i).card / 2 ≤ n1 ∧ n1 ≤ ((H.edge i).card + 1) / 2 := by
        simpa [n1] using h1
      have hdiff_abs : |(n0 : ℤ) - n1| ≤ 1 :=
        (nat_equitable_two_iff hk).mp ⟨h0'.1, h0'.2, h1'.1, h1'.2⟩
      have hcase : (∑ x ∈ H.edge i, vertexSign H χ x) = (n0 : ℤ) - n1 := by
        rw [hsum_eq, hk]
        omega
      rw [hcase]
      exact (natAbs_le_one_iff_abs_le_one _).mpr hdiff_abs
    apply discrepancy_le_of_discrepancyOf_le (H := H) (χ := χ) (k := 1)
    rw [discrepancyOf_eq_sum_vertexSign]
    exact Finset.sup_le fun i _ => hsum_le i

private lemma hereditaryDiscrepancy_le_one_iff_forall_induced {V : Type*} {ι : Type*}
    [Fintype ι] [DecidableEq V] (H : MultiHypergraph V ι) :
    H.hereditaryDiscrepancy ≤ 1 ↔
      ∀ (V' : Finset V) (hV' : V' ⊆ H.verts), (H.induced V' hV').discrepancy ≤ 1 := by
  unfold hereditaryDiscrepancy
  constructor
  · intro h V' hV'
    have hmem : (⟨V', Finset.mem_powerset.mpr hV'⟩ : ↥(H.verts.powerset)) ∈
        H.verts.powerset.attach := Finset.mem_attach _ _
    have hle := Finset.le_sup (f := fun V'' : ↥(H.verts.powerset) =>
      (H.induced V''.val (Finset.mem_powerset.mp V''.property)).discrepancy) hmem
    exact hle.trans h
  · intro h
    apply Finset.sup_le
    intro V' _
    exact h V'.val (Finset.mem_powerset.mp V'.property)

private lemma sum_nat_Icc_neg_one_pow_mem {a b : ℕ} :
    (∑ k ∈ Finset.Icc a b, (-1 : ℤ) ^ k) ∈ ({-1, 0, 1} : Set ℤ) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (not_le.mpr hab), Finset.sum_empty]
    simp
  · push Not at hab
    have hformula : ∀ d : ℕ,
        (∑ k ∈ Finset.Icc a (a + d), (-1 : ℤ) ^ k) =
          if Even (d + 1) then 0 else (-1 : ℤ) ^ a := by
      intro d
      induction d with
      | zero =>
          rw [show a + 0 = a from rfl, Finset.Icc_self]
          have hodd : ¬ Even (0 + 1) := by decide
          simp [hodd]
      | succ d ih =>
          have hb : a ≤ a + d + 1 := by omega
          rw [show a + (d + 1) = (a + d) + 1 by omega]
          rw [Finset.sum_Icc_succ_top hb (fun k => (-1 : ℤ) ^ k)]
          rw [show a + d + 1 = a + (d + 1) by omega]
          rw [pow_add]
          rw [ih]
          by_cases hprev : Even (d + 1)
          · have hcur : ¬ Even (d + 2) := by
              rw [show d + 2 = (d + 1) + 1 by omega, Nat.even_add_one]
              exact not_not.mpr hprev
            rw [ite_eq_left hprev, ite_eq_right hcur]
            simp [neg_one_pow_eq_ite, hprev]
          · have hcur : Even (d + 2) := by
              rw [show d + 2 = (d + 1) + 1 by omega, Nat.even_add_one]
              exact hprev
            rw [ite_eq_right hprev, ite_eq_left hcur]
            simp [neg_one_pow_eq_ite, hprev]
    have hd : b = a + (b - a) := by omega
    rw [hd, hformula (b - a)]
    split_ifs
    · simp
    · rcases neg_one_pow_eq_or ℤ a with h | h <;> simp [h]

private lemma sum_fin_neg_one_pow_of_convex {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P]
    (hconv : ∀ i j k : Fin n, i ≤ j → j ≤ k → P i → P k → P j) :
    (∑ k : Fin n, if P k then (-1 : ℤ) ^ (k : ℕ) else 0) ∈ ({-1, 0, 1} : Set ℤ) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter P
  by_cases hS : S.Nonempty
  · let l := S.min' hS
    let r := S.max' hS
    have hS_eq : S = Finset.Icc l r := by
      apply Finset.Subset.antisymm
      · intro x hx
        exact Finset.mem_Icc.mpr ⟨S.min'_le x hx, S.le_max' x hx⟩
      · intro x hx
        have hx' := Finset.mem_Icc.mp hx
        have hlS : l ∈ S := S.min'_mem hS
        have hrS : r ∈ S := S.max'_mem hS
        have hlP : P l := (Finset.mem_filter.mp hlS).2
        have hrP : P r := (Finset.mem_filter.mp hrS).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hconv l x r hx'.1 hx'.2 hlP hrP⟩
    have hsum_eq : (∑ k : Fin n, if P k then (-1 : ℤ) ^ (k : ℕ) else 0) =
        ∑ k ∈ Finset.Icc l r, (-1 : ℤ) ^ (k : ℕ) := by
      rw [← Finset.sum_filter (s := (Finset.univ : Finset (Fin n))) (p := P)
        (f := fun k : Fin n => (-1 : ℤ) ^ (k : ℕ))]
      change (∑ k ∈ S, (-1 : ℤ) ^ (k : ℕ)) = _
      rw [hS_eq]
    rw [hsum_eq]
    rw [Finset.sum_fin_Icc_eq_sum_nat_Icc]
    have hfilter : (∑ i ∈ Finset.Icc (l : ℕ) r,
        if h : i < n then (-1 : ℤ) ^ ((⟨i, h⟩ : Fin n) : ℕ) else 0) =
        ∑ i ∈ Finset.Icc (l : ℕ) r, (-1 : ℤ) ^ i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      have hrn : (r : ℕ) < n := r.isLt
      have hlt : i < n := lt_of_le_of_lt hi'.2 hrn
      simp [hlt]
    rw [hfilter]
    exact sum_nat_Icc_neg_one_pow_mem
  · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    have hzero : (∑ k : Fin n, if P k then (-1 : ℤ) ^ (k : ℕ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hk : ¬ P k := by
        intro hpk
        have : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpk⟩
        rw [hS0] at this
        exact Finset.notMem_empty k this
      simp [hk]
    rw [hzero]
    simp

private lemma sum_finset_eq_sum_orderIsoOfFin {α : Type*} [LinearOrder α]
    (R : Finset α) (f : α → ℤ) :
    (∑ i ∈ R, f i) = ∑ k : Fin R.card, f (R.orderIsoOfFin rfl k).val := by
  classical
  rw [← Finset.sum_attach R f]
  change (∑ x : ↥R, f x.val) = ∑ k : Fin R.card, f (R.orderIsoOfFin rfl k).val
  symm
  exact Fintype.sum_equiv (R.orderIsoOfFin rfl).toEquiv
    (fun k : Fin R.card => f (R.orderIsoOfFin rfl k).val)
    (fun x : ↥R => f x.val) (fun _ => rfl)

private lemma interval_alt_sign_column_sum_mem {V : Type*} {ι : Type*} [Fintype ι]
    [DecidableEq V] {H : MultiHypergraph V ι}
    (ev : Fin H.verts.card ≃ ↥H.verts)
    (hev : ∀ i : ι, ∃ a b : Fin H.verts.card, a < b ∧
      ∀ k, (ev k).val ∈ H.edge i ↔ a ≤ k ∧ k ≤ b)
    (R : Finset (Fin H.verts.card)) (i : ι) :
    (∑ k ∈ R,
        (if h : k ∈ R then
          (-1 : ℤ) ^ (((R.orderIsoOfFin rfl).symm ⟨k, h⟩ : Fin R.card).val) else 0) *
          (if (ev k).val ∈ H.edge i then (1 : ℤ) else 0)) ∈ ({-1, 0, 1} : Set ℤ) := by
  classical
  obtain ⟨a, b, _hab, hmem⟩ := hev i
  let eR := R.orderIsoOfFin rfl
  have hrewrite : (∑ k ∈ R,
        (if h : k ∈ R then
          (-1 : ℤ) ^ (((R.orderIsoOfFin rfl).symm ⟨k, h⟩ : Fin R.card).val) else 0) *
          (if (ev k).val ∈ H.edge i then (1 : ℤ) else 0)) =
      ∑ t : Fin R.card,
        if (a ≤ (R.orderEmbOfFin rfl t) ∧ (R.orderEmbOfFin rfl t) ≤ b)
        then (-1 : ℤ) ^ (t : ℕ) else 0 := by
    let f : Fin H.verts.card → ℤ := fun k =>
      (if h : k ∈ R then
        (-1 : ℤ) ^ (((R.orderIsoOfFin rfl).symm ⟨k, h⟩ : Fin R.card).val) else 0) *
        (if (ev k).val ∈ H.edge i then (1 : ℤ) else 0)
    have hre : (∑ k ∈ R, f k) = ∑ t : Fin R.card, f (R.orderEmbOfFin rfl t) := by
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ R rfl]
      rw [Finset.sum_map]
      rfl
    rw [hre]
    apply Finset.sum_congr rfl
    intro t _
    have heq_symm : ∀ h : R.orderEmbOfFin rfl t ∈ R,
        (R.orderIsoOfFin rfl).symm ⟨R.orderEmbOfFin rfl t, h⟩ = t := by
      intro h
      apply (R.orderIsoOfFin rfl).injective
      rw [OrderIso.apply_symm_apply]
      exact Subtype.ext (Finset.coe_orderIsoOfFin_apply R rfl t)
    have hmem_t : (ev (R.orderEmbOfFin rfl t)).val ∈ H.edge i ↔
        a ≤ R.orderEmbOfFin rfl t ∧ R.orderEmbOfFin rfl t ≤ b := hmem _
    by_cases hP : a ≤ R.orderEmbOfFin rfl t ∧ R.orderEmbOfFin rfl t ≤ b
    · have hE : (ev (R.orderEmbOfFin rfl t)).val ∈ H.edge i := hmem_t.mpr hP
      simp [f, heq_symm, Finset.orderEmbOfFin_mem, hE, hP]
    · have hE : (ev (R.orderEmbOfFin rfl t)).val ∉ H.edge i := by
        rw [hmem_t]
        exact hP
      simp [f, hE, hP]
  rw [hrewrite]
  apply sum_fin_neg_one_pow_of_convex
  intro t1 t2 t3 h12 h23 hP1 hP3
  have hval12 : R.orderEmbOfFin rfl t1 ≤ R.orderEmbOfFin rfl t2 :=
    (R.orderEmbOfFin rfl).monotone h12
  have hval23 : R.orderEmbOfFin rfl t2 ≤ R.orderEmbOfFin rfl t3 :=
    (R.orderEmbOfFin rfl).monotone h23
  refine ⟨?_, ?_⟩
  · exact le_trans hP1.1 hval12
  · exact le_trans hval23 hP3.2

set_option maxHeartbeats 800000 in
/-- Proposition 4.1 (§4.2, p. 64): an interval hypergraph is unimodular.
Proved by converting the consecutive-ones property into the Ghouila–Houri
signing condition (Theorem 4.5); the boundary cases are the vacuous zero
matrices. -/
@[bretto "B4.1-prop" (page := 64) (status := proved) (fidelity := faithful)
  (note := "consecutive-ones row signing + Ghouila-Houri sufficiency")]
theorem IsIntervalHypergraph.isUnimodularHypergraph {V : Type*} {ι : Type*}
    [Fintype ι] [DecidableEq V] {H : MultiHypergraph V ι}
    (hH : H.IsIntervalHypergraph) : H.IsUnimodularHypergraph := by
  classical
  obtain ⟨ev, hev⟩ := hH
  let ei : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let A : Matrix (Fin H.verts.card) (Fin (Fintype.card ι)) ℤ :=
    H.incidenceMatrixInt ev ei
  have hcol : HasColBicoloring Aᵀ := by
    rw [HasColBicoloring.transpose_iff]
    intro R
    refine ⟨fun k =>
      if h : k ∈ R then
        (-1 : ℤ) ^ (((R.orderIsoOfFin rfl).symm ⟨k, h⟩ : Fin R.card).val) else 0,
      fun k hk => ?_, fun j => ?_⟩
    · have hneg : (-1 : ℤ) ^ (((R.orderIsoOfFin rfl).symm ⟨k, hk⟩ : Fin R.card).val) = 1 ∨
          (-1 : ℤ) ^ (((R.orderIsoOfFin rfl).symm ⟨k, hk⟩ : Fin R.card).val) = -1 :=
        neg_one_pow_eq_or ℤ _
      simpa [hk] using hneg
    · have hsum := interval_alt_sign_column_sum_mem ev hev R (ei j)
      -- hsum is sum over k∈R with factor if h : k∈R then ... else0 times if ev k ∈ edge
      -- our sum is same with A k j = if ... then1 else0
      convert hsum using 2 with k hk
      simp [A, MultiHypergraph.incidenceMatrixInt, hk]
  have hAm : Matrix.IsTotallyUnimodular Aᵀ :=
    matrix_isTotallyUnimodular_of_hasColBicoloring hcol
  have hA : Matrix.IsTotallyUnimodular A := by
    simpa using hAm.transpose
  refine ⟨ev, ei, ?_⟩
  exact (custom_tu_iff A).mpr hA

private lemma sum_trace_attach_eq_filter {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq V]
    (H : MultiHypergraph V ι) (V' : Finset V) (i : ι) (f : ↥V' → ℤ) :
    (∑ x ∈ (H.edge i ∩ V').attach,
        f ⟨x.val, (Finset.mem_inter.mp x.property).2⟩) =
      ∑ v ∈ Finset.univ.filter (fun v : ↥V' => v.val ∈ H.edge i), f v := by
  classical
  refine Finset.sum_bij (fun x _ => (⟨x.val, (Finset.mem_inter.mp x.property).2⟩ : ↥V'))
    ?_ ?_ ?_ ?_
  · intro x _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_inter.mp x.property).1
  · intro x1 _ x2 _ h
    have hv := congrArg (fun z : ↥V' => (z : V)) h
    exact Subtype.ext hv
  · intro v hv
    refine ⟨⟨v.val, ?_⟩, Finset.mem_attach _ _, ?_⟩
    · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hv).2, v.property⟩
    · exact Subtype.ext rfl
  · intro x _
    rfl

private lemma sum_filter_subtype_eq_sum_ite {V : Type*} [DecidableEq V]
    (V' E : Finset V) (f : ↥V' → ℤ) :
    (∑ v ∈ Finset.univ.filter (fun v : ↥V' => v.val ∈ E), f v) =
      ∑ v : ↥V', if v.val ∈ E then f v else 0 := by
  classical
  rw [Finset.sum_filter]

private def inducedVertex {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq V]
    (H : MultiHypergraph V ι) (V' : Finset V) (hV' : V' ⊆ H.verts) (v : ↥V') :
    ↥(H.induced V' hV').verts :=
  ⟨v.val, by change v.val ∈ V'; exact v.property⟩

private lemma induced_edge_sum_eq_sum_subtype {V : Type*} {ι : Type*} [Fintype ι]
    [DecidableEq V] (H : MultiHypergraph V ι) (V' : Finset V) (hV' : V' ⊆ H.verts)
    (χ : ↥(H.induced V' hV').verts → Bool) (i : ι) :
    (∑ x ∈ (H.edge i ∩ V').attach,
        (if χ (inducedVertex H V' hV' ⟨x.val, (Finset.mem_inter.mp x.property).2⟩)
          then (1 : ℤ) else -1)) =
      ∑ v : ↥V', if v.val ∈ H.edge i then
        (if χ (inducedVertex H V' hV' v) then (1 : ℤ) else -1) else 0 := by
  classical
  let f : ↥V' → ℤ := fun v => if χ (inducedVertex H V' hV' v) then (1 : ℤ) else -1
  have h1 := sum_trace_attach_eq_filter H V' i f
  rw [sum_filter_subtype_eq_sum_ite V' (H.edge i) f] at h1
  rw [h1]

private lemma trace_card_le_one_of_not_mem_inducedIndices {V : Type*} {ι : Type*}
    [Fintype ι] [DecidableEq V] (H : MultiHypergraph V ι) (V' : Finset V) {i : ι}
    (hi : i ∉ H.inducedIndices V') :
    (H.trace V' i).card ≤ 1 := by
  classical
  by_contra h
  push Not at h
  have hne : (H.trace V' i).Nonempty := Finset.card_pos.mp (by omega)
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne, Or.inr h⟩)

private lemma sum_trace_attach_sign_natAbs_le_one {V : Type*} {ι : Type*}
    [Fintype ι] [DecidableEq V] (H : MultiHypergraph V ι) (V' : Finset V)
    (χ : ↥V' → Bool) {i : ι} (hi : i ∉ H.inducedIndices V') :
    (∑ x ∈ (H.edge i ∩ V').attach,
        (if χ ⟨x.val, (Finset.mem_inter.mp x.property).2⟩ then (1 : ℤ) else -1)).natAbs ≤ 1 := by
  classical
  have hcard := trace_card_le_one_of_not_mem_inducedIndices H V' hi
  have habs : |∑ x ∈ (H.edge i ∩ V').attach,
        (if χ ⟨x.val, (Finset.mem_inter.mp x.property).2⟩ then (1 : ℤ) else -1)| ≤ 1 := by
    calc
      |∑ x ∈ (H.edge i ∩ V').attach,
          (if χ ⟨x.val, (Finset.mem_inter.mp x.property).2⟩ then (1 : ℤ) else -1)|
          ≤ ∑ x ∈ (H.edge i ∩ V').attach,
              |(if χ ⟨x.val, (Finset.mem_inter.mp x.property).2⟩ then (1 : ℤ) else -1)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _x ∈ (H.edge i ∩ V').attach, (1 : ℤ) := by
            apply Finset.sum_congr rfl
            intro x _
            split_ifs <;> norm_num
      _ = ((H.edge i ∩ V').card : ℤ) := by
            rw [Finset.sum_const, Finset.card_attach]
            simp
      _ ≤ 1 := by exact_mod_cast hcard
  exact (natAbs_le_one_iff_abs_le_one _).mpr habs

private lemma mem_triple_of_natAbs_le_one {z : ℤ} (h : z.natAbs ≤ 1) :
    z ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [mem_triple_int_iff]
  have h' := (natAbs_le_one_iff_abs_le_one z).mp h
  rw [abs_le] at h'
  omega

set_option maxHeartbeats 1600000 in
private theorem isUnimodularHypergraph_of_hereditaryDiscrepancy_le_one
    {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq V] {H : MultiHypergraph V ι}
    (h3 : H.hereditaryDiscrepancy ≤ 1) : H.IsUnimodularHypergraph := by
  classical
  let ev : Fin H.verts.card ≃ ↥H.verts := H.verts.equivFin.symm
  let ei : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let A : Matrix (Fin H.verts.card) (Fin (Fintype.card ι)) ℤ :=
    H.incidenceMatrixInt ev ei
  have hforall := (hereditaryDiscrepancy_le_one_iff_forall_induced H).mp h3
  have hcol : HasColBicoloring Aᵀ := by
    rw [HasColBicoloring.transpose_iff]
    intro R
    let V' : Finset V := R.image fun k => (ev k).val
    have hV' : V' ⊆ H.verts := by
      intro v hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
      exact (ev k).property
    have hdiscV : (H.induced V' hV').discrepancy ≤ 1 := hforall V' hV'
    obtain ⟨χ, hχ⟩ := exists_discrepancyOf_le_of_discrepancy_le hdiscV
    let f : ↥V' → ℤ := fun v => if χ (inducedVertex H V' hV' v) then (1 : ℤ) else -1
    let mapR : ∀ k ∈ R, ↥V' := fun k hk =>
      ⟨(ev k).val, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩
    let σ : Fin H.verts.card → ℤ := fun k => if h : k ∈ R then f (mapR k h) else 0
    refine ⟨σ, ?_, fun j => ?_⟩
    · intro k hk
      dsimp only [σ]
      rw [dite_eq_left hk]
      dsimp only [f]
      split_ifs <;> simp
    · let i : ι := ei j
      have hsum_bij : (∑ k ∈ R, σ k * A k j) =
          ∑ v : ↥V', if v.val ∈ H.edge i then f v else 0 := by
        refine Finset.sum_bij (fun k hk => mapR k hk) ?_ ?_ ?_ ?_
        · intro k hk
          exact Finset.mem_univ _
        · intro k1 hk1 k2 hk2 h
          have hv := congrArg Subtype.val h
          exact ev.injective (Subtype.ext hv)
        · intro v hv
          obtain ⟨k, hk, hkv⟩ := Finset.mem_image.mp v.property
          refine ⟨k, hk, ?_⟩
          apply Subtype.ext
          exact hkv
        · intro k hk
          dsimp only [σ, f, mapR]
          rw [dite_eq_left hk]
          have hmapval : (⟨(ev k).val, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩ : ↥V').val = (ev k).val := rfl
          by_cases hm : (ev k).val ∈ H.edge i
          · have hm' : (⟨(ev k).val, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩ : ↥V').val ∈ H.edge i := by
              simpa [hmapval] using hm
            simp [A, MultiHypergraph.incidenceMatrixInt, i, hm]
          · have hm' : ¬ (⟨(ev k).val, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩ : ↥V').val ∈ H.edge i := by
              simpa [hmapval] using hm
            simp [A, MultiHypergraph.incidenceMatrixInt, i, hm]
      have hbound : (∑ v : ↥V', if v.val ∈ H.edge i then f v else 0).natAbs ≤ 1 := by
        by_cases hi : i ∈ H.inducedIndices V'
        · let G := H.induced V' hV'
          let e : {i // i ∈ H.inducedIndices V'} := ⟨i, hi⟩
          have hGterm_le : (∑ x ∈ (G.edge e).attach,
              (if χ ⟨x.val, G.edge_subset_verts e x.property⟩ then (1 : ℤ) else -1)).natAbs ≤ 1 := by
            have hsup := Finset.le_sup (s := Finset.univ)
              (f := fun e : {i // i ∈ H.inducedIndices V'} =>
                (∑ x ∈ ((H.induced V' hV').edge e).attach,
                  (if χ ⟨x.val, (H.induced V' hV').edge_subset_verts e x.property⟩ then (1 : ℤ) else -1)).natAbs)
              (Finset.mem_univ e)
            exact hsup.trans hχ
          have heq : (∑ x ∈ (G.edge e).attach,
              (if χ ⟨x.val, G.edge_subset_verts e x.property⟩ then (1 : ℤ) else -1)) =
              ∑ v : ↥V', if v.val ∈ H.edge i then f v else 0 := by
            have hbase := induced_edge_sum_eq_sum_subtype H V' hV' χ i
            have hleft : (∑ x ∈ (G.edge e).attach,
                (if χ ⟨x.val, G.edge_subset_verts e x.property⟩ then (1 : ℤ) else -1)) =
                (∑ x ∈ (H.edge i ∩ V').attach,
                  (if χ (inducedVertex H V' hV' ⟨x.val, (Finset.mem_inter.mp x.property).2⟩)
                    then (1 : ℤ) else -1)) := by
              rfl
            rw [hleft, hbase]
          rw [← heq]
          exact hGterm_le
        · have htrace := sum_trace_attach_sign_natAbs_le_one H V' (fun v : ↥V' => χ (inducedVertex H V' hV' v)) hi
          have hbase := induced_edge_sum_eq_sum_subtype H V' hV' χ i
          rw [← hbase]
          exact htrace
      have htriple := mem_triple_of_natAbs_le_one hbound
      rwa [hsum_bij]
  have hAm : Matrix.IsTotallyUnimodular Aᵀ :=
    matrix_isTotallyUnimodular_of_hasColBicoloring hcol
  have hA : Matrix.IsTotallyUnimodular A := by
    simpa using hAm.transpose
  refine ⟨ev, ei, ?_⟩
  exact (custom_tu_iff A).mpr hA

private lemma int_sub_two_mul_mem {s t : ℤ} (h1 : s / 2 ≤ t) (h2 : t ≤ (s + 1) / 2) :
    s - 2 * t = -1 ∨ s - 2 * t = 0 ∨ s - 2 * t = 1 := by
  omega

set_option maxHeartbeats 1600000 in
private theorem hereditaryDiscrepancy_le_one_of_unimodular
    {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq V] {H : MultiHypergraph V ι}
    (hH : H.IsUnimodularHypergraph) : H.hereditaryDiscrepancy ≤ 1 := by
  classical
  rw [hereditaryDiscrepancy_le_one_iff_forall_induced]
  intro V' hV'
  obtain ⟨ev, ei, hTU⟩ := hH
  let A : Matrix (Fin H.verts.card) (Fin (Fintype.card ι)) ℤ :=
    H.incidenceMatrixInt ev ei
  have hA : Matrix.IsTotallyUnimodular A := (custom_tu_iff A).mp hTU
  let M : Matrix ↥V' (Fin (Fintype.card ι)) ℤ :=
    fun v j => if v.val ∈ H.edge (ei j) then 1 else 0
  let r : ↥V' → Fin H.verts.card := fun v => ev.symm ⟨v.val, hV' v.property⟩
  have hMeq : M = A.submatrix r id := by
    ext v j
    simp [M, A, MultiHypergraph.incidenceMatrixInt, r]
  have hM : Matrix.IsTotallyUnimodular M := by
    rw [hMeq]
    exact hA.submatrix r id
  obtain ⟨y, hy01, hyM⟩ := exists_zero_one_halving hM
  let G := H.induced V' hV'
  let invV : ↥G.verts → ↥V' := fun u => ⟨u.val, u.property⟩
  let χ : ↥G.verts → Bool := fun u => decide (y (invV u) = 0)
  have hχ_prop : ∀ v : ↥V', χ (inducedVertex H V' hV' v) = decide (y v = 0) := by
    intro v
    congr 1
  have hdisc : G.discrepancyOf χ ≤ 1 := by
    unfold discrepancyOf
    apply Finset.sup_le
    intro e _
    let j : Fin (Fintype.card ι) := ei.symm e.val
    have hsum_eq : (∑ x ∈ (H.edge e.val ∩ V').attach,
        (if χ (inducedVertex H V' hV' ⟨x.val, (Finset.mem_inter.mp x.property).2⟩)
          then (1 : ℤ) else -1)) =
        ∑ v : ↥V', if v.val ∈ H.edge e.val then
          (if χ (inducedVertex H V' hV' v) then (1 : ℤ) else -1) else 0 :=
      induced_edge_sum_eq_sum_subtype H V' hV' χ e.val
    have hsig : (∑ v : ↥V', if v.val ∈ H.edge e.val then
          (if χ (inducedVertex H V' hV' v) then (1 : ℤ) else -1) else 0) =
        ∑ v : ↥V', if v.val ∈ H.edge (ei j) then (1 - 2 * y v) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      have hv : χ (inducedVertex H V' hV' v) = decide (y v = 0) := hχ_prop v
      rw [hv]
      obtain ⟨h0, h1⟩ := hy01 v
      by_cases hmem : v.val ∈ H.edge (ei j)
      · have hmem0 : v.val ∈ H.edge e.val := by simpa [j] using hmem
        by_cases hyv : y v = 0
        · simp [hmem0, hmem, hyv]
        · have hyv1 : y v = 1 := by omega
          have hdec : ¬ (y v = 0) := hyv
          simp [hmem0, hmem, hyv1]
      · have hmem0 : v.val ∉ H.edge e.val := by simpa [j] using hmem
        simp [hmem0, hmem]
    have hsum_term : (∑ v : ↥V', if v.val ∈ H.edge (ei j) then (1 - 2 * y v) else 0) =
        (∑ v : ↥V', M v j) - 2 * (∑ v : ↥V', M v j * y v) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hm : v.val ∈ H.edge (ei j)
      · simp [M, hm]
      · simp [M, hm]
    have hs_nonneg : 0 ≤ ∑ v : ↥V', M v j := by
      apply Finset.sum_nonneg
      intro v _
      by_cases hm : v.val ∈ H.edge (ei j) <;> simp [M, hm]
    have hbound := hyM j
    have htriple : (∑ v : ↥V', if v.val ∈ H.edge (ei j) then (1 - 2 * y v) else 0) ∈
        ({-1, 0, 1} : Set ℤ) := by
      rw [hsum_term]
      rw [mem_triple_int_iff]
      exact int_sub_two_mul_mem hbound.1 hbound.2
    have hterm_le : (∑ x ∈ (H.edge e.val ∩ V').attach,
        (if χ (inducedVertex H V' hV' ⟨x.val, (Finset.mem_inter.mp x.property).2⟩)
          then (1 : ℤ) else -1)).natAbs ≤ 1 := by
      rw [hsum_eq, hsig]
      exact (natAbs_le_one_iff_abs_le_one _).mpr (by
        rw [abs_le]
        rw [mem_triple_int_iff] at htriple
        omega)
    -- Compare the term in `discrepancyOf G χ` with the intersection sum
    have hterm_eq : (∑ x ∈ (G.edge e).attach,
        (if χ ⟨x.val, G.edge_subset_verts e x.property⟩ then (1 : ℤ) else -1)) =
        (∑ x ∈ (H.edge e.val ∩ V').attach,
          (if χ (inducedVertex H V' hV' ⟨x.val, (Finset.mem_inter.mp x.property).2⟩)
            then (1 : ℤ) else -1)) := by
      rfl
    rw [hterm_eq]
    exact hterm_le
  apply discrepancy_le_of_discrepancyOf_le (H := G) (χ := χ) (k := 1)
  exact hdisc

private def edgeVerts {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq V]
    (H : MultiHypergraph V ι) (i : ι) : Finset ↥H.verts :=
  Finset.univ.filter fun x : ↥H.verts => x.val ∈ H.edge i

private lemma card_edgeVerts {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq V]
    (H : MultiHypergraph V ι) (i : ι) :
    (edgeVerts H i).card = (H.edge i).card := by
  classical
  rw [← Finset.card_attach (s := H.edge i)]
  symm
  refine Finset.card_bij (fun x _ => (⟨x.val, H.edge_subset_verts i x.property⟩ : ↥H.verts))
    ?_ ?_ ?_
  · intro x hx
    simp [edgeVerts, x.property]
  · intro x1 _ x2 _ h
    exact Subtype.ext (congrArg (fun z : ↥H.verts => z.val) h)
  · intro v hv
    have hvE : v.val ∈ H.edge i := (Finset.mem_filter.mp hv).2
    refine ⟨⟨v.val, hvE⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext rfl

private lemma sum_edge_vertexSign_eq_sum_edgeVerts {V : Type*} {ι : Type*}
    [Fintype ι] [DecidableEq V] (H : MultiHypergraph V ι) (i : ι)
    (χ : ↥H.verts → Bool) :
    (∑ x ∈ H.edge i, vertexSign H χ x) =
      ∑ x ∈ edgeVerts H i, (if χ x then (1 : ℤ) else -1) := by
  classical
  refine Finset.sum_bij
    (fun x hx => (⟨x, H.edge_subset_verts i hx⟩ : ↥H.verts)) ?_ ?_ ?_ ?_
  · intro x hx
    simp [edgeVerts, hx]
  · intro x1 hx1 x2 hx2 h
    exact congrArg (fun z : ↥H.verts => z.val) h
  · intro v hv
    have hvE : v.val ∈ H.edge i := (Finset.mem_filter.mp hv).2
    refine ⟨v.val, hvE, ?_⟩
    exact Subtype.ext rfl
  · intro x hx
    simp [vertexSign, H.edge_subset_verts i hx]

private lemma sum_prod_piFinset_eq (α : Type*) [Fintype α] [DecidableEq α]
    (S : Finset α) (t : ℝ) :
    (∑ χ : α → Bool, Real.exp (t * ∑ x ∈ S,
        ((if χ x then (1 : ℤ) else -1 : ℤ) : ℝ))) =
      (2 * Real.cosh t) ^ S.card * (2 : ℝ) ^ (Fintype.card α - S.card) := by
  classical
  let g : α → Bool → ℝ := fun x b =>
    if x ∈ S then Real.exp (t * ((if b then (1 : ℤ) else -1 : ℤ) : ℝ)) else 1
  have hpoint : ∀ χ : α → Bool,
      Real.exp (t * ∑ x ∈ S, ((if χ x then (1 : ℤ) else -1 : ℤ) : ℝ)) =
        ∏ x : α, g x (χ x) := by
    intro χ
    rw [Finset.mul_sum, Real.exp_sum]
    calc
      (∏ x ∈ S, Real.exp (t * ((if χ x then (1 : ℤ) else -1 : ℤ) : ℝ)))
          = ∏ x ∈ S, g x (χ x) := by
              apply Finset.prod_congr rfl
              intro x hx
              simp [g, hx]
      _ = ∏ x : α, g x (χ x) := by
              exact Finset.prod_subset (Finset.subset_univ S)
                (fun x _ hx => by simp [g, hx])
  calc
    (∑ χ : α → Bool, Real.exp (t * ∑ x ∈ S,
        ((if χ x then (1 : ℤ) else -1 : ℤ) : ℝ)))
        = ∑ χ : α → Bool, ∏ x : α, g x (χ x) := by
          apply Finset.sum_congr rfl
          intro χ _
          exact hpoint χ
    _ = ∏ x : α, ∑ b : Bool, g x b := by
          have h := Finset.sum_prod_piFinset (s := (Finset.univ : Finset Bool))
            (g := fun x (b : Bool) => g x b)
          rw [Fintype.piFinset_univ] at h
          simpa using h
    _ = ∏ x : α, if x ∈ S then 2 * Real.cosh t else 2 := by
          apply Finset.prod_congr rfl
          intro x _
          by_cases hx : x ∈ S
          · rw [Fintype.sum_bool]
            have h1 : g x true = Real.exp t := by simp [g, hx]
            have h2 : g x false = Real.exp (-t) := by
              simp [g, hx]
            rw [ite_eq_left hx, h1, h2, Real.cosh_eq]
            ring
          · rw [Fintype.sum_bool, ite_eq_right hx]
            simp [g, hx]
            norm_num
    _ = (2 * Real.cosh t) ^ S.card * (2 : ℝ) ^ (Fintype.card α - S.card) := by
          rw [Finset.prod_ite (s := (Finset.univ : Finset α)) (p := fun x => x ∈ S)
            (f := fun _ => 2 * Real.cosh t) (g := fun _ => (2 : ℝ))]
          have h1 : (Finset.univ.filter fun x : α => x ∈ S) = S := by
            ext x; simp
          have h2 : (Finset.univ.filter fun x : α => ¬ x ∈ S).card =
              Fintype.card α - S.card := by
            have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
              (p := fun x => x ∈ S)
            rw [h1, Finset.card_univ] at h
            omega
          rw [h1, Finset.prod_const, Finset.prod_const]
          rw [h2]

private lemma partition_sum_bound (α : Type*) [Fintype α] [DecidableEq α]
    (S : Finset α) (t : ℝ) :
    (∑ χ : α → Bool, Real.exp (t * ∑ x ∈ S,
        ((if χ x then (1 : ℤ) else -1 : ℤ) : ℝ))) ≤
      (2 : ℝ) ^ Fintype.card α * Real.exp (t ^ 2 * (S.card : ℝ) / 2) := by
  classical
  rw [sum_prod_piFinset_eq]
  set c : ℝ := 2 * Real.cosh t
  set d : ℝ := 2 * Real.exp (t ^ 2 / 2)
  have hcd : c ≤ d := by
    dsimp [c, d]
    have h := Real.cosh_le_exp_half_sq t
    nlinarith [h, Real.exp_pos (t ^ 2 / 2)]
  have hnonneg : 0 ≤ c := by
    dsimp [c]
    have := Real.cosh_pos t
    positivity
  have hpow : c ^ S.card ≤ d ^ S.card :=
    pow_le_pow_left₀ hnonneg hcd S.card
  have hd_nonneg : 0 ≤ d := by
    dsimp [d]; positivity
  have hmul : c ^ S.card * (2 : ℝ) ^ (Fintype.card α - S.card) ≤
      d ^ S.card * (2 : ℝ) ^ (Fintype.card α - S.card) :=
    mul_le_mul_of_nonneg_right hpow (by positivity)
  refine hmul.trans (le_of_eq ?_)
  have hk : S.card ≤ Fintype.card α := by
    simpa using Finset.card_le_univ S
  have hdpow : d ^ S.card = (2 : ℝ) ^ S.card * Real.exp (t ^ 2 * (S.card : ℝ) / 2) := by
    dsimp [d]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 1
    ring_nf
  rw [hdpow]
  have hpow2 : (2 : ℝ) ^ S.card * (2 : ℝ) ^ (Fintype.card α - S.card) =
      (2 : ℝ) ^ Fintype.card α := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  calc
    (2 : ℝ) ^ S.card * Real.exp (t ^ 2 * (S.card : ℝ) / 2) *
        (2 : ℝ) ^ (Fintype.card α - S.card)
        = ((2 : ℝ) ^ S.card * (2 : ℝ) ^ (Fintype.card α - S.card)) *
            Real.exp (t ^ 2 * (S.card : ℝ) / 2) := by ring
    _ = (2 : ℝ) ^ Fintype.card α * Real.exp (t ^ 2 * (S.card : ℝ) / 2) := by
          rw [hpow2]

private lemma card_lt_of_exp_sum_lt {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (f : Ω → ℝ) {L t B : ℝ} (ht : 0 < t) (hB : 0 < B)
    (hsum : (∑ χ : Ω, Real.exp (t * f χ)) ≤ B) :
    (((Finset.univ.filter fun χ : Ω => L < f χ).card : ℕ) : ℝ) * Real.exp (t * L) < B := by
  classical
  set P : Finset Ω := Finset.univ.filter fun χ => L < f χ
  by_cases hP : P.Nonempty
  · have hle : ((P.card : ℕ) : ℝ) * Real.exp (t * L) =
        ∑ χ ∈ P, Real.exp (t * L) := by
      rw [Finset.sum_const]
      simp [nsmul_eq_mul]
    have hlt : (∑ χ ∈ P, Real.exp (t * L)) < ∑ χ ∈ P, Real.exp (t * f χ) := by
      apply Finset.sum_lt_sum_of_nonempty hP
      intro χ hχ
      apply Real.exp_lt_exp.mpr
      have hχ' : L < f χ := (Finset.mem_filter.mp hχ).2
      nlinarith [mul_lt_mul_of_pos_left hχ' ht]
    have hle2 : (∑ χ ∈ P, Real.exp (t * f χ)) ≤ ∑ χ : Ω, Real.exp (t * f χ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro χ _ _
      exact (Real.exp_pos _).le
    rw [hle]
    linarith
  · have hP0 : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
    rw [hP0]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact hB

set_option maxHeartbeats 2400000 in
/-- Theorem 4.7 (§4.2, p. 62): `disc(H) ≤ √(2n ln(2m))`, where `n` is the
order and `m` the size. Proved from the finite-sum Chernoff bound (Theorem
4.6, using `cosh t ≤ exp(t²/2)`) and the union bound; the cases `m = 0` and
`n = 0` are checked separately. -/
@[bretto "B4.7-thm" (page := 62) (status := proved) (fidelity := faithful)
  (note := "finite-sum Chernoff bound (Thm 4.6); boundary cases checked")]
theorem discrepancy_le {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq V]
    (H : MultiHypergraph V ι) :
    (H.discrepancy : ℝ) ≤ Real.sqrt (2 * H.order * Real.log (2 * H.size)) := by
  classical
  let n : ℕ := H.order
  let m : ℕ := H.size
  let L : ℝ := Real.sqrt (2 * (n : ℝ) * Real.log (2 * (m : ℝ)))
  by_cases hzero : m = 0 ∨ n = 0
  · rcases hzero with hm | hn
    · have : IsEmpty ι := by
        rw [← Fintype.card_eq_zero_iff]
        simpa [m, MultiHypergraph.size] using hm
      have hdis0 : H.discrepancy = 0 := by
        apply le_antisymm _ (Nat.zero_le _)
        apply discrepancy_le_of_discrepancyOf_le (H := H) (χ := fun _ => false) (k := 0)
        simp [MultiHypergraph.discrepancyOf]
      have hR0 : Real.sqrt (2 * H.order * Real.log (2 * H.size)) = 0 := by
        simp [MultiHypergraph.size]
      rw [hdis0, hR0]
      norm_num
    · have hverts : H.verts = ∅ := by
        apply Finset.card_eq_zero.mp
        simpa [MultiHypergraph.order, n] using hn
      have hedge : ∀ i, H.edge i = ∅ := by
        intro i
        apply Finset.subset_empty.mp
        rw [← hverts]
        exact H.edge_subset_verts i
      have hdis0 : H.discrepancy = 0 := by
        apply le_antisymm _ (Nat.zero_le _)
        apply discrepancy_le_of_discrepancyOf_le (H := H) (χ := fun _ => false) (k := 0)
        simp [MultiHypergraph.discrepancyOf, hedge]
      have hR0 : Real.sqrt (2 * H.order * Real.log (2 * H.size)) = 0 := by
        simp [MultiHypergraph.order, hverts]
      rw [hdis0, hR0]
      norm_num
  · push Not at hzero
    obtain ⟨hmne, hnne⟩ := hzero
    have hm0 : 0 < m := Nat.pos_of_ne_zero hmne
    have hn0 : 0 < n := Nat.pos_of_ne_zero hnne
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    have hlogpos : 0 < Real.log (2 * (m : ℝ)) := by
      apply Real.log_pos
      nlinarith
    have hradpos : 0 < 2 * (n : ℝ) * Real.log (2 * (m : ℝ)) := by nlinarith
    have hLpos : 0 < L := by
      dsimp [L]
      exact Real.sqrt_pos.mpr hradpos
    have hLsq : L ^ 2 = 2 * (n : ℝ) * Real.log (2 * (m : ℝ)) := by
      dsimp [L]
      rw [Real.sq_sqrt hradpos.le]
    let t : ℝ := L / (n : ℝ)
    have htpos : 0 < t := div_pos hLpos hnR
    have hkeyexp : Real.exp (t ^ 2 * (n : ℝ) / 2 - t * L) = 1 / (2 * (m : ℝ)) := by
      have hkey : t ^ 2 * (n : ℝ) / 2 - t * L = - Real.log (2 * (m : ℝ)) := by
        dsimp [t]
        field_simp [hnR.ne']
        rw [hLsq]
        field_simp [hnR.ne']
        ring
      rw [hkey, Real.exp_neg, Real.exp_log (by positivity : (0:ℝ) < 2 * (m : ℝ))]
      rw [one_div]
    let B : ℝ := (2 : ℝ) ^ n * Real.exp (t ^ 2 * (n : ℝ) / 2)
    have hBpos : 0 < B := by dsimp [B]; positivity
    have hBdiv : B / Real.exp (t * L) = (2 : ℝ) ^ n / (2 * (m : ℝ)) := by
      have h_div_exp : Real.exp (t ^ 2 * (n : ℝ) / 2) / Real.exp (t * L) =
          Real.exp (t ^ 2 * (n : ℝ) / 2 - t * L) := by rw [← Real.exp_sub]
      dsimp [B]
      calc
        (2 : ℝ) ^ n * Real.exp (t ^ 2 * (n : ℝ) / 2) / Real.exp (t * L)
            = (2 : ℝ) ^ n * (Real.exp (t ^ 2 * (n : ℝ) / 2) / Real.exp (t * L)) := by ring
        _ = (2 : ℝ) ^ n * Real.exp (t ^ 2 * (n : ℝ) / 2 - t * L) := by rw [h_div_exp]
        _ = (2 : ℝ) ^ n * (1 / (2 * (m : ℝ))) := by rw [hkeyexp]
        _ = (2 : ℝ) ^ n / (2 * (m : ℝ)) := by ring
    have hcardAlpha : Fintype.card ↥H.verts = n := by
      simp [n, MultiHypergraph.order]
    let Ω := ↥H.verts → Bool
    have hcardΩ : Fintype.card Ω = 2 ^ n := by
      dsimp [Ω]
      rw [Fintype.card_fun, hcardAlpha]
      simp
    have hcardΩR : ((Fintype.card Ω : ℕ) : ℝ) = (2 : ℝ) ^ n := by
      rw [hcardΩ]
      norm_cast
    let f : ι → Ω → ℝ := fun i χ =>
      ∑ x ∈ edgeVerts H i, (if χ x then (1 : ℝ) else -1)
    have hpartition (i : ι) :
        (∑ χ : Ω, Real.exp (t * f i χ)) =
          (2 * Real.cosh t) ^ (edgeVerts H i).card *
            (2 : ℝ) ^ (Fintype.card ↥H.verts - (edgeVerts H i).card) := by
      have h := sum_prod_piFinset_eq (↥H.verts) (edgeVerts H i) t
      simpa [f, Ω] using h
    have hmgf_le_B (i : ι) :
        (∑ χ : Ω, Real.exp (t * f i χ)) ≤ B := by
      have h1 := partition_sum_bound (↥H.verts) (edgeVerts H i) t
      have h2 : (∑ χ : Ω, Real.exp (t * f i χ)) ≤
          (2 : ℝ) ^ Fintype.card ↥H.verts *
            Real.exp (t ^ 2 * ((edgeVerts H i).card : ℝ) / 2) := by
        simpa [f, Ω] using h1
      have hk : (edgeVerts H i).card ≤ n := by
        rw [← hcardAlpha]
        exact Finset.card_le_univ _
      have hkR : ((edgeVerts H i).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      calc
        (∑ χ : Ω, Real.exp (t * f i χ))
            ≤ (2 : ℝ) ^ Fintype.card ↥H.verts *
                Real.exp (t ^ 2 * ((edgeVerts H i).card : ℝ) / 2) := h2
        _ = (2 : ℝ) ^ n *
                Real.exp (t ^ 2 * ((edgeVerts H i).card : ℝ) / 2) := by rw [hcardAlpha]
        _ ≤ (2 : ℝ) ^ n * Real.exp (t ^ 2 * (n : ℝ) / 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.exp_le_exp.mpr
              nlinarith [sq_nonneg t]
        _ = B := rfl
    have hmgf_neg_le_B (i : ι) :
        (∑ χ : Ω, Real.exp (t * (- f i χ))) ≤ B := by
      have h1 := partition_sum_bound (↥H.verts) (edgeVerts H i) (-t)
      have h2 : (∑ χ : Ω, Real.exp (t * (- f i χ))) ≤
          (2 : ℝ) ^ Fintype.card ↥H.verts *
            Real.exp ((-t) ^ 2 * ((edgeVerts H i).card : ℝ) / 2) := by
        calc
          (∑ χ : Ω, Real.exp (t * (- f i χ)))
              = ∑ χ : Ω, Real.exp ((-t) * f i χ) := by
                  apply Finset.sum_congr rfl
                  intro χ _
                  congr 1
                  ring
          _ ≤ _ := by simpa [f, Ω] using h1
      have hk : (edgeVerts H i).card ≤ n := by
        rw [← hcardAlpha]
        exact Finset.card_le_univ _
      have hkR : ((edgeVerts H i).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      calc
        (∑ χ : Ω, Real.exp (t * (- f i χ)))
            ≤ (2 : ℝ) ^ Fintype.card ↥H.verts *
                Real.exp ((-t) ^ 2 * ((edgeVerts H i).card : ℝ) / 2) := h2
        _ = (2 : ℝ) ^ n *
                Real.exp ((-t) ^ 2 * ((edgeVerts H i).card : ℝ) / 2) := by rw [hcardAlpha]
        _ = (2 : ℝ) ^ n *
                Real.exp (t ^ 2 * ((edgeVerts H i).card : ℝ) / 2) := by ring_nf
        _ ≤ (2 : ℝ) ^ n * Real.exp (t ^ 2 * (n : ℝ) / 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.exp_le_exp.mpr
              nlinarith [sq_nonneg t]
        _ = B := rfl
    let P : ι → Finset Ω := fun i => Finset.univ.filter fun χ => L < f i χ
    let N : ι → Finset Ω := fun i => Finset.univ.filter fun χ => L < - f i χ
    let Bad : Finset Ω := Finset.univ.filter fun χ => ∃ i : ι, L < |f i χ|
    have hP_lt (i : ι) : ((P i).card : ℝ) < (2 : ℝ) ^ n / (2 * (m : ℝ)) := by
      have h := card_lt_of_exp_sum_lt (f := f i) (L := L) (t := t) (B := B) htpos hBpos (hmgf_le_B i)
      have hdiv : ((P i).card : ℝ) < B / Real.exp (t * L) := by
        rw [lt_div_iff₀ (Real.exp_pos _)]
        exact h
      rwa [hBdiv] at hdiv
    have hN_lt (i : ι) : ((N i).card : ℝ) < (2 : ℝ) ^ n / (2 * (m : ℝ)) := by
      have h := card_lt_of_exp_sum_lt (f := fun χ => - f i χ) (L := L) (t := t) (B := B) htpos hBpos (hmgf_neg_le_B i)
      have hdiv : ((N i).card : ℝ) < B / Real.exp (t * L) := by
        rw [lt_div_iff₀ (Real.exp_pos _)]
        exact h
      rwa [hBdiv] at hdiv
    have hBad_sub : Bad ⊆ Finset.univ.biUnion fun i => P i ∪ N i := by
      intro χ hχ
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hχ).2
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ i, ?_⟩
      have hi' : L < f i χ ∨ f i χ < -L := by
        by_cases hx : 0 ≤ f i χ
        · left
          rwa [abs_of_nonneg hx] at hi
        · right
          have hxneg : f i χ < 0 := lt_of_not_ge hx
          rw [abs_of_neg hxneg] at hi
          linarith
      rcases hi' with hi' | hi'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)
      · have hpos : L < - f i χ := by linarith
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    have hBad_le_sum : Bad.card ≤ ∑ i : ι, (P i ∪ N i).card := by
      calc
        Bad.card ≤ (Finset.univ.biUnion fun i => P i ∪ N i).card :=
          Finset.card_le_card hBad_sub
        _ ≤ ∑ i : ι, (P i ∪ N i).card := by
          simpa using Finset.card_biUnion_le (s := (Finset.univ : Finset ι))
            (t := fun i => P i ∪ N i)
    have hhalf : (2 : ℝ) ^ n / (2 * (m : ℝ)) = ((2 : ℝ) ^ n / (m : ℝ)) / 2 := by
      field_simp [hmR.ne']
    have hPN_lt (i : ι) : (((P i ∪ N i).card : ℕ) : ℝ) < (2 : ℝ) ^ n / (m : ℝ) := by
      have hle : (((P i ∪ N i).card : ℕ) : ℝ) ≤ ((P i).card : ℝ) + (N i).card := by
        exact_mod_cast Finset.card_union_le (P i) (N i)
      have hP := hP_lt i
      have hN := hN_lt i
      rw [hhalf] at hP hN
      linarith
    have hsum_lt : ((∑ i : ι, (P i ∪ N i).card : ℕ) : ℝ) < (2 : ℝ) ^ n := by
      rw [Nat.cast_sum]
      have hpos : 0 < Fintype.card ι := by simpa [m, MultiHypergraph.size] using hm0
      obtain ⟨i0⟩ := Fintype.card_pos_iff.mp hpos
      have hle_each : ∀ i ∈ (Finset.univ : Finset ι),
          (((P i ∪ N i).card : ℕ) : ℝ) ≤ (2 : ℝ) ^ n / (m : ℝ) :=
        fun i _ => le_of_lt (hPN_lt i)
      have hst := Finset.sum_lt_sum hle_each
        (s := (Finset.univ : Finset ι)) (f := fun i => (((P i ∪ N i).card : ℕ) : ℝ))
        (g := fun _ => (2 : ℝ) ^ n / (m : ℝ)) ⟨i0, Finset.mem_univ i0, hPN_lt i0⟩
      have hconst : (∑ _i : ι, (2 : ℝ) ^ n / (m : ℝ)) = (2 : ℝ) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hm_eq : (Fintype.card ι : ℝ) = (m : ℝ) := by simp [m, MultiHypergraph.size]
        rw [hm_eq]
        field_simp [hmR.ne']
      simpa [hconst] using hst
    have hBad_lt : ((Bad.card : ℕ) : ℝ) < (2 : ℝ) ^ n := by
      have h1 : ((Bad.card : ℕ) : ℝ) ≤ ((∑ i : ι, (P i ∪ N i).card : ℕ) : ℝ) := by
        exact_mod_cast hBad_le_sum
      exact lt_of_le_of_lt h1 hsum_lt
    have hBad_lt_nat : Bad.card < Fintype.card Ω := by
      have hreal : ((Bad.card : ℕ) : ℝ) < ((Fintype.card Ω : ℕ) : ℝ) := by
        rw [hcardΩR]
        exact hBad_lt
      exact_mod_cast hreal
    have hex : ∃ χ : Ω, χ ∉ Bad := by
      by_contra h
      push Not at h
      have hsub : (Finset.univ : Finset Ω) ⊆ Bad := fun χ _ => h χ
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨χ, hχnot⟩ := hex
    have hgood : ∀ i : ι, |f i χ| ≤ L := by
      intro i
      by_contra hgt
      push Not at hgt
      exact hχnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hgt⟩⟩)
    have hdisc_floor : H.discrepancy ≤ Nat.floor L := by
      apply discrepancy_le_of_discrepancyOf_le (H := H) (χ := χ) (k := Nat.floor L)
      rw [discrepancyOf_eq_sum_vertexSign, Finset.sup_le_iff]
      intro i _
      have hcast : ((∑ x ∈ H.edge i, vertexSign H χ x : ℤ) : ℝ) = f i χ := by
        rw [sum_edge_vertexSign_eq_sum_edgeVerts]
        simp [f, Int.cast_sum]
      have hnats : (((∑ x ∈ H.edge i, vertexSign H χ x).natAbs : ℕ) : ℝ) ≤ L := by
        rw [Nat.cast_natAbs, Int.cast_abs, hcast]
        exact hgood i
      exact Nat.le_floor hnats
    have hfinal : (H.discrepancy : ℝ) ≤ L := by
      calc
        (H.discrepancy : ℝ) ≤ (Nat.floor L : ℝ) := by exact_mod_cast hdisc_floor
        _ ≤ L := Nat.floor_le hLpos.le
    simpa [L, n, m] using hfinal

/-- Theorem 4.5 (§4.2, p. 61), equivalence (1)⇔(3): unimodularity is
equivalent to hereditary discrepancy at most `1` (Ghouila–Houri). -/
@[bretto "B4.5-thm" (page := 61) (status := proved) (fidelity := faithful)
  (note := "Ghouila-Houri; polyhedral integrality + adjugate parity")]
theorem isUnimodularHypergraph_iff_hereditaryDiscrepancy_le_one
    (H : MultiHypergraph V ι) :
    H.IsUnimodularHypergraph ↔ H.hereditaryDiscrepancy ≤ 1 :=
  ⟨hereditaryDiscrepancy_le_one_of_unimodular,
    isUnimodularHypergraph_of_hereditaryDiscrepancy_le_one⟩

/-- Theorem 4.5 (§4.2, p. 61), equivalence (1)⇔(2): unimodularity is
equivalent to every induced subhypergraph having an equitable 2-coloring
(§3.2.2). -/
@[bretto "B4.5-thm-equiv2" (page := 61) (status := proved) (fidelity := faithful)
  (note := "Thm 4.5 (1)<->(2) equitable form; (1)<->(3) is B4.5-thm")]
theorem isUnimodularHypergraph_iff_forall_induced_hasEquitableColoring_two
    (H : MultiHypergraph V ι) :
    H.IsUnimodularHypergraph ↔
      ∀ (V' : Finset V) (hV' : V' ⊆ H.verts),
        ∃ c : V → Fin 2, (H.induced V' hV').IsEquitableKColoring (by norm_num) c := by
  constructor
  · intro hH V' hV'
    have hdisc := ((hereditaryDiscrepancy_le_one_iff_forall_induced H).mp
      ((isUnimodularHypergraph_iff_hereditaryDiscrepancy_le_one H).mp hH)) V' hV'
    exact (discrepancy_le_one_iff_exists_equitable_two (H.induced V' hV')).mp hdisc
  · intro h2
    apply (isUnimodularHypergraph_iff_hereditaryDiscrepancy_le_one H).mpr
    rw [hereditaryDiscrepancy_le_one_iff_forall_induced]
    intro V' hV'
    obtain ⟨c, hc⟩ := h2 V' hV'
    exact (discrepancy_le_one_iff_exists_equitable_two (H.induced V' hV')).mpr ⟨c, hc⟩


/-! ## §4.3 Balanced hypergraphs -/

/-- The vertex finset of a cycle `PathData` (its vertices before closing). -/
def cycleVertexFinset {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (pd : H.PathData x x len) : Finset V :=
  (Finset.univ.filter (fun k : Fin (len + 1) => k ≠ Fin.last len)).image pd.vertex

/-- A balanced hypergraph (§4.3, p. 64): every odd cycle has a cycle-edge
containing at least three of the cycle's vertices. Cycles have length at
least `3` (cf. Remark 4.1's cycle matrices `M_l`, `l ≥ 3`). -/
def IsBalanced (H : MultiHypergraph V ι) : Prop :=
  ∀ {x : V} {len : ℕ} (pd : H.PathData x x len), Odd len → 3 ≤ len →
    ∃ t : Fin len, 3 ≤ (H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd).card

/-- A totally balanced hypergraph (§4.3, p. 64): every cycle of length at
least `3` has a cycle-edge containing at least three cycle vertices. -/
def IsTotallyBalanced (H : MultiHypergraph V ι) : Prop :=
  ∀ {x : V} {len : ℕ} (pd : H.PathData x x len), 3 ≤ len →
    ∃ t : Fin len, 3 ≤ (H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd).card

/-- Remark 4.1 (§4.3, p. 64): totally balanced hypergraphs are balanced. -/
@[bretto "B4.1-remark-total-implies-balanced" (page := 64) (status := proved) (fidelity := faithful)
  (note := "total balanced ⇒ balanced; cycle/chord and M_l matrix characterizations deferred")]
theorem IsTotallyBalanced.isBalanced {H : MultiHypergraph V ι}
    (hbal : H.IsTotallyBalanced) : H.IsBalanced :=
  fun pd _ hlen => hbal pd hlen

/-- Proposition 4.2 (§4.3, p. 64), balanced case: every partial hypergraph
of a balanced hypergraph is balanced. -/
@[bretto "B4.2-prop-bal" (page := 64) (status := proved) (fidelity := faithful)]
theorem IsBalanced.partialHypergraph {H : MultiHypergraph V ι}
    (hbal : H.IsBalanced) (J : Finset ι) :
    (H.partialHypergraph J).IsBalanced := by
  intro x len pd hodd hlen
  let pd' : H.PathData x x len :=
    { vertex := pd.vertex
      edgeAt := fun t => (pd.edgeAt t).val
      vertex_zero := pd.vertex_zero
      vertex_last := pd.vertex_last
      mem_edge := pd.mem_edge
      vertex_distinct := pd.vertex_distinct
      edge_injective := fun a b h => pd.edge_injective (Subtype.ext h) }
  obtain ⟨t, ht⟩ := hbal pd' hodd hlen
  exact ⟨t, ht⟩

/-- Proposition 4.2 (§4.3, p. 64), totally balanced case: every partial
hypergraph of a totally balanced hypergraph is totally balanced. -/
@[bretto "B4.2-prop-tot" (page := 64) (status := proved) (fidelity := faithful)]
theorem IsTotallyBalanced.partialHypergraph {H : MultiHypergraph V ι}
    (hbal : H.IsTotallyBalanced) (J : Finset ι) :
    (H.partialHypergraph J).IsTotallyBalanced := by
  intro x len pd hlen
  let pd' : H.PathData x x len :=
    { vertex := pd.vertex
      edgeAt := fun t => (pd.edgeAt t).val
      vertex_zero := pd.vertex_zero
      vertex_last := pd.vertex_last
      mem_edge := pd.mem_edge
      vertex_distinct := pd.vertex_distinct
      edge_injective := fun a b h => pd.edge_injective (Subtype.ext h) }
  obtain ⟨t, ht⟩ := hbal pd' hlen
  exact ⟨t, ht⟩

/-- Proposition 4.5, Helly part (§4.3, p. 66): a balanced hypergraph has the
Helly property. (Nonempty vertex finset is needed for the empty family.) -/
@[bretto "B4.5-prop-helly" (page := 66) (status := proved) (fidelity := faithful) (note := "Prop. 4.5 Helly part")]
theorem IsBalanced.isHelly {H : MultiHypergraph V ι} [DecidableEq ι]
    (hbal : H.IsBalanced) (hv : H.verts.Nonempty) : H.IsHelly := by
  have key : ∀ (k : ℕ) (J : Finset ι), J.card = k → H.IsIntersectingFamily J →
      (H.commonIntersection J).Nonempty := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro J hkJ hJ
      by_cases hk2 : k ≤ 2
      · interval_cases k
        · have hJ0 : J = ∅ := Finset.card_eq_zero.mp hkJ
          obtain ⟨v, hv_mem⟩ := hv
          refine ⟨v, Finset.mem_filter.mpr ⟨hv_mem, ?_⟩⟩
          intro j
          rw [hJ0] at j
          exact absurd j.property (Finset.notMem_empty _)
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hkJ
          obtain ⟨x, hx⟩ := hJ i (Finset.mem_singleton_self i)
            i (Finset.mem_singleton_self i)
          have hxi : x ∈ H.edge i := (Finset.mem_inter.mp hx).1
          refine ⟨x, Finset.mem_filter.mpr ⟨H.edge_subset_verts i hxi, ?_⟩⟩
          intro j
          exact (Finset.mem_singleton.mp j.property).symm ▸ hxi
        · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hkJ
          obtain ⟨x, hx⟩ := hJ i (Finset.mem_insert_self i {j})
            j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
          obtain ⟨hxi, hxj⟩ := Finset.mem_inter.mp hx
          refine ⟨x, Finset.mem_filter.mpr ⟨H.edge_subset_verts i hxi, ?_⟩⟩
          intro t
          rcases Finset.mem_insert.mp t.property with h | h
          · exact h.symm ▸ hxi
          · exact (Finset.mem_singleton.mp h).symm ▸ hxj
      · push Not at hk2
        have hcard3 : 3 ≤ Fintype.card ↥J := by
          rw [Fintype.card_coe, hkJ]
          omega
        obtain ⟨A⟩ : Nonempty ↥J := Fintype.card_pos_iff.mp (by omega)
        have hexB : ∃ B : ↥J, B ≠ A := by
          by_contra hc
          push Not at hc
          have hle := Fintype.card_le_one_iff.mpr (fun a b => (hc a).trans (hc b).symm)
          omega
        obtain ⟨B, hBA⟩ := hexB
        have hexC : ∃ C : ↥J, C ≠ A ∧ C ≠ B := by
          by_contra hc
          push Not at hc
          have hsub : (Finset.univ : Finset ↥J) ⊆ {A, B} := by
            intro x _
            by_cases hxA : x = A
            · rw [hxA]
              exact Finset.mem_insert_self _ _
            · rw [hc x hxA]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_univ] at hle
          have h2 : ({A, B} : Finset ↥J).card ≤ 2 := by
            have h := Finset.card_insert_le A ({B} : Finset ↥J)
            simpa using h
          omega
        obtain ⟨C, hCA, hCB⟩ := hexC
        have hAB : A ≠ B := Ne.symm hBA
        have hAC : A ≠ C := Ne.symm hCA
        have hBC : B ≠ C := Ne.symm hCB
        have hxf : ∀ t : ↥J, ∃ x, x ∈ H.commonIntersection (J.erase t.val) := by
          intro t
          refine ih _ ?_ _ rfl ?_
          · rw [Finset.card_erase_of_mem t.property, hkJ]
            omega
          · intro i hi j hj
            exact hJ i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
        choose xf hxf using hxf
        have hmem : ∀ (t s : ↥J), t ≠ s → xf t ∈ H.edge s.val := by
          intro t s hts
          have h := (Finset.mem_filter.mp (hxf t)).2
            ⟨s.val, Finset.mem_erase.mpr
              ⟨fun h => hts (Subtype.ext h.symm), s.property⟩⟩
          exact h
        by_cases hA : xf A ∈ H.edge A.val
        · refine ⟨xf A, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (hxf A)).1, ?_⟩⟩
          intro s
          by_cases hs : s = A
          · subst hs
            exact hA
          · exact hmem A s (Ne.symm hs)
        by_cases hB : xf B ∈ H.edge B.val
        · refine ⟨xf B, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (hxf B)).1, ?_⟩⟩
          intro s
          by_cases hs : s = B
          · subst hs
            exact hB
          · exact hmem B s (Ne.symm hs)
        by_cases hC : xf C ∈ H.edge C.val
        · refine ⟨xf C, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (hxf C)).1, ?_⟩⟩
          intro s
          by_cases hs : s = C
          · subst hs
            exact hC
          · exact hmem C s (Ne.symm hs)
        have hneAB : xf A ≠ xf B := by
          intro h
          apply hA
          rw [h]
          exact hmem B A (Ne.symm hAB)
        have hneAC : xf A ≠ xf C := by
          intro h
          apply hA
          rw [h]
          exact hmem C A (Ne.symm hAC)
        have hneBC : xf B ≠ xf C := by
          intro h
          apply hB
          rw [h]
          exact hmem C B (Ne.symm hBC)
        have hvAB : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
        have hvAC : A.val ≠ C.val := fun h => hAC (Subtype.ext h)
        have hvBC : B.val ≠ C.val := fun h => hBC (Subtype.ext h)
        set pd : H.PathData (xf A) (xf A) 3 := {
          vertex := ![xf A, xf C, xf B, xf A]
          edgeAt := ![B.val, A.val, C.val]
          vertex_zero := rfl
          vertex_last := rfl
          mem_edge := by
            intro k
            fin_cases k
            · exact ⟨hmem A B hAB, hmem C B (Ne.symm hBC)⟩
            · exact ⟨hmem C A (Ne.symm hAC), hmem B A (Ne.symm hAB)⟩
            · exact ⟨hmem B C hBC, hmem A C hAC⟩
          vertex_distinct := by
            intro p q _
            fin_cases p <;> fin_cases q <;> simp_all
          edge_injective := by
            intro p q _
            fin_cases p <;> fin_cases q <;> simp_all
        } with hpd
        obtain ⟨t, ht⟩ := hbal pd (by decide) (by norm_num)
        have hverts : cycleVertexFinset pd = {xf A, xf C, xf B} := by
          ext v
          simp only [cycleVertexFinset, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨k, hk, rfl⟩
            fin_cases k
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd rfl hk
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, by decide, rfl⟩
            · exact ⟨1, by decide, rfl⟩
            · exact ⟨2, by decide, rfl⟩
        have hall : ∀ x ∈ ({xf A, xf C, xf B} : Finset V),
            x ∈ H.edge (pd.edgeAt t) := by
          by_contra hc
          push Not at hc
          obtain ⟨x, hxmem, hxnot⟩ := hc
          have hsub : (H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd) ⊆
              {xf A, xf C, xf B} \ {x} := by
            intro w hw
            rw [hverts] at hw
            refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, ?_⟩
            rw [Finset.mem_singleton]
            intro hw2
            exact hxnot (hw2 ▸ (Finset.mem_inter.mp hw).1)
          have hcardle := Finset.card_le_card hsub
          rw [hverts] at ht hcardle
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hxmem] at hcardle
          have hcard3 : ({xf A, xf C, xf B} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hneAC, hneAB]),
              Finset.card_insert_of_notMem (by
                simp only [Finset.mem_singleton]
                exact fun h => hneBC h.symm), Finset.card_singleton]
          omega
        fin_cases t
        · exact absurd (hall (xf B) (by simp)) hB
        · exact absurd (hall (xf A) (by simp)) hA
        · exact absurd (hall (xf C) (by simp)) hC
  intro J hJ
  exact key J.card J rfl hJ

/-- Induced subhypergraphs of a balanced hypergraph are balanced
(Proposition 4.3, point (1)⇒(3), §4.3, p. 65). -/
@[bretto "B4.3-prop-fwd" (page := 65) (status := proved) (fidelity := faithful)
  (note := "Prop. 4.3 (1)=>(3) direction")]
theorem IsBalanced.induced {H : MultiHypergraph V ι} (hbal : H.IsBalanced)
    (V' : Finset V) (hV' : V' ⊆ H.verts) : (H.induced V' hV').IsBalanced := by
  intro x len pd hodd hlen
  have hverts_sub : ∀ k : Fin (len + 1), pd.vertex k ∈ V' := by
    intro k
    by_cases hk : k = Fin.last len
    · subst hk
      rw [pd.vertex_last, ← pd.vertex_zero]
      have hmem := (pd.mem_edge ⟨0, by omega⟩).1
      exact Finset.inter_subset_right hmem
    · have hklt : k.val < len := by
        have h1 := k.isLt
        have h2 : k.val ≠ len := fun h => hk (Fin.ext h)
        omega
      have hmem := (pd.mem_edge ⟨k.val, hklt⟩).1
      exact Finset.inter_subset_right hmem
  set pdH : H.PathData x x len := {
    vertex := pd.vertex
    edgeAt := fun k => (pd.edgeAt k).val
    vertex_zero := pd.vertex_zero
    vertex_last := pd.vertex_last
    mem_edge := by
      intro k
      obtain ⟨h1, h2⟩ := pd.mem_edge k
      exact ⟨Finset.inter_subset_left h1, Finset.inter_subset_left h2⟩
    vertex_distinct := pd.vertex_distinct
    edge_injective := fun a b hab => pd.edge_injective (Subtype.ext hab)
  } with hpdH
  obtain ⟨t, ht⟩ := hbal pdH hodd hlen
  refine ⟨t, ?_⟩
  have hsub : cycleVertexFinset pd ⊆ V' := by
    intro v hv
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hv
    exact hverts_sub k
  have hfig : (H.induced V' hV').edge (pd.edgeAt t) ∩ cycleVertexFinset pd =
      H.edge (pd.edgeAt t).val ∩ cycleVertexFinset pd := by
    ext v
    constructor
    · intro hv
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_inter.mpr ⟨Finset.inter_subset_left h1, h2⟩
    · intro hv
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1, hsub h2⟩, h2⟩
  have hcv : cycleVertexFinset pdH = cycleVertexFinset pd := rfl
  rw [hfig]
  rwa [hcv] at ht

/-- Induced subhypergraphs of a totally balanced hypergraph are totally balanced
(Proposition 4.3, totally balanced form, §4.3, p. 65). -/
theorem IsTotallyBalanced.induced {H : MultiHypergraph V ι}
    (hbal : H.IsTotallyBalanced) (V' : Finset V) (hV' : V' ⊆ H.verts) :
    (H.induced V' hV').IsTotallyBalanced := by
  intro x len pd hlen
  have hverts_sub : ∀ k : Fin (len + 1), pd.vertex k ∈ V' := by
    intro k
    by_cases hk : k = Fin.last len
    · subst hk
      rw [pd.vertex_last, ← pd.vertex_zero]
      exact Finset.inter_subset_right (pd.mem_edge ⟨0, by omega⟩).1
    · have hklt : k.val < len := by
        have h1 := k.isLt
        have h2 : k.val ≠ len := fun h => hk (Fin.ext h)
        omega
      exact Finset.inter_subset_right (pd.mem_edge ⟨k.val, hklt⟩).1
  set pdH : H.PathData x x len := {
    vertex := pd.vertex
    edgeAt := fun k => (pd.edgeAt k).val
    vertex_zero := pd.vertex_zero
    vertex_last := pd.vertex_last
    mem_edge := fun k =>
      ⟨Finset.inter_subset_left (pd.mem_edge k).1,
       Finset.inter_subset_left (pd.mem_edge k).2⟩
    vertex_distinct := pd.vertex_distinct
    edge_injective := fun _ _ hab => pd.edge_injective (Subtype.ext hab)
  }
  obtain ⟨t, ht⟩ := hbal pdH hlen
  refine ⟨t, ?_⟩
  have hsub : cycleVertexFinset pd ⊆ V' := by
    intro v hv
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hv
    exact hverts_sub k
  have hfig : (H.induced V' hV').edge (pd.edgeAt t) ∩ cycleVertexFinset pd =
      H.edge (pd.edgeAt t).val ∩ cycleVertexFinset pd := by
    ext v
    constructor
    · intro hv
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_inter.mpr ⟨Finset.inter_subset_left h1, h2⟩
    · intro hv
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1, hsub h2⟩, h2⟩
  rw [hfig]
  exact ht

/-- Proposition 4.3 (§4.3, p. 65): balancedness is hereditary to induced
subhypergraphs, and conversely (taking `V' = H.verts`). -/
@[bretto "B4.3-prop-induced" (page := 65) (status := proved) (fidelity := faithful)
  (note := "induced-only form; superseded by B4.3-prop (all three clauses)")]
theorem isBalanced_iff_induced (H : MultiHypergraph V ι) :
    H.IsBalanced ↔ ∀ (V' : Finset V) (hV' : V' ⊆ H.verts),
      (H.induced V' hV').IsBalanced := by
  constructor
  · exact fun hbal V' hV' => hbal.induced V' hV'
  · intro hall x len pd hodd hlen
    have hsub : ∀ i : ι, H.edge i ∩ H.verts = H.edge i :=
      fun i => Finset.inter_eq_left.mpr (H.edge_subset_verts i)
    let pd' : (H.induced H.verts (Finset.Subset.refl _)).PathData x x len :=
      { vertex := pd.vertex
        edgeAt := fun k => ⟨pd.edgeAt k, by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · exact ⟨pd.vertex k.castSucc,
              Finset.mem_inter.mpr ⟨(pd.mem_edge k).1, H.edge_subset_verts _ (pd.mem_edge k).1⟩⟩
          · change (H.edge (pd.edgeAt k)).card = 1 ∨ 2 ≤ (H.edge (pd.edgeAt k) ∩ H.verts).card
            rw [hsub (pd.edgeAt k)]
            have hpos := Finset.card_pos.mpr ⟨pd.vertex k.castSucc, (pd.mem_edge k).1⟩
            omega⟩
        vertex_zero := pd.vertex_zero
        vertex_last := pd.vertex_last
        mem_edge := fun k => by
          have := pd.mem_edge k
          exact ⟨Finset.mem_inter.mpr ⟨this.1, H.edge_subset_verts _ this.1⟩,
                 Finset.mem_inter.mpr ⟨this.2, H.edge_subset_verts _ this.2⟩⟩
        vertex_distinct := pd.vertex_distinct
        edge_injective := fun _ _ h => pd.edge_injective (congrArg Subtype.val h) }
    obtain ⟨t, ht⟩ := hall H.verts (Finset.Subset.refl _) pd' hodd hlen
    refine ⟨t, ?_⟩
    have heq : (H.induced H.verts (Finset.Subset.refl _)).edge (pd'.edgeAt t) =
        H.edge (pd.edgeAt t) := hsub (pd.edgeAt t)
    have hcv : cycleVertexFinset pd' = cycleVertexFinset pd := rfl
    rwa [heq, hcv] at ht

/-- Proposition 4.3, totally balanced form (§4.3, p. 65): total balancedness
is hereditary to induced subhypergraphs, and conversely (taking `V' = H.verts`). -/
@[bretto "B4.3-prop-totally-induced" (page := 65) (status := proved) (fidelity := faithful)
  (note := "induced-only totally balanced form; superseded by B4.3-prop-totally")]
theorem isTotallyBalanced_iff_induced (H : MultiHypergraph V ι) :
    H.IsTotallyBalanced ↔ ∀ (V' : Finset V) (hV' : V' ⊆ H.verts),
      (H.induced V' hV').IsTotallyBalanced := by
  constructor
  · exact fun hbal V' hV' => hbal.induced V' hV'
  · intro hall x len pd hlen
    have hsub : ∀ i : ι, H.edge i ∩ H.verts = H.edge i :=
      fun i => Finset.inter_eq_left.mpr (H.edge_subset_verts i)
    let pd' : (H.induced H.verts (Finset.Subset.refl _)).PathData x x len :=
      { vertex := pd.vertex
        edgeAt := fun k => ⟨pd.edgeAt k, by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · exact ⟨pd.vertex k.castSucc,
              Finset.mem_inter.mpr ⟨(pd.mem_edge k).1, H.edge_subset_verts _ (pd.mem_edge k).1⟩⟩
          · change (H.edge (pd.edgeAt k)).card = 1 ∨ 2 ≤ (H.edge (pd.edgeAt k) ∩ H.verts).card
            rw [hsub (pd.edgeAt k)]
            have hpos := Finset.card_pos.mpr ⟨pd.vertex k.castSucc, (pd.mem_edge k).1⟩
            omega⟩
        vertex_zero := pd.vertex_zero
        vertex_last := pd.vertex_last
        mem_edge := fun k => by
          have := pd.mem_edge k
          exact ⟨Finset.mem_inter.mpr ⟨this.1, H.edge_subset_verts _ this.1⟩,
                 Finset.mem_inter.mpr ⟨this.2, H.edge_subset_verts _ this.2⟩⟩
        vertex_distinct := pd.vertex_distinct
        edge_injective := fun _ _ h => pd.edge_injective (congrArg Subtype.val h) }
    obtain ⟨t, ht⟩ := hall H.verts (Finset.Subset.refl _) pd' hlen
    refine ⟨t, ?_⟩
    have heq : (H.induced H.verts (Finset.Subset.refl _)).edge (pd'.edgeAt t) =
        H.edge (pd.edgeAt t) := hsub (pd.edgeAt t)
    have hcv : cycleVertexFinset pd' = cycleVertexFinset pd := rfl
    rwa [heq, hcv] at ht

/-- Proposition 4.3, contained-edge subhypergraph form (§4.3, p. 65):
balancedness is preserved by contained-edge subhypergraphs. -/
theorem IsBalanced.subhypergraph {H : MultiHypergraph V ι} (hbal : H.IsBalanced)
    (V' : Finset V) (hV' : V' ⊆ H.verts) :
    (H.subhypergraph V' hV').IsBalanced := by
  intro x len pd hodd hlen
  set pdH : H.PathData x x len := {
    vertex := pd.vertex
    edgeAt := fun k => (pd.edgeAt k).val
    vertex_zero := pd.vertex_zero
    vertex_last := pd.vertex_last
    mem_edge := fun k => pd.mem_edge k
    vertex_distinct := pd.vertex_distinct
    edge_injective := fun a b hab => pd.edge_injective (Subtype.ext hab)
  }
  obtain ⟨t, ht⟩ := hbal pdH hodd hlen
  refine ⟨t, ?_⟩
  have hcv : cycleVertexFinset pdH = cycleVertexFinset pd := rfl
  rw [hcv] at ht
  exact ht

/-- Proposition 4.3, contained-edge subhypergraph form, totally balanced case. -/
theorem IsTotallyBalanced.subhypergraph {H : MultiHypergraph V ι}
    (hbal : H.IsTotallyBalanced) (V' : Finset V) (hV' : V' ⊆ H.verts) :
    (H.subhypergraph V' hV').IsTotallyBalanced := by
  intro x len pd hlen
  set pdH : H.PathData x x len := {
    vertex := pd.vertex
    edgeAt := fun k => (pd.edgeAt k).val
    vertex_zero := pd.vertex_zero
    vertex_last := pd.vertex_last
    mem_edge := fun k => pd.mem_edge k
    vertex_distinct := pd.vertex_distinct
    edge_injective := fun a b hab => pd.edge_injective (Subtype.ext hab)
  }
  obtain ⟨t, ht⟩ := hbal pdH hlen
  refine ⟨t, ?_⟩
  have hcv : cycleVertexFinset pdH = cycleVertexFinset pd := rfl
  rw [hcv] at ht
  exact ht

/-- Proposition 4.3 (§4.3, p. 65), all three equivalences for balancedness:
`H` is balanced iff all contained-edge subhypergraphs are iff all induced
subhypergraphs are. -/
@[bretto "B4.3-prop" (page := 65) (status := proved) (fidelity := faithful)
  (note := "all three clauses: (1) ⇔ (2) contained-edge subhypergraphs ⇔ (3) induced subhypergraphs")]
theorem isBalanced_iff_subhypergraph_and_induced (H : MultiHypergraph V ι) :
    H.IsBalanced ↔
      (∀ (V' : Finset V) (hV' : V' ⊆ H.verts),
        (H.subhypergraph V' hV').IsBalanced) ∧
      (∀ (V' : Finset V) (hV' : V' ⊆ H.verts),
        (H.induced V' hV').IsBalanced) := by
  have hInd := isBalanced_iff_induced H
  constructor
  · intro hbal
    exact ⟨fun V' hV' => hbal.subhypergraph V' hV', (hInd.mp hbal)⟩
  · rintro ⟨hsub, _⟩
    -- use V' = H.verts: subhypergraph on full vertices agrees functorially with H
    intro x len pd hodd hlen
    let pd' : (H.subhypergraph H.verts (Finset.Subset.refl _)).PathData x x len := {
      vertex := pd.vertex
      edgeAt := fun k => ⟨pd.edgeAt k, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, H.edge_subset_verts (pd.edgeAt k)⟩⟩
      vertex_zero := pd.vertex_zero
      vertex_last := pd.vertex_last
      mem_edge := fun k => pd.mem_edge k
      vertex_distinct := pd.vertex_distinct
      edge_injective := fun a b hab =>
        pd.edge_injective (congrArg Subtype.val hab)
    }
    obtain ⟨t, ht⟩ := hsub H.verts (Finset.Subset.refl _) pd' hodd hlen
    refine ⟨t, ?_⟩
    have hcv : cycleVertexFinset pd' = cycleVertexFinset pd := rfl
    rw [hcv] at ht
    exact ht

/-- Proposition 4.3, all three equivalences for total balancedness. -/
@[bretto "B4.3-prop-totally" (page := 65) (status := proved) (fidelity := faithful)
  (note := "totally balanced form; contained-edge subhypergraph and induced equivalences")]
theorem isTotallyBalanced_iff_subhypergraph_and_induced (H : MultiHypergraph V ι) :
    H.IsTotallyBalanced ↔
      (∀ (V' : Finset V) (hV' : V' ⊆ H.verts),
        (H.subhypergraph V' hV').IsTotallyBalanced) ∧
      (∀ (V' : Finset V) (hV' : V' ⊆ H.verts),
        (H.induced V' hV').IsTotallyBalanced) := by
  have hInd := isTotallyBalanced_iff_induced H
  constructor
  · intro hbal
    exact ⟨fun V' hV' => hbal.subhypergraph V' hV', (hInd.mp hbal)⟩
  · rintro ⟨hsub, _⟩
    intro x len pd hlen
    let pd' : (H.subhypergraph H.verts (Finset.Subset.refl _)).PathData x x len := {
      vertex := pd.vertex
      edgeAt := fun k => ⟨pd.edgeAt k, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, H.edge_subset_verts (pd.edgeAt k)⟩⟩
      vertex_zero := pd.vertex_zero
      vertex_last := pd.vertex_last
      mem_edge := fun k => pd.mem_edge k
      vertex_distinct := pd.vertex_distinct
      edge_injective := fun a b hab =>
        pd.edge_injective (congrArg Subtype.val hab)
    }
    obtain ⟨t, ht⟩ := hsub H.verts (Finset.Subset.refl _) pd' hlen
    refine ⟨t, ?_⟩
    have hcv : cycleVertexFinset pd' = cycleVertexFinset pd := rfl
    rw [hcv] at ht
    exact ht

/-- Corollary 4.1 (§4.3, p. 66): a balanced hypergraph has the strong Helly
property. -/
@[bretto "B4.1-cor" (page := 66) (status := proved) (fidelity := faithful) (note := "Cor. 4.1")]
theorem IsBalanced.hasStrongHellyProperty {H : MultiHypergraph V ι}
    [DecidableEq ι] (hbal : H.IsBalanced) (_hv : H.verts.Nonempty) :
    H.HasStrongHellyProperty := by
  intro V' hV' hV'ne
  exact IsBalanced.isHelly (IsBalanced.induced hbal V' hV') hV'ne

/-! ### Proposition 4.8: balanced iff every induced subhypergraph is 2-colorable -/

private lemma coloring_two_walk_parity {α : Type*} {G : SimpleGraph α}
    (C : G.Coloring (Fin 2)) {u v : α} (p : G.Walk u v) :
    (C v).val = ((C u).val + p.length) % 2 := by
  induction p with
  | nil =>
      simp only [SimpleGraph.Walk.length_nil, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (C _).isLt).symm
  | cons hadj q ih =>
      rename_i a b c
      have hne : (C a).val ≠ (C b).val := by
        intro h
        exact C.valid hadj (Fin.ext h)
      have h1 : (C b).val = ((C a).val + 1) % 2 := by
        have ha := (C a).isLt
        have hb := (C b).isLt
        omega
      rw [ih, SimpleGraph.Walk.length_cons, h1]
      omega

private lemma pathData_of_graphOfHypergraph_cycle {H : MultiHypergraph V ι}
    {u : ↥H.verts} {c : (graphOfHypergraph H).Walk u u}
    (hc : c.IsCycle) :
    ∃ (pd : H.PathData u.val u.val c.length),
      (∀ k : Fin (c.length + 1), pd.vertex k = (c.getVert k.val).val) ∧
      (∀ t : Fin c.length, H.edge (pd.edgeAt t) =
        {(c.getVert t.val).val, (c.getVert (t.val + 1)).val}) := by
  classical
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  -- The cycle walk as a Bretto `PathData`.
  have hex : ∀ t : Fin c.length, ∃ i, H.edge i =
      {(c.getVert t.val).val, (c.getVert (t.val + 1)).val} := by
    intro t
    exact (c.adj_getVert_succ (show t.val + 1 ≤ c.length by omega)).2
  choose edgeAt hedge using hex
  have hget_inj : ∀ {i j : ℕ}, i ≤ c.length - 1 → j ≤ c.length - 1 →
      c.getVert i = c.getVert j → i = j :=
    fun hi hj h => hc.getVert_injOn' hi hj h
  have hget_end : ∀ {i : ℕ}, i ≤ c.length → c.getVert i = u → i = 0 ∨ i = c.length :=
    fun hi h => (hc.getVert_endpoint_iff hi).mp h
  refine ⟨{
    vertex := fun t => (c.getVert t.val).val
    edgeAt := edgeAt
    vertex_zero := by simp
    vertex_last := by simp
    mem_edge := by
      intro t
      rw [hedge t]
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)⟩
    vertex_distinct := by
      intro a b hab
      have hsub : c.getVert a.val = c.getVert b.val := Subtype.ext hab
      by_cases ha : a.val = c.length
      · by_cases hb : b.val = c.length
        · exact Or.inl (Fin.ext (ha.trans hb.symm))
        · have hb0 : b.val = 0 := by
            have hbu : c.getVert b.val = u := by
              rw [← hsub, ha]
              exact SimpleGraph.Walk.getVert_length c
            have h := hget_end (show b.val ≤ c.length by omega) hbu
            rcases h with h0 | h0
            · exact h0
            · exact absurd h0 hb
          exact Or.inr (Or.inr ⟨Fin.ext ha, Fin.ext hb0⟩)
      · by_cases hb : b.val = c.length
        · have ha0 : a.val = 0 := by
            have hau : c.getVert a.val = u := by
              rw [hsub, hb]
              exact SimpleGraph.Walk.getVert_length c
            have h := hget_end (show a.val ≤ c.length by omega) hau
            rcases h with h0 | h0
            · exact h0
            · exact absurd h0 ha
          exact Or.inr (Or.inl ⟨Fin.ext ha0, Fin.ext hb⟩)
        · have ha' : a.val ≤ c.length - 1 := by omega
          have hb' : b.val ≤ c.length - 1 := by omega
          exact Or.inl (Fin.ext (hget_inj ha' hb' hsub))
    edge_injective := by
      intro a b hab
      have ha_lt : a.val < c.length := a.isLt
      have hb_lt : b.val < c.length := b.isLt
      -- The hyperedge at the two positions is the same pair of vertices.
      have hpair : ({(c.getVert a.val).val, (c.getVert (a.val + 1)).val} :
          Finset V) =
          {(c.getVert b.val).val, (c.getVert (b.val + 1)).val} := by
        rw [← hedge a, hab, hedge b]
      have hne_succ : ∀ t : Fin c.length,
          c.getVert (t.val + 1) ≠ c.getVert t.val := by
        intro t ht
        have ht_lt : t.val < c.length := t.isLt
        by_cases ht1 : t.val + 1 = c.length
        · have h1 : c.getVert (t.val + 1) = u := by
            rw [ht1]
            exact SimpleGraph.Walk.getVert_length c
          have h2 : c.getVert t.val = u := ht ▸ h1
          have := hget_end (by omega) h2
          omega
        · have hle1 : t.val + 1 ≤ c.length - 1 := by omega
          have hle2 : t.val ≤ c.length - 1 := by omega
          have := hget_inj hle1 hle2 ht
          omega
      have hmem : (c.getVert a.val).val ∈
          ({(c.getVert b.val).val, (c.getVert (b.val + 1)).val} : Finset V) := by
        rw [← hpair]
        exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with h | h
      · have hsub : c.getVert a.val = c.getVert b.val := Subtype.ext h
        exact Fin.ext (hget_inj (by omega) (by omega) hsub)
      · rw [Finset.mem_singleton] at h
        have hsub : c.getVert a.val = c.getVert (b.val + 1) := Subtype.ext h
        have hmem2 : (c.getVert (a.val + 1)).val ∈
            ({(c.getVert b.val).val, (c.getVert (b.val + 1)).val} : Finset V) := by
          rw [← hpair]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp hmem2 with h2 | h2
        · -- getVert (a+1) = getVert b and getVert a = getVert (b+1)
          by_cases ha1 : a.val + 1 = c.length
          · have h1 : c.getVert (a.val + 1) = u := by
              rw [ha1]
              exact SimpleGraph.Walk.getVert_length c
            have hb0 : b.val = 0 := by
              have hsub2 : c.getVert b.val = u :=
                (Subtype.ext h2).symm.trans h1
              rcases hget_end (by omega) hsub2 with h0 | h0
              · exact h0
              · omega
            have ea1 : a.val = 1 := by
              have hsub' : c.getVert a.val = c.getVert 1 := by
                have hsub'' := hsub
                simp only [hb0, zero_add] at hsub''
                exact hsub''
              exact hget_inj (by omega) (by omega) hsub'
            have hfalse : False := by omega
            exact hfalse.elim
          · have hsub2 : c.getVert (a.val + 1) = c.getVert b.val :=
              Subtype.ext h2
            have e1 : a.val + 1 = b.val := hget_inj (by omega) (by omega) hsub2
            have e2 : a.val = b.val + 1 := by
              by_cases hb1 : b.val + 1 = c.length
              · have h1 : c.getVert (b.val + 1) = u := by
                  rw [hb1]
                  exact SimpleGraph.Walk.getVert_length c
                have : c.getVert a.val = u := hsub.trans h1
                rcases hget_end (by omega) this with h0 | h0
                · omega
                · omega
              · exact hget_inj (by omega) (by omega) hsub
            omega
        · rw [Finset.mem_singleton] at h2
          have hsub2 : c.getVert (a.val + 1) = c.getVert (b.val + 1) :=
            Subtype.ext h2
          by_cases ha1 : a.val + 1 = c.length
          · have hb1 : b.val + 1 = c.length := by
              have hgu : c.getVert (b.val + 1) = u := by
                rw [← hsub2, ha1]
                exact SimpleGraph.Walk.getVert_length c
              rcases hget_end (by omega) hgu with h0 | h0
              · omega
              · exact h0
            exact Fin.ext (by omega)
          · by_cases hb1 : b.val + 1 = c.length
            · have hgu : c.getVert (a.val + 1) = u := by
                rw [hsub2, hb1]
                exact SimpleGraph.Walk.getVert_length c
              rcases hget_end (by omega) hgu with h0 | h0
              · omega
              · omega
            · have := hget_inj (show a.val + 1 ≤ c.length - 1 by omega)
                (show b.val + 1 ≤ c.length - 1 by omega) hsub2
              exact Fin.ext (by omega) }, ?_, ?_⟩
  · intro k; rfl
  · intro t; exact hedge t


private theorem balanced_hasKColoring_two_aux :
    ∀ (n : ℕ) (ι' : Type v) [Fintype ι'] (H : MultiHypergraph V ι'),
      H.verts.card = n → H.IsBalanced → H.HasKColoring 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ι' _ H hcard hbal
    classical
    by_contra hnot
    have hv : H.verts.Nonempty := by
      by_contra hv
      rw [Finset.not_nonempty_iff_eq_empty] at hv
      apply hnot
      refine ⟨fun _ => 0, ?_⟩
      intro i hi
      have hempty : H.edge i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hxverts := H.edge_subset_verts i hx
        rw [hv] at hxverts
        exact Finset.notMem_empty x hxverts
      rw [hempty] at hi
      simp at hi
    have hsub : ∀ (V' : Finset V) (hV' : V' ⊆ H.verts), V' ≠ H.verts →
        (H.induced V' hV').HasKColoring 2 := by
      intro V' hV' hne
      have hcardlt : (H.induced V' hV').verts.card < n := by
        have hssub : V' ⊂ H.verts := Finset.ssubset_iff_subset_ne.mpr ⟨hV', hne⟩
        have hlt := Finset.card_lt_card hssub
        rw [hcard] at hlt
        exact hlt
      exact ih V'.card hcardlt {i : ι' // i ∈ H.inducedIndices V'}
        (H.induced V' hV') rfl (hbal.induced V' hV')
    have hG_no_odd : ∀ (v : ↥H.verts) (p : (graphOfHypergraph H).Walk v v),
        p.IsCycle → ¬ Odd p.length := by
      intro v p hp hodd
      obtain ⟨pd, hpd_vert, hpd_edge⟩ := pathData_of_graphOfHypergraph_cycle hp
      have hlen3 : 3 ≤ p.length := hp.three_le_length
      obtain ⟨t, ht⟩ := hbal pd hodd hlen3
      have hadj := p.adj_getVert_succ t.isLt
      have hne : (p.getVert t.val).val ≠ (p.getVert (t.val + 1)).val := by
        intro h
        exact hadj.1 (Subtype.ext h)
      have hcard : (H.edge (pd.edgeAt t)).card = 2 := by
        rw [hpd_edge t, Finset.card_pair hne]
      have hle : (H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd).card ≤
          (H.edge (pd.edgeAt t)).card := Finset.card_le_card Finset.inter_subset_left
      omega
    obtain ⟨cG⟩ := colorable_two_of_forall_isCycle_not_odd hG_no_odd
    have hG_conn : (graphOfHypergraph H).Connected := by
      have : Nonempty ↥H.verts := by
        obtain ⟨x0, hx0⟩ := hv
        exact ⟨⟨x0, hx0⟩⟩
      refine SimpleGraph.Connected.mk ?_
      intro u0 v0
      by_contra huv
      set F1 : Finset ↥H.verts :=
        Finset.univ.filter (fun u => (graphOfHypergraph H).Reachable u0 u) with hF1def
      set V1 : Finset V := F1.image Subtype.val with hV1def
      set V2 : Finset V := H.verts \ V1 with hV2def
      have hmemV1 : ∀ {z : V}, z ∈ V1 ↔
          ∃ u : ↥H.verts, (graphOfHypergraph H).Reachable u0 u ∧ u.val = z := by
        intro z
        simp [hV1def, hF1def]
      have hu0V1 : u0.val ∈ V1 := by
        rw [hmemV1]
        exact ⟨u0, SimpleGraph.Reachable.rfl, rfl⟩
      have hV1sub : V1 ⊆ H.verts := by
        intro z hz
        rw [hmemV1] at hz
        obtain ⟨u, -, rfl⟩ := hz
        exact u.property
      have hV1ne : V1 ≠ H.verts := by
        intro heq
        have hv1 : v0.val ∈ V1 := by rw [heq]; exact v0.property
        rw [hmemV1] at hv1
        obtain ⟨u, hreach, hval⟩ := hv1
        have hqu : u = v0 := Subtype.ext hval
        rw [hqu] at hreach
        exact huv hreach
      have hV2sub : V2 ⊆ H.verts := by
        rw [hV2def]; exact Finset.sdiff_subset
      have hV2ne : V2 ≠ H.verts := by
        intro heq
        have hu2 : u0.val ∈ V2 := by rw [heq]; exact u0.property
        rw [hV2def] at hu2
        exact (Finset.mem_sdiff.mp hu2).2 hu0V1
      have hV1union : V1 ∪ V2 = H.verts := by
        rw [hV2def]; exact Finset.union_sdiff_of_subset hV1sub
      have hcard1 : V1.card < n := by
        have hssub : V1 ⊂ H.verts :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hV1sub, hV1ne⟩
        have hlt := Finset.card_lt_card hssub
        rw [hcard] at hlt
        exact hlt
      have hcard2 : V2.card < n := by
        have hssub : V2 ⊂ H.verts :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hV2sub, hV2ne⟩
        have hlt := Finset.card_lt_card hssub
        rw [hcard] at hlt
        exact hlt
      obtain ⟨c1, hc1⟩ := hsub V1 hV1sub hV1ne
      obtain ⟨c2, hc2⟩ := hsub V2 hV2sub hV2ne
      let c : V → Fin 2 := fun z =>
        if h1 : z ∈ V1 then c1 z
        else if h2 : z ∈ V2 then c2 z
        else 0
      have hc : H.IsKColoring c := by
        intro i hi
        set E : Finset V := H.edge i with hEdef
        set t1 : Finset V := E ∩ V1 with ht1def
        set t2 : Finset V := E ∩ V2 with ht2def
        by_cases h1big : 2 ≤ t1.card
        · have htrace1 : H.trace V1 i = t1 := by
            change H.edge i ∩ V1 = t1
            rw [ht1def, hEdef]
          have hmem_i : i ∈ H.inducedIndices V1 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inr ?_⟩
            · rw [htrace1]
              exact Finset.card_pos.mp (by omega)
            · rwa [htrace1]
          have hicolor : 1 < ((H.induced V1 hV1sub).edge ⟨i, hmem_i⟩).card := by
            show 1 < (H.edge i ∩ V1).card
            change 1 < t1.card
            omega
          obtain ⟨x, hx, y, hy, hxy⟩ := hc1 ⟨i, hmem_i⟩ hicolor
          have hxE : x ∈ E := (Finset.mem_inter.mp hx).1
          have hyE : y ∈ E := (Finset.mem_inter.mp hy).1
          have hxV1 : x ∈ V1 := (Finset.mem_inter.mp hx).2
          have hyV1 : y ∈ V1 := (Finset.mem_inter.mp hy).2
          have hcx : c x = c1 x := by simp [c, hxV1]
          have hcy : c y = c1 y := by simp [c, hyV1]
          exact ⟨x, hxE, y, hyE, by rw [hcx, hcy]; exact hxy⟩
        · by_cases h2big : 2 ≤ t2.card
          · have htrace2 : H.trace V2 i = t2 := by
              change H.edge i ∩ V2 = t2
              rw [ht2def, hEdef]
            have hmem_i : i ∈ H.inducedIndices V2 := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inr ?_⟩
              · rw [htrace2]
                exact Finset.card_pos.mp (by omega)
              · rwa [htrace2]
            have hicolor : 1 < ((H.induced V2 hV2sub).edge ⟨i, hmem_i⟩).card := by
              show 1 < (H.edge i ∩ V2).card
              change 1 < t2.card
              omega
            obtain ⟨x, hx, y, hy, hxy⟩ := hc2 ⟨i, hmem_i⟩ hicolor
            have hxE : x ∈ E := (Finset.mem_inter.mp hx).1
            have hyE : y ∈ E := (Finset.mem_inter.mp hy).1
            have hxV2 : x ∈ V2 := (Finset.mem_inter.mp hx).2
            have hyV2 : y ∈ V2 := (Finset.mem_inter.mp hy).2
            have hxnotV1 : x ∉ V1 := (Finset.mem_sdiff.mp hxV2).2
            have hynotV1 : y ∉ V1 := (Finset.mem_sdiff.mp hyV2).2
            have hcx : c x = c2 x := by simp [c, hxnotV1, hxV2]
            have hcy : c y = c2 y := by simp [c, hynotV1, hyV2]
            exact ⟨x, hxE, y, hyE, by rw [hcx, hcy]; exact hxy⟩
          · exfalso
            have h1le : t1.card ≤ 1 := by omega
            have h2le : t2.card ≤ 1 := by omega
            have hEsub : E ⊆ V1 ∪ V2 := by
              intro z hz
              rw [hV1union]
              exact H.edge_subset_verts i hz
            have htunion : t1 ∪ t2 = E := by
              apply Finset.Subset.antisymm
              · intro z hz
                rcases Finset.mem_union.mp hz with hz1 | hz2
                · exact (Finset.mem_inter.mp hz1).1
                · exact (Finset.mem_inter.mp hz2).1
              · intro z hzE
                have hzV : z ∈ V1 ∪ V2 := hEsub hzE
                rcases Finset.mem_union.mp hzV with hzv1 | hzv2
                · exact Finset.mem_union.mpr
                    (Or.inl (Finset.mem_inter.mpr ⟨hzE, hzv1⟩))
                · exact Finset.mem_union.mpr
                    (Or.inr (Finset.mem_inter.mpr ⟨hzE, hzv2⟩))
            have hdisj12 : Disjoint t1 t2 := by
              rw [Finset.disjoint_left]
              intro z hz1 hz2
              have hzv1 : z ∈ V1 := (Finset.mem_inter.mp hz1).2
              have hzv2 : z ∈ V2 := (Finset.mem_inter.mp hz2).2
              exact (Finset.mem_sdiff.mp hzv2).2 hzv1
            have hcardE : E.card = t1.card + t2.card := by
              rw [← htunion]
              exact Finset.card_union_of_disjoint hdisj12
            have ht1pos : 0 < t1.card := by omega
            have ht2pos : 0 < t2.card := by omega
            obtain ⟨x, hx⟩ := Finset.card_pos.mp ht1pos
            obtain ⟨y, hy⟩ := Finset.card_pos.mp ht2pos
            have hxE : x ∈ E := (Finset.mem_inter.mp hx).1
            have hyE : y ∈ E := (Finset.mem_inter.mp hy).1
            have hxV1 : x ∈ V1 := (Finset.mem_inter.mp hx).2
            have hyV2 : y ∈ V2 := (Finset.mem_inter.mp hy).2
            have hxy : x ≠ y := by
              intro h
              have hyV1 : y ∈ V1 := h ▸ hxV1
              exact (Finset.mem_sdiff.mp hyV2).2 hyV1
            have hcard2 : E.card = 2 := by omega
            have hpairsub : ({x, y} : Finset V) ⊆ E := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact hxE
              · rw [Finset.mem_singleton] at hz
                subst hz
                exact hyE
            have hEpair : ({x, y} : Finset V) = E :=
              Finset.eq_of_subset_of_card_le hpairsub
                (by rw [Finset.card_pair hxy, hcard2])
            have hxH : x ∈ H.verts := H.edge_subset_verts i hxE
            have hyH : y ∈ H.verts := H.edge_subset_verts i hyE
            have hadjG : (graphOfHypergraph H).Adj ⟨x, hxH⟩ ⟨y, hyH⟩ := by
              refine ⟨?_, i, ?_⟩
              · intro hsub
                exact hxy (congrArg Subtype.val hsub)
              · rw [← hEdef]
                exact hEpair.symm
            have hyV1 : y ∈ V1 := by
              rw [hmemV1]
              rw [hmemV1] at hxV1
              obtain ⟨u, hreach, hux⟩ := hxV1
              have hu_eq : u = ⟨x, hxH⟩ := Subtype.ext hux
              rw [hu_eq] at hreach
              exact ⟨⟨y, hyH⟩, hreach.trans hadjG.reachable, rfl⟩
            exact (Finset.mem_sdiff.mp hyV2).2 hyV1
      exact hnot ⟨c, hc⟩
    let cH : V → Fin 2 := fun x => if hx : x ∈ H.verts then cG ⟨x, hx⟩ else 0
    have hcH : H.IsKColoring cH := by
      intro i hi
      by_contra hno
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hi
      have hmono : ∀ x ∈ H.edge i, ∀ y ∈ H.edge i, cH x = cH y := by
        intro x hx y hy
        by_contra hne
        exact hno ⟨x, hx, y, hy, hne⟩
      let u : ↥H.verts := ⟨a, H.edge_subset_verts i ha⟩
      let v : ↥H.verts := ⟨b, H.edge_subset_verts i hb⟩
      have huv : cG u = cG v := by
        have hm := hmono a ha b hb
        have h1 : cH a = cG u := by
          dsimp [cH]
          rw [dite_eq_left (H.edge_subset_verts i ha)]
        have h2 : cH b = cG v := by
          dsimp [cH]
          rw [dite_eq_left (H.edge_subset_verts i hb)]
        rw [← h1, ← h2]
        exact hm
      have hEcard_ne2 : (H.edge i).card ≠ 2 := by
        intro hcard2
        have hsubab : ({a, b} : Finset V) ⊆ H.edge i := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact ha
          · rw [Finset.mem_singleton] at hz
            subst hz
            exact hb
        have hpairEq : ({a, b} : Finset V) = H.edge i :=
          Finset.eq_of_subset_of_card_le hsubab
            (by rw [Finset.card_pair hab, hcard2])
        have hadjG : (graphOfHypergraph H).Adj u v := by
          refine ⟨?_, i, ?_⟩
          · intro hsub
            exact hab (congrArg Subtype.val hsub)
          · simpa [u, v] using hpairEq.symm
        exact (cG.valid hadjG) huv
      have hEcard3 : 3 ≤ (H.edge i).card := by omega
      obtain ⟨p, hp⟩ := hG_conn.exists_isPath u v
      have huv_ne : u ≠ v := fun h => hab (congrArg Subtype.val h)
      have hp_len_pos : 1 ≤ p.length := by
        by_contra h0
        have hlen0 : p.length = 0 := by omega
        exact huv_ne (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
      set J : Finset ℕ :=
        (Finset.Icc 1 p.length).filter
          (fun k => (p.getVert k).val ∈ H.edge i) with hJdef
      have hJne : J.Nonempty := by
        refine ⟨p.length, ?_⟩
        rw [hJdef]
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_len_pos, le_rfl⟩, ?_⟩
        rw [SimpleGraph.Walk.getVert_length]
        simpa [v] using hb
      let j : ℕ := J.min' hJne
      have hjmem : j ∈ J := Finset.min'_mem J hJne
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hjmem).1).1
      have hjle : j ≤ p.length := (Finset.mem_Icc.mp (Finset.mem_filter.mp hjmem).1).2
      have hjE : (p.getVert j).val ∈ H.edge i := (Finset.mem_filter.mp hjmem).2
      have hjmin : ∀ k ∈ J, j ≤ k := fun k hk => Finset.min'_le J k hk
      have hinterior : ∀ k, 0 < k → k < j → (p.getVert k).val ∉ H.edge i := by
        intro k hk0 hkj hkE
        have hkL : k ≤ p.length := by omega
        have hkmem : k ∈ J := by
          rw [hJdef]
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkL⟩, hkE⟩
        have := hjmin k hkmem
        omega
      have hcG_eq_of_mem : ∀ {x y : ↥H.verts},
          x.val ∈ H.edge i → y.val ∈ H.edge i → cG x = cG y := by
        intro x y hx hy
        have hm := hmono x.val hx y.val hy
        have ex : cH x.val = cG x := by simp [cH, x.property]
        have ey : cH y.val = cG y := by simp [cH, y.property]
        rw [← ex, ← ey]
        exact hm
      have hmem0 : (p.getVert 0).val ∈ H.edge i := by
        rw [SimpleGraph.Walk.getVert_zero]
        change a ∈ H.edge i
        exact ha
      have hj_ne1 : j ≠ 1 := by
        intro hj1
        have h0L : 0 < p.length := by omega
        have hadj0 : (graphOfHypergraph H).Adj (p.getVert 0) (p.getVert 1) :=
          p.adj_getVert_succ h0L
        have h1mem : (p.getVert 1).val ∈ H.edge i := by
          rw [← hj1]
          exact hjE
        have heq01 := hcG_eq_of_mem hmem0 h1mem
        exact (cG.valid hadj0) heq01
      have hj_ge2 : 2 ≤ j := by omega
      have heven_j : Even j := by
        have htake_len : (p.take j).length = j := by
          rw [SimpleGraph.Walk.take_length]
          exact min_eq_left hjle
        have hpar := coloring_two_walk_parity cG (p.take j)
        rw [htake_len] at hpar
        have h0j : cG (p.getVert 0) = cG (p.getVert j) := hcG_eq_of_mem hmem0 hjE
        have hj0u : p.getVert 0 = u := SimpleGraph.Walk.getVert_zero p
        have cu_eq : cG u = cG (p.getVert j) :=
          (congrArg cG hj0u).symm.trans h0j
        rw [cu_eq.symm] at hpar
        have hbound : (cG u).val < 2 := (cG u).isLt
        have hmod : j % 2 = 0 := by omega
        exact Nat.even_iff.mpr hmod
      have hodd_len : Odd (j + 1) := by
        obtain ⟨k, hk⟩ := heven_j
        exact ⟨k, by omega⟩
      have hlen3_len : 3 ≤ j + 1 := by omega
      let vtx : Fin (j + 1 + 1) → V := fun k =>
        if hk : k.val = j + 1 then u.val else (p.getVert k.val).val
      let eAt : Fin (j + 1) → ι' := fun t =>
        if ht : t.val < j then
          Classical.choose ((p.adj_getVert_succ
            (show t.val < p.length by omega)).2)
        else i
      have hvtx_lt : ∀ (k : Fin (j + 1 + 1)), k.val < j + 1 →
          vtx k = (p.getVert k.val).val := by
        intro k hk
        dsimp [vtx]
        rw [ite_eq_right (by omega)]
      have hvtx_last : vtx (Fin.last (j + 1)) = u.val := by
        dsimp [vtx]
        rw [ite_eq_left rfl]
      have heAt_choose : ∀ (t : Fin (j + 1)) (ht : t.val < j),
          H.edge (eAt t) = {(p.getVert t.val).val, (p.getVert (t.val + 1)).val} := by
        intro t ht
        dsimp [eAt]
        rw [dite_eq_left ht]
        exact Classical.choose_spec (p := fun e => H.edge e =
          {(p.getVert t.val).val, (p.getVert (t.val + 1)).val})
          ((p.adj_getVert_succ (show t.val < p.length by omega)).2)
      have heAt_i : ∀ (t : Fin (j + 1)) (ht : ¬ t.val < j), eAt t = i := by
        intro t ht
        dsimp [eAt]
        rw [dite_eq_right ht]
      let pd : H.PathData u.val u.val (j + 1) :=
        { vertex := vtx
          edgeAt := eAt
          vertex_zero := by
            show vtx (0 : Fin (j + 1 + 1)) = u.val
            rw [hvtx_lt (0 : Fin (j + 1 + 1)) (by simp)]
            exact congrArg Subtype.val (SimpleGraph.Walk.getVert_zero p)
          vertex_last := by
            show vtx (Fin.last (j + 1)) = u.val
            exact hvtx_last
          mem_edge := by
            intro t
            have hcast_lt : (t.castSucc : Fin (j + 1 + 1)).val < j + 1 := by
              have := t.isLt
              simp only [Fin.val_castSucc]
              omega
            have hcastv : vtx t.castSucc = (p.getVert t.val).val := by
              rw [hvtx_lt t.castSucc hcast_lt]
              rfl
            by_cases ht : t.val < j
            · have hsuc_lt : (t.succ : Fin (j + 1 + 1)).val < j + 1 := by
                have := t.isLt
                simp only [Fin.val_succ]
                omega
              have hsucv : vtx t.succ = (p.getVert (t.val + 1)).val := by
                rw [hvtx_lt t.succ hsuc_lt]
                rfl
              rw [hcastv, hsucv, heAt_choose t ht]
              exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem
                (Finset.mem_singleton_self _)⟩
            · have ht_eq : t.val = j := by have := t.isLt; omega
              have hsuc_last : t.succ = Fin.last (j + 1) := Fin.ext (by
                simp only [Fin.val_succ, Fin.val_last]
                omega)
              rw [heAt_i t ht, hcastv, hsuc_last, hvtx_last]
              constructor
              · simpa [ht_eq] using hjE
              · change a ∈ H.edge i
                exact ha
          vertex_distinct := by
            intro a b hab
            by_cases ha : a.val = j + 1
            · by_cases hb : b.val = j + 1
              · exact Or.inl (Fin.ext (ha.trans hb.symm))
              · have hblt : b.val < j + 1 := by have := b.isLt; omega
                have hbval : vtx b = (p.getVert b.val).val := hvtx_lt b hblt
                have havtx : vtx a = u.val := by
                  dsimp [vtx]; rw [ite_eq_left ha]
                have heq : u.val = (p.getVert b.val).val := by
                  rw [← havtx, ← hbval]; exact hab
                have hget_b : p.getVert b.val = u := Subtype.ext heq.symm
                have hb0 : b.val = 0 := by
                  have hget0 : p.getVert 0 = u := SimpleGraph.Walk.getVert_zero p
                  have heq0 : p.getVert b.val = p.getVert 0 := by rw [hget_b, hget0]
                  exact hp.getVert_injOn (show b.val ≤ p.length by omega)
                    (show 0 ≤ p.length by omega) heq0
                exact Or.inr (Or.inr ⟨Fin.ext ha, Fin.ext hb0⟩)
            · by_cases hb : b.val = j + 1
              · have halt : a.val < j + 1 := by have := a.isLt; omega
                have havtx : vtx a = (p.getVert a.val).val := hvtx_lt a halt
                have hbval : vtx b = u.val := by dsimp [vtx]; rw [ite_eq_left hb]
                have heq : (p.getVert a.val).val = u.val := by
                  rw [← havtx, ← hbval]; exact hab
                have hget_a : p.getVert a.val = u := Subtype.ext heq
                have ha0 : a.val = 0 := by
                  have hget0 : p.getVert 0 = u := SimpleGraph.Walk.getVert_zero p
                  have heq0 : p.getVert a.val = p.getVert 0 := by rw [hget_a, hget0]
                  exact hp.getVert_injOn (show a.val ≤ p.length by omega)
                    (show 0 ≤ p.length by omega) heq0
                exact Or.inr (Or.inl ⟨Fin.ext ha0, Fin.ext hb⟩)
              · have halt : a.val < j + 1 := by have := a.isLt; omega
                have hblt : b.val < j + 1 := by have := b.isLt; omega
                have havtx : vtx a = (p.getVert a.val).val := hvtx_lt a halt
                have hbval : vtx b = (p.getVert b.val).val := hvtx_lt b hblt
                have heq : (p.getVert a.val).val = (p.getVert b.val).val := by
                  rw [← havtx, ← hbval]; exact hab
                have hsubeq : p.getVert a.val = p.getVert b.val := Subtype.ext heq
                have hvals : a.val = b.val :=
                  hp.getVert_injOn (show a.val ≤ p.length by omega)
                    (show b.val ≤ p.length by omega) hsubeq
                exact Or.inl (Fin.ext hvals)
          edge_injective := by
            intro a b hab
            by_cases ha : a.val < j
            · by_cases hb : b.val < j
              · have hpair : ({(p.getVert a.val).val, (p.getVert (a.val + 1)).val} : Finset V) =
                    {(p.getVert b.val).val, (p.getVert (b.val + 1)).val} := by
                  rw [← heAt_choose a ha, ← heAt_choose b hb, hab]
                have haL : a.val ≤ p.length := by omega
                have hbL : b.val ≤ p.length := by omega
                have ha1L : a.val + 1 ≤ p.length := by omega
                have hb1L : b.val + 1 ≤ p.length := by omega
                have hget_eq : ∀ {x y : ℕ}, x ≤ p.length → y ≤ p.length →
                    (p.getVert x).val = (p.getVert y).val → x = y := by
                  intro x y hx hy hxy
                  exact hp.getVert_injOn hx hy (Subtype.ext hxy)
                have hmem : (p.getVert a.val).val ∈
                    ({(p.getVert b.val).val, (p.getVert (b.val + 1)).val} : Finset V) := by
                  rw [← hpair]; exact Finset.mem_insert_self _ _
                rcases Finset.mem_insert.mp hmem with h1 | h1
                · exact Fin.ext (hget_eq haL hbL h1)
                · rw [Finset.mem_singleton] at h1
                  have hab1 : a.val = b.val + 1 := hget_eq haL hb1L h1
                  have hmem2 : (p.getVert (a.val + 1)).val ∈
                      ({(p.getVert b.val).val, (p.getVert (b.val + 1)).val} : Finset V) := by
                    rw [← hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                  rcases Finset.mem_insert.mp hmem2 with h2 | h2
                  · have := hget_eq ha1L hbL h2
                    omega
                  · rw [Finset.mem_singleton] at h2
                    have := hget_eq ha1L hb1L h2
                    omega
              · have hcard_pa : (H.edge (eAt a)).card = 2 := by
                  rw [heAt_choose a ha]
                  have hadj := p.adj_getVert_succ (show a.val < p.length by omega)
                  have hne : (p.getVert a.val).val ≠ (p.getVert (a.val + 1)).val := by
                    intro h
                    exact hadj.1 (Subtype.ext h)
                  exact Finset.card_pair hne
                have hEqEdge : H.edge (eAt a) = H.edge i := by
                  have heai : eAt a = i := by
                    rw [hab]
                    exact heAt_i b hb
                  rw [heai]
                rw [hEqEdge] at hcard_pa
                omega
            · by_cases hb : b.val < j
              · have hcard_pb : (H.edge (eAt b)).card = 2 := by
                  rw [heAt_choose b hb]
                  have hadj := p.adj_getVert_succ (show b.val < p.length by omega)
                  have hne : (p.getVert b.val).val ≠ (p.getVert (b.val + 1)).val := by
                    intro h
                    exact hadj.1 (Subtype.ext h)
                  exact Finset.card_pair hne
                have hcard_pa : (H.edge (eAt a)).card = 2 := by
                  rw [hab]
                  exact hcard_pb
                have hEqEdge : H.edge (eAt a) = H.edge i := by
                  rw [heAt_i a ha]
                rw [hEqEdge] at hcard_pa
                omega
              · have haeq : a.val = j := by have := a.isLt; omega
                have hbeq : b.val = j := by have := b.isLt; omega
                exact Fin.ext (by omega) }
      have hint_le_two : ∀ t : Fin (j + 1),
          (H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd).card ≤ 2 := by
        intro t
        by_cases ht : t.val < j
        · have hcard2 : (H.edge (eAt t)).card = 2 := by
            rw [heAt_choose t ht]
            have hadj := p.adj_getVert_succ (show t.val < p.length by omega)
            have hne : (p.getVert t.val).val ≠ (p.getVert (t.val + 1)).val := by
              intro h
              exact hadj.1 (Subtype.ext h)
            exact Finset.card_pair hne
          have hcard2' : (H.edge (pd.edgeAt t)).card = 2 := hcard2
          exact (Finset.card_le_card (Finset.inter_subset_left)).trans (by rw [hcard2'])
        · have he : pd.edgeAt t = i := heAt_i t ht
          rw [he]
          have hsub : H.edge i ∩ cycleVertexFinset pd ⊆
              {u.val, (p.getVert j).val} := by
            intro z hz
            obtain ⟨hzE, hzcyc⟩ := Finset.mem_inter.mp hz
            rw [cycleVertexFinset] at hzcyc
            obtain ⟨k, hk, hkz⟩ := Finset.mem_image.mp hzcyc
            obtain ⟨-, hkne⟩ := Finset.mem_filter.mp hk
            have hkval_ne : k.val ≠ j + 1 := by
              intro h
              exact hkne (Fin.ext h)
            have hklt : k.val < j + 1 := by have := k.isLt; omega
            have hkz' : vtx k = z := hkz
            have hvk : z = (p.getVert k.val).val := by
              rw [← hkz']
              exact hvtx_lt k hklt
            by_cases hk0 : k.val = 0
            · rw [Finset.mem_insert]
              left
              rw [hvk, hk0]
              exact congrArg Subtype.val (SimpleGraph.Walk.getVert_zero p)
            · by_cases hkj : k.val = j
              · rw [Finset.mem_insert]
                right
                rw [Finset.mem_singleton]
                rw [hvk, hkj]
              · exfalso
                have hkgt : 0 < k.val := by omega
                have hkltj : k.val < j := by omega
                have hzE' : (p.getVert k.val).val ∈ H.edge i := by
                  rwa [← hvk]
                exact hinterior k.val hkgt hkltj hzE'
          have hpaircard : ({u.val, (p.getVert j).val} : Finset V).card ≤ 2 := by
            have h := Finset.card_insert_le u.val ({(p.getVert j).val} : Finset V)
            simp only [Finset.card_singleton] at h
            omega
          exact (Finset.card_le_card hsub).trans hpaircard
      obtain ⟨t, ht3⟩ := hbal pd hodd_len hlen3_len
      have htle := hint_le_two t
      omega
    exact hnot ⟨cH, hcH⟩

/-- Berge's theorem in colouring form: every balanced hypergraph has a
2-coloring (`docs/ERRATA.md` E1). Proved by minimal counterexample: the
graph of 2-element edges is connected (otherwise splitting into two proper
induced subhypergraphs and applying induction would colour `H`), hence has
no odd cycle and a bipartition; a monochromatic edge would produce an
unbalanced odd cycle. -/
theorem IsBalanced.hasKColoring_two {H : MultiHypergraph V ι}
    (hbal : H.IsBalanced) : H.HasKColoring 2 :=
  balanced_hasKColoring_two_aux H.verts.card ι H rfl hbal

/-- Proposition 4.8 (§4.3, p. 68): `H` is balanced iff every induced
subhypergraph is 2-colorable (`χ ≤ 2`). The forward direction is Berge's
theorem (`IsBalanced.hasKColoring_two` composed with
`IsBalanced.induced`); the converse restricts an odd unbalanced cycle to
its vertex set, where the induced subhypergraph contains an odd cycle of
2-element edges and hence is not 2-colorable. The book's proof routes
through Theorem 4.8 for balanced hypergraphs, which is false as shown by
`C₄` (`docs/ERRATA.md` E1); this is the direct Berge proof. -/
@[bretto "B4.8-prop" (page := 68) (status := proved) (fidelity := corrected) (note := "statement true (Berge) but book proof via Thm 4.8 broken; ERRATA E1")]
theorem isBalanced_iff_chromaticNumber_induced_le_two [DecidableEq ι]
    (H : MultiHypergraph V ι) :
    H.IsBalanced ↔ ∀ (V' : Finset V) (hV' : V' ⊆ H.verts),
      (H.induced V' hV').chromaticNumber ≤ 2 := by
  constructor
  · intro hbal V' hV'
    exact chromaticNumber_min (H.induced V' hV')
      (IsBalanced.hasKColoring_two (hbal.induced V' hV'))
  · intro hall x len pd hodd hlen
    by_contra hno
    have hle : ∀ t : Fin len,
        (H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd).card ≤ 2 := by
      intro t
      by_contra hgt
      apply hno
      refine ⟨t, ?_⟩
      omega
    set V' : Finset V := cycleVertexFinset pd with hV'def
    have hV'sub : V' ⊆ H.verts := by
      intro z hz
      rw [hV'def, cycleVertexFinset] at hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨-, hkne⟩ := Finset.mem_filter.mp hk
      by_cases hkl : k = Fin.last len
      · subst hkl
        rw [pd.vertex_last, ← pd.vertex_zero]
        have h0 := (pd.mem_edge ⟨0, by omega⟩).1
        have h0' : (⟨0, by omega⟩ : Fin len).castSucc = (0 : Fin (len + 1)) :=
          Fin.ext rfl
        rw [h0'] at h0
        exact H.edge_subset_verts (pd.edgeAt ⟨0, by omega⟩) h0
      · have hkval : k.val < len := by
          have hlt := k.isLt
          have hne : k.val ≠ len := fun h => hkne (Fin.ext h)
          omega
        let t : Fin len := ⟨k.val, hkval⟩
        have hkt : t.castSucc = k := Fin.ext rfl
        rw [← hkt]
        exact H.edge_subset_verts (pd.edgeAt t) (pd.mem_edge t).1
    have hvertV' : ∀ k : Fin (len + 1), pd.vertex k ∈ V' := by
      intro k
      rw [hV'def, cycleVertexFinset]
      by_cases hk : k = Fin.last len
      · refine Finset.mem_image.mpr ⟨0, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro h
          have hval := congrArg Fin.val h
          simp only [Fin.val_zero, Fin.val_last] at hval
          omega
        · rw [hk, pd.vertex_zero, pd.vertex_last]
      · exact Finset.mem_image.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
    have hV'ne : V'.Nonempty := ⟨pd.vertex 0, hvertV' 0⟩
    have hcol2 : (H.induced V' hV'sub).HasKColoring 2 :=
      HasKColoring.mono (hall V' hV'sub) (chromaticNumber_spec _ hV'ne)
    obtain ⟨c, hc⟩ := hcol2
    have hdistinct : ∀ t : Fin len, pd.vertex t.castSucc ≠ pd.vertex t.succ := by
      intro t heq
      rcases pd.vertex_distinct t.castSucc t.succ heq with h | h | h
      · have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        omega
      · rcases h with ⟨h1, h2⟩
        have h1v := congrArg Fin.val h1
        have h2v := congrArg Fin.val h2
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last] at h1v h2v
        omega
      · rcases h with ⟨h1, h2⟩
        have h1v := congrArg Fin.val h1
        have h2v := congrArg Fin.val h2
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last] at h1v h2v
        omega
    have htrace_eq : ∀ t : Fin len,
        H.trace V' (pd.edgeAt t) =
          {pd.vertex t.castSucc, pd.vertex t.succ} := by
      intro t
      have hsub : ({pd.vertex t.castSucc, pd.vertex t.succ} : Finset V) ⊆
          H.trace V' (pd.edgeAt t) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_inter.mpr ⟨(pd.mem_edge t).1, hvertV' t.castSucc⟩
        · rw [Finset.mem_singleton] at hz
          subst hz
          exact Finset.mem_inter.mpr ⟨(pd.mem_edge t).2, hvertV' t.succ⟩
      have hpaircard : ({pd.vertex t.castSucc, pd.vertex t.succ} : Finset V).card = 2 :=
        Finset.card_pair (hdistinct t)
      have htrace_le : (H.trace V' (pd.edgeAt t)).card ≤ 2 := hle t
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [hpaircard]; exact htrace_le)).symm
    have hmemidx : ∀ t : Fin len, pd.edgeAt t ∈ H.inducedIndices V' := by
      intro t
      have htr := htrace_eq t
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inr ?_⟩
      · show (H.trace V' (pd.edgeAt t)).Nonempty
        rw [htr]
        exact ⟨pd.vertex t.castSucc, Finset.mem_insert_self _ _⟩
      · show 2 ≤ (H.trace V' (pd.edgeAt t)).card
        rw [htr, Finset.card_pair (hdistinct t)]
    have hcdiff : ∀ t : Fin len, c (pd.vertex t.castSucc) ≠ c (pd.vertex t.succ) := by
      intro t
      have hmem := hmemidx t
      have hicolor : 1 < ((H.induced V' hV'sub).edge ⟨pd.edgeAt t, hmem⟩).card := by
        show 1 < (H.trace V' (pd.edgeAt t)).card
        rw [htrace_eq t, Finset.card_pair (hdistinct t)]
        norm_num
      obtain ⟨u, hu, v, hv, huv⟩ := hc ⟨pd.edgeAt t, hmem⟩ hicolor
      have hu' : u ∈ ({pd.vertex t.castSucc, pd.vertex t.succ} : Finset V) := by
        rw [← htrace_eq t]; exact hu
      have hv' : v ∈ ({pd.vertex t.castSucc, pd.vertex t.succ} : Finset V) := by
        rw [← htrace_eq t]; exact hv
      rcases Finset.mem_insert.mp hu' with rfl | hu''
      · rcases Finset.mem_insert.mp hv' with rfl | hv''
        · exact absurd rfl huv
        · rw [Finset.mem_singleton] at hv''
          subst hv''
          exact huv
      · rw [Finset.mem_singleton] at hu''
        subst hu''
        rcases Finset.mem_insert.mp hv' with rfl | hv''
        · exact huv.symm
        · rw [Finset.mem_singleton] at hv''
          subst hv''
          exact absurd rfl huv
    have hstep_val : ∀ t : Fin len,
        (c (pd.vertex t.succ)).val = ((c (pd.vertex t.castSucc)).val + 1) % 2 := by
      intro t
      have hne := hcdiff t
      have h1 := (c (pd.vertex t.castSucc)).isLt
      have h2 := (c (pd.vertex t.succ)).isLt
      have hneval : (c (pd.vertex t.castSucc)).val ≠ (c (pd.vertex t.succ)).val := by
        intro h
        exact hne (Fin.ext h)
      omega
    have hparity : ∀ k (hk : k ≤ len),
        (c (pd.vertex ⟨k, Nat.lt_succ_of_le hk⟩)).val =
          ((c (pd.vertex 0)).val + k) % 2 := by
      intro k
      induction k with
      | zero =>
          intro hk
          have hv0 : pd.vertex ⟨0, Nat.lt_succ_of_le hk⟩ = pd.vertex 0 :=
            congrArg pd.vertex (Fin.ext rfl)
          rw [hv0]
          have hbound : (c (pd.vertex 0)).val < 2 := (c (pd.vertex 0)).isLt
          omega
      | succ k ih =>
          intro hk
          have hklt : k < len := Nat.lt_of_succ_le hk
          have hprev := ih (Nat.le_of_lt hklt)
          have hstep := hstep_val ⟨k, hklt⟩
          have hcast_eq : (⟨k, hklt⟩ : Fin len).castSucc =
              (⟨k, by omega⟩ : Fin (len + 1)) := Fin.ext rfl
          have hsucc_eq : (⟨k, hklt⟩ : Fin len).succ =
              (⟨k + 1, by omega⟩ : Fin (len + 1)) := Fin.ext rfl
          rw [hcast_eq, hsucc_eq] at hstep
          rw [hstep, hprev]
          omega
    have hfin := hparity len le_rfl
    have hlast_eq : (⟨len, Nat.lt_succ_of_le le_rfl⟩ : Fin (len + 1)) =
        Fin.last len := Fin.ext rfl
    rw [hlast_eq, pd.vertex_last, pd.vertex_zero] at hfin
    have hbound : (c (pd.vertex 0)).val < 2 := (c (pd.vertex 0)).isLt
    have hlenmod : len % 2 = 1 := Nat.odd_iff.mp hodd
    omega

/-! ## §4.4 Normal hypergraphs -/

/-- A perfect graph (§4.4, p. 68): every induced subgraph `Γ'` satisfies
`χ(Γ') = ω(Γ')`, where `χ` is `chromaticNumber` and `ω` is `cliqueNumber`.
Stated for a hypergraph used as a graph (`IsGraph` in the theorems); induced
subgraphs are the project's `induced` construction. -/
def IsPerfectGraph (Γ : MultiHypergraph V ι) : Prop :=
  ∀ (V' : Finset V) (hV' : V' ⊆ Γ.verts),
    (Γ.induced V' hV').chromaticNumber = (Γ.induced V' hV').cliqueNumber

/-- The complement graph `Γ̄` (§4.4, p. 68): vertices are those of `Γ` (as the
subtype `↥Γ.verts`), and edges are the vertex pairs that are not edges of `Γ`.
The subtype vertex type keeps every finset finite; see `docs/GAPS.md` §19. -/
def complementGraph (Γ : MultiHypergraph V ι) :
    MultiHypergraph ↥Γ.verts
      {p : Finset ↥Γ.verts // p.card = 2 ∧
        ∀ i, Γ.edge i ≠ p.image Subtype.val} where
  verts := Finset.univ
  edge := fun p => p.val
  edge_subset_verts := fun _p => Finset.subset_univ _

/-- A `k`-clique cover of `Γ` (§4.4, p. 68: "`Γ` can be partitioned into `k`
disjoint cliques"): a map on the vertex set whose fibers are cliques. Empty
parts are allowed (unused cliques), matching `HasKColoring`. -/
def IsKCliqueCover (Γ : MultiHypergraph V ι) {k : ℕ} (c : ↥Γ.verts → Fin k) : Prop :=
  ∀ t, Γ.IsClique ((Finset.univ.filter fun x => c x = t).image Subtype.val)

/-- `Γ` admits a partition into at most `k` disjoint cliques (§4.4, p. 68). -/
def HasKCliqueCover (Γ : MultiHypergraph V ι) (k : ℕ) : Prop :=
  ∃ c : ↥Γ.verts → Fin k, Γ.IsKCliqueCover c

theorem exists_hasKCliqueCover (Γ : MultiHypergraph V ι) : ∃ k, Γ.HasKCliqueCover k := by
  classical
  refine ⟨Γ.verts.card + 1, fun u => (Γ.verts.equivFin u).castSucc, fun t => ?_⟩
  have hcard : ((Finset.univ.filter fun x => (Γ.verts.equivFin x).castSucc = t).image
      Subtype.val).card ≤ 1 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    by_contra hle
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter
        fun x => (Γ.verts.equivFin x).castSucc = t).card)
    have hx' : (Γ.verts.equivFin x).castSucc = t := (Finset.mem_filter.mp hx).2
    have hy' : (Γ.verts.equivFin y).castSucc = t := (Finset.mem_filter.mp hy).2
    apply hxy
    apply Γ.verts.equivFin.injective
    exact Fin.castSucc_inj.mp (hx'.trans hy'.symm)
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    exact u.property
  · intro x hx y hy hxy
    exfalso
    have hsub : ({x, y} : Finset V) ⊆ (Finset.univ.filter
        fun x => (Γ.verts.equivFin x).castSucc = t).image Subtype.val := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · rw [Finset.mem_singleton] at hz
        subst hz
        exact hy
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hxy] at h2
    omega

/-- The clique-cover number `θ(Γ)` (§4.4, p. 68): the least `k` such that `Γ`
can be partitioned into `k` disjoint cliques. It is `0` when the vertex set is
empty, matching `chromaticNumber` (`docs/GAPS.md` §17). -/
noncomputable def cliqueCoverNumber (Γ : MultiHypergraph V ι) : ℕ :=
  if Γ.verts = ∅ then 0 else
    @Nat.find Γ.HasKCliqueCover (fun _k => Classical.propDecidable _)
      (exists_hasKCliqueCover Γ)

theorem cliqueCoverNumber_eq_zero_of_verts_empty (Γ : MultiHypergraph V ι)
    (h : Γ.verts = ∅) : Γ.cliqueCoverNumber = 0 := by
  unfold cliqueCoverNumber
  rw [ite_eq_left h]

theorem cliqueCoverNumber_spec (Γ : MultiHypergraph V ι) (hv : Γ.verts.Nonempty) :
    Γ.HasKCliqueCover Γ.cliqueCoverNumber := by
  classical
  unfold cliqueCoverNumber
  rw [ite_eq_right (Finset.nonempty_iff_ne_empty.mp hv)]
  exact Nat.find_spec (exists_hasKCliqueCover Γ)

theorem cliqueCoverNumber_min (Γ : MultiHypergraph V ι) {k : ℕ}
    (h : Γ.HasKCliqueCover k) : Γ.cliqueCoverNumber ≤ k := by
  classical
  by_cases hv : Γ.verts.Nonempty
  · unfold cliqueCoverNumber
    rw [ite_eq_right (Finset.nonempty_iff_ne_empty.mp hv)]
    exact Nat.find_min' (exists_hasKCliqueCover Γ) h
  · rw [cliqueCoverNumber_eq_zero_of_verts_empty Γ
      (Finset.not_nonempty_iff_eq_empty.mp hv)]
    exact Nat.zero_le k

/-- A normal hypergraph (§4.4, p. 68): every partial hypergraph `H'` of `H`
has the hyperedge coloring property `q(H') = Δ(H')`, where `q` is
`chromaticIndex` and `Δ` is the maximum star cardinality (`maxStarCard`,
`docs/GAPS.md` §17). -/
def IsNormalHypergraph (H : MultiHypergraph V ι) : Prop :=
  ∀ J : Finset ι, (H.partialHypergraph J).HasHyperedgeColoringProperty

/-- Proposition 4.9, one direction (§4.4, p. 69): a normal hypergraph has the
Helly property. (The book routes this through Theorem 4.11: an intersecting
family `F`, as a partial hypergraph, has `ν(F) = 1`, hence `τ(F) = 1` by the
König property. The direct counting proof given here extracts the same
conclusion from `q(F) = Δ(F)`: every member of `F` needs a distinct color, so
some vertex lies in all of `F`.) -/
@[bretto "B4.9-prop-helly" (page := 69) (status := proved) (fidelity := strengthenedHyp) (note := "Prop. 4.9 Helly direction; verts.Nonempty hypothesis")]
theorem IsNormalHypergraph.isHelly {H : MultiHypergraph V ι}
    (hH : H.IsNormalHypergraph) (hv : H.verts.Nonempty) : H.IsHelly := by
  classical
  intro F hF
  by_cases hFne : F.Nonempty
  · set H' := H.partialHypergraph F with hH'def
    have hnorm : H'.chromaticIndex = H'.maxStarCard := hH F
    have hInt : H'.IsIntersectingFamily Finset.univ := by
      intro a _ b _
      exact hF a.val a.property b.val b.property
    have hcard1 : F.card ≤ H'.intersectingNumber := by
      unfold intersectingNumber
      have h := Finset.le_sup (f := Finset.card) (s :=
        @Finset.filter (Finset ↥F) (fun J => H'.IsIntersectingFamily J)
          (fun J => Classical.propDecidable _) Finset.univ)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInt⟩)
      rwa [Finset.card_univ, Fintype.card_coe] at h
    have hq : F.card ≤ H'.chromaticIndex :=
      hcard1.trans (intersectingNumber_le_chromaticIndex H')
    have hΔ : H'.maxStarCard ≤ F.card := by
      unfold maxStarCard
      apply Finset.sup_le
      intro x _
      calc (H'.star x).card ≤ (Finset.univ : Finset ↥F).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = F.card := by rw [Finset.card_univ, Fintype.card_coe]
    obtain ⟨i0, hi0F⟩ := hFne
    obtain ⟨x0, hx0⟩ := hF i0 hi0F i0 hi0F
    have hx0' : x0 ∈ H'.verts :=
      Finset.mem_biUnion.mpr ⟨i0, hi0F, (Finset.mem_inter.mp hx0).1⟩
    obtain ⟨x, hxverts, hxmax⟩ := Finset.exists_max_image H'.verts
      (fun x => (H'.star x).card) ⟨x0, hx0'⟩
    have hmaxeq : (H'.star x).card = H'.maxStarCard := by
      unfold maxStarCard
      apply le_antisymm
      · exact Finset.le_sup (f := fun x => (H'.star x).card) hxverts
      · apply Finset.sup_le
        intro y hy
        exact hxmax y hy
    have hstarcard : (H'.star x).card = F.card := by
      rw [hmaxeq]
      omega
    have hstar : H'.star x = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hstarcard, Fintype.card_coe]
    refine ⟨x, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · have hmem : (⟨i0, hi0F⟩ : ↥F) ∈ H'.star x := by
        rw [hstar]
        exact Finset.mem_univ _
      have hxmem := (Finset.mem_filter.mp hmem).2
      exact H.edge_subset_verts i0 hxmem
    · intro j
      have hmem : j ∈ H'.star x := by
        rw [hstar]
        exact Finset.mem_univ _
      exact (Finset.mem_filter.mp hmem).2
  · obtain ⟨v, hv_mem⟩ := hv
    refine ⟨v, Finset.mem_filter.mpr ⟨hv_mem, ?_⟩⟩
    intro j
    rw [Finset.not_nonempty_iff_eq_empty.mp hFne] at j
    exact absurd j.property (Finset.notMem_empty _)

/-- Remark 4.2 (§4.4, p. 69): a bipartite graph is perfect. Direct proof on
the Bretto carrier (no König–Egerváry bridge needed, since `ω ≤ 2` for
bipartite graphs): every induced subgraph is bipartite, hence
`χ ≤ 2` and `ω ≤ 2`; if it has an edge then `χ = ω = 2`, and if not then
`χ = ω = 1` (or `0` on the empty vertex set). -/
@[bretto "B4.2-remark-bipartite" (page := 69) (status := proved) (fidelity := faithful) (note := "cited in book; direct proof (omega <= 2), no Koenig bridge needed")]
theorem IsGraph.isPerfectGraph_of_isBipartite {Γ : MultiHypergraph V ι}
    (hΓ : Γ.IsGraph) (hbip : Γ.IsBipartite) : Γ.IsPerfectGraph := by
  classical
  obtain ⟨V1, V2, hunion, hdisj, hedge⟩ := hbip
  intro V' hV'
  set Γ' := Γ.induced V' hV' with hΓ'def
  have hcard2' : ∀ j : ↥(Γ.inducedIndices V'), (Γ'.edge j).card = 2 := by
    intro j
    have hj := (Finset.mem_filter.mp j.property).2
    have hle : (Γ'.edge j).card ≤ 2 := by
      show (Γ.trace V' j.val).card ≤ 2
      have hsub : Γ.trace V' j.val ⊆ Γ.edge j.val := Finset.inter_subset_left
      exact (Finset.card_le_card hsub).trans_eq (IsGraph.card_eq_two hΓ j.val)
    have hge : 2 ≤ (Γ'.edge j).card := by
      show 2 ≤ (Γ.trace V' j.val).card
      rcases hj.2 with hloop | h2
      · have hcard := IsGraph.card_eq_two hΓ j.val
        omega
      · exact h2
    omega
  by_cases hV'ne : V'.Nonempty
  · -- The bipartite colouring of `Γ'`, and `χ(Γ') ≤ 2`.
    have hχ2 : Γ'.chromaticNumber ≤ 2 := by
      refine chromaticNumber_min Γ' ⟨fun x => if x ∈ V1 then 0 else 1, ?_⟩
      intro j _
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp (hcard2' j)
      have hae : a ∈ Γ.edge j.val := by
        have h1 : a ∈ Γ'.edge j := heq ▸ Finset.mem_insert_self a {b}
        exact (Finset.mem_inter.mp h1).1
      have hbe : b ∈ Γ.edge j.val := by
        have h1 : b ∈ Γ'.edge j := heq ▸ Finset.mem_insert_of_mem
          (Finset.mem_singleton_self b)
        exact (Finset.mem_inter.mp h1).1
      have hparts := hedge j.val a hae b hbe hab
      refine ⟨a, heq ▸ Finset.mem_insert_self a {b}, b,
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b), ?_⟩
      rcases hparts with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
      · show (if a ∈ V1 then (0 : Fin 2) else 1) ≠ (if b ∈ V1 then (0 : Fin 2) else 1)
        rw [ite_eq_left ha1, ite_eq_right (fun hb1 => Finset.disjoint_left.mp hdisj hb1 hb2)]
        decide
      · show (if a ∈ V1 then (0 : Fin 2) else 1) ≠ (if b ∈ V1 then (0 : Fin 2) else 1)
        rw [ite_eq_right (fun ha1 => Finset.disjoint_left.mp hdisj ha1 ha2), ite_eq_left hb1]
        decide
    -- `ω(Γ') ≤ 2`: a clique meets each part in at most one point.
    have hω2 : Γ'.cliqueNumber ≤ 2 := by
      unfold cliqueNumber
      apply Finset.sup_le
      intro C hC
      obtain ⟨hCsub, hCpair⟩ := (Finset.mem_filter.mp hC).2
      have hCverts : C ⊆ V1 ∪ V2 := by
        intro x hx
        have hxΓ : x ∈ Γ.verts := hV' (hCsub hx)
        rwa [← hunion] at hxΓ
      have hfiltereq : C.filter (fun x => x ∉ V1) = C.filter (fun x => x ∈ V2) := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxC, hx1⟩
          refine ⟨hxC, ?_⟩
          rcases Finset.mem_union.mp (hCverts hxC) with h | h
          · exact absurd h hx1
          · exact h
        · rintro ⟨hxC, hx2⟩
          refine ⟨hxC, fun hx1 => Finset.disjoint_left.mp hdisj hx1 hx2⟩
      have hsplit : C.card = (C.filter (fun x => x ∈ V1)).card +
          (C.filter (fun x => x ∈ V2)).card := by
        have h := Finset.card_filter_add_card_filter_not (s := C)
          (p := fun x => x ∈ V1)
        rw [hfiltereq] at h
        exact h.symm
      have hle1 : ∀ (W : Finset V), W = V1 ∨ W = V2 →
          (C.filter (fun x => x ∈ W)).card ≤ 1 := by
        intro W hW
        apply Finset.card_le_one.mpr
        intro a ha b hb
        by_contra hne
        obtain ⟨haC, haW⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbC, hbW⟩ := Finset.mem_filter.mp hb
        obtain ⟨j, hj⟩ := hCpair a haC b hbC hne
        have hae : a ∈ Γ.edge j.val := (Finset.mem_inter.mp
          (hj ▸ Finset.mem_insert_self a {b})).1
        have hbe : b ∈ Γ.edge j.val := (Finset.mem_inter.mp
          (hj ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
        rcases hedge j.val a hae b hbe hne with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
        · rcases hW with rfl | rfl
          · exact (Finset.disjoint_left.mp hdisj hbW) hb2
          · exact (Finset.disjoint_left.mp hdisj ha1) haW
        · rcases hW with rfl | rfl
          · exact (Finset.disjoint_left.mp hdisj haW) ha2
          · exact (Finset.disjoint_left.mp hdisj hb1) hbW
      rw [hsplit]
      have h1 := hle1 V1 (Or.inl rfl)
      have h2 := hle1 V2 (Or.inr rfl)
      omega
    by_cases hpair : ∃ x ∈ V', ∃ y ∈ V', x ≠ y ∧
        ∃ j : ↥(Γ.inducedIndices V'), Γ'.edge j = {x, y}
    · obtain ⟨x, hx, y, hy, hxy, j, hj⟩ := hpair
      have hωge : 2 ≤ Γ'.cliqueNumber := by
        have hclique : Γ'.IsClique ({x, y} : Finset V) := by
          refine ⟨fun z hz => ?_, ?_⟩
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hx
            · rw [Finset.mem_singleton] at hz
              subst hz
              exact hy
          · intro a ha b hb hab
            rcases Finset.mem_insert.mp ha with rfl | ha
            · rcases Finset.mem_insert.mp hb with rfl | hb
              · exact absurd rfl hab
              · rw [Finset.mem_singleton] at hb
                subst hb
                exact ⟨j, hj⟩
            · rw [Finset.mem_singleton] at ha
              subst ha
              rcases Finset.mem_insert.mp hb with rfl | hb
              · exact ⟨j, by rw [hj, Finset.pair_comm]⟩
              · rw [Finset.mem_singleton] at hb
                subst hb
                exact absurd rfl hab
        unfold cliqueNumber
        have hle := Finset.le_sup (f := Finset.card)
          (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hclique.1, hclique⟩)
        rwa [Finset.card_pair hxy] at hle
      have hχge : 2 ≤ Γ'.chromaticNumber := by
        by_contra hlt
        push Not at hlt
        have hcol1 : Γ'.HasKColoring 1 :=
          HasKColoring.mono (by omega)
            (chromaticNumber_spec Γ' ⟨x, hx⟩)
        obtain ⟨c, hc⟩ := hcol1
        obtain ⟨u, hu, v, hv, huv⟩ := hc j (by
          simp [hj, Finset.card_pair hxy])
        exact huv (Subsingleton.elim _ _)
      exact le_antisymm (by omega) (by omega)
    · push Not at hpair
      obtain ⟨x0, hx0⟩ := hV'ne
      have hχ1 : Γ'.chromaticNumber ≤ 1 := by
        refine chromaticNumber_min Γ' ⟨fun _ => 0, ?_⟩
        intro j _
        obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp (hcard2' j)
        have haV : a ∈ V' := (Finset.mem_inter.mp
          (heq ▸ Finset.mem_insert_self a {b})).2
        have hbV : b ∈ V' := (Finset.mem_inter.mp
          (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
        exact (hpair a haV b hbV hab j heq).elim
      have hχge1 : 1 ≤ Γ'.chromaticNumber := by
        by_contra hlt
        push Not at hlt
        have hχ0 : Γ'.chromaticNumber = 0 := by omega
        obtain ⟨c, -⟩ := chromaticNumber_spec Γ' ⟨x0, hx0⟩
        rw [hχ0] at c
        have hlt0 := (c x0).isLt
        omega
      have hω1 : Γ'.cliqueNumber ≤ 1 := by
        unfold cliqueNumber
        apply Finset.sup_le
        intro C hC
        obtain ⟨hCsub, hCpair⟩ := (Finset.mem_filter.mp hC).2
        apply Finset.card_le_one.mpr
        intro a ha b hb
        by_contra hne
        obtain ⟨j, hj⟩ := hCpair a ha b hb hne
        exact hpair a (hCsub ha) b (hCsub hb) hne j hj
      have hωge1 : 1 ≤ Γ'.cliqueNumber := by
        have hclique : Γ'.IsClique ({x0} : Finset V) := by
          refine ⟨fun z hz => ?_, ?_⟩
          · rw [Finset.mem_singleton] at hz
            subst hz
            exact hx0
          · intro a ha b hb hab
            rw [Finset.mem_singleton] at ha hb
            exact absurd (ha.trans hb.symm) hab
        unfold cliqueNumber
        have hle := Finset.le_sup (f := Finset.card)
          (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hclique.1, hclique⟩)
        rwa [Finset.card_singleton] at hle
      exact le_antisymm (by omega) (by omega)
  · have hV'empty : V' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hV'ne
    have hχ0 : Γ'.chromaticNumber = 0 :=
      chromaticNumber_eq_zero_of_verts_empty Γ' hV'empty
    have hω0 : Γ'.cliqueNumber = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      unfold cliqueNumber
      apply Finset.sup_le
      intro C hC
      have hCsub : C ⊆ Γ'.verts := (Finset.mem_filter.mp hC).2.1
      have hCempty : C = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro z hz
        exact Finset.notMem_empty z (hV'empty ▸ hCsub hz)
      rw [hCempty]
      simp
    rw [hχ0, hω0]



/-! ## §4.4 (continued) Chordal graphs are perfect: the bridge

The SimpleGraph on `↥Γ.verts` associated to a Bretto graph `Γ`, transfer of
Bretto chordality to it, and the perfection induction on the Bretto carrier
consuming the adapted Dirac simplicial-vertex theorem. -/

/-- Induced subhypergraphs of a graph are graphs. -/
theorem IsGraph.induced_isGraph {Γ : MultiHypergraph V ι} (hΓ : Γ.IsGraph)
    (V' : Finset V) (hV' : V' ⊆ Γ.verts) : (Γ.induced V' hV').IsGraph := by
  obtain ⟨hmulti, hne, hloop, hsimple⟩ := hΓ
  have hcard2 : ∀ j : ↥(Γ.inducedIndices V'),
      ((Γ.induced V' hV').edge j).card = 2 := by
    intro j
    have hj := (Finset.mem_filter.mp j.property).2
    have hle : ((Γ.induced V' hV').edge j).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (hmulti j.val)
    have hge : 2 ≤ ((Γ.induced V' hV').edge j).card := by
      rcases hj.2 with h1 | h2
      · exact absurd h1 (hloop j.val)
      · exact h2
    omega
  refine ⟨fun j => (hcard2 j).le, fun j => (Finset.mem_filter.mp j.property).2.1,
    fun j hj => by
      have hj1 : ((Γ.induced V' hV').edge j).card = 1 := hj
      rw [hcard2 j] at hj1
      exact absurd hj1 (by norm_num), ?_⟩
  intro a b hab
  have htraces : ∀ j : ↥(Γ.inducedIndices V'), Γ.edge j.val = (Γ.induced V' hV').edge j := by
    intro j
    have hsub : (Γ.induced V' hV').edge j ⊆ Γ.edge j.val := Finset.inter_subset_left
    have hΓ2 : ∀ i, (Γ.edge i).card = 2 := fun i => by
      have h1 := Finset.card_pos.mpr (hne i)
      have h2 := hmulti i
      have h3 : (Γ.edge i).card ≠ 1 := hloop i
      omega
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard2 j, hΓ2 j.val])).symm
  have heq : (Γ.induced V' hV').edge a = (Γ.induced V' hV').edge b :=
    Finset.eq_of_subset_of_card_le hab (by rw [hcard2 a, hcard2 b])
  exact Subtype.ext (hsimple a.val b.val (by rw [htraces a, htraces b, heq]))

/-- Bretto chordality is hereditary to induced subhypergraphs. -/
theorem IsChordal.induced_isChordal {Γ : MultiHypergraph V ι} (hch : Γ.IsChordal)
    (V' : Finset V) (hV' : V' ⊆ Γ.verts) : (Γ.induced V' hV').IsChordal := by
  intro x len pd hlen
  have hvertsub : ∀ t : Fin (len + 1), pd.vertex t ∈ V' := by
    intro t
    by_cases ht : t = Fin.last len
    · subst ht
      rw [pd.vertex_last, ← pd.vertex_zero]
      exact Finset.inter_subset_right (pd.mem_edge ⟨0, by omega⟩).1
    · have htlt : t.val < len := by
        have h1 := t.isLt
        have h2 : t.val ≠ len := fun h => ht (Fin.ext h)
        omega
      exact Finset.inter_subset_right (pd.mem_edge ⟨t.val, htlt⟩).1
  set pdΓ : Γ.PathData x x len :=
    { vertex := pd.vertex
      edgeAt := fun k => (pd.edgeAt k).val
      vertex_zero := pd.vertex_zero
      vertex_last := pd.vertex_last
      mem_edge := fun k => ⟨Finset.inter_subset_left (pd.mem_edge k).1,
        Finset.inter_subset_left (pd.mem_edge k).2⟩
      vertex_distinct := pd.vertex_distinct
      edge_injective := fun a b hab => pd.edge_injective (Subtype.ext hab) } with hpdΓ
  obtain ⟨a, b, hab, hnonconsec, hadj⟩ := hch pdΓ hlen
  obtain ⟨i, hi1, hi2⟩ := hadj
  have hvne : pd.vertex a.castSucc ≠ pd.vertex b.castSucc := by
    intro heq
    rcases pd.vertex_distinct a.castSucc b.castSucc heq with h | h | h
    · have h2 : a.val = b.val := by
        have h3 := congrArg Fin.val h
        exact h3
      exact hab (Fin.ext h2)
    · have h2 : b.val = len := congrArg Fin.val h.2
      have := b.isLt
      omega
    · have h1 : a.val = len := congrArg Fin.val h.1
      have := a.isLt
      omega
  have hmem1 : pd.vertex a.castSucc ∈ Γ.trace V' i :=
    Finset.mem_inter.mpr ⟨hi1, hvertsub a.castSucc⟩
  have hmem2 : pd.vertex b.castSucc ∈ Γ.trace V' i :=
    Finset.mem_inter.mpr ⟨hi2, hvertsub b.castSucc⟩
  have hmem : i ∈ Γ.inducedIndices V' := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨pd.vertex a.castSucc, hmem1⟩,
      Or.inr ?_⟩
    exact Finset.one_lt_card.mpr ⟨pd.vertex a.castSucc, hmem1,
      pd.vertex b.castSucc, hmem2, hvne⟩
  exact ⟨a, b, hab, hnonconsec, ⟨⟨i, hmem⟩, hmem1, hmem2⟩⟩

/-- Colouring the induced subhypergraph on the whole vertex finset is the
same as colouring the hypergraph: traces there are the edges. -/
theorem chromaticNumber_induced_verts (H : MultiHypergraph V ι) :
    (H.induced H.verts Finset.Subset.rfl).chromaticNumber = H.chromaticNumber := by
  classical
  have htrace : ∀ i : ι, H.trace H.verts i = H.edge i :=
    fun i => Finset.inter_eq_left.mpr (H.edge_subset_verts i)
  by_cases hv : H.verts.Nonempty
  · apply le_antisymm
    · obtain ⟨c, hc⟩ := chromaticNumber_spec H hv
      refine chromaticNumber_min _ ⟨c, ?_⟩
      intro j hj
      obtain ⟨x, hx, y, hy, hxy⟩ := hc j.val (by
        have hj' : 1 < (H.trace H.verts j.val).card := hj
        rwa [htrace] at hj')
      exact ⟨x, by show x ∈ H.trace H.verts j.val; rw [htrace]; exact hx, y,
        by show y ∈ H.trace H.verts j.val; rw [htrace]; exact hy, hxy⟩
    · obtain ⟨c, hc⟩ := chromaticNumber_spec (H.induced H.verts Finset.Subset.rfl) hv
      refine chromaticNumber_min H ⟨c, ?_⟩
      intro i hi
      have hmem : i ∈ H.inducedIndices H.verts := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
        · rw [htrace]
          exact Finset.card_pos.mp (by omega)
        · by_cases h1 : (H.edge i).card = 1
          · exact Or.inl h1
          · exact Or.inr (by rw [htrace]; omega)
      obtain ⟨x, hx, y, hy, hxy⟩ := hc ⟨i, hmem⟩ (by
        show 1 < (H.trace H.verts i).card
        rwa [htrace])
      have hx' : x ∈ H.trace H.verts i := hx
      have hy' : y ∈ H.trace H.verts i := hy
      rw [htrace] at hx' hy'
      exact ⟨x, hx', y, hy', hxy⟩
  · rw [chromaticNumber_eq_zero_of_verts_empty
        (H.induced H.verts Finset.Subset.rfl)
        (Finset.not_nonempty_iff_eq_empty.mp hv),
      chromaticNumber_eq_zero_of_verts_empty H
        (Finset.not_nonempty_iff_eq_empty.mp hv)]

/-- Cliques of the induced subhypergraph on the whole vertex finset are
exactly cliques of the hypergraph. -/
theorem cliqueNumber_induced_verts (H : MultiHypergraph V ι) :
    (H.induced H.verts Finset.Subset.rfl).cliqueNumber = H.cliqueNumber := by
  classical
  have htrace : ∀ i : ι, H.trace H.verts i = H.edge i :=
    fun i => Finset.inter_eq_left.mpr (H.edge_subset_verts i)
  have hiff : ∀ C : Finset V, (H.induced H.verts Finset.Subset.rfl).IsClique C ↔
      H.IsClique C := by
    intro C
    constructor
    · rintro ⟨hsub, hpair⟩
      refine ⟨hsub, fun x hx y hy hne => ?_⟩
      obtain ⟨j, hj⟩ := hpair x hx y hy hne
      exact ⟨j.val, by rw [← htrace j.val]; exact hj⟩
    · rintro ⟨hsub, hpair⟩
      refine ⟨hsub, fun x hx y hy hne => ?_⟩
      obtain ⟨i, hi⟩ := hpair x hx y hy hne
      have hmem : i ∈ H.inducedIndices H.verts := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, Or.inr ?_⟩
        · rw [htrace, hi]
          exact ⟨x, Finset.mem_insert_self x {y}⟩
        · rw [htrace, hi, Finset.card_pair hne]
      exact ⟨⟨i, hmem⟩, by
        show H.trace H.verts i = {x, y}
        rw [htrace]
        exact hi⟩
  apply le_antisymm <;> unfold cliqueNumber <;> apply Finset.sup_le <;> intro C hC
  · exact Finset.le_sup (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hiff C |>.mp (Finset.mem_filter.mp hC).2).1,
        (hiff C).mp (Finset.mem_filter.mp hC).2⟩)
  · exact Finset.le_sup (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hiff C |>.mpr (Finset.mem_filter.mp hC).2).1,
        (hiff C).mpr (Finset.mem_filter.mp hC).2⟩)

/-- For every hypergraph, `ω(H) ≤ χ(H)`: a clique's points receive pairwise
distinct colours. -/
theorem cliqueNumber_le_chromaticNumber (H : MultiHypergraph V ι) :
    H.cliqueNumber ≤ H.chromaticNumber := by
  classical
  by_cases hv : H.verts.Nonempty
  · have hne' : (H.verts.powerset.filter fun C => H.IsClique C).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.empty_subset _), Finset.empty_subset _,
        fun x hx => absurd hx (Finset.notMem_empty x)⟩⟩
    obtain ⟨C, hC, hCmax⟩ := Finset.exists_max_image _ Finset.card hne'
    have hclique : H.IsClique C := (Finset.mem_filter.mp hC).2
    have hω : C.card = H.cliqueNumber := by
      unfold cliqueNumber
      exact le_antisymm (Finset.le_sup hC) (Finset.sup_le fun A hA => hCmax A hA)
    obtain ⟨c, hc⟩ := chromaticNumber_spec H hv
    have hinj : Set.InjOn c ↑C := by
      intro a ha b hb hEq
      by_contra hne
      obtain ⟨j, hj⟩ := hclique.2 a ha b hb hne
      obtain ⟨u, hu, v, hv, huv⟩ := hc j (by simp [hj, Finset.card_pair hne])
      rcases Finset.mem_insert.mp (hj ▸ hu) with rfl | hu'
      · rcases Finset.mem_insert.mp (hj ▸ hv) with rfl | hv'
        · exact huv rfl
        · rw [Finset.mem_singleton] at hv'
          subst hv'
          exact huv hEq
      · rw [Finset.mem_singleton] at hu'
        subst hu'
        rcases Finset.mem_insert.mp (hj ▸ hv) with rfl | hv'
        · exact huv hEq.symm
        · rw [Finset.mem_singleton] at hv'
          subst hv'
          exact huv rfl
    have hcard := Finset.card_le_card_of_injOn c (fun x _ => Finset.mem_univ (c x)) hinj
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    rw [← hω]
    exact hcard
  · have h0 : H.verts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hv
    rw [chromaticNumber_eq_zero_of_verts_empty H h0]
    unfold cliqueNumber
    apply Finset.sup_le
    intro C hC
    have hCsub : C ⊆ H.verts := (Finset.mem_filter.mp hC).2.1
    rw [h0] at hCsub
    have : C = ∅ := Finset.eq_empty_of_forall_notMem (fun z hz =>
      Finset.notMem_empty z (hCsub hz))
    rw [this]
    simp

/-- Remark 4.2 (§4.4, p. 69): a chordal graph is perfect. Induction on the
number of vertices: a chordal graph has a simplicial vertex (Dirac's
theorem, adapted above for the associated simple graph, whose chordality
transfers from Bretto chordality); deleting it preserves perfectness by
the induction hypothesis, its neighbours form a clique of size one less
than `ω`, so an optimal colouring of the remainder extends. -/
@[bretto "B4.2-remark-chordal" (page := 69) (status := proved) (fidelity := faithful) (note := "cited in book; Dirac simplicial vertex (adapted PaperLib) + induction")]
theorem IsGraph.isPerfectGraph_of_isChordal [DecidableEq ι] {Γ : MultiHypergraph V ι}
    (hΓ : Γ.IsGraph) (hch : Γ.IsChordal) : Γ.IsPerfectGraph := by
  have key : ∀ n : ℕ, ∀ {W : Type u} {κ : Type v} [Fintype κ] [DecidableEq W]
      [DecidableEq κ] (Δ : MultiHypergraph W κ), Δ.verts.card = n →
      Δ.IsGraph → Δ.IsChordal → Δ.IsPerfectGraph := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W κ _ _ _ Δ hn hΔ hΔch V' hV'
      classical
      set Γ' := Δ.induced V' hV' with hΓ'def
      have hΓ'graph : Γ'.IsGraph := hΔ.induced_isGraph V' hV'
      have hΓ'ch : Γ'.IsChordal := hΔch.induced_isChordal V' hV'
      by_cases hV'empty : V' = ∅
      · have hχ0 : Γ'.chromaticNumber = 0 :=
          chromaticNumber_eq_zero_of_verts_empty Γ' hV'empty
        have hω0 : Γ'.cliqueNumber = 0 := by
          apply le_antisymm _ (Nat.zero_le _)
          unfold cliqueNumber
          apply Finset.sup_le
          intro C hC
          have hCsub : C ⊆ Γ'.verts := (Finset.mem_filter.mp hC).2.1
          have hCempty : C = ∅ := Finset.eq_empty_of_forall_notMem (fun z hz =>
            Finset.notMem_empty z (hV'empty ▸ hCsub hz))
          rw [hCempty]
          simp
        rw [hχ0, hω0]
      · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hV'empty
        have : Nonempty ↥Γ'.verts := ⟨⟨x0, hx0⟩⟩
        obtain ⟨s, hs⟩ :=
          (hΓ'ch.graphOfHypergraph_isChordal hΓ'graph).exists_isSimplicial
        have hsnotmem : s.val ∉ Γ'.neighborSet s.val := by
          intro hmem
          obtain ⟨-, i, hi⟩ := Finset.mem_filter.mp hmem
          have hcard := IsGraph.card_eq_two hΓ'graph i
          rw [hi] at hcard
          simp at hcard
        have hneighcard : (Γ'.neighborSet s.val).card =
            ((graphOfHypergraph Γ').neighborFinset s).card := by
          have heq : Γ'.neighborSet s.val =
              ((graphOfHypergraph Γ').neighborFinset s).image Subtype.val := by
            ext y
            constructor
            · intro hy
              obtain ⟨hyverts, i, hi⟩ := Finset.mem_filter.mp hy
              refine Finset.mem_image.mpr ⟨⟨y, hyverts⟩, ?_, rfl⟩
              rw [SimpleGraph.mem_neighborFinset]
              refine ⟨fun h => ?_, i, hi⟩
              have hval : s.val = y := congrArg Subtype.val h
              subst hval
              exact hsnotmem hy
            · intro hy
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨-, i, hi⟩ :=
                (SimpleGraph.mem_neighborFinset (G := graphOfHypergraph Γ')
                  (v := s) (w := a)).mp ha
              exact Finset.mem_filter.mpr ⟨a.property, i, hi⟩
          rw [heq, Finset.card_image_of_injective _ Subtype.val_injective]
        have hC0clique : Γ'.IsClique (insert s.val (Γ'.neighborSet s.val)) := by
          refine ⟨fun z hz => ?_, ?_⟩
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact s.property
            · exact (Finset.mem_filter.mp hz).1
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hx
            · have hy' : y ∈ Γ'.neighborSet s.val := by
                rcases Finset.mem_insert.mp hy with h | h
                · exact absurd h.symm hxy
                · exact h
              obtain ⟨-, i, hi⟩ := Finset.mem_filter.mp hy'
              exact ⟨i, hi⟩
            · rcases Finset.mem_insert.mp hy with rfl | hy
              · obtain ⟨-, i, hi⟩ := Finset.mem_filter.mp hx
                exact ⟨i, by rw [hi, Finset.pair_comm]⟩
              · have hxs : (⟨x, (Finset.mem_filter.mp hx).1⟩ : ↥Γ'.verts) ∈
                    (graphOfHypergraph Γ').neighborSet s := by
                  rw [SimpleGraph.mem_neighborSet]
                  obtain ⟨-, i, hi⟩ := Finset.mem_filter.mp hx
                  exact ⟨fun h => hsnotmem (h ▸ hx), i, hi⟩
                have hys : (⟨y, (Finset.mem_filter.mp hy).1⟩ : ↥Γ'.verts) ∈
                    (graphOfHypergraph Γ').neighborSet s := by
                  rw [SimpleGraph.mem_neighborSet]
                  obtain ⟨-, i, hi⟩ := Finset.mem_filter.mp hy
                  exact ⟨fun h => hsnotmem (h ▸ hy), i, hi⟩
                have hadj := hs hxs hys (Subtype.coe_ne_coe.mp hxy)
                exact hadj.2
        have hdeg : (Γ'.neighborSet s.val).card + 1 ≤ Γ'.cliqueNumber := by
          unfold cliqueNumber
          have hle := Finset.le_sup (f := Finset.card)
            (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC0clique.1, hC0clique⟩)
          rwa [Finset.card_insert_of_notMem hsnotmem] at hle
        set Γ'' := Γ'.induced (Γ'.verts.erase s.val) (Finset.erase_subset _ _) with hΓ''def
        have hΓ''graph : Γ''.IsGraph := hΓ'graph.induced_isGraph _ _
        have hΓ''ch : Γ''.IsChordal := hΓ'ch.induced_isChordal _ _
        have hlt : Γ''.verts.card < n := by
          have h1 : Γ''.verts.card = V'.card - 1 := by
            have h2 : (Γ'.verts.erase s.val).card = Γ'.verts.card - 1 :=
              Finset.card_erase_of_mem s.property
            have h3 : Γ'.verts.card = V'.card := rfl
            show (Γ'.verts.erase s.val).card = V'.card - 1
            omega
          have hle : V'.card ≤ n := by
            rw [← hn]
            exact Finset.card_le_card hV'
          have hpos : 1 ≤ V'.card := Finset.card_pos.mpr ⟨x0, hx0⟩
          omega
        have hperfΓ'' : Γ''.chromaticNumber = Γ''.cliqueNumber := by
          have h := ih Γ''.verts.card hlt Γ'' rfl hΓ''graph hΓ''ch
            Γ''.verts Finset.Subset.rfl
          rwa [chromaticNumber_induced_verts, cliqueNumber_induced_verts] at h
        have hωmono : Γ''.cliqueNumber ≤ Γ'.cliqueNumber := by
          unfold cliqueNumber
          apply Finset.sup_le
          intro C hC
          obtain ⟨hCsub, hCpair⟩ := (Finset.mem_filter.mp hC).2
          have hcliqueΓ' : Γ'.IsClique C := by
            refine ⟨fun z hz => Finset.erase_subset _ _ (hCsub hz),
              fun x hx y hy hne => ?_⟩
            obtain ⟨j, hj⟩ := hCpair x hx y hy hne
            refine ⟨j.val, ?_⟩
            have hsub : ({x, y} : Finset W) ⊆ Γ'.edge j.val := by
              intro z hz
              rw [← hj] at hz
              exact (Finset.mem_inter.mp hz).1
            exact (Finset.eq_of_subset_of_card_le hsub (by
              rw [IsGraph.card_eq_two hΓ'graph j.val, Finset.card_pair hne])).symm
          exact Finset.le_sup (Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hcliqueΓ'.1, hcliqueΓ'⟩)
        by_cases hΓ''ne : Γ''.verts.Nonempty
        · obtain ⟨c0, hc0⟩ := chromaticNumber_spec Γ'' hΓ''ne
          have hχle : Γ''.chromaticNumber ≤ Γ'.cliqueNumber := by
            rw [hperfΓ'']
            exact hωmono
          obtain ⟨c0, hc0⟩ := HasKColoring.mono hχle ⟨c0, hc0⟩
          set used : Finset (Fin Γ'.cliqueNumber) :=
            (Γ'.neighborSet s.val).image c0 with huseddef
          have husedcard : used.card < Γ'.cliqueNumber := by
            have hle : used.card ≤ (Γ'.neighborSet s.val).card :=
              Finset.card_image_le
            omega
          obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (show used.card < Fintype.card (Fin Γ'.cliqueNumber) by
              rwa [Fintype.card_fin])
          have hχle' : Γ'.chromaticNumber ≤ Γ'.cliqueNumber := by
            refine chromaticNumber_min Γ' ⟨Function.update c0 s.val a, ?_⟩
            intro j hj
            obtain ⟨p, q, hpq, heq⟩ :=
              Finset.card_eq_two.mp (IsGraph.card_eq_two hΓ'graph j)
            by_cases hsedge : s.val ∈ Γ'.edge j
            · by_cases hp : p = s.val
              · subst hp
                have hqedge : q ∈ Γ'.edge j :=
                  heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
                have hqneigh : q ∈ Γ'.neighborSet s.val :=
                  Finset.mem_filter.mpr ⟨Γ'.edge_subset_verts j hqedge, j, heq⟩
                refine ⟨s.val, hsedge, q, hqedge, ?_⟩
                rw [Function.update_self,
                  Function.update_of_ne (fun h => hpq h.symm)]
                intro hEq
                exact ha (hEq ▸ Finset.mem_image.mpr ⟨q, hqneigh, rfl⟩)
              · have hq : q = s.val := by
                  rcases Finset.mem_insert.mp (heq ▸ hsedge) with h | h
                  · exact absurd h.symm hp
                  · exact (Finset.mem_singleton.mp h).symm
                subst hq
                have hpedge : p ∈ Γ'.edge j :=
                  heq ▸ Finset.mem_insert_self p {s.val}
                have hpneigh : p ∈ Γ'.neighborSet s.val :=
                  Finset.mem_filter.mpr ⟨Γ'.edge_subset_verts j hpedge, j, by
                    rw [heq, Finset.pair_comm]⟩
                refine ⟨s.val, hsedge, p, hpedge, ?_⟩
                rw [Function.update_self, Function.update_of_ne hp]
                intro hEq
                exact ha (hEq ▸ Finset.mem_image.mpr ⟨p, hpneigh, rfl⟩)
            · have hsub : Γ'.edge j ⊆ Γ'.verts.erase s.val := by
                intro z hz
                refine Finset.mem_erase.mpr ⟨fun hz2 => hsedge (hz2 ▸ hz), ?_⟩
                exact Γ'.edge_subset_verts j hz
              have htrace : Γ'.trace (Γ'.verts.erase s.val) j = Γ'.edge j :=
                Finset.inter_eq_left.mpr hsub
              have hmem : j ∈ Γ'.inducedIndices (Γ'.verts.erase s.val) := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_, Or.inr ?_⟩
                · rw [htrace]
                  exact Finset.card_pos.mp (by omega)
                · rw [htrace, IsGraph.card_eq_two hΓ'graph j]
              obtain ⟨u, hu, v, hv, huv⟩ := hc0 ⟨j, hmem⟩ (by
                show 1 < (Γ'.trace (Γ'.verts.erase s.val) j).card
                rwa [htrace])
              have hu1 : u ∈ Γ'.trace (Γ'.verts.erase s.val) j := hu
              have hv1 : v ∈ Γ'.trace (Γ'.verts.erase s.val) j := hv
              have hune : u ≠ s.val := (Finset.mem_erase.mp (Finset.mem_inter.mp hu1).2).1
              have hvne : v ≠ s.val := (Finset.mem_erase.mp (Finset.mem_inter.mp hv1).2).1
              rw [htrace] at hu1 hv1
              refine ⟨u, hu1, v, hv1, ?_⟩
              rwa [Function.update_of_ne hune, Function.update_of_ne hvne]
          exact le_antisymm hχle' (cliqueNumber_le_chromaticNumber Γ')
        · have hempty : Γ''.verts = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp hΓ''ne
          have hverts1 : Γ'.verts = {s.val} := by
            ext z
            constructor
            · intro hz
              by_contra hznot
              have hzmem : z ∈ Γ''.verts :=
                Finset.mem_erase.mpr ⟨fun h => hznot (Finset.mem_singleton.mpr h), hz⟩
              rw [hempty] at hzmem
              exact Finset.notMem_empty z hzmem
            · intro hz
              rw [Finset.mem_singleton] at hz
              subst hz
              exact s.property
          have hχ1 : Γ'.chromaticNumber ≤ 1 := by
            refine chromaticNumber_min Γ' ⟨fun _ => 0, ?_⟩
            intro j hj
            obtain ⟨p, q, hpq, heq⟩ :=
              Finset.card_eq_two.mp (IsGraph.card_eq_two hΓ'graph j)
            have hp1 : p = s.val := by
              have h1 : p ∈ Γ'.verts := Γ'.edge_subset_verts j
                (heq ▸ Finset.mem_insert_self p {q})
              rw [hverts1] at h1
              exact Finset.mem_singleton.mp h1
            have hq1 : q = s.val := by
              have h1 : q ∈ Γ'.verts := Γ'.edge_subset_verts j
                (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
              rw [hverts1] at h1
              exact Finset.mem_singleton.mp h1
            exact (hpq (hp1.trans hq1.symm)).elim
          have hχge1 : 1 ≤ Γ'.chromaticNumber := by
            by_contra hlt
            push Not at hlt
            have hχ0 : Γ'.chromaticNumber = 0 := by omega
            obtain ⟨c, -⟩ := chromaticNumber_spec Γ' ⟨s.val, s.property⟩
            rw [hχ0] at c
            have hlt0 := (c s.val).isLt
            omega
          have hω1 : Γ'.cliqueNumber ≤ 1 := by
            unfold cliqueNumber
            apply Finset.sup_le
            intro C hC
            have hCsub : C ⊆ Γ'.verts := (Finset.mem_filter.mp hC).2.1
            apply Finset.card_le_one.mpr
            intro a ha b hb
            rw [hverts1] at hCsub
            have ha1 : a = s.val := Finset.mem_singleton.mp (hCsub ha)
            have hb1 : b = s.val := Finset.mem_singleton.mp (hCsub hb)
            rw [ha1, hb1]
          have hωge1 : 1 ≤ Γ'.cliqueNumber := by
            have hclique : Γ'.IsClique ({s.val} : Finset W) := by
              refine ⟨fun z hz => ?_, ?_⟩
              · rw [Finset.mem_singleton] at hz
                subst hz
                exact s.property
              · intro a ha b hb hab
                rw [Finset.mem_singleton] at ha hb
                exact absurd (ha.trans hb.symm) hab
            unfold cliqueNumber
            have hle := Finset.le_sup (f := Finset.card)
              (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hclique.1, hclique⟩)
            rwa [Finset.card_singleton] at hle
          exact le_antisymm (by omega) (by omega)
  exact key Γ.verts.card Γ rfl hΓ hch

/-! ## Helper lemmas for the Perfect Graph Theorem (Thm 4.9) -/

/-- Two hypergraphs on the same ambient vertex type have the same vertices and
the same set of edge values (multiplicities and index types ignored). -/
private def pg_SameEdges {V : Type u} {ι : Type v} {ι' : Type v}
    [Fintype ι] [Fintype ι'] [DecidableEq V]
    (H : MultiHypergraph V ι) (H' : MultiHypergraph V ι') : Prop :=
  H.verts = H'.verts ∧
    (∀ i, ∃ i', H.edge i = H'.edge i') ∧
    (∀ i', ∃ i, H'.edge i' = H.edge i)

private lemma pg_SameEdges.symm {V : Type u} {ι : Type v} {ι' : Type v}
    [Fintype ι] [Fintype ι'] [DecidableEq V]
    {H : MultiHypergraph V ι} {H' : MultiHypergraph V ι'}
    (h : pg_SameEdges H H') : pg_SameEdges H' H := by
  obtain ⟨hv, h1, h2⟩ := h
  exact ⟨hv.symm, h2, h1⟩

private lemma pg_SameEdges.isStableSet_iff {V : Type u} {ι : Type v} {ι' : Type v}
    [Fintype ι] [Fintype ι'] [DecidableEq V]
    {H : MultiHypergraph V ι} {H' : MultiHypergraph V ι'}
    (h : pg_SameEdges H H') (A : Finset V) :
    H.IsStableSet A ↔ H'.IsStableSet A := by
  obtain ⟨hv, h1, h2⟩ := h
  constructor
  · rintro ⟨hsub, hno⟩
    refine ⟨hv ▸ hsub, ?_⟩
    intro i' hi'
    obtain ⟨i, hi⟩ := h2 i'
    rw [hi] at hi'
    exact hno i hi'
  · rintro ⟨hsub, hno⟩
    refine ⟨hv.symm ▸ hsub, ?_⟩
    intro i hi
    obtain ⟨i', hi'⟩ := h1 i
    rw [hi'] at hi
    exact hno i' hi

private lemma pg_SameEdges.isClique_iff {V : Type u} {ι : Type v} {ι' : Type v}
    [Fintype ι] [Fintype ι'] [DecidableEq V]
    {H : MultiHypergraph V ι} {H' : MultiHypergraph V ι'}
    (h : pg_SameEdges H H') (C : Finset V) :
    H.IsClique C ↔ H'.IsClique C := by
  obtain ⟨hv, h1, h2⟩ := h
  constructor
  · rintro ⟨hsub, hpairs⟩
    refine ⟨hv ▸ hsub, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := hpairs x hx y hy hxy
    obtain ⟨i', hi'⟩ := h1 i
    exact ⟨i', hi'.symm.trans hi⟩
  · rintro ⟨hsub, hpairs⟩
    refine ⟨hv.symm ▸ hsub, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i', hi'⟩ := hpairs x hx y hy hxy
    obtain ⟨i, hi⟩ := h2 i'
    exact ⟨i, hi.symm.trans hi'⟩

private lemma pg_SameEdges.stabilityNumber_eq {V : Type u} {ι : Type v} {ι' : Type v}
    [Fintype ι] [Fintype ι'] [DecidableEq V]
    {H : MultiHypergraph V ι} {H' : MultiHypergraph V ι'}
    (h : pg_SameEdges H H') :
    H.stabilityNumber = H'.stabilityNumber := by
  classical
  have hsame : pg_SameEdges H H' := h
  obtain ⟨hv, h1, h2⟩ := h
  unfold stabilityNumber
  apply le_antisymm <;> apply Finset.sup_le <;> intro A hA
  · obtain ⟨hAsub, hAst⟩ := Finset.mem_filter.mp hA
    have hAsub' : A ⊆ H'.verts := by rw [← hv]; exact Finset.mem_powerset.mp hAsub
    have hAst' : H'.IsStableSet A := (pg_SameEdges.isStableSet_iff hsame A).mp hAst
    exact Finset.le_sup (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hAsub', hAst'⟩)
  · obtain ⟨hAsub, hAst⟩ := Finset.mem_filter.mp hA
    have hAsub' : A ⊆ H.verts := by rw [hv]; exact Finset.mem_powerset.mp hAsub
    have hAst' : H.IsStableSet A := (pg_SameEdges.isStableSet_iff hsame A).mpr hAst
    exact Finset.le_sup (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hAsub', hAst'⟩)

private lemma pg_SameEdges.cliqueNumber_eq {V : Type u} {ι : Type v} {ι' : Type v}
    [Fintype ι] [Fintype ι'] [DecidableEq V]
    {H : MultiHypergraph V ι} {H' : MultiHypergraph V ι'}
    (h : pg_SameEdges H H') :
    H.cliqueNumber = H'.cliqueNumber := by
  classical
  have hsame : pg_SameEdges H H' := h
  obtain ⟨hv, h1, h2⟩ := h
  unfold cliqueNumber
  apply le_antisymm <;> apply Finset.sup_le <;> intro C hC
  · obtain ⟨hCsub, hCcl⟩ := Finset.mem_filter.mp hC
    have hCsub' : C ⊆ H'.verts := by rw [← hv]; exact Finset.mem_powerset.mp hCsub
    have hCcl' : H'.IsClique C := (pg_SameEdges.isClique_iff hsame C).mp hCcl
    exact Finset.le_sup (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hCsub', hCcl'⟩)
  · obtain ⟨hCsub, hCcl⟩ := Finset.mem_filter.mp hC
    have hCsub' : C ⊆ H.verts := by rw [hv]; exact Finset.mem_powerset.mp hCsub
    have hCcl' : H.IsClique C := (pg_SameEdges.isClique_iff hsame C).mpr hCcl
    exact Finset.le_sup (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hCsub', hCcl'⟩)

/-- Cliques of an induced subgraph of a graph are exactly cliques of the graph
contained in the chosen vertex set. -/
private lemma pg_isClique_induced_iff {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hΓ : Γ.IsGraph)
    (V' : Finset V) (hV' : V' ⊆ Γ.verts) (C : Finset V) :
    (Γ.induced V' hV').IsClique C ↔ C ⊆ V' ∧ Γ.IsClique C := by
  constructor
  · rintro ⟨hCsub, hpairs⟩
    refine ⟨hCsub, ?_⟩
    refine ⟨hCsub.trans hV', ?_⟩
    intro x hx y hy hxy
    obtain ⟨j, hj⟩ := hpairs x hx y hy hxy
    have htrace : Γ.trace V' j.val = {x, y} := hj
    have hsub : Γ.trace V' j.val ⊆ Γ.edge j.val := Finset.inter_subset_left
    have hcardtr : (Γ.trace V' j.val).card = 2 := by
      rw [htrace]
      exact Finset.card_pair hxy
    have heq : Γ.trace V' j.val = Γ.edge j.val :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [hcardtr, hΓ.card_eq_two j.val])
    exact ⟨j.val, by rw [← heq]; exact htrace⟩
  · rintro ⟨hCsubV', hclique⟩
    refine ⟨hCsubV', ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := hclique.2 x hx y hy hxy
    have htrace : Γ.trace V' i = {x, y} := by
      show Γ.edge i ∩ V' = {x, y}
      rw [hi]
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, -⟩
        exact hz
      · intro hz
        refine ⟨hz, ?_⟩
        rcases hz with rfl | rfl
        · exact hCsubV' hx
        · exact hCsubV' hy
    have hmem : i ∈ Γ.inducedIndices V' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
      · rw [htrace]
        exact ⟨x, Finset.mem_insert_self x {y}⟩
      · right
        rw [htrace]
        exact le_of_eq (Finset.card_pair hxy).symm
    exact ⟨⟨i, hmem⟩, htrace⟩

/-- Stable sets of an induced subgraph of a graph are exactly stable sets of
the graph contained in the chosen vertex set. -/
private lemma pg_isStableSet_induced_iff {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hΓ : Γ.IsGraph)
    (V' : Finset V) (hV' : V' ⊆ Γ.verts) (A : Finset V) :
    (Γ.induced V' hV').IsStableSet A ↔ A ⊆ V' ∧ Γ.IsStableSet A := by
  constructor
  · rintro ⟨hAsub, hno⟩
    refine ⟨hAsub, ?_⟩
    refine ⟨hAsub.trans hV', ?_⟩
    intro i hi
    have htrace : Γ.trace V' i = Γ.edge i := by
      apply Finset.inter_eq_left.mpr
      exact hi.trans hAsub
    have hmem : i ∈ Γ.inducedIndices V' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
      · rw [htrace]
        exact hΓ.2.1 i
      · right
        rw [htrace]
        exact le_of_eq (hΓ.card_eq_two i).symm
    exact hno ⟨i, hmem⟩ (by
      change Γ.trace V' i ⊆ A
      rw [htrace]
      exact hi)
  · rintro ⟨hAsubV', hAst⟩
    refine ⟨hAsubV', ?_⟩
    intro j hj
    -- `hj : (induced).edge j ⊆ A`
    have htrace : Γ.trace V' j.val = Γ.edge j.val := by
      have hcardtr : 2 ≤ (Γ.trace V' j.val).card := by
        have hjprops := (Finset.mem_filter.mp j.property).2
        rcases hjprops.2 with h1 | h2
        · rw [hΓ.card_eq_two j.val] at h1
          omega
        · exact h2
      have hcardge : (Γ.edge j.val).card ≤ (Γ.trace V' j.val).card := by
        rw [hΓ.card_eq_two j.val]
        exact hcardtr
      exact Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcardge
    change Γ.trace V' j.val ⊆ A at hj
    have hsub : Γ.edge j.val ⊆ A := by
      rw [← htrace]
      exact hj
    exact hAst.2 j.val hsub

private lemma pg_cliqueNumber_induced_le {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hΓ : Γ.IsGraph)
    (V' : Finset V) (hV' : V' ⊆ Γ.verts) :
    (Γ.induced V' hV').cliqueNumber ≤ Γ.cliqueNumber := by
  classical
  unfold cliqueNumber
  apply Finset.sup_le
  intro C hC
  obtain ⟨hCsub, hCcl⟩ := Finset.mem_filter.mp hC
  have hCclG : Γ.IsClique C :=
    ((pg_isClique_induced_iff hΓ V' hV' C).mp hCcl).2
  exact Finset.le_sup (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hCclG.1, hCclG⟩)

private lemma pg_stabilityNumber_induced_le {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hΓ : Γ.IsGraph)
    (V' : Finset V) (hV' : V' ⊆ Γ.verts) :
    (Γ.induced V' hV').stabilityNumber ≤ Γ.stabilityNumber := by
  classical
  unfold stabilityNumber
  apply Finset.sup_le
  intro A hA
  obtain ⟨hAsub, hAst⟩ := Finset.mem_filter.mp hA
  have hAstG : Γ.IsStableSet A :=
    ((pg_isStableSet_induced_iff hΓ V' hV' A).mp hAst).2
  exact Finset.le_sup (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hAstG.1, hAstG⟩)

private lemma pg_stabilityNumber_induced_verts {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hΓ : Γ.IsGraph) :
    (Γ.induced Γ.verts Finset.Subset.rfl).stabilityNumber = Γ.stabilityNumber := by
  classical
  have hiff : ∀ A : Finset V,
      (Γ.induced Γ.verts Finset.Subset.rfl).IsStableSet A ↔ Γ.IsStableSet A := by
    intro A
    rw [pg_isStableSet_induced_iff hΓ Γ.verts Finset.Subset.rfl A]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨h.1, h⟩
  unfold stabilityNumber
  apply le_antisymm <;> apply Finset.sup_le <;> intro A hA
  · obtain ⟨hAsub, hAst⟩ := Finset.mem_filter.mp hA
    have hAstG := (hiff A).mp hAst
    exact Finset.le_sup (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hAstG.1, hAstG⟩)
  · obtain ⟨hAsub, hAst⟩ := Finset.mem_filter.mp hA
    have hAst' := (hiff A).mpr hAst
    exact Finset.le_sup (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hAst'.1), hAst'⟩)

/-- Iterating `induced` on `W ⊆ V'` gives the same edge values as inducing
directly on `W` (for a graph). -/
private lemma pg_induced_induced_sameEdges {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hΓ : Γ.IsGraph)
    (V' : Finset V) (hV' : V' ⊆ Γ.verts)
    (W : Finset V) (hW : W ⊆ V') :
    pg_SameEdges
      ((Γ.induced V' hV').induced W (by exact hW))
      (Γ.induced W (fun x hx => hV' (hW hx))) := by
  classical
  set H := Γ.induced V' hV' with hHdef
  have hHgraph : H.IsGraph := hΓ.induced_isGraph V' hV'
  refine ⟨rfl, ?_, ?_⟩
  · intro k
    -- k : index of H.induced W
    let i : ι := k.val.val
    have hkprop := (Finset.mem_filter.mp k.property).2
    have htraceH : H.trace W k.val = Γ.trace W i := by
      show (H.edge k.val) ∩ W = (Γ.edge i) ∩ W
      have hHedge : H.edge k.val = Γ.edge i ∩ V' := rfl
      rw [hHedge]
      ext x
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hx3⟩
        exact ⟨hx1, hx3⟩
      · rintro ⟨hx1, hx3⟩
        exact ⟨⟨hx1, hW hx3⟩, hx3⟩
    have hmem : i ∈ Γ.inducedIndices W := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
      · have hne : (H.trace W k.val).Nonempty := hkprop.1
        rwa [htraceH] at hne
      · right
        rcases hkprop.2 with h1 | h2
        · have hcardH : (H.edge k.val).card = 2 := hHgraph.card_eq_two k.val
          exfalso
          rw [hcardH] at h1
          omega
        · have h2' : 2 ≤ (Γ.trace W i).card := by rwa [← htraceH]
          exact h2'
    refine ⟨⟨i, hmem⟩, ?_⟩
    exact htraceH
  · intro l
    -- l : index of Γ.induced W
    have hlprop := (Finset.mem_filter.mp l.property).2
    have htraceW_nonempty : (Γ.trace W l.val).Nonempty := hlprop.1
    have htraceW_ge2 : 2 ≤ (Γ.trace W l.val).card := by
      rcases hlprop.2 with h1 | h2
      · have hcard := hΓ.card_eq_two l.val
        rw [hcard] at h1
        omega
      · exact h2
    have hsubtrace : Γ.trace W l.val ⊆ Γ.trace V' l.val := by
      intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨h1, hW h2⟩
    have htraceV'_ge2 : 2 ≤ (Γ.trace V' l.val).card :=
      le_trans htraceW_ge2 (Finset.card_le_card hsubtrace)
    · -- build j in H index
      have htraceV'_nonempty : (Γ.trace V' l.val).Nonempty :=
        htraceW_nonempty.mono (by
          intro x hx
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_inter.mpr ⟨h1, hW h2⟩)
      have hmemV' : l.val ∈ Γ.inducedIndices V' := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ l.val, ?_, ?_⟩
        · exact htraceV'_nonempty
        · exact Or.inr htraceV'_ge2
      let j : {i : ι // i ∈ Γ.inducedIndices V'} := ⟨l.val, hmemV'⟩
      have hj_memW : j ∈ H.inducedIndices W := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_, ?_⟩
        · show (H.trace W j).Nonempty
          have htrace : H.trace W j = Γ.trace W l.val := by
            show (H.edge j) ∩ W = (Γ.edge l.val) ∩ W
            have hHedge : H.edge j = Γ.edge l.val ∩ V' := rfl
            rw [hHedge]
            ext x
            simp only [Finset.mem_inter]
            constructor
            · rintro ⟨⟨hx1, _⟩, hx3⟩
              exact ⟨hx1, hx3⟩
            · rintro ⟨hx1, hx3⟩
              exact ⟨⟨hx1, hW hx3⟩, hx3⟩
          rwa [htrace]
        · right
          have htrace : H.trace W j = Γ.trace W l.val := by
            show (H.edge j) ∩ W = (Γ.edge l.val) ∩ W
            have hHedge : H.edge j = Γ.edge l.val ∩ V' := rfl
            rw [hHedge]
            ext x
            simp only [Finset.mem_inter]
            constructor
            · rintro ⟨⟨hx1, _⟩, hx3⟩
              exact ⟨hx1, hx3⟩
            · rintro ⟨hx1, hx3⟩
              exact ⟨⟨hx1, hW hx3⟩, hx3⟩
          rw [htrace]
          exact htraceW_ge2
      refine ⟨⟨j, hj_memW⟩, ?_⟩
      have hHedge : H.edge j = Γ.edge l.val ∩ V' := rfl
      change Γ.edge l.val ∩ W = H.edge j ∩ W
      rw [hHedge]
      ext x
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hx1, hx3⟩
        exact ⟨⟨hx1, hW hx3⟩, hx3⟩
      · rintro ⟨⟨hx1, _⟩, hx3⟩
        exact ⟨hx1, hx3⟩


/-- Every hypergraph attains its clique number. -/
private lemma pg_exists_clique_card_eq {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    (H : MultiHypergraph V ι) :
    ∃ C : Finset V, H.IsClique C ∧ C.card = H.cliqueNumber := by
  classical
  have hne : (H.verts.powerset.filter fun C => H.IsClique C).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    refine ⟨Finset.empty_subset _, fun x hx => ?_⟩
    exact absurd hx (Finset.notMem_empty x)
  obtain ⟨C, hC, hCmax⟩ := Finset.exists_max_image _ Finset.card hne
  refine ⟨C, (Finset.mem_filter.mp hC).2, ?_⟩
  unfold cliqueNumber
  apply le_antisymm
  · exact Finset.le_sup hC
  · apply Finset.sup_le
    intro A hA
    exact hCmax A hA

/-- A clique meets a stable set in at most one vertex. -/
private lemma pg_clique_inter_stable_card_le_one {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (_hΓ : Γ.IsGraph) {K S : Finset V}
    (hK : Γ.IsClique K) (hS : Γ.IsStableSet S) :
    (K ∩ S).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  obtain ⟨hxK, hxS⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyK, hyS⟩ := Finset.mem_inter.mp hy
  obtain ⟨i, hi⟩ := hK.2 x hxK y hyK hxy
  have hsub : Γ.edge i ⊆ S := by
    rw [hi]
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hxS
    · rw [Finset.mem_singleton] at hz
      subst hz
      exact hyS
  exact hS.2 i hsub

/-- If deleting a vertex makes the graph `k`-colorable with `k < ω`, then the
whole graph is `ω`-colorable (give the deleted vertex a fresh colour). -/
private lemma pg_hasKColoring_of_erase_hasKColoring {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hΓ : Γ.IsGraph) {s : V} (_hs : s ∈ Γ.verts)
    {k : ℕ}
    (hcol : (Γ.induced (Γ.verts.erase s) (Finset.erase_subset s Γ.verts)).HasKColoring k)
    (hk : k < Γ.cliqueNumber) :
    Γ.HasKColoring Γ.cliqueNumber := by
  classical
  obtain ⟨c, hc⟩ := hcol
  let c' : V → Fin Γ.cliqueNumber := fun x =>
    if x = s then ⟨k, hk⟩ else Fin.castLE (Nat.le_of_lt hk) (c x)
  refine ⟨c', ?_⟩
  intro i _
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp (hΓ.card_eq_two i)
  have hamem : a ∈ Γ.edge i := heq ▸ Finset.mem_insert_self a {b}
  have hbmem : b ∈ Γ.edge i := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  by_cases ha : a = s
  · refine ⟨a, hamem, b, hbmem, ?_⟩
    have hbne : b ≠ s := fun h => hab (ha.trans h.symm)
    intro hEq
    have hEqval := congrArg Fin.val hEq
    have hvs : (c' a).val = k := by simp [c', ha]
    have hvb : (c' b).val < k := by
      simp [c', hbne]
    omega
  · by_cases hb : b = s
    · refine ⟨a, hamem, b, hbmem, ?_⟩
      intro hEq
      have hEqval := congrArg Fin.val hEq
      have hva : (c' a).val < k := by
        simp [c', ha]
      have hvb : (c' b).val = k := by simp [c', hb]
      omega
    · have hsnotedge : s ∉ Γ.edge i := by
        intro hsE
        rw [heq] at hsE
        rcases Finset.mem_insert.mp hsE with h | h
        · exact ha h.symm
        · rw [Finset.mem_singleton] at h
          exact hb h.symm
      have hsub : Γ.edge i ⊆ Γ.verts.erase s := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, Γ.edge_subset_verts i hx⟩
        intro hxs
        exact hsnotedge (hxs ▸ hx)
      have htrace : Γ.trace (Γ.verts.erase s) i = Γ.edge i :=
        Finset.inter_eq_left.mpr hsub
      have hmem : i ∈ Γ.inducedIndices (Γ.verts.erase s) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
        · rw [htrace]
          exact hΓ.2.1 i
        · right
          rw [htrace]
          exact le_of_eq (hΓ.card_eq_two i).symm
      have hcardH : 1 < ((Γ.induced (Γ.verts.erase s) (Finset.erase_subset s Γ.verts)).edge
          ⟨i, hmem⟩).card := by
        change 1 < (Γ.trace (Γ.verts.erase s) i).card
        rw [htrace, hΓ.card_eq_two i]
        omega
      obtain ⟨x, hx, y, hy, hxy⟩ := hc ⟨i, hmem⟩ hcardH
      have hxE : x ∈ Γ.edge i := by
        have hx' : x ∈ Γ.trace (Γ.verts.erase s) i := hx
        rwa [htrace] at hx'
      have hyE : y ∈ Γ.edge i := by
        have hy' : y ∈ Γ.trace (Γ.verts.erase s) i := hy
        rwa [htrace] at hy'
      have hxs : x ≠ s := fun h => hsnotedge (h ▸ hxE)
      have hys : y ≠ s := fun h => hsnotedge (h ▸ hyE)
      refine ⟨x, hxE, y, hyE, ?_⟩
      have hxc : c' x = Fin.castLE (Nat.le_of_lt hk) (c x) := by simp [c', hxs]
      have hyc : c' y = Fin.castLE (Nat.le_of_lt hk) (c y) := by simp [c', hys]
      rw [hxc, hyc]
      intro hEq
      exact hxy (Fin.castLE_inj.mp hEq)

/-- If deleting a stable set `S` makes the graph `k`-colorable with `k < ω`,
then the whole graph is `ω`-colorable (give all of `S` a fresh colour). -/
private lemma pg_hasKColoring_of_sdiff_hasKColoring {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hΓ : Γ.IsGraph) {S : Finset V}
    (hSst : Γ.IsStableSet S) {k : ℕ}
    (hcol : (Γ.induced (Γ.verts \ S) Finset.sdiff_subset).HasKColoring k)
    (hk : k < Γ.cliqueNumber) :
    Γ.HasKColoring Γ.cliqueNumber := by
  classical
  obtain ⟨c, hc⟩ := hcol
  let c' : V → Fin Γ.cliqueNumber := fun x =>
    if x ∈ S then ⟨k, hk⟩ else Fin.castLE (Nat.le_of_lt hk) (c x)
  refine ⟨c', ?_⟩
  intro i _
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp (hΓ.card_eq_two i)
  have hamem : a ∈ Γ.edge i := heq ▸ Finset.mem_insert_self a {b}
  have hbmem : b ∈ Γ.edge i := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  by_cases haS : a ∈ S
  · by_cases hbS : b ∈ S
    · exfalso
      apply hSst.2 i
      rw [heq]
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact haS
      · rw [Finset.mem_singleton] at hz
        subst hz
        exact hbS
    · refine ⟨a, hamem, b, hbmem, ?_⟩
      intro hEq
      have hEqval := congrArg Fin.val hEq
      have hva : (c' a).val = k := by simp [c', haS]
      have hvb : (c' b).val < k := by
        simp [c', hbS]
      omega
  · by_cases hbS : b ∈ S
    · refine ⟨a, hamem, b, hbmem, ?_⟩
      intro hEq
      have hEqval := congrArg Fin.val hEq
      have hva : (c' a).val < k := by
        simp [c', haS]
      have hvb : (c' b).val = k := by simp [c', hbS]
      omega
    · have hdisj : Γ.edge i ∩ S = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨hzE, hzS⟩ := Finset.mem_inter.mp hz
        rw [heq] at hzE
        rcases Finset.mem_insert.mp hzE with rfl | hzE
        · exact haS hzS
        · rw [Finset.mem_singleton] at hzE
          subst hzE
          exact hbS hzS
      have hsub : Γ.edge i ⊆ Γ.verts \ S := by
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨Γ.edge_subset_verts i hx, ?_⟩
        intro hxS
        have hxinter : x ∈ Γ.edge i ∩ S := Finset.mem_inter.mpr ⟨hx, hxS⟩
        rw [hdisj] at hxinter
        exact Finset.notMem_empty x hxinter
      have htrace : Γ.trace (Γ.verts \ S) i = Γ.edge i :=
        Finset.inter_eq_left.mpr hsub
      have hmem : i ∈ Γ.inducedIndices (Γ.verts \ S) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
        · rw [htrace]
          exact hΓ.2.1 i
        · right
          rw [htrace]
          exact le_of_eq (hΓ.card_eq_two i).symm
      have hcardH : 1 < ((Γ.induced (Γ.verts \ S) Finset.sdiff_subset).edge
          ⟨i, hmem⟩).card := by
        change 1 < (Γ.trace (Γ.verts \ S) i).card
        rw [htrace, hΓ.card_eq_two i]
        omega
      obtain ⟨x, hx, y, hy, hxy⟩ := hc ⟨i, hmem⟩ hcardH
      have hxE : x ∈ Γ.edge i := by
        have hx' : x ∈ Γ.trace (Γ.verts \ S) i := hx
        rwa [htrace] at hx'
      have hyE : y ∈ Γ.edge i := by
        have hy' : y ∈ Γ.trace (Γ.verts \ S) i := hy
        rwa [htrace] at hy'
      have hxS : x ∉ S := by
        intro hxS
        have hxinter : x ∈ Γ.edge i ∩ S := Finset.mem_inter.mpr ⟨hxE, hxS⟩
        rw [hdisj] at hxinter
        exact Finset.notMem_empty x hxinter
      have hyS : y ∉ S := by
        intro hyS
        have hyinter : y ∈ Γ.edge i ∩ S := Finset.mem_inter.mpr ⟨hyE, hyS⟩
        rw [hdisj] at hyinter
        exact Finset.notMem_empty y hyinter
      refine ⟨x, hxE, y, hyE, ?_⟩
      have hxc : c' x = Fin.castLE (Nat.le_of_lt hk) (c x) := by simp [c', hxS]
      have hyc : c' y = Fin.castLE (Nat.le_of_lt hk) (c y) := by simp [c', hyS]
      rw [hxc, hyc]
      intro hEq
      exact hxy (Fin.castLE_inj.mp hEq)

/-- A colour class of a colouring of `Γ - s` is stable in `Γ`. -/
private lemma pg_colorClass_stable {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hΓ : Γ.IsGraph) {s : V} {k : ℕ}
    {c : V → Fin k}
    (hc : (Γ.induced (Γ.verts.erase s) (Finset.erase_subset s Γ.verts)).IsKColoring c)
    (t : Fin k) :
    Γ.IsStableSet ((Γ.verts.erase s).filter (fun x => c x = t)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x hx
    exact Finset.erase_subset s Γ.verts (Finset.mem_filter.mp hx).1
  · intro i hi
    have hsub_erase : Γ.edge i ⊆ Γ.verts.erase s := fun x hx =>
      (Finset.mem_filter.mp (hi hx)).1
    have htrace : Γ.trace (Γ.verts.erase s) i = Γ.edge i :=
      Finset.inter_eq_left.mpr hsub_erase
    have hmem : i ∈ Γ.inducedIndices (Γ.verts.erase s) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
      · rw [htrace]
        exact hΓ.2.1 i
      · right
        rw [htrace]
        exact le_of_eq (hΓ.card_eq_two i).symm
    have hcard1 : 1 < ((Γ.induced (Γ.verts.erase s) (Finset.erase_subset s Γ.verts)).edge
        ⟨i, hmem⟩).card := by
      change 1 < (Γ.trace (Γ.verts.erase s) i).card
      rw [htrace, hΓ.card_eq_two i]
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := hc ⟨i, hmem⟩ hcard1
    have hxE : x ∈ Γ.edge i := by
      have hx' : x ∈ Γ.trace (Γ.verts.erase s) i := hx
      rwa [htrace] at hx'
    have hyE : y ∈ Γ.edge i := by
      have hy' : y ∈ Γ.trace (Γ.verts.erase s) i := hy
      rwa [htrace] at hy'
    have hxcol : c x = t := (Finset.mem_filter.mp (hi hxE)).2
    have hycol : c y = t := (Finset.mem_filter.mp (hi hyE)).2
    exact hxy (hxcol.trans hycol.symm)

/-- A maximum clique disjoint from `s` hits every colour class of an
`ω`-colouring of `Γ - s`. -/
private lemma pg_clique_hits_colorClass_of_not_mem {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hΓ : Γ.IsGraph) {s : V} (_hs : s ∈ Γ.verts)
    {c : V → Fin Γ.cliqueNumber}
    (hc : (Γ.induced (Γ.verts.erase s) (Finset.erase_subset s Γ.verts)).IsKColoring c)
    {K : Finset V} (hK : Γ.IsClique K) (hKcard : K.card = Γ.cliqueNumber)
    (hsK : s ∉ K) (t : Fin Γ.cliqueNumber) :
    (K ∩ ((Γ.verts.erase s).filter (fun x => c x = t))).Nonempty := by
  classical
  have hinj : Set.InjOn c (K : Set V) := by
    intro x hx y hy hxy
    by_contra hne
    have hxK : x ∈ K := hx
    have hyK : y ∈ K := hy
    have hxne : x ≠ s := fun h => hsK (h ▸ hxK)
    have hyne : y ≠ s := fun h => hsK (h ▸ hyK)
    have hxV : x ∈ Γ.verts := hK.1 hxK
    have hyV : y ∈ Γ.verts := hK.1 hyK
    obtain ⟨i, hi⟩ := hK.2 x hxK y hyK hne
    have hsub : Γ.edge i ⊆ Γ.verts.erase s := by
      rw [hi]
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_erase.mpr ⟨hxne, hxV⟩
      · rw [Finset.mem_singleton] at hz
        subst hz
        exact Finset.mem_erase.mpr ⟨hyne, hyV⟩
    have htrace : Γ.trace (Γ.verts.erase s) i = Γ.edge i :=
      Finset.inter_eq_left.mpr hsub
    have hmem : i ∈ Γ.inducedIndices (Γ.verts.erase s) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
      · rw [htrace]
        exact hΓ.2.1 i
      · right
        rw [htrace]
        exact le_of_eq (hΓ.card_eq_two i).symm
    have hcard1 : 1 < ((Γ.induced (Γ.verts.erase s) (Finset.erase_subset s Γ.verts)).edge
        ⟨i, hmem⟩).card := by
      change 1 < (Γ.trace (Γ.verts.erase s) i).card
      rw [htrace, hΓ.card_eq_two i]
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := hc ⟨i, hmem⟩ hcard1
    have huE : u ∈ Γ.edge i := by
      have hu' : u ∈ Γ.trace (Γ.verts.erase s) i := hu
      rwa [htrace] at hu'
    have hvE : v ∈ Γ.edge i := by
      have hv' : v ∈ Γ.trace (Γ.verts.erase s) i := hv
      rwa [htrace] at hv'
    rw [hi] at huE hvE
    rcases Finset.mem_insert.mp huE with hux | hu2
    · rw [hux] at huv
      rcases Finset.mem_insert.mp hvE with hvx | hv2
      · rw [hvx] at huv
        exact huv rfl
      · rw [Finset.mem_singleton] at hv2
        rw [hv2] at huv
        exact huv hxy
    · rw [Finset.mem_singleton] at hu2
      rw [hu2] at huv
      rcases Finset.mem_insert.mp hvE with hvx | hv2
      · rw [hvx] at huv
        exact huv hxy.symm
      · rw [Finset.mem_singleton] at hv2
        rw [hv2] at huv
        exact huv rfl
  let img : Finset (Fin Γ.cliqueNumber) := K.image c
  have himgcard : img.card = K.card := Finset.card_image_of_injOn hinj
  have himg : img = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [himgcard, hKcard, Fintype.card_fin]
  have htmem : t ∈ img := by
    rw [himg]
    exact Finset.mem_univ t
  obtain ⟨x, hxK, hxcol⟩ := Finset.mem_image.mp htmem
  have hxV : x ∈ Γ.verts := hK.1 hxK
  have hxne : x ≠ s := fun h => hsK (h ▸ hxK)
  refine ⟨x, Finset.mem_inter.mpr ⟨hxK, ?_⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxne, hxV⟩, hxcol⟩

/-- A maximum clique containing `s` is disjoint from exactly one colour class
of an `ω`-colouring of `Γ - s`. -/
private lemma pg_clique_colorClass_exists_unique_empty {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hΓ : Γ.IsGraph) {s : V} (_hs : s ∈ Γ.verts)
    {c : V → Fin Γ.cliqueNumber}
    (hc : (Γ.induced (Γ.verts.erase s) (Finset.erase_subset s Γ.verts)).IsKColoring c)
    {K : Finset V} (hK : Γ.IsClique K) (hKcard : K.card = Γ.cliqueNumber)
    (hsK : s ∈ K) :
    ∃! t : Fin Γ.cliqueNumber,
      K ∩ ((Γ.verts.erase s).filter (fun x => c x = t)) = ∅ := by
  classical
  have hKpos : 1 ≤ Γ.cliqueNumber := by
    rw [← hKcard]
    exact Finset.card_pos.mpr ⟨s, hsK⟩
  let K' : Finset V := K.erase s
  have hK'card : K'.card = Γ.cliqueNumber - 1 := by
    show (K.erase s).card = Γ.cliqueNumber - 1
    rw [Finset.card_erase_of_mem hsK, hKcard]
  have hinj : Set.InjOn c (K' : Set V) := by
    intro x hx y hy hxy
    by_contra hne
    have hxK' : x ∈ K' := hx
    have hyK' : y ∈ K' := hy
    have hxK : x ∈ K := Finset.mem_of_mem_erase hxK'
    have hyK : y ∈ K := Finset.mem_of_mem_erase hyK'
    have hxne : x ≠ s := (Finset.mem_erase.mp hxK').1
    have hyne : y ≠ s := (Finset.mem_erase.mp hyK').1
    have hxV : x ∈ Γ.verts := hK.1 hxK
    have hyV : y ∈ Γ.verts := hK.1 hyK
    obtain ⟨i, hi⟩ := hK.2 x hxK y hyK hne
    have hsub : Γ.edge i ⊆ Γ.verts.erase s := by
      rw [hi]
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_erase.mpr ⟨hxne, hxV⟩
      · rw [Finset.mem_singleton] at hz
        subst hz
        exact Finset.mem_erase.mpr ⟨hyne, hyV⟩
    have htrace : Γ.trace (Γ.verts.erase s) i = Γ.edge i :=
      Finset.inter_eq_left.mpr hsub
    have hmem : i ∈ Γ.inducedIndices (Γ.verts.erase s) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
      · rw [htrace]
        exact hΓ.2.1 i
      · right
        rw [htrace]
        exact le_of_eq (hΓ.card_eq_two i).symm
    have hcard1 : 1 < ((Γ.induced (Γ.verts.erase s) (Finset.erase_subset s Γ.verts)).edge
        ⟨i, hmem⟩).card := by
      change 1 < (Γ.trace (Γ.verts.erase s) i).card
      rw [htrace, hΓ.card_eq_two i]
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := hc ⟨i, hmem⟩ hcard1
    have huE : u ∈ Γ.edge i := by
      have hu' : u ∈ Γ.trace (Γ.verts.erase s) i := hu
      rwa [htrace] at hu'
    have hvE : v ∈ Γ.edge i := by
      have hv' : v ∈ Γ.trace (Γ.verts.erase s) i := hv
      rwa [htrace] at hv'
    rw [hi] at huE hvE
    rcases Finset.mem_insert.mp huE with hux | hu2
    · rw [hux] at huv
      rcases Finset.mem_insert.mp hvE with hvx | hv2
      · rw [hvx] at huv
        exact huv rfl
      · rw [Finset.mem_singleton] at hv2
        rw [hv2] at huv
        exact huv hxy
    · rw [Finset.mem_singleton] at hu2
      rw [hu2] at huv
      rcases Finset.mem_insert.mp hvE with hvx | hv2
      · rw [hvx] at huv
        exact huv hxy.symm
      · rw [Finset.mem_singleton] at hv2
        rw [hv2] at huv
        exact huv rfl
  let img : Finset (Fin Γ.cliqueNumber) := K'.image c
  have himgcard : img.card = K'.card := Finset.card_image_of_injOn hinj
  have himgcard' : img.card = Γ.cliqueNumber - 1 := by
    rw [himgcard, hK'card]
  let comp : Finset (Fin Γ.cliqueNumber) := Finset.univ \ img
  have hcompcard : comp.card = 1 := by
    have hsub : img ⊆ Finset.univ := Finset.subset_univ img
    have h := Finset.card_sdiff_of_subset hsub
    have huniv : (Finset.univ : Finset (Fin Γ.cliqueNumber)).card = Γ.cliqueNumber := by
      simp
    rw [show comp.card = (Finset.univ \ img).card from rfl, h, huniv, himgcard']
    omega
  obtain ⟨t0, ht0⟩ := Finset.card_eq_one.mp hcompcard
  have ht0mem : t0 ∈ comp := by rw [ht0]; exact Finset.mem_singleton_self t0
  have ht0notimg : t0 ∉ img := (Finset.mem_sdiff.mp ht0mem).2
  have hP0 : K ∩ ((Γ.verts.erase s).filter (fun x => c x = t0)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hxK, hxC⟩ := Finset.mem_inter.mp hx
    have hxne : x ≠ s := (Finset.mem_erase.mp (Finset.mem_filter.mp hxC).1).1
    have hxV : x ∈ Γ.verts := (Finset.mem_erase.mp (Finset.mem_filter.mp hxC).1).2
    have hxK' : x ∈ K' := Finset.mem_erase.mpr ⟨hxne, hxK⟩
    have hxcol : c x = t0 := (Finset.mem_filter.mp hxC).2
    have : t0 ∈ img := Finset.mem_image.mpr ⟨x, hxK', hxcol⟩
    exact ht0notimg this
  refine ⟨t0, hP0, ?_⟩
  intro t htKempty
  by_contra htne
  have htnotcomp : t ∉ comp := by
    intro htc
    have htmem : t ∈ ({t0} : Finset (Fin Γ.cliqueNumber)) := by
      rw [← ht0]; exact htc
    exact htne (Finset.mem_singleton.mp htmem)
  have htimg : t ∈ img := by
    by_contra htn
    have : t ∈ comp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htn⟩
    exact htnotcomp this
  obtain ⟨x, hxK', hxcol⟩ := Finset.mem_image.mp htimg
  have hxK : x ∈ K := Finset.mem_of_mem_erase hxK'
  have hxne : x ≠ s := (Finset.mem_erase.mp hxK').1
  have hxV : x ∈ Γ.verts := hK.1 hxK
  have hxmem : x ∈ K ∩ ((Γ.verts.erase s).filter (fun x => c x = t)) :=
    Finset.mem_inter.mpr ⟨hxK,
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxne, hxV⟩, hxcol⟩⟩
  rw [htKempty] at hxmem
  exact Finset.notMem_empty x hxmem


/-- Sum of the product of two `0/1` indicators over a vertex subtype equals
the cardinality of the intersection. -/
private lemma pg_sum_indicator_inter_subtype {W : Type u} [DecidableEq W]
    (V : Finset W) (S T : Finset W) (hS : S ⊆ V) (_hT : T ⊆ V) :
    (∑ x : ↥V,
      (if x.val ∈ S then (1 : ℚ) else 0) * (if x.val ∈ T then (1 : ℚ) else 0))
      = ((S ∩ T).card : ℚ) := by
  classical
  have hterm : ∀ x : ↥V,
      (if x.val ∈ S then (1 : ℚ) else 0) * (if x.val ∈ T then (1 : ℚ) else 0)
        = if x.val ∈ S ∩ T then (1 : ℚ) else 0 := by
    intro x
    by_cases hxS : x.val ∈ S <;> by_cases hxT : x.val ∈ T <;>
      simp [hxS, hxT, Finset.mem_inter]
  simp_rw [hterm]
  have hsum : (∑ x : ↥V, if x.val ∈ S ∩ T then (1 : ℚ) else 0)
      = ((Finset.univ.filter (fun x : ↥V => x.val ∈ S ∩ T)).card : ℚ) := by
    simp
  rw [hsum]
  congr 1
  have himg : (Finset.univ.filter (fun x : ↥V => x.val ∈ S ∩ T)).image Subtype.val
      = S ∩ T := by
    ext v
    constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hx).2
    · intro hv
      have hvV : v ∈ V := hS (Finset.mem_inter.mp hv).1
      have hxfilter : (⟨v, hvV⟩ : ↥V) ∈
          Finset.univ.filter (fun x : ↥V => x.val ∈ S ∩ T) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      exact Finset.mem_image.mpr ⟨⟨v, hvV⟩, hxfilter, rfl⟩
  conv_rhs => rw [← himg]
  exact (Finset.card_image_of_injective _ Subtype.val_injective).symm

/-- Linear-algebraic core of Gasparian's proof: if `m` characteristic vectors
of `m` sets `S i` and `m` characteristic vectors of sets `Q j` satisfy
`|S i ∩ Q j| = 1 - δ_{ij}`, then `m ≤ |V|` (for `m ≥ 2`). -/
private lemma pg_card_le_of_indicator_intersections {W : Type u} {Idx : Type*}
    [DecidableEq W] [Fintype Idx] [DecidableEq Idx]
    (V : Finset W) (S Q : Idx → Finset W)
    (hSsub : ∀ i, S i ⊆ V) (hQsub : ∀ i, Q i ⊆ V)
    (hinter : ∀ i j, (S i ∩ Q j).card = if i = j then 0 else 1)
    (hm : 2 ≤ Fintype.card Idx) :
    Fintype.card Idx ≤ V.card := by
  classical
  let U := ↥V
  let row : Idx → (U → ℚ) := fun i x => if x.val ∈ S i then (1 : ℚ) else 0
  have hLI : LinearIndependent ℚ row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have happly : ∀ x : U, ∑ i : Idx, g i * (if x.val ∈ S i then (1 : ℚ) else 0) = 0 := by
      intro x
      have h := congrFun hg x
      simpa [row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    have hsumij : ∀ i j : Idx,
        (∑ x : U,
          (if x.val ∈ S i then (1 : ℚ) else 0) * (if x.val ∈ Q j then (1 : ℚ) else 0))
          = if i = j then (0 : ℚ) else 1 := by
      intro i j
      rw [pg_sum_indicator_inter_subtype V (S i) (Q j) (hSsub i) (hQsub j), hinter i j]
      split_ifs <;> norm_num
    have hgj : ∀ j : Idx, g j = ∑ i : Idx, g i := by
      intro j
      have hzero : (∑ x : U,
          (∑ i : Idx, g i * (if x.val ∈ S i then (1 : ℚ) else 0)) *
            (if x.val ∈ Q j then (1 : ℚ) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        rw [happly x, zero_mul]
      have hcalc : (∑ x : U,
          (∑ i : Idx, g i * (if x.val ∈ S i then (1 : ℚ) else 0)) *
            (if x.val ∈ Q j then (1 : ℚ) else 0))
          = (∑ i : Idx, g i) - g j := by
        calc
          _ = ∑ x : U, ∑ i : Idx,
                (g i * (if x.val ∈ S i then (1 : ℚ) else 0)) *
                  (if x.val ∈ Q j then (1 : ℚ) else 0) := by
                apply Finset.sum_congr rfl
                intro x _
                rw [Finset.sum_mul]
          _ = ∑ i : Idx, ∑ x : U,
                (g i * (if x.val ∈ S i then (1 : ℚ) else 0)) *
                  (if x.val ∈ Q j then (1 : ℚ) else 0) := Finset.sum_comm
          _ = ∑ i : Idx, g i *
                (∑ x : U,
                  (if x.val ∈ S i then (1 : ℚ) else 0) *
                    (if x.val ∈ Q j then (1 : ℚ) else 0)) := by
                apply Finset.sum_congr rfl
                intro i _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro x _
                ring
          _ = ∑ i : Idx, g i * (if i = j then (0 : ℚ) else 1) := by
                apply Finset.sum_congr rfl
                intro i _
                rw [hsumij i j]
          _ = (∑ i : Idx, g i) - g j := by
                have hstep : (∑ i : Idx, g i * (if i = j then (0 : ℚ) else 1))
                    = ∑ i : Idx, (g i - if i = j then g i else 0) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  split_ifs with hij <;> simp [hij]
                rw [hstep, Finset.sum_sub_distrib]
                congr 1
                simp [Finset.sum_ite_eq']
      rw [hcalc] at hzero
      linarith
    let C : ℚ := ∑ i : Idx, g i
    have hC : C = (Fintype.card Idx : ℚ) * C := by
      calc
        C = ∑ j : Idx, g j := rfl
        _ = ∑ j : Idx, C := by
              apply Finset.sum_congr rfl
              intro j _
              exact hgj j
        _ = (Fintype.card Idx : ℚ) * C := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmQ : (2 : ℚ) ≤ Fintype.card Idx := by exact_mod_cast hm
    have hm1 : ((Fintype.card Idx : ℚ) - 1) ≠ 0 := by linarith
    have hzeroC : ((Fintype.card Idx : ℚ) - 1) * C = 0 := by linarith
    have hC0 : C = 0 := (mul_eq_zero.mp hzeroC).resolve_left hm1
    have hC0' : (∑ i : Idx, g i) = 0 := by simpa [C] using hC0
    intro j
    rw [hgj j, hC0']
  have hfin := hLI.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hfin
  simpa [U] using hfin


/-- Gasparian's minimal-counterexample bound: a minimal imperfect graph (a
non-perfect graph all of whose proper induced subgraphs are perfect) has at
least `αω + 1` vertices. -/
private lemma pg_min_imperfect_card_ge {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hG : Γ.IsGraph)
    (hnot : ¬ Γ.IsPerfectGraph)
    (hproper : ∀ (V' : Finset V) (hV' : V' ⊆ Γ.verts), V' ≠ Γ.verts →
      (Γ.induced V' hV').IsPerfectGraph) :
    Γ.stabilityNumber * Γ.cliqueNumber + 1 ≤ Γ.verts.card := by
  classical
  -- `Γ` is imperfect, so `χ(Γ) > ω(Γ)`.
  have hchi_ne : Γ.chromaticNumber ≠ Γ.cliqueNumber := by
    intro heq
    apply hnot
    intro V' hV'
    by_cases hVeq : V' = Γ.verts
    · subst hVeq
      simpa [chromaticNumber_induced_verts, cliqueNumber_induced_verts] using heq
    · have hperf := hproper V' hV' hVeq
      have hfull := hperf (Γ.induced V' hV').verts Finset.Subset.rfl
      rwa [chromaticNumber_induced_verts (Γ.induced V' hV'),
           cliqueNumber_induced_verts (Γ.induced V' hV')] at hfull
  have hchi_gt : Γ.cliqueNumber < Γ.chromaticNumber :=
    lt_of_le_of_ne (cliqueNumber_le_chromaticNumber Γ) (Ne.symm hchi_ne)
  -- At least two vertices (graphs on `< 2` vertices are bipartite, hence perfect).
  have hn2 : 2 ≤ Γ.verts.card := by
    by_contra hle
    have hlt : Γ.verts.card < 2 := not_le.mp hle
    have hbip : Γ.IsBipartite := by
      refine ⟨Γ.verts, ∅, by simp, by simp, ?_⟩
      intro i x hx y hy hxy
      have hcard2 := hG.card_eq_two i
      have hle' := Finset.card_le_card (Γ.edge_subset_verts i)
      omega
    have hperf := hG.isPerfectGraph_of_isBipartite hbip
    have hfull := hperf Γ.verts Finset.Subset.rfl
    rw [chromaticNumber_induced_verts, cliqueNumber_induced_verts] at hfull
    omega
  have hnpos : 0 < Γ.verts.card := by omega
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hnpos
  -- `ω, α ≥ 1` via singletons.
  have hωpos : 1 ≤ Γ.cliqueNumber := by
    have hcl : Γ.IsClique ({v0} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rw [Finset.mem_singleton] at hz
        subst z
        exact hv0
      · intro x hx y hy hxy
        rw [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy
    unfold cliqueNumber
    have hle := Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hcl.1, hcl⟩)
    rwa [Finset.card_singleton] at hle
  have hαpos : 1 ≤ Γ.stabilityNumber := by
    have hst : Γ.IsStableSet ({v0} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rw [Finset.mem_singleton] at hz
        subst z
        exact hv0
      · intro i hi
        have hcardle : (Γ.edge i).card ≤ 1 := by
          have := Finset.card_le_card hi
          rwa [Finset.card_singleton] at this
        have hcard2 := hG.card_eq_two i
        omega
    unfold stabilityNumber
    have hle := Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hst.1, hst⟩)
    rwa [Finset.card_singleton] at hle
  -- No stable set is the whole vertex set.
  have hstable_ne_univ : ∀ S : Finset V, Γ.IsStableSet S → S ≠ Γ.verts := by
    intro S hSst hSeq
    have hbip : Γ.IsBipartite := by
      refine ⟨Γ.verts, ∅, by simp, by simp, ?_⟩
      intro i x hx y hy hxy
      have hsub : Γ.edge i ⊆ S := by rw [hSeq]; exact Γ.edge_subset_verts i
      exact (hSst.2 i hsub).elim
    have hperf := hG.isPerfectGraph_of_isBipartite hbip
    have hfull := hperf Γ.verts Finset.Subset.rfl
    rw [chromaticNumber_induced_verts, cliqueNumber_induced_verts] at hfull
    omega
  -- Deleting a vertex gives a graph with `χ = ω`.
  have hchi_erase : ∀ (s : V), s ∈ Γ.verts →
      (Γ.induced (Γ.verts.erase s) (Finset.erase_subset s Γ.verts)).chromaticNumber
        = Γ.cliqueNumber := by
    intro s hs
    set Hs := Γ.induced (Γ.verts.erase s) (Finset.erase_subset s Γ.verts) with hHsdef
    have hproperS : Γ.verts.erase s ≠ Γ.verts := by
      intro h
      have hmem : s ∈ Γ.verts.erase s := by rw [h]; exact hs
      exact (Finset.mem_erase.mp hmem).1 rfl
    have hperf := hproper _ (Finset.erase_subset s Γ.verts) hproperS
    have hchi_eq : Hs.chromaticNumber = Hs.cliqueNumber := by
      have hfull := hperf Hs.verts Finset.Subset.rfl
      rwa [chromaticNumber_induced_verts Hs, cliqueNumber_induced_verts Hs] at hfull
    have hle : Hs.chromaticNumber ≤ Γ.cliqueNumber := by
      rw [hchi_eq]
      exact pg_cliqueNumber_induced_le hG (Γ.verts.erase s) (Finset.erase_subset s Γ.verts)
    apply le_antisymm hle
    by_contra hnotle
    have hlt : Hs.chromaticNumber < Γ.cliqueNumber := not_le.mp hnotle
    have hHne : Hs.verts.Nonempty := by
      have hcard : Hs.verts.card = Γ.verts.card - 1 := by
        change (Γ.verts.erase s).card = Γ.verts.card - 1
        rw [Finset.card_erase_of_mem hs]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := chromaticNumber_spec Hs hHne
    have hcol : Hs.HasKColoring Hs.chromaticNumber := ⟨c, hc⟩
    have hext := pg_hasKColoring_of_erase_hasKColoring hG hs hcol hlt
    have hle' : Γ.chromaticNumber ≤ Γ.cliqueNumber := chromaticNumber_min Γ hext
    omega
  -- Deleting a nonempty stable set `S` gives a graph with `ω = ω(Γ)`.
  have hclique_sdiff : ∀ (S : Finset V), S ≠ ∅ → Γ.IsStableSet S →
      (Γ.induced (Γ.verts \ S) Finset.sdiff_subset).cliqueNumber = Γ.cliqueNumber := by
    intro S hS0 hSst
    set HS := Γ.induced (Γ.verts \ S) Finset.sdiff_subset with hHSdef
    have hproperS : Γ.verts \ S ≠ Γ.verts := by
      obtain ⟨s, hsS⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
      intro hEq
      have hsV : s ∈ Γ.verts := hSst.1 hsS
      have hsdiff : s ∈ Γ.verts \ S := by rw [hEq]; exact hsV
      exact (Finset.mem_sdiff.mp hsdiff).2 hsS
    have hperf := hproper _ Finset.sdiff_subset hproperS
    have hchi_eq : HS.chromaticNumber = HS.cliqueNumber := by
      have hfull := hperf HS.verts Finset.Subset.rfl
      rwa [chromaticNumber_induced_verts HS, cliqueNumber_induced_verts HS] at hfull
    have hle : HS.cliqueNumber ≤ Γ.cliqueNumber :=
      pg_cliqueNumber_induced_le hG (Γ.verts \ S) Finset.sdiff_subset
    apply le_antisymm hle
    by_contra hnotle
    have hlt : HS.cliqueNumber < Γ.cliqueNumber := not_le.mp hnotle
    have hHne : HS.verts.Nonempty := by
      by_contra hne
      have he : Γ.verts \ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      apply hstable_ne_univ S hSst
      ext x
      constructor
      · intro hx
        exact hSst.1 hx
      · intro hxV
        by_contra hxS
        have hmem : x ∈ Γ.verts \ S := Finset.mem_sdiff.mpr ⟨hxV, hxS⟩
        rw [he] at hmem
        exact Finset.notMem_empty x hmem
    have hchi_lt : HS.chromaticNumber < Γ.cliqueNumber := by
      rw [hchi_eq]; exact hlt
    obtain ⟨c, hc⟩ := chromaticNumber_spec HS hHne
    have hcol : HS.HasKColoring HS.chromaticNumber := ⟨c, hc⟩
    have hext := pg_hasKColoring_of_sdiff_hasKColoring hG hSst hcol hchi_lt
    have hle' : Γ.chromaticNumber ≤ Γ.cliqueNumber := chromaticNumber_min Γ hext
    omega
  -- A maximum stable set `S₀` of size `α`.
  obtain ⟨S0, hS0st, hS0card⟩ := exists_stable_card_eq (fun i => hG.2.1 i)
  -- Colourings of `Γ - s` for `s ∈ S₀`.
  have hcol_exists : ∀ s : ↥S0,
      ∃ c : V → Fin Γ.cliqueNumber,
        (Γ.induced (Γ.verts.erase s.val) (Finset.erase_subset s.val Γ.verts)).IsKColoring c := by
    intro s
    have hsV : s.val ∈ Γ.verts := hS0st.1 s.property
    set Hs := Γ.induced (Γ.verts.erase s.val) (Finset.erase_subset s.val Γ.verts) with hHsdef
    have hHne : Hs.verts.Nonempty := by
      have hcard : Hs.verts.card = Γ.verts.card - 1 := by
        change (Γ.verts.erase s.val).card = Γ.verts.card - 1
        rw [Finset.card_erase_of_mem hsV]
      exact Finset.card_pos.mp (by omega)
    have hspec := chromaticNumber_spec Hs hHne
    rw [show Hs.chromaticNumber = Γ.cliqueNumber from hchi_erase s.val hsV] at hspec
    exact hspec
  let col : ↥S0 → V → Fin Γ.cliqueNumber := fun s => Classical.choose (hcol_exists s)
  have hcol_spec : ∀ s : ↥S0,
      (Γ.induced (Γ.verts.erase s.val) (Finset.erase_subset s.val Γ.verts)).IsKColoring (col s) :=
    fun s => Classical.choose_spec (hcol_exists s)
  -- Index set: `S₀` plus one colour class per `(s ∈ S₀, colour t)`.
  let Idx := Option (↥S0 × Fin Γ.cliqueNumber)
  let Sfun : Idx → Finset V := fun idx =>
    match idx with
    | none => S0
    | some st =>
        (Γ.verts.erase st.1.val).filter (fun x => col st.1 x = st.2)
  have hSfun_stable : ∀ i : Idx, Γ.IsStableSet (Sfun i) := by
    intro i
    cases i with
    | none => exact hS0st
    | some st => exact pg_colorClass_stable hG (hcol_spec st.1) st.2
  have hSfun_sub : ∀ i : Idx, Sfun i ⊆ Γ.verts := fun i => (hSfun_stable i).1
  -- A maximum clique `Qᵢ` disjoint from each `Sᵢ`.
  have hQ_exists : ∀ i : Idx,
      ∃ Q : Finset V, Γ.IsClique Q ∧ Q.card = Γ.cliqueNumber ∧ Disjoint Q (Sfun i) := by
    intro i
    by_cases hempty : Sfun i = ∅
    · obtain ⟨C, hCcl, hCcard⟩ := pg_exists_clique_card_eq Γ
      refine ⟨C, hCcl, hCcard, ?_⟩
      rw [hempty]
      exact Finset.disjoint_empty_right C
    · have hcl := hclique_sdiff (Sfun i) hempty (hSfun_stable i)
      set HSi := Γ.induced (Γ.verts \ Sfun i) Finset.sdiff_subset with hHSidef
      obtain ⟨C, hCcl, hCcard⟩ := pg_exists_clique_card_eq HSi
      have hCclG : Γ.IsClique C :=
        ((pg_isClique_induced_iff hG (Γ.verts \ Sfun i) Finset.sdiff_subset C).mp hCcl).2
      have hCcard' : C.card = Γ.cliqueNumber := by
        rw [hCcard]; exact hcl
      have hCsub : C ⊆ Γ.verts \ Sfun i := hCcl.1
      have hdisj : Disjoint C (Sfun i) :=
        Finset.disjoint_left.mpr (fun x hxC hxS =>
          (Finset.mem_sdiff.mp (hCsub hxC)).2 hxS)
      exact ⟨C, hCclG, hCcard', hdisj⟩
  let Qfun : Idx → Finset V := fun i => Classical.choose (hQ_exists i)
  have hQ_spec : ∀ i : Idx,
      Γ.IsClique (Qfun i) ∧ (Qfun i).card = Γ.cliqueNumber ∧ Disjoint (Qfun i) (Sfun i) :=
    fun i => Classical.choose_spec (hQ_exists i)
  have hQfun_sub : ∀ i : Idx, Qfun i ⊆ Γ.verts := fun i => (hQ_spec i).1.1
  have hdisj_empty : ∀ {A B : Finset V}, Disjoint A B → A ∩ B = ∅ := by
    intro A B hAB
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
    exact (Finset.disjoint_left.mp hAB) hxA hxB
  -- Every `Q (some (sj,tj))` contains `sj`.
  have hQ_contains_s : ∀ (sj : ↥S0) (tj : Fin Γ.cliqueNumber),
      sj.val ∈ Qfun (some (sj, tj)) := by
    intro sj tj
    by_contra hnot
    have hspec := hQ_spec (some (sj, tj))
    have hsV : sj.val ∈ Γ.verts := hS0st.1 sj.property
    have hhit := pg_clique_hits_colorClass_of_not_mem hG hsV (hcol_spec sj)
      hspec.1 hspec.2.1 hnot tj
    have hne : (Qfun (some (sj, tj)) ∩ Sfun (some (sj, tj))).Nonempty := by
      simpa [Sfun] using hhit
    exact hne.ne_empty (hdisj_empty hspec.2.2)
  -- `Sᵢ ∩ Qⱼ = ∅` iff `i = j`.
  have h_unique_disjoint : ∀ i j : Idx, Sfun i ∩ Qfun j = ∅ → i = j := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some sj =>
        have hmem : sj.1.val ∈ Sfun none ∩ Qfun (some sj) :=
          Finset.mem_inter.mpr ⟨sj.1.property, hQ_contains_s sj.1 sj.2⟩
        rw [hij] at hmem
        exact absurd hmem (Finset.notMem_empty _)
    | some si =>
      cases j with
      | none =>
        have hnotQ : si.1.val ∉ Qfun none := by
          intro hQ
          have hspec := hQ_spec none
          exact (Finset.disjoint_left.mp hspec.2.2) hQ si.1.property
        have hhit := pg_clique_hits_colorClass_of_not_mem hG (hS0st.1 si.1.property)
          (hcol_spec si.1) (hQ_spec none).1 (hQ_spec none).2.1 hnotQ si.2
        have hne : (Qfun none ∩ Sfun (some si)).Nonempty := by
          simpa [Sfun] using hhit
        have hempty : Qfun none ∩ Sfun (some si) = ∅ := by
          rw [Finset.inter_comm]
          exact hij
        exfalso
        exact hne.ne_empty hempty
      | some sj =>
        have hmem_sjQ := hQ_contains_s sj.1 sj.2
        have hsi_eq : si.1 = sj.1 := by
          by_contra hne
          have hvalne : si.1.val ≠ sj.1.val := fun h => hne (Subtype.ext h)
          have hnotQ : si.1.val ∉ Qfun (some sj) := by
            intro hQ
            have hcardle := pg_clique_inter_stable_card_le_one hG
              (hQ_spec (some sj)).1 hS0st
            have hmem1 : si.1.val ∈ Qfun (some sj) ∩ S0 :=
              Finset.mem_inter.mpr ⟨hQ, si.1.property⟩
            have hmem2 : sj.1.val ∈ Qfun (some sj) ∩ S0 :=
              Finset.mem_inter.mpr ⟨hmem_sjQ, sj.1.property⟩
            have heq := Finset.card_le_one.mp hcardle si.1.val hmem1 sj.1.val hmem2
            exact hvalne heq
          have hhit := pg_clique_hits_colorClass_of_not_mem hG (hS0st.1 si.1.property)
            (hcol_spec si.1) (hQ_spec (some sj)).1 (hQ_spec (some sj)).2.1 hnotQ si.2
          have hne' : (Qfun (some sj) ∩ Sfun (some si)).Nonempty := by
            simpa [Sfun] using hhit
          have hempty : Qfun (some sj) ∩ Sfun (some si) = ∅ := by
            rw [Finset.inter_comm]
            exact hij
          exact hne'.ne_empty hempty
        have huniq := pg_clique_colorClass_exists_unique_empty hG
          (hS0st.1 sj.1.property) (hcol_spec sj.1)
          (hQ_spec (some sj)).1 (hQ_spec (some sj)).2.1 hmem_sjQ
        obtain ⟨t0, -, huniq_t⟩ := huniq
        have hQdisj_i : Qfun (some sj) ∩ Sfun (some si) = ∅ := by
          rw [Finset.inter_comm]
          exact hij
        have hQdisj_j : Qfun (some sj) ∩ Sfun (some sj) = ∅ :=
          hdisj_empty (hQ_spec (some sj)).2.2
        have hcolor_eq : Sfun (some si) =
            (Γ.verts.erase sj.1.val).filter (fun x => col sj.1 x = si.2) := by
          have : Sfun (some si) =
              (Γ.verts.erase si.1.val).filter (fun x => col si.1 x = si.2) := rfl
          rw [this, hsi_eq]
        have hQdisj_i' : Qfun (some sj) ∩
            ((Γ.verts.erase sj.1.val).filter (fun x => col sj.1 x = si.2)) = ∅ := by
          rw [← hcolor_eq]; exact hQdisj_i
        have hQdisj_j' : Qfun (some sj) ∩
            ((Γ.verts.erase sj.1.val).filter (fun x => col sj.1 x = sj.2)) = ∅ := by
          simpa [Sfun] using hQdisj_j
        have hti : si.2 = t0 := huniq_t si.2 hQdisj_i'
        have htj : sj.2 = t0 := huniq_t sj.2 hQdisj_j'
        have hp : si = sj := Prod.ext hsi_eq (hti.trans htj.symm)
        rw [hp]
  -- Intersection cardinality `|Sᵢ ∩ Qⱼ| = 1 - δ_{ij}`.
  have h_inter_card : ∀ i j : Idx, (Sfun i ∩ Qfun j).card = if i = j then 0 else 1 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hempty : Sfun i ∩ Qfun i = ∅ := by
        rw [Finset.inter_comm]
        exact hdisj_empty (hQ_spec i).2.2
      rw [ite_eq_left rfl, hempty]
      simp
    · rw [ite_eq_right hij]
      have hne : (Sfun i ∩ Qfun j).Nonempty := by
        by_contra h
        have he := Finset.not_nonempty_iff_eq_empty.mp h
        exact hij (h_unique_disjoint i j he)
      have hle : (Sfun i ∩ Qfun j).card ≤ 1 := by
        have hle' : (Qfun j ∩ Sfun i).card ≤ 1 :=
          pg_clique_inter_stable_card_le_one hG (hQ_spec j).1 (hSfun_stable i)
        rw [Finset.inter_comm] at hle'
        exact hle'
      have hge : 1 ≤ (Sfun i ∩ Qfun j).card := Finset.card_pos.mpr hne
      omega
  -- Apply the rank/linear-independence bound.
  have hcardIdx : Fintype.card Idx = Γ.stabilityNumber * Γ.cliqueNumber + 1 := by
    change Fintype.card (Option (↥S0 × Fin Γ.cliqueNumber)) = _
    simp [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, hS0card]
  have hm : 2 ≤ Fintype.card Idx := by
    rw [hcardIdx]
    have hα0 : 0 < Γ.stabilityNumber := by omega
    have hω0 : 0 < Γ.cliqueNumber := by omega
    have hprod : 0 < Γ.stabilityNumber * Γ.cliqueNumber := Nat.mul_pos hα0 hω0
    omega
  have hlin := pg_card_le_of_indicator_intersections Γ.verts Sfun Qfun
    hSfun_sub hQfun_sub h_inter_card hm
  rw [hcardIdx] at hlin
  exact hlin


/-- Gasparian's hereditary characterization of perfect graphs: a graph is
perfect iff every induced subgraph `H` satisfies `|V(H)| ≤ α(H) ω(H)`. -/
private theorem pg_perfectGraph_iff_hereditary_of_isGraph :
    ∀ (n : ℕ) {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
      (Γ : MultiHypergraph V ι), Γ.verts.card = n → Γ.IsGraph →
      (Γ.IsPerfectGraph ↔
        ∀ (V' : Finset V) (hV' : V' ⊆ Γ.verts),
          V'.card ≤ (Γ.induced V' hV').stabilityNumber *
                      (Γ.induced V' hV').cliqueNumber) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V ι _ _ Γ hn hG
    classical
    constructor
    · -- perfect -> hereditary
      intro hperf V' hV'
      set H := Γ.induced V' hV' with hHdef
      have hHgraph : H.IsGraph := hG.induced_isGraph V' hV'
      have hχω : H.chromaticNumber = H.cliqueNumber := hperf V' hV'
      by_cases hVempty : V' = ∅
      · subst hVempty
        simp
      · have hVne : V'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hVempty
        have hHne : H.verts.Nonempty := by
          change V'.Nonempty
          exact hVne
        obtain ⟨c, hc⟩ := chromaticNumber_spec H hHne
        let C : Fin H.chromaticNumber → Finset V :=
          fun t => V'.filter (fun x => c x = t)
        have hCstable : ∀ t, H.IsStableSet (C t) := by
          intro t
          refine ⟨?_, ?_⟩
          · intro x hx
            exact (Finset.mem_filter.mp hx).1
          · intro i hi
            have h1 : 1 < (H.edge i).card := by
              rw [hHgraph.card_eq_two i]; norm_num
            obtain ⟨x, hx, y, hy, hxy⟩ := hc i h1
            have hxC : x ∈ C t := hi hx
            have hyC : y ∈ C t := hi hy
            have hxcol : c x = t := (Finset.mem_filter.mp hxC).2
            have hycol : c y = t := (Finset.mem_filter.mp hyC).2
            exact hxy (hxcol.trans hycol.symm)
        have hCcard_le : ∀ t, (C t).card ≤ H.stabilityNumber := by
          intro t
          unfold stabilityNumber
          exact Finset.le_sup (f := Finset.card)
            (Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (hCstable t).1, hCstable t⟩)
        have hpartition : (∑ t : Fin H.chromaticNumber, (C t).card) = V'.card := by
          calc
            (∑ t : Fin H.chromaticNumber, (C t).card)
                = ∑ t : Fin H.chromaticNumber,
                    ∑ x ∈ V', if c x = t then 1 else 0 := by
                  apply Finset.sum_congr rfl
                  intro t _
                  exact Finset.card_filter (fun x => c x = t) V'
            _ = ∑ x ∈ V', ∑ t : Fin H.chromaticNumber,
                    if c x = t then 1 else 0 := Finset.sum_comm
            _ = ∑ x ∈ V', 1 := by
                  apply Finset.sum_congr rfl
                  intro x hx
                  simp
            _ = V'.card := by simp
        have hbound : (∑ t : Fin H.chromaticNumber, (C t).card) ≤
            ∑ t : Fin H.chromaticNumber, H.stabilityNumber :=
          Finset.sum_le_sum (fun t _ => hCcard_le t)
        have hsumconst : (∑ t : Fin H.chromaticNumber, H.stabilityNumber)
            = H.chromaticNumber * H.stabilityNumber := by
          simp [Finset.sum_const]
        have hle : V'.card ≤ H.chromaticNumber * H.stabilityNumber := by
          rw [← hpartition]
          exact hbound.trans_eq hsumconst
        rw [hχω, Nat.mul_comm] at hle
        exact hle
    · -- hereditary -> perfect
      intro hcond
      by_contra hnot
      have hproper : ∀ (V' : Finset V) (hV' : V' ⊆ Γ.verts), V' ≠ Γ.verts →
          (Γ.induced V' hV').IsPerfectGraph := by
        intro V' hV' hne
        have hcardlt : V'.card < n := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hV', hne⟩)
        have hG' : (Γ.induced V' hV').IsGraph := hG.induced_isGraph V' hV'
        have hcond' : ∀ (W : Finset V) (hW : W ⊆ (Γ.induced V' hV').verts),
            W.card ≤ ((Γ.induced V' hV').induced W hW).stabilityNumber *
                        ((Γ.induced V' hV').induced W hW).cliqueNumber := by
          intro W hW
          have hWΓ : W ⊆ Γ.verts := fun x hx => hV' (hW hx)
          have hsame := pg_induced_induced_sameEdges hG V' hV' W hW
          have hα : ((Γ.induced V' hV').induced W hW).stabilityNumber =
              (Γ.induced W hWΓ).stabilityNumber :=
            pg_SameEdges.stabilityNumber_eq hsame
          have hω : ((Γ.induced V' hV').induced W hW).cliqueNumber =
              (Γ.induced W hWΓ).cliqueNumber :=
            pg_SameEdges.cliqueNumber_eq hsame
          rw [hα, hω]
          exact hcond W hWΓ
        exact (ih V'.card hcardlt (Γ.induced V' hV') rfl hG').mpr hcond'
      have hge := pg_min_imperfect_card_ge hG hnot hproper
      have hle := hcond Γ.verts Finset.Subset.rfl
      rw [pg_stabilityNumber_induced_verts hG, cliqueNumber_induced_verts Γ] at hle
      omega


/-- `induced` stability number only depends on the vertex finset. -/
private lemma pg_stabilityNumber_induced_congr {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} {V₁ V₂ : Finset V} (h : V₁ = V₂)
    (h₁ : V₁ ⊆ Γ.verts) (h₂ : V₂ ⊆ Γ.verts) :
    (Γ.induced V₁ h₁).stabilityNumber = (Γ.induced V₂ h₂).stabilityNumber := by
  cases h
  rfl

/-- `induced` clique number only depends on the vertex finset. -/
private lemma pg_cliqueNumber_induced_congr {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} {V₁ V₂ : Finset V} (h : V₁ = V₂)
    (h₁ : V₁ ⊆ Γ.verts) (h₂ : V₂ ⊆ Γ.verts) :
    (Γ.induced V₁ h₁).cliqueNumber = (Γ.induced V₂ h₂).cliqueNumber := by
  cases h
  rfl

/-- Sups of cardinalities of a family of subsets and of their images under an
injective map (for predicates matching along images). -/
private lemma pg_sup_card_eq_of_image_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (W : Finset α) (V' : Finset β)
    (hV' : V' = W.image f) (P : Finset α → Prop) [DecidablePred P]
    (Q : Finset β → Prop) [DecidablePred Q]
    (hiff : ∀ A ⊆ W, P A ↔ Q (A.image f)) :
    (W.powerset.filter P).sup Finset.card = (V'.powerset.filter Q).sup Finset.card := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro A hA
    obtain ⟨hAsub, hPA⟩ := Finset.mem_filter.mp hA
    have hAsubW : A ⊆ W := Finset.mem_powerset.mp hAsub
    have hQA : Q (A.image f) := (hiff A hAsubW).mp hPA
    have himgsub : A.image f ⊆ V' := by
      rw [hV']
      exact Finset.image_subset_image hAsubW
    have hle := Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr himgsub, hQA⟩)
    simpa [Finset.card_image_of_injective A hf] using hle
  · apply Finset.sup_le
    intro C hC
    obtain ⟨hCsub, hQC⟩ := Finset.mem_filter.mp hC
    have hCsubV' : C ⊆ V' := Finset.mem_powerset.mp hCsub
    let A : Finset α := W.filter (fun a => f a ∈ C)
    have hAW : A ⊆ W := Finset.filter_subset _ _
    have himgA : A.image f = C := by
      apply Finset.Subset.antisymm
      · intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp ha).2
      · intro y hy
        have hyV' : y ∈ W.image f := by
          have := hCsubV' hy
          rwa [hV'] at this
        obtain ⟨a, haW, rfl⟩ := Finset.mem_image.mp hyV'
        exact Finset.mem_image.mpr
          ⟨a, Finset.mem_filter.mpr ⟨haW, hy⟩, rfl⟩
    have hPA : P A := (hiff A hAW).mpr (by rw [himgA]; exact hQC)
    have hmemA : A ∈ W.powerset.filter P :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAW, hPA⟩
    have hle := Finset.le_sup (f := Finset.card) hmemA
    have hcardA : A.card = C.card := by
      rw [← himgA, Finset.card_image_of_injective A hf]
    omega

/-- The complement graph of a graph is a graph. -/
private lemma pg_complementGraph_isGraph {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (_hΓ : Γ.IsGraph) :
    Γ.complementGraph.IsGraph := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    change p.val.card ≤ 2
    rw [p.property.1]
  · intro p
    change p.val.Nonempty
    exact Finset.card_pos.mp (by rw [p.property.1]; norm_num)
  · intro p hp
    change p.val.card = 1 at hp
    rw [p.property.1] at hp
    norm_num at hp
  · intro p q hsub
    apply Subtype.ext
    exact Finset.eq_of_subset_of_card_le hsub
      (by rw [q.property.1, p.property.1])

/-- A pair-subset `p` of the vertex subtype is an edge index of the induced
complement graph on `W` iff `p ⊆ W`. -/
private lemma pg_complement_inducedIndices_mem {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (W : Finset ↥Γ.verts)
    (p : {p : Finset ↥Γ.verts // p.card = 2 ∧
      ∀ i, Γ.edge i ≠ p.image Subtype.val}) :
    p ∈ (Γ.complementGraph).inducedIndices W ↔ p.val ⊆ W := by
  classical
  constructor
  · intro hp
    have hprop := (Finset.mem_filter.mp hp).2
    have htrace_nonempty := hprop.1
    have htrace_eq : (Γ.complementGraph).trace W p = p.val ∩ W := rfl
    rcases hprop.2 with h1 | h2
    · change p.val.card = 1 at h1
      rw [p.property.1] at h1
      norm_num at h1
    · change 2 ≤ (p.val ∩ W).card at h2
      have hcardtr : (p.val ∩ W).card = 2 := by
        have hle : (p.val ∩ W).card ≤ p.val.card :=
          Finset.card_le_card Finset.inter_subset_left
        rw [p.property.1] at hle
        omega
      have heq : p.val ∩ W = p.val :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
          rw [hcardtr, p.property.1])
      intro x hx
      have hxinter : x ∈ p.val ∩ W := by rw [heq]; exact hx
      exact (Finset.mem_inter.mp hxinter).2
  · intro hsub
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_, ?_⟩
    · show ((Γ.complementGraph).trace W p).Nonempty
      have heq : (Γ.complementGraph).trace W p = p.val := by
        show p.val ∩ W = p.val
        exact Finset.inter_eq_left.mpr hsub
      rw [heq]
      exact Finset.card_pos.mp (by rw [p.property.1]; norm_num)
    · right
      show 2 ≤ ((Γ.complementGraph).trace W p).card
      have heq : (Γ.complementGraph).trace W p = p.val := by
        show p.val ∩ W = p.val
        exact Finset.inter_eq_left.mpr hsub
      rw [heq]
      exact le_of_eq p.property.1.symm


/-- `V' = W.image Subtype.val` with `W ⊆ W` in the complement graph. -/
private lemma pg_complement_stable_iff_clique {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hG : Γ.IsGraph)
    {W : Finset ↥Γ.verts} (hW : W ⊆ Γ.complementGraph.verts)
    {V' : Finset V} (hV' : V' ⊆ Γ.verts)
    (hV'eq : V' = W.image Subtype.val)
    {A : Finset ↥Γ.verts} (hA : A ⊆ W) :
    ((Γ.complementGraph).induced W hW).IsStableSet A ↔
      (Γ.induced V' hV').IsClique (A.image Subtype.val) := by
  classical
  constructor
  · intro hAst
    have hCsubV' : A.image Subtype.val ⊆ V' := by
      rw [hV'eq]
      exact Finset.image_subset_image hA
    have hcliqueG : Γ.IsClique (A.image Subtype.val) := by
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hx
        exact u.property
      · intro x hx y hy hxy
        obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hy
        have huv : u ≠ v := fun h => hxy (by rw [h])
        by_contra hno
        let pval : Finset ↥Γ.verts := {u, v}
        have hpcard : pval.card = 2 := Finset.card_pair huv
        have hpimg : pval.image Subtype.val = {u.val, v.val} := by
          simp [pval]
        have hpκ : ∀ i, Γ.edge i ≠ pval.image Subtype.val := by
          intro i hi
          apply hno
          refine ⟨i, ?_⟩
          rw [hi, hpimg]
        let p : {p : Finset ↥Γ.verts // p.card = 2 ∧
            ∀ i, Γ.edge i ≠ p.image Subtype.val} := ⟨pval, hpcard, hpκ⟩
        have hpW : p.val ⊆ W := by
          intro z hz
          have hz' : z ∈ ({u, v} : Finset ↥Γ.verts) := hz
          rcases Finset.mem_insert.mp hz' with hzu | hzv
          · rw [hzu]; exact hA huA
          · rw [Finset.mem_singleton] at hzv
            subst hzv
            exact hA hvA
        have hmem : p ∈ (Γ.complementGraph).inducedIndices W :=
          (pg_complement_inducedIndices_mem W p).mpr hpW
        have hnot := hAst.2 ⟨p, hmem⟩
        apply hnot
        intro z hz
        have hz' : z ∈ p.val ∩ W := hz
        have hzval : z ∈ ({u, v} : Finset ↥Γ.verts) := (Finset.mem_inter.mp hz').1
        rcases Finset.mem_insert.mp hzval with hzu | hzv
        · rw [hzu]; exact huA
        · rw [Finset.mem_singleton] at hzv
          subst hzv
          exact hvA
    exact (pg_isClique_induced_iff hG V' hV' (A.image Subtype.val)).mpr
      ⟨hCsubV', hcliqueG⟩
  · intro hCcl
    refine ⟨hA, ?_⟩
    intro j hj
    have hpsubW : j.val.val ⊆ W :=
      (pg_complement_inducedIndices_mem W j.val).mp j.property
    have hedge : ((Γ.complementGraph).induced W hW).edge j = j.val.val := by
      show j.val.val ∩ W = j.val.val
      exact Finset.inter_eq_left.mpr hpsubW
    have hpval_subA : j.val.val ⊆ A := by
      rw [← hedge]
      exact hj
    obtain ⟨u, v, huv, hpuv⟩ := Finset.card_eq_two.mp j.val.property.1
    have huA : u ∈ A := hpval_subA (by rw [hpuv]; exact Finset.mem_insert_self u {v})
    have hvA : v ∈ A := hpval_subA (by
      rw [hpuv]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have hfuC : u.val ∈ A.image Subtype.val := Finset.mem_image.mpr ⟨u, huA, rfl⟩
    have hfvC : v.val ∈ A.image Subtype.val := Finset.mem_image.mpr ⟨v, hvA, rfl⟩
    have hune : u.val ≠ v.val := fun h => huv (Subtype.ext h)
    have hclG := ((pg_isClique_induced_iff hG V' hV' (A.image Subtype.val)).mp hCcl).2
    obtain ⟨i, hi⟩ := hclG.2 u.val hfuC v.val hfvC hune
    have hpimg : j.val.val.image Subtype.val = {u.val, v.val} := by
      rw [hpuv]; simp
    exact j.val.property.2 i (by rw [hpimg, hi])

/-- Cliques of an induced complement graph are stable sets of the induced
graph. -/
private lemma pg_complement_clique_iff_stable {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hG : Γ.IsGraph)
    {W : Finset ↥Γ.verts} (hW : W ⊆ Γ.complementGraph.verts)
    {V' : Finset V} (hV' : V' ⊆ Γ.verts)
    (hV'eq : V' = W.image Subtype.val)
    {A : Finset ↥Γ.verts} (hA : A ⊆ W) :
    ((Γ.complementGraph).induced W hW).IsClique A ↔
      (Γ.induced V' hV').IsStableSet (A.image Subtype.val) := by
  classical
  constructor
  · intro hAcl
    have hCsubV' : A.image Subtype.val ⊆ V' := by
      rw [hV'eq]
      exact Finset.image_subset_image hAcl.1
    have hstableG : Γ.IsStableSet (A.image Subtype.val) := by
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hx
        exact u.property
      · intro i hi
        have hcard := hG.card_eq_two i
        obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hcard
        have hxC : x ∈ A.image Subtype.val := hi (by
          rw [heq]; exact Finset.mem_insert_self x {y})
        have hyC : y ∈ A.image Subtype.val := hi (by
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        obtain ⟨u, huA, hux⟩ := Finset.mem_image.mp hxC
        obtain ⟨v, hvA, hvy⟩ := Finset.mem_image.mp hyC
        have hune : u ≠ v := by
          intro h
          apply hxy
          rw [← hux, ← hvy, h]
        obtain ⟨j, hj⟩ := hAcl.2 u huA v hvA hune
        have hpW : j.val.val ⊆ W :=
          (pg_complement_inducedIndices_mem W j.val).mp j.property
        have hedge : ((Γ.complementGraph).induced W hW).edge j = j.val.val := by
          show j.val.val ∩ W = j.val.val
          exact Finset.inter_eq_left.mpr hpW
        have hpEq : j.val.val = {u, v} := by
          rw [← hedge, hj]
        have hpimg : j.val.val.image Subtype.val = {u.val, v.val} := by
          rw [hpEq]; simp
        exact j.val.property.2 i (by rw [hpimg, heq, ← hux, ← hvy])
    exact (pg_isStableSet_induced_iff hG V' hV' (A.image Subtype.val)).mpr
      ⟨hCsubV', hstableG⟩
  · intro hCst
    have hGst := ((pg_isStableSet_induced_iff hG V' hV' (A.image Subtype.val)).mp hCst).2
    refine ⟨hA, ?_⟩
    intro u huA v hvA huv
    let pval : Finset ↥Γ.verts := {u, v}
    have hpcard : pval.card = 2 := Finset.card_pair huv
    have hpimg : pval.image Subtype.val = {u.val, v.val} := by simp [pval]
    have hpκ : ∀ i, Γ.edge i ≠ pval.image Subtype.val := by
      intro i hi
      have hsubC : Γ.edge i ⊆ A.image Subtype.val := by
        rw [hi, hpimg]
        intro z hz
        rcases Finset.mem_insert.mp hz with hzu | hzv
        · rw [hzu]; exact Finset.mem_image.mpr ⟨u, huA, rfl⟩
        · rw [Finset.mem_singleton] at hzv
          rw [hzv]; exact Finset.mem_image.mpr ⟨v, hvA, rfl⟩
      exact hGst.2 i hsubC
    let p : {p : Finset ↥Γ.verts // p.card = 2 ∧
        ∀ i, Γ.edge i ≠ p.image Subtype.val} := ⟨pval, hpcard, hpκ⟩
    have hpW : p.val ⊆ W := by
      intro z hz
      have hz' : z ∈ ({u, v} : Finset ↥Γ.verts) := hz
      rcases Finset.mem_insert.mp hz' with hzu | hzv
      · rw [hzu]; exact hA huA
      · rw [Finset.mem_singleton] at hzv
        subst hzv
        exact hA hvA
    have hmem : p ∈ (Γ.complementGraph).inducedIndices W :=
      (pg_complement_inducedIndices_mem W p).mpr hpW
    refine ⟨⟨p, hmem⟩, ?_⟩
    show p.val ∩ W = {u, v}
    rw [Finset.inter_eq_left.mpr hpW]

/-- The vertex finset of `W ⊆ ↥Γ.verts` transported to `V`. -/
private def pg_imageVerts {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    (Γ : MultiHypergraph V ι) (W : Finset ↥Γ.verts) : Finset V :=
  W.image Subtype.val

private lemma pg_imageVerts_subset {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    (Γ : MultiHypergraph V ι) (W : Finset ↥Γ.verts) :
    pg_imageVerts Γ W ⊆ Γ.verts := by
  intro x hx
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  exact u.property

private lemma pg_imageVerts_card {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    (Γ : MultiHypergraph V ι) (W : Finset ↥Γ.verts) :
    (pg_imageVerts Γ W).card = W.card := by
  unfold pg_imageVerts
  exact Finset.card_image_of_injective W Subtype.val_injective

private def pg_liftFinset {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (V' : Finset V) (_hV' : V' ⊆ Γ.verts) :
    Finset ↥Γ.verts :=
  Finset.univ.filter (fun u : ↥Γ.verts => u.val ∈ V')

private lemma pg_liftFinset_image {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (V' : Finset V) (hV' : V' ⊆ Γ.verts) :
    (pg_liftFinset V' hV').image Subtype.val = V' := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hu).2
  · intro hx
    refine Finset.mem_image.mpr ⟨⟨x, hV' hx⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩

private lemma pg_liftFinset_card {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (V' : Finset V) (hV' : V' ⊆ Γ.verts) :
    (pg_liftFinset V' hV').card = V'.card := by
  classical
  have h := Finset.card_image_of_injective (pg_liftFinset V' hV') Subtype.val_injective
  rw [pg_liftFinset_image V' hV'] at h
  exact h.symm

/-- Stability number of an induced complement graph equals the clique number
of the corresponding induced graph. -/
private lemma pg_complement_induced_stabilityNumber_eq {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hG : Γ.IsGraph)
    {W : Finset ↥Γ.verts} (hW : W ⊆ Γ.complementGraph.verts) :
    ((Γ.complementGraph).induced W hW).stabilityNumber =
      (Γ.induced (pg_imageVerts Γ W) (pg_imageVerts_subset Γ W)).cliqueNumber := by
  classical
  unfold stabilityNumber cliqueNumber
  exact pg_sup_card_eq_of_image_equiv Subtype.val Subtype.val_injective W
    (pg_imageVerts Γ W) rfl
    (fun A => ((Γ.complementGraph).induced W hW).IsStableSet A)
    (fun C => (Γ.induced (pg_imageVerts Γ W) (pg_imageVerts_subset Γ W)).IsClique C)
    (fun A hA => pg_complement_stable_iff_clique hG hW
      (pg_imageVerts_subset Γ W) rfl hA)

/-- Clique number of an induced complement graph equals the stability number
of the corresponding induced graph. -/
private lemma pg_complement_induced_cliqueNumber_eq {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hG : Γ.IsGraph)
    {W : Finset ↥Γ.verts} (hW : W ⊆ Γ.complementGraph.verts) :
    ((Γ.complementGraph).induced W hW).cliqueNumber =
      (Γ.induced (pg_imageVerts Γ W) (pg_imageVerts_subset Γ W)).stabilityNumber := by
  classical
  unfold cliqueNumber stabilityNumber
  exact pg_sup_card_eq_of_image_equiv Subtype.val Subtype.val_injective W
    (pg_imageVerts Γ W) rfl
    (fun A => ((Γ.complementGraph).induced W hW).IsClique A)
    (fun C => (Γ.induced (pg_imageVerts Γ W) (pg_imageVerts_subset Γ W)).IsStableSet C)
    (fun A hA => pg_complement_clique_iff_stable hG hW
      (pg_imageVerts_subset Γ W) rfl hA)

/-- The hereditary `n ≤ αω` condition is invariant under taking the graph
complement. -/
private lemma pg_hereditary_complement_iff {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hG : Γ.IsGraph) :
    (∀ (W : Finset ↥Γ.verts) (hW : W ⊆ Γ.complementGraph.verts),
      W.card ≤ ((Γ.complementGraph).induced W hW).stabilityNumber *
                  ((Γ.complementGraph).induced W hW).cliqueNumber)
      ↔
    (∀ (V' : Finset V) (hV' : V' ⊆ Γ.verts),
      V'.card ≤ (Γ.induced V' hV').stabilityNumber *
                  (Γ.induced V' hV').cliqueNumber) := by
  classical
  constructor
  · intro hcomp V' hV'
    let W : Finset ↥Γ.verts := pg_liftFinset V' hV'
    have hW : W ⊆ Γ.complementGraph.verts := Finset.subset_univ W
    have hle := hcomp W hW
    have hWcard : W.card = V'.card := pg_liftFinset_card V' hV'
    have himg : pg_imageVerts Γ W = V' := pg_liftFinset_image V' hV'
    have hstab := pg_complement_induced_stabilityNumber_eq hG hW
    have hcl := pg_complement_induced_cliqueNumber_eq hG hW
    have hclique_congr : (Γ.induced (pg_imageVerts Γ W) (pg_imageVerts_subset Γ W)).cliqueNumber =
        (Γ.induced V' hV').cliqueNumber :=
      pg_cliqueNumber_induced_congr himg (pg_imageVerts_subset Γ W) hV'
    have hstable_congr : (Γ.induced (pg_imageVerts Γ W) (pg_imageVerts_subset Γ W)).stabilityNumber =
        (Γ.induced V' hV').stabilityNumber :=
      pg_stabilityNumber_induced_congr himg (pg_imageVerts_subset Γ W) hV'
    have hle' : V'.card ≤ (Γ.induced V' hV').cliqueNumber *
        (Γ.induced V' hV').stabilityNumber := by
      simpa [hWcard, hstab, hcl, hclique_congr, hstable_congr] using hle
    rw [Nat.mul_comm (Γ.induced V' hV').cliqueNumber
      (Γ.induced V' hV').stabilityNumber] at hle'
    exact hle'
  · intro hH W hW
    have hle := hH (pg_imageVerts Γ W) (pg_imageVerts_subset Γ W)
    have hstab := pg_complement_induced_stabilityNumber_eq hG hW
    have hcl := pg_complement_induced_cliqueNumber_eq hG hW
    have hcard := pg_imageVerts_card Γ W
    rw [hstab, hcl, ← hcard,
      Nat.mul_comm
        (Γ.induced (pg_imageVerts Γ W) (pg_imageVerts_subset Γ W)).cliqueNumber
        (Γ.induced (pg_imageVerts Γ W) (pg_imageVerts_subset Γ W)).stabilityNumber]
    exact hle

/-- Theorem 4.9, the Perfect Graph Theorem (§4.4, p. 68): a graph is perfect
iff its complement is perfect. Proved via the minimal-imperfect-graph
linear-algebra argument of Gasparian, *Minimal imperfect graphs: a simple
approach* (Combinatorica 16, 1996): a minimal imperfect graph satisfies
`n = α·ω + 1` with colour-class/clique incidence matrix `A Bᵀ = J − I`.
Audit (§2.2): the `IsGraph` hypothesis was added (the book states
this for graphs) — without it the statement is false: a single triple edge
`{0,1,2}` has `χ = 2 ≠ 1 = ω` (not perfect) while its complement is `K₃`,
which is perfect (counterexample in `Bretto/Chapter4/Examples.lean`). -/
@[bretto "B4.9-thm" (page := 68) (status := proved) (fidelity := strengthenedHyp)
  (note := "Gasparian minimal-imperfect + rank argument (ABᵀ = J - I); IsGraph hypothesis added by audit")]
theorem isPerfectGraph_iff_isPerfectGraph_complementGraph
    {Γ : MultiHypergraph V ι} (hΓ : Γ.IsGraph) :
    Γ.IsPerfectGraph ↔ Γ.complementGraph.IsPerfectGraph := by
  classical
  have hΓc : Γ.complementGraph.IsGraph := pg_complementGraph_isGraph hΓ
  have h1 := pg_perfectGraph_iff_hereditary_of_isGraph Γ.verts.card Γ rfl hΓ
  have h2 := pg_perfectGraph_iff_hereditary_of_isGraph
    (Γ.complementGraph).verts.card Γ.complementGraph rfl hΓc
  rw [h1, h2]
  exact (pg_hereditary_complement_iff hΓ).symm

/-! ### The `θ = α` form of perfectness (§4.4, p. 68) -/

/-- A coloring of the complement graph is exactly a clique cover. -/
private lemma pg_hasKColoring_complementGraph_iff_hasKCliqueCover
    {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (_hG : Γ.IsGraph) (k : ℕ) :
    Γ.complementGraph.HasKColoring k ↔ Γ.HasKCliqueCover k := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun t => ?_⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact u.property
    · intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have hu' : c u = t := (Finset.mem_filter.mp hu).2
      have hv' : c v = t := (Finset.mem_filter.mp hv).2
      by_contra hno
      have huv : u ≠ v := fun h => hxy (by rw [h])
      let p : Finset ↥Γ.verts := {u, v}
      have hpcard : p.card = 2 := Finset.card_pair huv
      have hpimg : p.image Subtype.val = {u.val, v.val} := by simp [p]
      have hpκ : ∀ i, Γ.edge i ≠ p.image Subtype.val := by
        intro i hi
        exact hno ⟨i, by rw [hi, hpimg]⟩
      let j : {p : Finset ↥Γ.verts // p.card = 2 ∧
          ∀ i, Γ.edge i ≠ p.image Subtype.val} := ⟨p, hpcard, hpκ⟩
      have hj : ∃ a ∈ (Γ.complementGraph).edge j,
          ∃ b ∈ (Γ.complementGraph).edge j, c a ≠ c b :=
        hc j (by
          have hje : (Γ.complementGraph).edge j = p := rfl
          rw [hje, hpcard]
          omega)
      obtain ⟨a, ha, b, hb, hab⟩ := hj
      have hpu : ∀ a : ↥Γ.verts, a ∈ p → c a = t := by
        intro a ha'
        have h' : a = u ∨ a = v := by simpa [p] using ha'
        rcases h' with h' | h'
        · rw [h']; exact hu'
        · rw [h']; exact hv'
      exact hab (by rw [hpu a ha, hpu b hb])
  · rintro ⟨d, hd⟩
    refine ⟨d, fun j hj => ?_⟩
    have hcard : ((Γ.complementGraph).edge j).card = 2 := j.property.1
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hcard
    refine ⟨u, ?_, v, ?_, ?_⟩
    · rw [huv_eq]
      exact Finset.mem_insert_self u {v}
    · rw [huv_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    · intro hcuv
      have hu : u.val ∈ (Finset.univ.filter fun x : ↥Γ.verts => d x = d u).image Subtype.val :=
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      have hv : v.val ∈ (Finset.univ.filter fun x : ↥Γ.verts => d x = d u).image Subtype.val :=
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcuv]⟩, rfl⟩
      obtain ⟨i, hi⟩ := (hd (d u)).2 u.val hu v.val hv (fun h => huv (Subtype.ext h))
      have himg : j.val.image Subtype.val = {u.val, v.val} := by
        rw [show j.val = {u, v} from huv_eq]
        simp
      exact j.property.2 i (by rw [hi, himg])

theorem chromaticNumber_complementGraph_eq_cliqueCoverNumber
    {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hG : Γ.IsGraph) :
    Γ.complementGraph.chromaticNumber = Γ.cliqueCoverNumber := by
  classical
  by_cases hv : Γ.verts = ∅
  · have hvc : Γ.complementGraph.verts = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x _
      have hx : x.val ∈ (∅ : Finset V) := by
        rw [← hv]
        exact x.property
      exact Finset.notMem_empty x.val hx
    rw [chromaticNumber_eq_zero_of_verts_empty _ hvc,
      cliqueCoverNumber_eq_zero_of_verts_empty _ hv]
  · have hvne : Γ.verts.Nonempty := Finset.nonempty_iff_ne_empty.mpr hv
    obtain ⟨x0, hx0⟩ := hvne
    have hcne : Γ.complementGraph.verts.Nonempty :=
      ⟨⟨x0, hx0⟩, Finset.mem_univ _⟩
    apply le_antisymm
    · exact chromaticNumber_min _
        ((pg_hasKColoring_complementGraph_iff_hasKCliqueCover hG _).mpr
          (cliqueCoverNumber_spec Γ ⟨x0, hx0⟩))
    · exact cliqueCoverNumber_min Γ
        ((pg_hasKColoring_complementGraph_iff_hasKCliqueCover hG _).mp
          (chromaticNumber_spec _ hcne))

/-- Cliques of the complement graph are stable sets: the clique number of the
complement is the stability number. -/
private lemma pg_cliqueNumber_complementGraph_eq_stabilityNumber
    {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hG : Γ.IsGraph) :
    Γ.complementGraph.cliqueNumber = Γ.stabilityNumber := by
  classical
  have h1 := pg_complement_induced_cliqueNumber_eq hG
    (W := Finset.univ) (hW := Finset.subset_univ _)
  have himg : pg_imageVerts Γ (Finset.univ : Finset ↥Γ.verts) = Γ.verts := by
    show (Finset.univ : Finset ↥Γ.verts).image Subtype.val = Γ.verts
    simp
  have h2 : ((Γ.complementGraph).induced Finset.univ (Finset.subset_univ _)).cliqueNumber =
      Γ.complementGraph.cliqueNumber := by
    rw [show (Finset.univ : Finset ↥Γ.verts) = Γ.complementGraph.verts from rfl]
    exact cliqueNumber_induced_verts Γ.complementGraph
  have h3 : (Γ.induced (pg_imageVerts Γ Finset.univ)
        (pg_imageVerts_subset Γ Finset.univ)).stabilityNumber = Γ.stabilityNumber := by
    rw [pg_stabilityNumber_induced_congr himg (pg_imageVerts_subset Γ Finset.univ)
      Finset.Subset.rfl, pg_stabilityNumber_induced_verts hG]
  calc Γ.complementGraph.cliqueNumber
      = ((Γ.complementGraph).induced Finset.univ (Finset.subset_univ _)).cliqueNumber :=
        h2.symm
    _ = (Γ.induced (pg_imageVerts Γ Finset.univ)
          (pg_imageVerts_subset Γ Finset.univ)).stabilityNumber := h1
    _ = Γ.stabilityNumber := h3

/-- Hypergraphs with the same edges have the same chromatic number. -/
private lemma pg_SameEdges.chromaticNumber_eq {V : Type u} {ι ι' : Type v}
    [Fintype ι] [Fintype ι'] [DecidableEq V]
    {H : MultiHypergraph V ι} {H' : MultiHypergraph V ι'}
    (h : pg_SameEdges H H') :
    H.chromaticNumber = H'.chromaticNumber := by
  have hiff : ∀ k, H.HasKColoring k ↔ H'.HasKColoring k := by
    intro k
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, fun i' hi' => ?_⟩
      obtain ⟨i, hi⟩ := h.2.2 i'
      have hi2 : 1 < (H.edge i).card := by rw [← hi]; exact hi'
      obtain ⟨x, hx, y, hy, hxy⟩ := hc i hi2
      exact ⟨x, by rwa [hi], y, by rwa [hi], hxy⟩
    · rintro ⟨c, hc⟩
      refine ⟨c, fun i hi => ?_⟩
      obtain ⟨i', hi'⟩ := h.2.1 i
      have hi2 : 1 < (H'.edge i').card := by rw [← hi']; exact hi
      obtain ⟨x, hx, y, hy, hxy⟩ := hc i' hi2
      exact ⟨x, by rwa [hi'], y, by rwa [hi'], hxy⟩
  by_cases hv : H.verts = ∅
  · have hv' : H'.verts = ∅ := by rw [← h.1]; exact hv
    rw [chromaticNumber_eq_zero_of_verts_empty _ hv,
      chromaticNumber_eq_zero_of_verts_empty _ hv']
  · have hvne : H.verts.Nonempty := Finset.nonempty_iff_ne_empty.mpr hv
    have hvne' : H'.verts.Nonempty := by rw [← h.1]; exact hvne
    apply le_antisymm
    · exact chromaticNumber_min _ ((hiff _).mpr (chromaticNumber_spec _ hvne'))
    · exact chromaticNumber_min _ ((hiff _).mp (chromaticNumber_spec _ hvne))

/-- Induced subgraphs of perfect graphs are perfect. -/
private lemma pg_isPerfectGraph_induced {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V]
    {Γ : MultiHypergraph V ι} (hperf : Γ.IsPerfectGraph) (hG : Γ.IsGraph)
    (V' : Finset V) (hV' : V' ⊆ Γ.verts) :
    (Γ.induced V' hV').IsPerfectGraph := by
  intro W hW
  have hWG : W ⊆ Γ.verts := fun x hx => hV' (hW hx)
  have hsame := pg_induced_induced_sameEdges hG V' hV' W hW
  rw [pg_SameEdges.chromaticNumber_eq hsame, pg_SameEdges.cliqueNumber_eq hsame]
  exact hperf W hWG

/-- A clique cover with `k` cliques bounds the order by `k · ω`. -/
private lemma pg_card_le_cliqueCover_mul_cliqueNumber (H : MultiHypergraph V ι) :
    H.verts.card ≤ H.cliqueCoverNumber * H.cliqueNumber := by
  classical
  by_cases hv : H.verts = ∅
  · rw [hv]
    simp
  · have hvne : H.verts.Nonempty := Finset.nonempty_iff_ne_empty.mpr hv
    obtain ⟨c, hc⟩ := cliqueCoverNumber_spec H hvne
    have hpartition :
        (∑ t, ((Finset.univ.filter fun x => c x = t).image Subtype.val).card) =
          H.verts.card := by
      have h := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset ↥H.verts))
        (t := (Finset.univ : Finset (Fin H.cliqueCoverNumber)))
        (f := c) (fun x _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_coe] at h
      rw [h]
      exact Finset.sum_congr rfl fun t _ =>
        Finset.card_image_of_injective _ Subtype.val_injective
    have hle : ∀ t, ((Finset.univ.filter fun x => c x = t).image Subtype.val).card ≤
        H.cliqueNumber := by
      intro t
      unfold cliqueNumber
      exact Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hc t).1, hc t⟩)
    calc H.verts.card
        = ∑ t, ((Finset.univ.filter fun x => c x = t).image Subtype.val).card :=
          hpartition.symm
      _ ≤ ∑ _t : Fin H.cliqueCoverNumber, H.cliqueNumber :=
          Finset.sum_le_sum fun t _ => hle t
      _ = H.cliqueCoverNumber * H.cliqueNumber := by simp

/-- The `θ = α` form of perfectness (§4.4, p. 68, after the Perfect Graph
Theorem): a graph is perfect iff every induced subgraph satisfies
`θ(Γ') = α(Γ')`, where `θ` is the clique-cover number and `α` the stability
number. -/
@[bretto "B4.9-thm-theta" (page := 69) (status := proved) (fidelity := convention)
  (note := "θ = α form of perfectness via the Perfect Graph Theorem; θ is the book's min clique partition (p. 68)")]
theorem isPerfectGraph_iff_forall_induced_cliqueCoverNumber_eq_stabilityNumber
    {Γ : MultiHypergraph V ι} (hΓ : Γ.IsGraph) :
    Γ.IsPerfectGraph ↔
      ∀ (V' : Finset V) (hV' : V' ⊆ Γ.verts),
        (Γ.induced V' hV').cliqueCoverNumber = (Γ.induced V' hV').stabilityNumber := by
  classical
  constructor
  · intro hperf V' hV'
    have hperf' := pg_isPerfectGraph_induced hperf hΓ V' hV'
    have hG' : (Γ.induced V' hV').IsGraph := hΓ.induced_isGraph V' hV'
    have hcomp : (Γ.induced V' hV').complementGraph.IsPerfectGraph :=
      (isPerfectGraph_iff_isPerfectGraph_complementGraph hG').mp hperf'
    have hχω : ((Γ.induced V' hV').complementGraph).chromaticNumber =
        ((Γ.induced V' hV').complementGraph).cliqueNumber := by
      have h := hcomp ((Γ.induced V' hV').complementGraph).verts Finset.Subset.rfl
      rwa [chromaticNumber_induced_verts, cliqueNumber_induced_verts] at h
    rw [← chromaticNumber_complementGraph_eq_cliqueCoverNumber hG', hχω,
      pg_cliqueNumber_complementGraph_eq_stabilityNumber hG']
  · intro h
    rw [pg_perfectGraph_iff_hereditary_of_isGraph Γ.verts.card Γ rfl hΓ]
    intro V' hV'
    have hθα := h V' hV'
    calc V'.card ≤
          (Γ.induced V' hV').cliqueCoverNumber * (Γ.induced V' hV').cliqueNumber :=
          pg_card_le_cliqueCover_mul_cliqueNumber (Γ.induced V' hV')
      _ = (Γ.induced V' hV').stabilityNumber *
            (Γ.induced V' hV').cliqueNumber := by rw [hθα]

/-! ## Chapter 4, §4.4: normal hypergraphs, perfect line graphs, bicolorability -/

section NormalHypergraphResults

variable [DecidableEq ι]

/-- For a line-graph edge index `p` (a two-element set of hyperedge indices),
`p` survives in the induced line graph on `J` exactly when both endpoints lie
in `J`. -/
private lemma lineGraph_mem_inducedIndices_iff (H : MultiHypergraph V ι)
    (J : Finset ι)
    (p : ↥(Finset.univ.powerset.filter fun p : Finset ι =>
      p.card = 2 ∧ ∃ i j, i ≠ j ∧ p = {i, j} ∧ (H.edge i ∩ H.edge j).Nonempty)) :
    p ∈ H.lineGraph.inducedIndices J ↔ (p.val : Finset ι) ⊆ J := by
  have hpcard : (H.lineGraph.edge p).card = 2 :=
    (Finset.mem_filter.mp p.property).2.1
  have hpvalcard : (p.val : Finset ι).card = 2 := by simpa [lineGraph] using hpcard
  unfold inducedIndices
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, htrace, hcard⟩
    have hnot1 : (H.lineGraph.edge p).card ≠ 1 := by omega
    have h2 : 2 ≤ (H.lineGraph.trace J p).card := by
      rcases hcard with h | h
      · exact absurd h hnot1
      · exact h
    have hsub : H.lineGraph.trace J p ⊆ (p.val : Finset ι) := Finset.inter_subset_left
    have heq : H.lineGraph.trace J p = (p.val : Finset ι) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x hx
    have hx' : x ∈ H.lineGraph.trace J p := by rw [heq]; exact hx
    exact (Finset.mem_inter.mp hx').2
  · intro hpJ
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · show (H.lineGraph.trace J p).Nonempty
      have htrace : H.lineGraph.trace J p = (p.val : Finset ι) :=
        Finset.inter_eq_left.mpr hpJ
      rw [htrace]
      exact Finset.card_pos.mp (by omega : 0 < (p.val : Finset ι).card)
    · show (H.lineGraph.edge p).card = 1 ∨ 2 ≤ (H.lineGraph.trace J p).card
      right
      have htrace : H.lineGraph.trace J p = (p.val : Finset ι) :=
        Finset.inter_eq_left.mpr hpJ
      rw [htrace]
      exact le_of_eq hpvalcard.symm

/-- A line-graph edge survives in the induced line graph on `J` and has its
full two-point value exactly when both endpoints belong to `J`. -/
private lemma lineGraph_induced_edge_eq_pair (H : MultiHypergraph V ι)
    (J : Finset ι)
    (p : ↥(Finset.univ.powerset.filter fun p : Finset ι =>
      p.card = 2 ∧ ∃ i j, i ≠ j ∧ p = {i, j} ∧ (H.edge i ∩ H.edge j).Nonempty))
    (hpJ : (p.val : Finset ι) ⊆ J) :
    (H.lineGraph.induced J (Finset.subset_univ J)).edge
      ⟨p, (lineGraph_mem_inducedIndices_iff H J p).mpr hpJ⟩ = p.val := by
  show H.lineGraph.trace J p = (p.val : Finset ι)
  unfold MultiHypergraph.trace
  exact Finset.inter_eq_left.mpr hpJ

/-- The identity between colorings of the induced line graph on `J` and
colorings of the line graph of the partial hypergraph on `J`. -/
private lemma hasKColoring_induced_lineGraph_iff {H : MultiHypergraph V ι}
    (J : Finset ι) (hJ : J.Nonempty) (k : ℕ) :
    (H.lineGraph.induced J (Finset.subset_univ J)).HasKColoring k ↔
      ((H.partialHypergraph J).lineGraph).HasKColoring k := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun x : ↥J => c x.val, ?_⟩
    intro q hq
    obtain ⟨hqcard, i, j, hij, hqeq, hinter⟩ := (Finset.mem_filter.mp q.property).2
    have hijval : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have hinter' : (H.edge i.val ∩ H.edge j.val).Nonempty := by
      simpa [partialHypergraph] using hinter
    obtain ⟨p, hpi, hpj⟩ := exists_lineGraph_edge hijval hinter'
    have hpval : p.val = {i.val, j.val} := by
      have hsub : ({i.val, j.val} : Finset ι) ⊆ p.val := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hpi
        · rw [Finset.mem_singleton] at hx
          subst hx
          exact hpj
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair hijval]
        exact (Finset.mem_filter.mp p.property).2.1.le)).symm
    have hpJ : (p.val : Finset ι) ⊆ J := by
      rw [hpval]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact i.property
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact j.property
    let q' : ↥(H.lineGraph.inducedIndices J) :=
      ⟨p, (lineGraph_mem_inducedIndices_iff H J p).mpr hpJ⟩
    have hedge : (H.lineGraph.induced J (Finset.subset_univ J)).edge q' = p.val :=
      lineGraph_induced_edge_eq_pair H J p hpJ
    have hq'card : 1 < ((H.lineGraph.induced J (Finset.subset_univ J)).edge q').card := by
      rw [hedge, hpval, Finset.card_pair hijval]
      norm_num
    have hcol := hc q' hq'card
    obtain ⟨x, hx, y, hy, hxy⟩ := hcol
    rw [hedge, hpval] at hx hy
    have hx' : x = i.val ∨ x = j.val := by
      simpa using hx
    have hy' : y = i.val ∨ y = j.val := by
      simpa using hy
    have hcij : c i.val ≠ c j.val := by
      intro hEq
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact hxy rfl
      · exact hxy hEq
      · exact hxy hEq.symm
      · exact hxy rfl
    refine ⟨i, ?_, j, ?_, hcij⟩
    · show i ∈ q.val
      rw [hqeq]; exact Finset.mem_insert_self i {j}
    · show j ∈ q.val
      rw [hqeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  · rintro ⟨c, hc⟩
    obtain ⟨j0, hj0⟩ := hJ
    let c' : ι → Fin k := fun x =>
      if hx : x ∈ J then c ⟨x, hx⟩ else c ⟨j0, hj0⟩
    refine ⟨c', ?_⟩
    intro q hq
    have hpJ : (q.val.val : Finset ι) ⊆ J :=
      (lineGraph_mem_inducedIndices_iff H J q.val).mp q.property
    obtain ⟨hpcard, a, b, hab, hpeq, hinter⟩ :=
      (Finset.mem_filter.mp q.val.property).2
    have haJ : a ∈ J := by
      have : a ∈ (q.val.val : Finset ι) := by rw [hpeq]; exact Finset.mem_insert_self a {b}
      exact hpJ this
    have hbJ : b ∈ J := by
      have : b ∈ (q.val.val : Finset ι) := by
        rw [hpeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      exact hpJ this
    have hpa : a ∈ H.lineGraph.edge q.val := by
      show a ∈ (q.val.val : Finset ι)
      rw [hpeq]; exact Finset.mem_insert_self a {b}
    have hpb : b ∈ H.lineGraph.edge q.val := by
      show b ∈ (q.val.val : Finset ι)
      rw [hpeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hinter' : (H.edge a ∩ H.edge b).Nonempty :=
      lineGraph_edge_inter hpa hpb hab
    let q' : ↥(Finset.univ.powerset.filter fun p : Finset ↥J =>
        p.card = 2 ∧ ∃ i j : ↥J, i ≠ j ∧ p = {i, j} ∧
          (((H.partialHypergraph J).edge i) ∩
            ((H.partialHypergraph J).edge j)).Nonempty) :=
      ⟨{⟨a, haJ⟩, ⟨b, hbJ⟩}, by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        refine ⟨Finset.card_pair ?_, ⟨⟨a, haJ⟩, ⟨b, hbJ⟩, ?_, rfl, ?_⟩⟩
        · intro h; exact hab (congrArg Subtype.val h)
        · intro h; exact hab (congrArg Subtype.val h)
        · simpa [partialHypergraph] using hinter'⟩
    have hq'val : ((H.partialHypergraph J).lineGraph).edge q' =
        ({⟨a, haJ⟩, ⟨b, hbJ⟩} : Finset ↥J) := rfl
    have habJ : (⟨a, haJ⟩ : ↥J) ≠ ⟨b, hbJ⟩ := fun h => hab (congrArg Subtype.val h)
    have hq'card : 1 < (((H.partialHypergraph J).lineGraph).edge q').card := by
      rw [hq'val, Finset.card_pair habJ]
      norm_num
    have hcol := hc q' hq'card
    obtain ⟨x, hx, y, hy, hxy⟩ := hcol
    rw [hq'val] at hx hy
    have hxpair : x = ⟨a, haJ⟩ ∨ x = ⟨b, hbJ⟩ := by simpa using hx
    have hypair : y = ⟨a, haJ⟩ ∨ y = ⟨b, hbJ⟩ := by simpa using hy
    have hx'a : x.val ∈ (q.val.val : Finset ι) := by
      rcases hxpair with rfl | rfl <;> rw [hpeq]
      · exact Finset.mem_insert_self a {b}
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hy'b : y.val ∈ (q.val.val : Finset ι) := by
      rcases hypair with rfl | rfl <;> rw [hpeq]
      · exact Finset.mem_insert_self a {b}
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hedgeq : (H.lineGraph.induced J (Finset.subset_univ J)).edge q =
        (q.val.val : Finset ι) := by
      show H.lineGraph.trace J q.val = (q.val.val : Finset ι)
      unfold MultiHypergraph.trace
      exact Finset.inter_eq_left.mpr hpJ
    refine ⟨x.val, ?_, y.val, ?_, ?_⟩
    · rw [hedgeq]; exact hx'a
    · rw [hedgeq]; exact hy'b
    · have hcx : c' x.val = c x := by
        simp only [c', dite_eq_left x.property]
      have hcy : c' y.val = c y := by
        simp only [c', dite_eq_left y.property]
      rw [hcx, hcy]
      exact hxy

/-- Chromatic number of the induced line graph on `J` equals the chromatic
index `q(H_J)` of the partial hypergraph on `J`. -/
private theorem chromaticNumber_induced_lineGraph_eq_chromaticIndex_partial
    (H : MultiHypergraph V ι) (J : Finset ι) :
    (H.lineGraph.induced J (Finset.subset_univ J)).chromaticNumber =
      (H.partialHypergraph J).chromaticIndex := by
  rw [chromaticIndex_eq_chromaticNumber_lineGraph]
  by_cases hJ : J.Nonempty
  · apply le_antisymm
    · obtain ⟨j0, hj0⟩ := hJ
      have hneP : ((H.partialHypergraph J).lineGraph).verts.Nonempty :=
        ⟨⟨j0, hj0⟩, Finset.mem_univ _⟩
      obtain ⟨c, hc⟩ := chromaticNumber_spec _ hneP
      apply chromaticNumber_min
      exact (hasKColoring_induced_lineGraph_iff J ⟨j0, hj0⟩ _).mpr ⟨c, hc⟩
    · obtain ⟨j0, hj0⟩ := hJ
      have hneL : (H.lineGraph.induced J (Finset.subset_univ J)).verts.Nonempty :=
        ⟨j0, hj0⟩
      obtain ⟨c, hc⟩ := chromaticNumber_spec _ hneL
      apply chromaticNumber_min
      exact (hasKColoring_induced_lineGraph_iff J ⟨j0, hj0⟩ _).mp ⟨c, hc⟩
  · have hJempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
    have hvertsL : (H.lineGraph.induced J (Finset.subset_univ J)).verts = ∅ := hJempty
    have hvertsP : ((H.partialHypergraph J).lineGraph).verts = ∅ := by
      change (Finset.univ : Finset ↥J) = ∅
      apply Finset.eq_empty_of_forall_notMem
      intro x _
      have hnot : x.val ∉ (∅ : Finset ι) := Finset.notMem_empty x.val
      rw [← hJempty] at hnot
      exact hnot x.property
    rw [chromaticNumber_eq_zero_of_verts_empty _ hvertsL,
      chromaticNumber_eq_zero_of_verts_empty _ hvertsP]

omit [DecidableEq ι] in
/-- A two-element line-graph edge whose endpoints are `a` and `b` has value
`{a, b}`. -/
private lemma lineGraph_edge_eq_pair {H : MultiHypergraph V ι} [DecidableEq ι]
    (p : ↥(Finset.univ.powerset.filter fun p : Finset ι =>
      p.card = 2 ∧ ∃ i j, i ≠ j ∧ p = {i, j} ∧ (H.edge i ∩ H.edge j).Nonempty))
    {a b : ι} (ha : a ∈ H.lineGraph.edge p) (hb : b ∈ H.lineGraph.edge p)
    (hab : a ≠ b) : (p.val : Finset ι) = {a, b} := by
  have hpcard : (H.lineGraph.edge p).card = 2 :=
    (Finset.mem_filter.mp p.property).2.1
  have hpvalcard : (p.val : Finset ι).card = 2 := by simpa [lineGraph] using hpcard
  have hsub : ({a, b} : Finset ι) ⊆ (p.val : Finset ι) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · rw [Finset.mem_singleton] at hx
      subst hx
      exact hb
  exact (Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_pair hab]
    exact hpvalcard.le)).symm

/-- The maximum star cardinality of a partial hypergraph is at most the clique
number of the corresponding induced line graph. -/
private lemma maxStarCard_partialHypergraph_le_cliqueNumber_lineGraph_induced
    (H : MultiHypergraph V ι) (J : Finset ι) :
    (H.partialHypergraph J).maxStarCard ≤
      (H.lineGraph.induced J (Finset.subset_univ J)).cliqueNumber := by
  classical
  unfold maxStarCard cliqueNumber
  apply Finset.sup_le
  intro x hx
  let C : Finset ι := J.filter (fun i => x ∈ H.edge i)
  have hCimage : ((H.partialHypergraph J).star x).image Subtype.val = C := by
    ext i
    constructor
    · intro hi
      rw [Finset.mem_image] at hi
      obtain ⟨a, ha, rfl⟩ := hi
      have hxa : x ∈ H.edge a.val := by
        simpa [MultiHypergraph.partialHypergraph, MultiHypergraph.star] using
          (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨a.property, hxa⟩
    · intro hi
      have hi' := Finset.mem_filter.mp hi
      rw [Finset.mem_image]
      refine ⟨⟨i, hi'.1⟩, ?_, rfl⟩
      rw [MultiHypergraph.star]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2⟩
  have hCcard : C.card = ((H.partialHypergraph J).star x).card := by
    rw [← hCimage, Finset.card_image_of_injective _ Subtype.val_injective]
  have hCsub : C ⊆ (H.lineGraph.induced J (Finset.subset_univ J)).verts := by
    intro i hi
    exact (Finset.mem_filter.mp hi).1
  have hCclique : (H.lineGraph.induced J (Finset.subset_univ J)).IsClique C := by
    refine ⟨hCsub, ?_⟩
    intro a ha b hb hab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    obtain ⟨p, hpa, hpb⟩ := exists_lineGraph_edge (H := H) hab
      ⟨x, Finset.mem_inter.mpr ⟨ha'.2, hb'.2⟩⟩
    have hpval : (p.val : Finset ι) = {a, b} := by
      have hsub : ({a, b} : Finset ι) ⊆ (p.val : Finset ι) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hpa
        · rw [Finset.mem_singleton] at hz
          subst hz
          exact hpb
      have hpcard : (p.val : Finset ι).card = 2 := (Finset.mem_filter.mp p.property).2.1
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair hab]
        exact hpcard.le)).symm
    have hpJ : (p.val : Finset ι) ⊆ J := by
      rw [hpval]
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ha'.1
      · rw [Finset.mem_singleton] at hz
        subst hz
        exact hb'.1
    refine ⟨⟨p, (lineGraph_mem_inducedIndices_iff H J p).mpr hpJ⟩, ?_⟩
    exact (lineGraph_induced_edge_eq_pair H J p hpJ).trans hpval
  have hle := Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hCsub, hCclique⟩ :
      C ∈ (H.lineGraph.induced J (Finset.subset_univ J)).verts.powerset.filter
        (fun C => (H.lineGraph.induced J (Finset.subset_univ J)).IsClique C))
  rw [hCcard] at hle
  exact hle

/-- Under the Helly property, every clique of the induced line graph on `J`
is contained in a star, so its cardinality is at most `Δ(H_J)`. -/
private lemma cliqueNumber_lineGraph_induced_le_maxStarCard_partial
    {H : MultiHypergraph V ι} (hhelly : H.IsHelly)
    (hne : ∀ i, (H.edge i).Nonempty) (J : Finset ι) :
    (H.lineGraph.induced J (Finset.subset_univ J)).cliqueNumber ≤
      (H.partialHypergraph J).maxStarCard := by
  classical
  unfold cliqueNumber maxStarCard
  apply Finset.sup_le
  intro C hC
  obtain ⟨hCsubP, hCcl⟩ := Finset.mem_filter.mp hC
  have hCsub : C ⊆ (H.lineGraph.induced J (Finset.subset_univ J)).verts :=
    Finset.mem_powerset.mp hCsubP
  by_cases hCempty : C = ∅
  · rw [hCempty]
    exact Nat.zero_le _
  have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCempty
  have hInt : H.IsIntersectingFamily C := by
    intro i hi j hj
    by_cases hij : i = j
    · rw [hij]
      obtain ⟨z, hz⟩ := hne j
      exact ⟨z, Finset.mem_inter.mpr ⟨hz, hz⟩⟩
    · obtain ⟨q, hq⟩ := hCcl.2 i hi j hj hij
      have hiq : i ∈ (H.lineGraph.induced J (Finset.subset_univ J)).edge q := by
        rw [hq]; exact Finset.mem_insert_self i {j}
      have hjq : j ∈ (H.lineGraph.induced J (Finset.subset_univ J)).edge q := by
        rw [hq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      have hi' : i ∈ H.lineGraph.edge q.val := (Finset.mem_inter.mp hiq).1
      have hj' : j ∈ H.lineGraph.edge q.val := (Finset.mem_inter.mp hjq).1
      exact lineGraph_edge_inter hi' hj' hij
  obtain ⟨x, hx⟩ := hhelly C hInt
  obtain ⟨hxverts, hxall⟩ := Finset.mem_filter.mp hx
  have hxall' : ∀ j : ↥C, x ∈ H.edge j.val := fun j => by
    simpa using hxall j
  let C' : Finset ↥J := Finset.univ.filter (fun i : ↥J => i.val ∈ C)
  have hC'image : C'.image Subtype.val = C := by
    ext i
    constructor
    · intro hi
      rw [Finset.mem_image] at hi
      obtain ⟨a, ha, rfl⟩ := hi
      exact (Finset.mem_filter.mp ha).2
    · intro hi
      have hiJ : i ∈ J := hCsub hi
      rw [Finset.mem_image]
      refine ⟨⟨i, hiJ⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hC'card : C'.card = C.card := by
    have h := Finset.card_image_of_injective C' Subtype.val_injective
    rw [hC'image] at h
    exact h.symm
  obtain ⟨i0, hi0C⟩ := hCne
  have hi0J : i0 ∈ J := hCsub hi0C
  have hxPverts : x ∈ (H.partialHypergraph J).verts := by
    refine Finset.mem_biUnion.mpr ⟨i0, hi0J, ?_⟩
    exact hxall' ⟨i0, hi0C⟩
  have hC'sub : C' ⊆ (H.partialHypergraph J).star x := by
    intro i hi
    have hiC : i.val ∈ C := (Finset.mem_filter.mp hi).2
    rw [MultiHypergraph.star]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxall' ⟨i.val, hiC⟩⟩
  have hle : C'.card ≤ ((H.partialHypergraph J).star x).card :=
    Finset.card_le_card hC'sub
  calc C.card = C'.card := hC'card.symm
    _ ≤ ((H.partialHypergraph J).star x).card := hle
    _ ≤ (H.partialHypergraph J).verts.sup (fun y => ((H.partialHypergraph J).star y).card) :=
      Finset.le_sup (f := fun y => ((H.partialHypergraph J).star y).card) hxPverts

/-- Proposition 4.9 (§4.4, p. 69): a hypergraph with nonempty vertices and no
empty hyperedge is normal iff it is Helly and its line graph is perfect. -/
@[bretto "B4.9-prop" (page := 69) (status := proved) (fidelity := strengthenedHyp)
  (note := "verts.Nonempty and nonempty-edge hypotheses added by audit; Helly direction proved separately")]
theorem isNormalHypergraph_iff_isHelly_and_isPerfectGraph_lineGraph
    (H : MultiHypergraph V ι) (hv : H.verts.Nonempty)
    (hne : ∀ i, (H.edge i).Nonempty) :
    H.IsNormalHypergraph ↔ H.IsHelly ∧ H.lineGraph.IsPerfectGraph := by
  classical
  constructor
  · intro hH
    refine ⟨IsNormalHypergraph.isHelly hH hv, ?_⟩
    intro J hJ
    let LJ := H.lineGraph.induced J (Finset.subset_univ J)
    have hsame : LJ = H.lineGraph.induced J hJ := rfl
    rw [← hsame]
    have hnorm := hH J
    have hstep : LJ.chromaticNumber = (H.partialHypergraph J).chromaticIndex :=
      chromaticNumber_induced_lineGraph_eq_chromaticIndex_partial H J
    have hstep2 : (H.partialHypergraph J).chromaticIndex =
        (H.partialHypergraph J).maxStarCard := hnorm
    have hχ : LJ.chromaticNumber = (H.partialHypergraph J).maxStarCard :=
      hstep.trans hstep2
    apply le_antisymm
    · rw [hχ]
      exact maxStarCard_partialHypergraph_le_cliqueNumber_lineGraph_induced H J
    · exact cliqueNumber_le_chromaticNumber LJ
  · rintro ⟨hhelly, hperf⟩ J
    let LJ := H.lineGraph.induced J (Finset.subset_univ J)
    have hχ : LJ.chromaticNumber = LJ.cliqueNumber :=
      hperf J (by intro x _; exact Finset.mem_univ x)
    have hχq : LJ.chromaticNumber = (H.partialHypergraph J).chromaticIndex :=
      chromaticNumber_induced_lineGraph_eq_chromaticIndex_partial H J
    have hleω : LJ.cliqueNumber ≤ (H.partialHypergraph J).maxStarCard :=
      cliqueNumber_lineGraph_induced_le_maxStarCard_partial hhelly hne J
    have hleΔ : (H.partialHypergraph J).maxStarCard ≤ LJ.cliqueNumber :=
      maxStarCard_partialHypergraph_le_cliqueNumber_lineGraph_induced H J
    exact hχq.symm.trans (hχ.trans (le_antisymm hleω hleΔ))

/-- Corollary 4.2 (§4.4, p. 70): every subtree hypergraph is normal. -/
@[bretto "B4.2-cor" (page := 70) (status := proved) (fidelity := faithful)
  (note := "Cor. 4.2")]
theorem IsSubtreeHypergraph.isNormalHypergraph {H : MultiHypergraph V ι}
    (hH : H.IsSubtreeHypergraph) : H.IsNormalHypergraph := by
  classical
  have hH' := hH
  obtain ⟨Γ, hΓ, hconn⟩ := hH
  have hne : ∀ i, (H.edge i).Nonempty := fun i => (hconn i).1
  by_cases hv : H.verts.Nonempty
  · refine (isNormalHypergraph_iff_isHelly_and_isPerfectGraph_lineGraph H hv hne).mpr ⟨?_, ?_⟩
    · exact IsSubtreeHypergraph.isHelly hH' hv
    · exact (lineGraph_isGraph H).isPerfectGraph_of_isChordal
        (IsSubtreeHypergraph.isChordal_lineGraph hH')
  · have hvertsempty : H.verts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hv
    have hι : IsEmpty ι := by
      refine ⟨fun i => ?_⟩
      obtain ⟨x, hx⟩ := hne i
      have hx' : x ∈ H.verts := H.edge_subset_verts i hx
      rw [hvertsempty] at hx'
      exact Finset.notMem_empty x hx'
    intro J
    have hJidx : IsEmpty ↥J := ⟨fun x => hι.false x.val⟩
    have hmax : (H.partialHypergraph J).maxStarCard = 0 := by
      unfold maxStarCard
      have hverts : (H.partialHypergraph J).verts = ∅ := by
        unfold partialHypergraph
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        rw [Finset.mem_biUnion] at hx
        obtain ⟨i, _, hxe⟩ := hx
        have hx' : x ∈ H.verts := H.edge_subset_verts i hxe
        rw [hvertsempty] at hx'
        exact Finset.notMem_empty x hx'
      rw [hverts]
      simp
    have hχ : (H.partialHypergraph J).chromaticIndex = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      apply chromaticIndex_min
      exact ⟨fun i => (hJidx.false i).elim, fun i => (hJidx.false i).elim⟩
    show (H.partialHypergraph J).chromaticIndex = (H.partialHypergraph J).maxStarCard
    rw [hχ, hmax]

/-- Preimage of a vertex set `A ⊆ J` under the subtype map `↥J → ι`. -/
private def jPreimage (J : Finset ι) (A : Finset ι) : Finset ↥J :=
  Finset.univ.filter (fun i : ↥J => i.val ∈ A)

omit [Fintype ι] in
private lemma jPreimage_image {J A : Finset ι} (hAJ : A ⊆ J) :
    (jPreimage J A).image Subtype.val = A := by
  ext i
  constructor
  · intro hi
    rw [Finset.mem_image] at hi
    obtain ⟨a, ha, rfl⟩ := hi
    exact (Finset.mem_filter.mp ha).2
  · intro hi
    rw [Finset.mem_image]
    refine ⟨⟨i, hAJ hi⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩

omit [Fintype ι] in
private lemma jPreimage_card {J A : Finset ι} (hAJ : A ⊆ J) :
    (jPreimage J A).card = A.card := by
  have h := Finset.card_image_of_injective (jPreimage J A) Subtype.val_injective
  rw [jPreimage_image hAJ] at h
  exact h.symm

omit [Fintype ι] in
private lemma jPreimage_eq_of_subset {J : Finset ι} {M : Finset ↥J} {A : Finset ι}
    (hA : ∀ i : ↥J, i.val ∈ A ↔ i ∈ M) :
    jPreimage J A = M := by
  ext i
  simp only [jPreimage, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hA i

/-- A matching of the partial hypergraph `H_J` is a stable set of the induced
line graph `L(H)[J]`. -/
private lemma isMatching_jPreimage_iff_isStableSet (H : MultiHypergraph V ι)
    (J : Finset ι) (A : Finset ι) (hAJ : A ⊆ J) :
    (H.partialHypergraph J).IsMatching (jPreimage J A) ↔
      (H.lineGraph.induced J (Finset.subset_univ J)).IsStableSet A := by
  classical
  constructor
  · intro hM
    refine ⟨hAJ, ?_⟩
    intro q hqsub
    have hpJ : (q.val.val : Finset ι) ⊆ J :=
      (lineGraph_mem_inducedIndices_iff H J q.val).mp q.property
    have hpcard : (q.val.val : Finset ι).card = 2 :=
      (Finset.mem_filter.mp q.val.property).2.1
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hpcard
    have hedge : (H.lineGraph.induced J (Finset.subset_univ J)).edge q =
        (q.val.val : Finset ι) := by
      show H.lineGraph.trace J q.val = (q.val.val : Finset ι)
      unfold MultiHypergraph.trace
      exact Finset.inter_eq_left.mpr hpJ
    have haEdge : a ∈ (H.lineGraph.induced J (Finset.subset_univ J)).edge q := by
      rw [hedge, hpair]; exact Finset.mem_insert_self a {b}
    have hbEdge : b ∈ (H.lineGraph.induced J (Finset.subset_univ J)).edge q := by
      rw [hedge, hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have haA : a ∈ A := hqsub haEdge
    have hbA : b ∈ A := hqsub hbEdge
    let ai : ↥J := ⟨a, hAJ haA⟩
    let bi : ↥J := ⟨b, hAJ hbA⟩
    have hai : ai ∈ jPreimage J A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, haA⟩
    have hbi : bi ∈ jPreimage J A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbA⟩
    have haib : ai ≠ bi := by
      intro h; exact hab (congrArg Subtype.val h)
    have hdisj := hM ai hai bi hbi haib
    have haL : a ∈ H.lineGraph.edge q.val := by
      change a ∈ (q.val.val : Finset ι)
      rw [hpair]; exact Finset.mem_insert_self a {b}
    have hbL : b ∈ H.lineGraph.edge q.val := by
      change b ∈ (q.val.val : Finset ι)
      rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    obtain ⟨z, hz⟩ := lineGraph_edge_inter haL hbL hab
    exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
  · intro hS ai hai bi hbi haibi
    by_contra hnot
    rw [Finset.not_disjoint_iff] at hnot
    obtain ⟨z, hzai, hzbi⟩ := hnot
    have haA : ai.val ∈ A := (Finset.mem_filter.mp hai).2
    have hbA : bi.val ∈ A := (Finset.mem_filter.mp hbi).2
    have haibval : ai.val ≠ bi.val := fun h => haibi (Subtype.ext h)
    obtain ⟨p, hpa, hpb⟩ := exists_lineGraph_edge haibval
      ⟨z, Finset.mem_inter.mpr ⟨hzai, hzbi⟩⟩
    have hpval : (p.val : Finset ι) = {ai.val, bi.val} :=
      lineGraph_edge_eq_pair p hpa hpb haibval
    have hpJ : (p.val : Finset ι) ⊆ J := by
      rw [hpval]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ai.property
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact bi.property
    let q : ↥(H.lineGraph.inducedIndices J) :=
      ⟨p, (lineGraph_mem_inducedIndices_iff H J p).mpr hpJ⟩
    have hedge : (H.lineGraph.induced J (Finset.subset_univ J)).edge q =
        (p.val : Finset ι) := by
      show H.lineGraph.trace J p = (p.val : Finset ι)
      unfold MultiHypergraph.trace
      exact Finset.inter_eq_left.mpr hpJ
    apply hS.2 q
    rw [hedge, hpval]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact haA
    · rw [Finset.mem_singleton] at hx
      subst hx
      exact hbA

/-- The matching number of a partial hypergraph equals the stability number
of the corresponding induced line graph. -/
private theorem matchingNumber_eq_stabilityNumber_lineGraph_induced
    (H : MultiHypergraph V ι) (J : Finset ι) :
    (H.partialHypergraph J).matchingNumber =
      (H.lineGraph.induced J (Finset.subset_univ J)).stabilityNumber := by
  classical
  apply le_antisymm
  · unfold matchingNumber
    apply Finset.sup_le
    intro M hM
    obtain ⟨hMsub, hMmatch⟩ := Finset.mem_filter.mp hM
    let A : Finset ι := M.image Subtype.val
    have hAJ : A ⊆ J := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨a, _, rfl⟩ := hx
      exact a.property
    have hMpre : jPreimage J A = M := by
      apply jPreimage_eq_of_subset
      intro i
      constructor
      · intro hi
        rw [Finset.mem_image] at hi
        obtain ⟨a, ha, hai⟩ := hi
        have : a = i := Subtype.ext hai
        subst this
        exact ha
      · intro hi
        exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    have hstable : (H.lineGraph.induced J (Finset.subset_univ J)).IsStableSet A := by
      have := (isMatching_jPreimage_iff_isStableSet H J A hAJ).mp (by rw [hMpre]; exact hMmatch)
      exact this
    have hcard : A.card = M.card := by
      have h := Finset.card_image_of_injective M Subtype.val_injective
      exact h
    have hle : A.card ≤ (H.lineGraph.induced J (Finset.subset_univ J)).stabilityNumber := by
      unfold stabilityNumber
      apply Finset.le_sup (f := Finset.card)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAJ, hstable⟩
    rw [hcard] at hle
    exact hle
  · unfold stabilityNumber
    apply Finset.sup_le
    intro A hA
    obtain ⟨hAsubP, hAstab⟩ := Finset.mem_filter.mp hA
    have hAJ : A ⊆ J := Finset.mem_powerset.mp hAsubP
    have hMmatch : (H.partialHypergraph J).IsMatching (jPreimage J A) :=
      (isMatching_jPreimage_iff_isStableSet H J A hAJ).mpr hAstab
    have hcard : (jPreimage J A).card = A.card := jPreimage_card hAJ
    have hle : (jPreimage J A).card ≤ (H.partialHypergraph J).matchingNumber := by
      unfold matchingNumber
      apply Finset.le_sup (f := Finset.card)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMmatch⟩
    rw [hcard] at hle
    exact hle

/-- Every clique of an induced line graph is a pairwise-intersecting family of
hyperedges (as soon as every hyperedge is nonempty). -/
private lemma isIntersectingFamily_of_isClique_lineGraph_induced
    (H : MultiHypergraph V ι) (J : Finset ι) {F : Finset ι}
    (_hFJ : F ⊆ J)
    (hcl : (H.lineGraph.induced J (Finset.subset_univ J)).IsClique F)
    (hne : ∀ i, (H.edge i).Nonempty) :
    H.IsIntersectingFamily F := by
  intro i hi j hj
  by_cases hij : i = j
  · rw [hij]
    obtain ⟨z, hz⟩ := hne j
    exact ⟨z, Finset.mem_inter.mpr ⟨hz, hz⟩⟩
  · obtain ⟨q, hq⟩ := hcl.2 i hi j hj hij
    have hiq : i ∈ (H.lineGraph.induced J (Finset.subset_univ J)).edge q := by
      rw [hq]; exact Finset.mem_insert_self i {j}
    have hjq : j ∈ (H.lineGraph.induced J (Finset.subset_univ J)).edge q := by
      rw [hq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    have hi' : i ∈ H.lineGraph.edge q.val := (Finset.mem_inter.mp hiq).1
    have hj' : j ∈ H.lineGraph.edge q.val := (Finset.mem_inter.mp hjq).1
    exact lineGraph_edge_inter hi' hj' hij

/-- The transversal number of a partial hypergraph with nonempty vertices and
the Helly property equals the chromatic number of the induced subgraph of the
complement of its line graph. -/
private theorem transversalNumber_eq_chromaticNumber_complement_induced
    {H : MultiHypergraph V ι} (hhelly : H.IsHelly)
    (hne : ∀ i, (H.edge i).Nonempty) (J : Finset ι) (hJ : J.Nonempty) :
    (H.partialHypergraph J).transversalNumber =
      ((H.lineGraph.complementGraph).induced
        (pg_liftFinset (Γ := H.lineGraph) J (by intro x _; exact Finset.mem_univ x))
        (Finset.subset_univ _)).chromaticNumber := by
  classical
  let Γ := H.lineGraph
  let W : Finset ↥Γ.verts :=
    pg_liftFinset (Γ := Γ) J (by intro x _; exact Finset.mem_univ x)
  have hW : W ⊆ Γ.complementGraph.verts := Finset.subset_univ W
  have hWimage : W.image Subtype.val = J :=
    pg_liftFinset_image (Γ := Γ) J (by intro x _; exact Finset.mem_univ x)
  let CW := Γ.complementGraph.induced W hW
  have hJsub : J ⊆ Γ.verts := by intro x _; exact Finset.mem_univ x
  symm
  apply le_antisymm
  · -- Transversal -> coloring of the induced complement graph.
    obtain ⟨T, hTtrans, hTsub, hTcard⟩ :=
      exists_transversal_card_eq (H := H.partialHypergraph J)
        (fun i => hne i.val)
    have hTne : T.Nonempty := by
      obtain ⟨i0, hi0⟩ := hJ
      obtain ⟨z, hz⟩ := hTtrans ⟨i0, hi0⟩
      exact ⟨z, (Finset.mem_inter.mp hz).1⟩
    let x0 : V := hTne.choose
    have hx0T : x0 ∈ T := hTne.choose_spec
    obtain ⟨i0, hi0⟩ := hJ
    have hpick : ∀ i : ↥J, ∃ x : V, x ∈ T ∧ x ∈ H.edge i.val := by
      intro i
      obtain ⟨z, hz⟩ := hTtrans i
      exact ⟨z, (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩
    let pick : ↥J → V := fun i => Classical.choose (hpick i)
    have hpickT : ∀ i, pick i ∈ T := fun i => (Classical.choose_spec (hpick i)).1
    have hpickE : ∀ i, pick i ∈ H.edge i.val := fun i => (Classical.choose_spec (hpick i)).2
    let defaultColor : Fin T.card := T.equivFin ⟨x0, hx0T⟩
    let colOf : ↥J → Fin T.card := fun i => T.equivFin ⟨pick i, hpickT i⟩
    let c : ↥Γ.verts → Fin T.card := fun u =>
      if hu : u.val ∈ J then colOf ⟨u.val, hu⟩ else defaultColor
    have hc : CW.IsKColoring c := by
      intro q hqcard
      have hqvalJ : (q.val.val : Finset ↥Γ.verts) ⊆ W :=
        (pg_complement_inducedIndices_mem W q.val).mp q.property
      have hqvalcard : (q.val.val : Finset ↥Γ.verts).card = 2 := q.val.property.1
      have hedge : CW.edge q = (q.val.val : Finset ↥Γ.verts) := by
        change Γ.complementGraph.edge q.val ∩ W = (q.val.val : Finset ↥Γ.verts)
        exact Finset.inter_eq_left.mpr hqvalJ
      have hqcard2 : (CW.edge q).card = 2 := by rw [hedge]; exact hqvalcard
      obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp hqcard2
      have huW : u ∈ W := by
        have : u ∈ CW.edge q := by rw [hpair]; exact Finset.mem_insert_self u {v}
        exact hqvalJ (by rw [← hedge]; exact this)
      have hvW : v ∈ W := by
        have : v ∈ CW.edge q := by rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        exact hqvalJ (by rw [← hedge]; exact this)
      have huJ : u.val ∈ J := (Finset.mem_filter.mp huW).2
      have hvJ : v.val ∈ J := (Finset.mem_filter.mp hvW).2
      refine ⟨u, ?_, v, ?_, ?_⟩
      · rw [hpair]; exact Finset.mem_insert_self u {v}
      · rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      · intro hceq
        have hcU : c u = colOf ⟨u.val, huJ⟩ := dite_eq_left huJ
        have hcV : c v = colOf ⟨v.val, hvJ⟩ := dite_eq_left hvJ
        rw [hcU, hcV] at hceq
        have heqT : (⟨pick ⟨u.val, huJ⟩, hpickT ⟨u.val, huJ⟩⟩ : ↥T) =
            ⟨pick ⟨v.val, hvJ⟩, hpickT ⟨v.val, hvJ⟩⟩ :=
          T.equivFin.injective hceq
        have hpickEq : pick ⟨u.val, huJ⟩ = pick ⟨v.val, hvJ⟩ := by
          exact congrArg Subtype.val heqT
        have hinter : (H.edge u.val ∩ H.edge v.val).Nonempty := by
          refine ⟨pick ⟨u.val, huJ⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
          · exact hpickE ⟨u.val, huJ⟩
          · rw [hpickEq]
            exact hpickE ⟨v.val, hvJ⟩
        have huvval : u.val ≠ v.val := fun h => huv (Subtype.ext h)
        obtain ⟨p, hpu, hpv⟩ := exists_lineGraph_edge (H := H) huvval hinter
        have hpval : (p.val : Finset ι) = {u.val, v.val} :=
          lineGraph_edge_eq_pair p hpu hpv huvval
        have hpairVal : (q.val.val.image Subtype.val : Finset ι) = {u.val, v.val} := by
          rw [← hedge, hpair]
          simp
        have hprop := q.val.property.2
        exact hprop p (by rw [hpairVal]; exact hpval)
    have hχle : CW.chromaticNumber ≤ T.card := by
      refine chromaticNumber_min CW ⟨c, hc⟩
    -- it remains to show T.card = τ
    rw [← hTcard]
    -- first get χ(CW) ≤ T.card, then T.card ≤ χ?? Wait we need χ ≤ τ here, actually this proves χ≤τ; good.
    -- Need the reverse inequality separately; but we are inside the wrong direction!
    exact hχle
  · -- Coloring -> transversal, giving τ ≤ χ.
    have hCWverts : CW.verts.Nonempty := by
      obtain ⟨i0, hi0⟩ := hJ
      refine ⟨⟨i0, Finset.mem_univ i0⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩
    obtain ⟨c, hc⟩ := chromaticNumber_spec CW hCWverts
    let A : Fin CW.chromaticNumber → Finset ↥Γ.verts :=
      fun t => W.filter (fun u => c u = t)
    have hAsub : ∀ t, A t ⊆ W := fun t => Finset.filter_subset _ _
    have hAst : ∀ t, CW.IsStableSet (A t) := by
      intro t
      refine ⟨hAsub t, ?_⟩
      intro q hqsub
      have hqvalJ : (q.val.val : Finset ↥Γ.verts) ⊆ W :=
        (pg_complement_inducedIndices_mem W q.val).mp q.property
      have hqvalcard : (q.val.val : Finset ↥Γ.verts).card = 2 := q.val.property.1
      have hedge : CW.edge q = (q.val.val : Finset ↥Γ.verts) := by
        change Γ.complementGraph.edge q.val ∩ W = (q.val.val : Finset ↥Γ.verts)
        exact Finset.inter_eq_left.mpr hqvalJ
      have hqcard2 : (CW.edge q).card = 2 := by rw [hedge]; exact hqvalcard
      have hcardgt : 1 < (CW.edge q).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := hc q hcardgt
      have hxA : x ∈ A t := hqsub hx
      have hyA : y ∈ A t := hqsub hy
      have hcx : c x = t := (Finset.mem_filter.mp hxA).2
      have hcy : c y = t := (Finset.mem_filter.mp hyA).2
      exact hxy (hcx.trans hcy.symm)
    have hclique : ∀ t, (Γ.induced J hJsub).IsClique ((A t).image Subtype.val) := by
      intro t
      have hstable := hAst t
      have h := (pg_complement_stable_iff_clique (Γ := Γ) (lineGraph_isGraph H) hW
        hJsub (by rw [hWimage]) (hAsub t)).mp hstable
      exact h
    have hint : ∀ t, H.IsIntersectingFamily ((A t).image Subtype.val) := by
      intro t
      have hFJ : (A t).image Subtype.val ⊆ J := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨u, hu, rfl⟩ := hx
        exact (Finset.mem_filter.mp (hAsub t hu)).2
      have hcl : (H.lineGraph.induced J (Finset.subset_univ J)).IsClique
          ((A t).image Subtype.val) := hclique t
      exact isIntersectingFamily_of_isClique_lineGraph_induced H J hFJ hcl hne
    obtain ⟨i0, hi0⟩ := hJ
    obtain ⟨x0, hx0⟩ := hne i0
    have exists_common : ∀ t, (A t).Nonempty → ∃ x : V,
        x ∈ H.commonIntersection ((A t).image Subtype.val) := by
      intro t ht
      obtain ⟨x, hx⟩ := hhelly ((A t).image Subtype.val) (hint t)
      exact ⟨x, hx⟩
    let f : Fin CW.chromaticNumber → V := fun t =>
      if ht : (A t).Nonempty then Classical.choose (exists_common t ht) else x0
    have hf_common : ∀ t (ht : (A t).Nonempty),
        f t ∈ H.commonIntersection ((A t).image Subtype.val) := by
      intro t ht
      simp only [f, dite_eq_left ht]
      exact Classical.choose_spec (exists_common t ht)
    let T : Finset V := Finset.univ.image f
    have hTcard : T.card ≤ CW.chromaticNumber := by
      have h := Finset.card_image_le (f := f) (s := Finset.univ)
      simpa [T] using h
    have hTsub : T ⊆ (H.partialHypergraph J).verts := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨t, _, rfl⟩ := hx
      by_cases ht : (A t).Nonempty
      · obtain ⟨u, hu⟩ := ht
        have huW : u ∈ W := hAsub t hu
        have huJ : u.val ∈ J := (Finset.mem_filter.mp huW).2
        have huF : u.val ∈ (A t).image Subtype.val :=
          Finset.mem_image.mpr ⟨u, hu, rfl⟩
        have hmem := Finset.mem_filter.mp (hf_common t ⟨u, hu⟩) |>.2
        have hxedge : f t ∈ H.edge u.val := by
          have := hmem ⟨u.val, huF⟩
          simpa using this
        exact Finset.mem_biUnion.mpr ⟨u.val, huJ, hxedge⟩
      · have hfx : f t = x0 := by simp only [f, dite_eq_right ht]
        rw [hfx]
        exact Finset.mem_biUnion.mpr ⟨i0, hi0, hx0⟩
    have hTtrans : (H.partialHypergraph J).IsTransversal T := by
      intro i
      -- canonical vertex in W associated with i
      let u : ↥Γ.verts := ⟨i.val, Finset.mem_univ i.val⟩
      have huW : u ∈ W :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩
      let t : Fin CW.chromaticNumber := c u
      have huA : u ∈ A t :=
        Finset.mem_filter.mpr ⟨huW, rfl⟩
      have htne : (A t).Nonempty := ⟨u, huA⟩
      have hftCommon := hf_common t htne
      have hFmem : u.val ∈ (A t).image Subtype.val :=
        Finset.mem_image.mpr ⟨u, huA, rfl⟩
      have hftEdge : f t ∈ H.edge i.val := by
        have hmem := (Finset.mem_filter.mp hftCommon).2
        have := hmem ⟨u.val, hFmem⟩
        simpa [u] using this
      have hftT : f t ∈ T := Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
      exact ⟨f t, Finset.mem_inter.mpr ⟨hftT, hftEdge⟩⟩
    have htrans := transversalNumber_le_of_isTransversal hTsub hTtrans
    exact htrans.trans hTcard

omit [DecidableEq ι] in
/-- A normal hypergraph has no empty hyperedge (otherwise the singleton partial
hypergraph has `q = 1` and `Δ = 0`). -/
private lemma isNormalHypergraph_hasNoEmptyEdge {H : MultiHypergraph V ι}
    (hH : H.IsNormalHypergraph) : ∀ i, (H.edge i).Nonempty := by
  classical
  intro i
  by_contra hempty
  have hEq := hH {i}
  let H' := H.partialHypergraph ({i} : Finset ι)
  have hmax : H'.maxStarCard = 0 := by
    unfold maxStarCard
    have hverts : H'.verts = ∅ := by
      change ({i} : Finset ι).biUnion H.edge = ∅
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨j, hj, hxe⟩ := hx
      rw [Finset.mem_singleton] at hj
      subst hj
      exact hempty ⟨x, hxe⟩
    rw [hverts]
    simp
  have hχ0 : H'.chromaticIndex = 0 := by
    have : H'.chromaticIndex = H'.maxStarCard := hEq
    rw [this, hmax]
  obtain ⟨c, -⟩ := chromaticIndex_spec H'
  rw [hχ0] at c
  exact Fin.elim0 (c ⟨i, by simp⟩)

omit [DecidableEq ι] in
/-- The König property for all partial hypergraphs implies the Helly property
(for nonempty vertex set). -/
private lemma isHelly_of_forall_partial_hasKonigProperty {H : MultiHypergraph V ι}
    (hk : ∀ J : Finset ι, (H.partialHypergraph J).HasKonigProperty)
    (hne : ∀ i, (H.edge i).Nonempty)
    (hv : H.verts.Nonempty) : H.IsHelly := by
  classical
  intro F hF
  by_cases hFne : F.Nonempty
  · let HJ := H.partialHypergraph F
    have hK := hk F
    have hν_le1 : HJ.matchingNumber ≤ 1 := by
      unfold matchingNumber
      apply Finset.sup_le
      intro M hM
      obtain ⟨_, hMmatch⟩ := Finset.mem_filter.mp hM
      by_contra hgt
      push Not at hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
      have hdisj := hMmatch a ha b hb hab
      obtain ⟨z, hz⟩ := hF a.val a.property b.val b.property
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
    obtain ⟨i0, hi0⟩ := hFne
    have hν_ge1 : 1 ≤ HJ.matchingNumber := by
      have hM0 : HJ.IsMatching ({⟨i0, hi0⟩} : Finset ↥F) := by
        intro a ha b hb hab
        rw [Finset.mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hab
      have hle : (({⟨i0, hi0⟩} : Finset ↥F)).card ≤ HJ.matchingNumber := by
        unfold matchingNumber
        exact Finset.le_sup (f := Finset.card)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM0⟩)
      simpa using hle
    have hν1 : HJ.matchingNumber = 1 := le_antisymm hν_le1 hν_ge1
    have hτ1 : HJ.transversalNumber = 1 := by
      rw [← hK, hν1]
    obtain ⟨T, hTtrans, hTsub, hTcard⟩ :=
      exists_transversal_card_eq (H := HJ)
        (fun j : ↥F => by
          change (H.edge j.val).Nonempty
          exact hne j.val)
    have hTone : T.card = 1 := hTcard.trans hτ1
    obtain ⟨x, hxT⟩ := Finset.card_eq_one.mp hTone
    refine ⟨x, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · have hxTmem : x ∈ T := by
        rw [hxT]
        exact Finset.mem_singleton_self x
      have hxTverts : x ∈ HJ.verts := hTsub hxTmem
      change x ∈ F.biUnion H.edge at hxTverts
      rw [Finset.mem_biUnion] at hxTverts
      obtain ⟨i, _, hx⟩ := hxTverts
      exact H.edge_subset_verts i hx
    · intro j
      obtain ⟨z, hz⟩ := hTtrans j
      have hzT : z ∈ T := (Finset.mem_inter.mp hz).1
      have hzedge : z ∈ HJ.edge j := (Finset.mem_inter.mp hz).2
      have hzx : z = x := by
        rw [hxT] at hzT
        exact Finset.mem_singleton.mp hzT
      rw [hzx] at hzedge
      exact hzedge
  · have hFempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFne
    obtain ⟨v, hv_mem⟩ := hv
    refine ⟨v, Finset.mem_filter.mpr ⟨hv_mem, ?_⟩⟩
    intro j
    exact ((Finset.eq_empty_iff_forall_notMem.mp hFempty) j.val j.property).elim

omit [DecidableEq ι] in
/-- A hypergraph with an empty hyperedge fails the König property on the
singleton partial hypergraph generated by that edge. -/
private lemma emptyEdge_not_forall_partial_hasKonigProperty {H : MultiHypergraph V ι}
    {i : ι} (hi : H.edge i = ∅) :
    ¬ ∀ J : Finset ι, (H.partialHypergraph J).HasKonigProperty := by
  classical
  intro hK
  let H' := H.partialHypergraph ({i} : Finset ι)
  have hverts : H'.verts = ∅ := by
    change ({i} : Finset ι).biUnion H.edge = ∅
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨j, hj, hxe⟩ := hx
    rw [Finset.mem_singleton] at hj
    subst hj
    rw [hi] at hxe
    exact Finset.notMem_empty x hxe
  have hτ : H'.transversalNumber = 0 := by
    unfold transversalNumber
    have hfilt : (H'.verts.powerset.filter (fun B => H'.IsTransversal B)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro B hB
      have hTB : H'.IsTransversal B := (Finset.mem_filter.mp hB).2
      obtain ⟨z, hz⟩ := hTB ⟨i, by simp⟩
      have hzedge : z ∈ H'.edge ⟨i, by simp⟩ := (Finset.mem_inter.mp hz).2
      have hzedge' : z ∈ H.edge i := hzedge
      rw [hi] at hzedge'
      exact Finset.notMem_empty z hzedge'
    rw [hfilt]
    rfl
  have hM_univ : H'.IsMatching (Finset.univ : Finset ↥({i} : Finset ι)) := by
    intro a _ b _ hab
    exact absurd (Subtype.ext (by
      have ha : a.val = i := Finset.mem_singleton.mp a.property
      have hb : b.val = i := Finset.mem_singleton.mp b.property
      rw [ha, hb])) hab
  have hν_ge : 1 ≤ H'.matchingNumber := by
    have hcard : (Finset.univ : Finset ↥({i} : Finset ι)).card = 1 := by simp
    have hle : (Finset.univ : Finset ↥({i} : Finset ι)).card ≤ H'.matchingNumber := by
      unfold matchingNumber
      exact Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_univ⟩)
    omega
  have hν_le : H'.matchingNumber ≤ 1 := by
    unfold matchingNumber
    apply Finset.sup_le
    intro M _
    have hle := Finset.card_le_card (Finset.subset_univ M :
      M ⊆ (Finset.univ : Finset ↥({i} : Finset ι)))
    have hcard : (Finset.univ : Finset ↥({i} : Finset ι)).card = 1 := by simp
    omega
  have hν : H'.matchingNumber = 1 := le_antisymm hν_le hν_ge
  have hKonig : H'.HasKonigProperty := hK {i}
  unfold MultiHypergraph.HasKonigProperty at hKonig
  rw [hν, hτ] at hKonig
  omega

/-- Theorem 4.11 (§4.4, p. 69): a hypergraph is normal iff every partial
hypergraph has the König property (`ν = τ`). -/
@[bretto "B4.11-thm" (page := 69) (status := proved) (fidelity := faithful)]
theorem isNormalHypergraph_iff_forall_partial_hasKonigProperty
    (H : MultiHypergraph V ι) :
    H.IsNormalHypergraph ↔
      ∀ J : Finset ι, (H.partialHypergraph J).HasKonigProperty := by
  classical
  constructor
  · intro hH
    have hne := isNormalHypergraph_hasNoEmptyEdge hH
    by_cases hv : H.verts.Nonempty
    · have hHelly := IsNormalHypergraph.isHelly hH hv
      have hperfLine := (isNormalHypergraph_iff_isHelly_and_isPerfectGraph_lineGraph H hv hne).mp hH |>.2
      have hperfComp :=
        (isPerfectGraph_iff_isPerfectGraph_complementGraph (lineGraph_isGraph H)).mp hperfLine
      intro J
      by_cases hJ : J.Nonempty
      · let Γ := H.lineGraph
        let WJ : Finset ↥Γ.verts :=
          pg_liftFinset (Γ := Γ) J (by intro x _; exact Finset.mem_univ x)
        have hWJ : WJ ⊆ Γ.complementGraph.verts := Finset.subset_univ WJ
        have hWJimage : pg_imageVerts Γ WJ = J := by
          unfold pg_imageVerts
          exact pg_liftFinset_image (Γ := Γ) J (by intro x _; exact Finset.mem_univ x)
        have hJsubΓ : J ⊆ Γ.verts := by intro x _; exact Finset.mem_univ x
        have hτχ := transversalNumber_eq_chromaticNumber_complement_induced
          (H := H) hHelly hne J hJ
        have hmatch := matchingNumber_eq_stabilityNumber_lineGraph_induced H J
        have hclique := pg_complement_induced_cliqueNumber_eq (Γ := Γ)
          (lineGraph_isGraph H) (W := WJ) (Finset.subset_univ WJ)
        have hstabEq :
            (Γ.induced (pg_imageVerts Γ WJ) (pg_imageVerts_subset Γ WJ)).stabilityNumber =
              (H.lineGraph.induced J (Finset.subset_univ J)).stabilityNumber := by
          have h := pg_stabilityNumber_induced_congr (Γ := Γ) hWJimage
            (pg_imageVerts_subset Γ WJ) hJsubΓ
          refine h.trans ?_
          rfl
        have hcliqueJ : (Γ.complementGraph.induced WJ hWJ).cliqueNumber =
            (H.lineGraph.induced J (Finset.subset_univ J)).stabilityNumber :=
          hclique.trans hstabEq
        have hperfW := hperfComp WJ hWJ
        unfold MultiHypergraph.HasKonigProperty
        calc
          (H.partialHypergraph J).matchingNumber
              = (H.lineGraph.induced J (Finset.subset_univ J)).stabilityNumber := hmatch
          _ = (Γ.complementGraph.induced WJ hWJ).cliqueNumber := hcliqueJ.symm
          _ = (Γ.complementGraph.induced WJ hWJ).chromaticNumber := hperfW.symm
          _ = (H.partialHypergraph J).transversalNumber := hτχ.symm
      · have hJempty := Finset.not_nonempty_iff_eq_empty.mp hJ
        have hJidx : ¬ Nonempty ↥J := by
          rintro ⟨x⟩
          exact (Finset.eq_empty_iff_forall_notMem.mp hJempty) x.val x.property
        exact hasKonigProperty_of_isEmpty_index
          (H := H.partialHypergraph J) hJidx
    · have hvertsempty := Finset.not_nonempty_iff_eq_empty.mp hv
      have hι_empty : IsEmpty ι := by
        refine ⟨fun i => ?_⟩
        obtain ⟨x, hx⟩ := hne i
        have hx' : x ∈ H.verts := H.edge_subset_verts i hx
        rw [hvertsempty] at hx'
        exact Finset.notMem_empty x hx'
      intro J
      have hJidx : ¬ Nonempty ↥J := fun ⟨x⟩ => hι_empty.false x.val
      exact hasKonigProperty_of_isEmpty_index
        (H := H.partialHypergraph J) hJidx
  · intro hK
    have hne : ∀ i, (H.edge i).Nonempty := by
      intro i
      by_contra hni
      have hi : H.edge i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hni
      exact emptyEdge_not_forall_partial_hasKonigProperty hi hK
    by_cases hv : H.verts.Nonempty
    · have hHelly := isHelly_of_forall_partial_hasKonigProperty hK hne hv
      let Γ := H.lineGraph
      have hcompPerfect : Γ.complementGraph.IsPerfectGraph := by
        intro W hW
        by_cases hWempty : W = ∅
        · have hWverts : (Γ.complementGraph.induced W hW).verts = ∅ := hWempty
          have hχ0 := chromaticNumber_eq_zero_of_verts_empty _ hWverts
          have hωle := cliqueNumber_le_chromaticNumber (Γ.complementGraph.induced W hW)
          omega
        · have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWempty
          let J := pg_imageVerts Γ W
          have hJne : J.Nonempty := by
            obtain ⟨u, hu⟩ := hWne
            exact ⟨u.val, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
          let WJ : Finset ↥Γ.verts :=
            pg_liftFinset (Γ := Γ) J (by intro x _; exact Finset.mem_univ x)
          have hW_eq : W = WJ := by
            ext u
            constructor
            · intro hu
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
            · intro hu
              have huJ : u.val ∈ J := (Finset.mem_filter.mp hu).2
              change u.val ∈ pg_imageVerts Γ W at huJ
              unfold pg_imageVerts at huJ
              rw [Finset.mem_image] at huJ
              obtain ⟨v, hvW, hvu⟩ := huJ
              have hveq : v = u := Subtype.ext hvu
              subst hveq
              exact hvW
          have hC_same : pg_SameEdges (Γ.complementGraph.induced W hW)
              (Γ.complementGraph.induced WJ (Finset.subset_univ WJ)) := by
            refine ⟨hW_eq, ?_, ?_⟩
            · intro q1
              have hpJ : (q1.val.val : Finset ↥Γ.verts) ⊆ W :=
                (pg_complement_inducedIndices_mem W q1.val).mp q1.property
              have hpJ' : (q1.val.val : Finset ↥Γ.verts) ⊆ WJ := by
                rw [← hW_eq]
                exact hpJ
              let q2 : ↥(Γ.complementGraph.inducedIndices WJ) :=
                ⟨q1.val, (pg_complement_inducedIndices_mem WJ q1.val).mpr hpJ'⟩
              refine ⟨q2, ?_⟩
              have h1 : (Γ.complementGraph.induced W hW).edge q1 =
                  (q1.val.val : Finset ↥Γ.verts) := by
                change Γ.complementGraph.edge q1.val ∩ W = (q1.val.val : Finset ↥Γ.verts)
                exact Finset.inter_eq_left.mpr hpJ
              have h2 : (Γ.complementGraph.induced WJ (Finset.subset_univ WJ)).edge q2 =
                  (q1.val.val : Finset ↥Γ.verts) := by
                change Γ.complementGraph.edge q1.val ∩ WJ = (q1.val.val : Finset ↥Γ.verts)
                exact Finset.inter_eq_left.mpr hpJ'
              rw [h1, h2]
            · intro q2
              have hpJ' : (q2.val.val : Finset ↥Γ.verts) ⊆ WJ :=
                (pg_complement_inducedIndices_mem WJ q2.val).mp q2.property
              have hpJ : (q2.val.val : Finset ↥Γ.verts) ⊆ W := by
                rw [hW_eq]
                exact hpJ'
              let q1 : ↥(Γ.complementGraph.inducedIndices W) :=
                ⟨q2.val, (pg_complement_inducedIndices_mem W q2.val).mpr hpJ⟩
              refine ⟨q1, ?_⟩
              have h1 : (Γ.complementGraph.induced WJ (Finset.subset_univ WJ)).edge q2 =
                  (q2.val.val : Finset ↥Γ.verts) := by
                change Γ.complementGraph.edge q2.val ∩ WJ = (q2.val.val : Finset ↥Γ.verts)
                exact Finset.inter_eq_left.mpr hpJ'
              have h2 : (Γ.complementGraph.induced W hW).edge q1 =
                  (q2.val.val : Finset ↥Γ.verts) := by
                change Γ.complementGraph.edge q2.val ∩ W = (q2.val.val : Finset ↥Γ.verts)
                exact Finset.inter_eq_left.mpr hpJ
              rw [h1, h2]
          have hχC := pg_SameEdges.chromaticNumber_eq hC_same
          have hωC := pg_SameEdges.cliqueNumber_eq hC_same
          have hWJimage : pg_imageVerts Γ WJ = J := by
            unfold pg_imageVerts
            exact pg_liftFinset_image (Γ := Γ) J (by intro x _; exact Finset.mem_univ x)
          have hJsubΓ : J ⊆ Γ.verts := by intro x _; exact Finset.mem_univ x
          have hτχ := transversalNumber_eq_chromaticNumber_complement_induced
            (H := H) hHelly hne J hJne
          have hKJ := hK J
          have hmatch := matchingNumber_eq_stabilityNumber_lineGraph_induced H J
          have hclique := pg_complement_induced_cliqueNumber_eq (Γ := Γ)
            (lineGraph_isGraph H) (W := WJ) (Finset.subset_univ WJ)
          have hstabEq :
              (Γ.induced (pg_imageVerts Γ WJ) (pg_imageVerts_subset Γ WJ)).stabilityNumber =
                (H.lineGraph.induced J (Finset.subset_univ J)).stabilityNumber := by
            have h := pg_stabilityNumber_induced_congr (Γ := Γ) hWJimage
              (pg_imageVerts_subset Γ WJ) hJsubΓ
            refine h.trans ?_
            rfl
          have hcliqueJ : (Γ.complementGraph.induced WJ (Finset.subset_univ WJ)).cliqueNumber =
              (H.lineGraph.induced J (Finset.subset_univ J)).stabilityNumber :=
            hclique.trans hstabEq
          have hC2eq :
              (Γ.complementGraph.induced WJ (Finset.subset_univ WJ)).chromaticNumber =
                (Γ.complementGraph.induced WJ (Finset.subset_univ WJ)).cliqueNumber :=
            hτχ.symm.trans (hKJ.symm.trans (hmatch.trans hcliqueJ.symm))
          exact hχC.trans (hC2eq.trans hωC.symm)
      have hperfLine : Γ.IsPerfectGraph :=
        (isPerfectGraph_iff_isPerfectGraph_complementGraph (lineGraph_isGraph H)).mpr
          hcompPerfect
      exact (isNormalHypergraph_iff_isHelly_and_isPerfectGraph_lineGraph H hv hne).mpr
        ⟨hHelly, hperfLine⟩
    · have hvertsempty := Finset.not_nonempty_iff_eq_empty.mp hv
      have hι_empty : IsEmpty ι := by
        refine ⟨fun i => ?_⟩
        obtain ⟨x, hx⟩ := hne i
        have hx' : x ∈ H.verts := H.edge_subset_verts i hx
        rw [hvertsempty] at hx'
        exact Finset.notMem_empty x hx'
      intro J
      have hJidx : IsEmpty ↥J := ⟨fun x => hι_empty.false x.val⟩
      have hmax : (H.partialHypergraph J).maxStarCard = 0 := by
        unfold maxStarCard
        have hverts : (H.partialHypergraph J).verts = ∅ := by
          unfold partialHypergraph
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          rw [Finset.mem_biUnion] at hx
          obtain ⟨i, _, hxe⟩ := hx
          have hx' : x ∈ H.verts := H.edge_subset_verts i hxe
          rw [hvertsempty] at hx'
          exact Finset.notMem_empty x hx'
        rw [hverts]
        simp
      have hχ : (H.partialHypergraph J).chromaticIndex = 0 := by
        apply le_antisymm _ (Nat.zero_le _)
        apply chromaticIndex_min
        exact ⟨fun i => (hJidx.false i).elim, fun i => (hJidx.false i).elim⟩
      show (H.partialHypergraph J).chromaticIndex = (H.partialHypergraph J).maxStarCard
      rw [hχ, hmax]

/-- Cyclic successor on `Fin n`. -/
private def cycNext {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, hn⟩

private lemma cycNext_of_lt {n : ℕ} (hn : 0 < n) {i : Fin n}
    (h : i.val + 1 < n) : cycNext hn i = ⟨i.val + 1, h⟩ := by
  unfold cycNext
  rw [dite_eq_left h]

private lemma cycNext_of_not_lt {n : ℕ} (hn : 0 < n) {i : Fin n}
    (h : ¬ i.val + 1 < n) : cycNext hn i = ⟨0, hn⟩ := by
  unfold cycNext
  rw [dite_eq_right h]

private lemma cycNext_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    cycNext (by omega : 0 < n) i ≠ i := by
  intro hEq
  have hv := congrArg Fin.val hEq
  by_cases hlt : i.val + 1 < n
  · rw [cycNext_of_lt _ hlt] at hv
    simp at hv
  · have hle : n ≤ i.val + 1 := by omega
    have hi : i.val = n - 1 := by omega
    rw [cycNext_of_not_lt _ hlt] at hv
    simp at hv
    omega

private lemma two_coloring_adj_val {n : ℕ} (hn : 0 < n) {x y : Fin n}
    (h : y = cycNext hn x ∨ x = cycNext hn y) :
    y.val = x.val + 1 ∨ x.val = y.val + 1 ∨
      (x.val = 0 ∧ y.val = n - 1) ∨ (y.val = 0 ∧ x.val = n - 1) := by
  rcases h with rfl | rfl
  · by_cases hlt : x.val + 1 < n
    · rw [cycNext_of_lt _ hlt]
      left; rfl
    · have hx : x.val = n - 1 := by have := x.isLt; omega
      rw [cycNext_of_not_lt _ hlt]
      right; right; right
      exact ⟨rfl, hx⟩
  · by_cases hlt : y.val + 1 < n
    · rw [cycNext_of_lt _ hlt]
      right; left; rfl
    · have hy : y.val = n - 1 := by have := y.isLt; omega
      rw [cycNext_of_not_lt _ hlt]
      right; right; left
      exact ⟨rfl, hy⟩

/-- A cyclic sequence of three distinct positions in a cycle of length at least
four has a pair of non-consecutive positions. -/
private lemma exists_nonconsecutive_of_three {n : ℕ} (hn : 4 ≤ n)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (b ≠ cycNext (by omega : 0 < n) a ∧ a ≠ cycNext (by omega : 0 < n) b) ∨
    (c ≠ cycNext (by omega : 0 < n) a ∧ a ≠ cycNext (by omega : 0 < n) c) ∨
    (c ≠ cycNext (by omega : 0 < n) b ∧ b ≠ cycNext (by omega : 0 < n) c) := by
  by_contra h
  have hAB : b = cycNext (by omega : 0 < n) a ∨ a = cycNext (by omega : 0 < n) b := by
    by_cases hb : b = cycNext (by omega : 0 < n) a
    · exact Or.inl hb
    · right
      by_contra ha
      exact h (Or.inl ⟨hb, ha⟩)
  have hAC : c = cycNext (by omega : 0 < n) a ∨ a = cycNext (by omega : 0 < n) c := by
    by_cases hc : c = cycNext (by omega : 0 < n) a
    · exact Or.inl hc
    · right
      by_contra ha
      exact h (Or.inr (Or.inl ⟨hc, ha⟩))
  have hBC : c = cycNext (by omega : 0 < n) b ∨ b = cycNext (by omega : 0 < n) c := by
    by_cases hc : c = cycNext (by omega : 0 < n) b
    · exact Or.inl hc
    · right
      by_contra hb
      exact h (Or.inr (Or.inr ⟨hc, hb⟩))
  have h1 := two_coloring_adj_val (by omega : 0 < n) hAB
  have h2 := two_coloring_adj_val (by omega : 0 < n) hAC
  have h3 := two_coloring_adj_val (by omega : 0 < n) hBC
  have habv : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
  have hacv : a.val ≠ c.val := fun hv => hac (Fin.ext hv)
  have hbcv : b.val ≠ c.val := fun hv => hbc (Fin.ext hv)
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  rcases h1 with h1 | h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
    rcases h2 with h2 | h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
    rcases h3 with h3 | h3 | ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩ <;>
    omega

/-- A bicoloring of a cyclic sequence of odd length (`Fin n`) cannot change
colour at every cyclic step. -/
private lemma no_two_coloring_odd_cycle {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (c : Fin n → Fin 2)
    (hnext : ∀ i : Fin n, c i ≠ c (cycNext (by omega : 0 < n) i)) : False := by
  have hnpos : 0 < n := by omega
  have hflip : ∀ i : Fin n,
      (c (cycNext hnpos i)).val = 1 - (c i).val := by
    intro i
    have hne := hnext i
    have h1 := (c i).isLt
    have h2 := (c (cycNext hnpos i)).isLt
    have hneval : (c i).val ≠ (c (cycNext hnpos i)).val := fun hv =>
      hne (Fin.ext hv)
    omega
  have hpar : ∀ k (hk : k < n),
      (c ⟨k, hk⟩).val =
        (if Even k then (c ⟨0, hnpos⟩).val else 1 - (c ⟨0, hnpos⟩).val) := by
    intro k
    induction k with
    | zero =>
        intro hk
        simp
    | succ k ih =>
        intro hk
        have hklt : k < n := by omega
        have hk1 : k + 1 < n := hk
        have hnext_eq : cycNext hnpos ⟨k, hklt⟩ = ⟨k + 1, hk1⟩ := by
          rw [cycNext_of_lt _ (by simpa using hk1)]
        have hflipv := hflip ⟨k, hklt⟩
        rw [hnext_eq] at hflipv
        have ihv := ih hklt
        rw [ihv] at hflipv
        have h0 := (c ⟨0, hnpos⟩).isLt
        rcases Nat.even_or_odd k with hk_even | hk_odd
        · obtain ⟨t, ht⟩ := hk_even
          have hkEven : Even k := ⟨t, ht⟩
          have hk1_not : ¬ Even (k + 1) := by
            rintro ⟨s, hs⟩
            omega
          rw [ite_eq_left hkEven] at hflipv
          rw [hflipv, ite_eq_right hk1_not]
        · obtain ⟨t, ht⟩ := hk_odd
          have hk_not : ¬ Even k := by
            rintro ⟨s, hs⟩
            omega
          have hk1_even : Even (k + 1) := ⟨t + 1, by omega⟩
          rw [ite_eq_right hk_not] at hflipv
          rw [hflipv, ite_eq_left hk1_even]
          omega
  obtain ⟨t, ht⟩ := hodd
  let lastFin : Fin n := ⟨n - 1, by omega⟩
  have hevenlast : Even (n - 1) := ⟨t, by omega⟩
  have hparlast := hpar (n - 1) (by omega)
  rw [ite_eq_left hevenlast] at hparlast
  have hlastnext : cycNext hnpos lastFin = ⟨0, hnpos⟩ := by
    apply cycNext_of_not_lt
    simp [lastFin]
    omega
  have hne := hnext lastFin
  rw [hlastnext] at hne
  apply hne
  apply Fin.ext
  simpa [lastFin] using hparlast

/-- A bad odd cycle in the sense of Fournier–Las Vergnas / Sterboul: an odd
cyclic sequence of distinct vertices and edges, with consecutive edges meeting
in the standard cycle vertex and non-consecutive edges disjoint. -/
private structure BadOddCycle (H : MultiHypergraph V ι) where
  n : ℕ
  hn : 3 ≤ n
  hodd : Odd n
  v : Fin n → V
  e : Fin n → ι
  v_inj : Function.Injective v
  e_inj : Function.Injective e
  mem : ∀ i : Fin n, v i ∈ H.edge (e i)
  mem_next : ∀ i : Fin n,
    v (cycNext (by omega : 0 < n) i) ∈ H.edge (e i)
  inter : ∀ (i : Fin n) (hi : i.val + 1 < n),
    (H.edge (e i) ∩ H.edge (e ⟨i.val + 1, hi⟩)).card = 1
  disj : ∀ i j : Fin n, i ≠ j →
    j ≠ cycNext (by omega : 0 < n) i →
    i ≠ cycNext (by omega : 0 < n) j →
    Disjoint (H.edge (e i)) (H.edge (e j))

omit [DecidableEq ι] in
private lemma BadOddCycle.inter_eq_singleton {H : MultiHypergraph V ι}
    (β : BadOddCycle H) {i : Fin β.n} (hi : i.val + 1 < β.n) :
    H.edge (β.e i) ∩ H.edge (β.e ⟨i.val + 1, hi⟩) =
      {β.v (cycNext (by omega : 0 < β.n) i)} := by
  have hcyc : cycNext (by omega : 0 < β.n) i = ⟨i.val + 1, hi⟩ :=
    cycNext_of_lt _ hi
  have hmem2 : β.v ⟨i.val + 1, hi⟩ ∈ H.edge (β.e i) := by
    have := β.mem_next i
    rwa [hcyc] at this
  have hmem3 : β.v ⟨i.val + 1, hi⟩ ∈ H.edge (β.e ⟨i.val + 1, hi⟩) :=
    β.mem ⟨i.val + 1, hi⟩
  have hsub : ({β.v (cycNext (by omega : 0 < β.n) i)} :
      Finset V) ⊆ H.edge (β.e i) ∩ H.edge (β.e ⟨i.val + 1, hi⟩) := by
    rw [hcyc]
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    exact Finset.mem_inter.mpr ⟨hmem2, hmem3⟩
  have hcard := β.inter i hi
  have heq : ({β.v (cycNext (by omega : 0 < β.n) i)} : Finset V) =
      H.edge (β.e i) ∩ H.edge (β.e ⟨i.val + 1, hi⟩) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard, Finset.card_singleton]
  exact heq.symm

omit [DecidableEq ι] in
private lemma BadOddCycle.no_three_common {H : MultiHypergraph V ι}
    (β : BadOddCycle H) :
    ∀ a b c : Fin β.n, a ≠ b → a ≠ c → b ≠ c →
      ¬ ∃ x : V, x ∈ H.edge (β.e a) ∧ x ∈ H.edge (β.e b) ∧
        x ∈ H.edge (β.e c) := by
  intro a b c hab hac hbc hx
  obtain ⟨x, hxa, hxb, hxc⟩ := hx
  by_cases hn4 : 4 ≤ β.n
  · have hns := exists_nonconsecutive_of_three hn4 hab hac hbc
    rcases hns with ⟨hba, hab'⟩ | ⟨hca, hac'⟩ | ⟨hcb, hbc'⟩
    · exact Finset.disjoint_left.mp (β.disj a b hab hba hab') hxa hxb
    · exact Finset.disjoint_left.mp (β.disj a c hac hca hac') hxa hxc
    · exact Finset.disjoint_left.mp (β.disj b c hbc hcb hbc') hxb hxc
  · have hn3 : β.n = 3 := by omega
    -- in a 3-cycle the three distinct positions cover all of `Fin β.n`
    let i0 : Fin β.n := ⟨0, by omega⟩
    let i1 : Fin β.n := ⟨1, by omega⟩
    let i2 : Fin β.n := ⟨2, by omega⟩
    have hcardS : ({a, b, c} : Finset (Fin β.n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    have hSsub : ({a, b, c} : Finset (Fin β.n)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hcardS, Fintype.card_fin]
      exact hn3.symm
    have hcover : ∀ i : Fin β.n, i = a ∨ i = b ∨ i = c := by
      intro i
      have hi : i ∈ ({a, b, c} : Finset (Fin β.n)) := by
        rw [hSsub]
        exact Finset.mem_univ i
      simpa using hi
    have hmem_all : ∀ i : Fin β.n, x ∈ H.edge (β.e i) := by
      intro i
      rcases hcover i with rfl | rfl | rfl
      · exact hxa
      · exact hxb
      · exact hxc
    have hi01 : i0.val + 1 < β.n := by simp [i0]; omega
    have hi12 : i1.val + 1 < β.n := by simp [i1]; omega
    have hcyc0 : cycNext (by omega : 0 < β.n) i0 = i1 := by
      apply cycNext_of_lt _ hi01
    have hcyc1 : cycNext (by omega : 0 < β.n) i1 = i2 := by
      apply cycNext_of_lt _ hi12
    have heq01 := β.inter_eq_singleton (i := i0) hi01
    have heq12 := β.inter_eq_singleton (i := i1) hi12
    rw [hcyc0] at heq01
    rw [hcyc1] at heq12
    have hx01 : x ∈ H.edge (β.e i0) ∩ H.edge (β.e i1) :=
      Finset.mem_inter.mpr ⟨hmem_all i0, hmem_all i1⟩
    have hx12 : x ∈ H.edge (β.e i1) ∩ H.edge (β.e i2) :=
      Finset.mem_inter.mpr ⟨hmem_all i1, hmem_all i2⟩
    rw [heq01] at hx01
    rw [heq12] at hx12
    have hx1 : x = β.v i1 := Finset.mem_singleton.mp hx01
    have hx2 : x = β.v i2 := Finset.mem_singleton.mp hx12
    have hv_eq : β.v i1 = β.v i2 := hx1.symm.trans hx2
    have hidx : i1 = i2 := β.v_inj hv_eq
    have hvaleq : (1 : ℕ) = 2 := congrArg Fin.val hidx
    omega

omit [DecidableEq ι] in
private lemma BadOddCycle.positions_card_le_two {H : MultiHypergraph V ι}
    (β : BadOddCycle H) (x : V) :
    (Finset.univ.filter (fun i : Fin β.n => x ∈ H.edge (β.e i))).card ≤ 2 := by
  by_contra h
  have h2 : 2 < (Finset.univ.filter
      (fun i : Fin β.n => x ∈ H.edge (β.e i))).card := not_le.mp h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card.mp h2
  have hxa : x ∈ H.edge (β.e a) := (Finset.mem_filter.mp ha).2
  have hxb : x ∈ H.edge (β.e b) := (Finset.mem_filter.mp hb).2
  have hxc : x ∈ H.edge (β.e c) := (Finset.mem_filter.mp hc).2
  exact β.no_three_common a b c hab hac hbc ⟨x, hxa, hxb, hxc⟩

/-- A normal hypergraph contains no bad odd cycle: on the partial hypergraph
of the cycle edges, the maximum star cardinality is at most `2`, while an odd
cycle needs at least `3` hyperedge colours. -/
private theorem isNormalHypergraph_not_badOddCycle {H : MultiHypergraph V ι}
    (hH : H.IsNormalHypergraph) : ¬ Nonempty (BadOddCycle H) := by
  classical
  rintro ⟨β⟩
  let J : Finset ι := Finset.univ.image β.e
  let invPos : ↥J → Fin β.n := fun j =>
    Classical.choose (Finset.mem_image.mp j.property)
  have hinvPos : ∀ j, β.e (invPos j) = j.val := fun j =>
    (Classical.choose_spec (Finset.mem_image.mp j.property)).2
  have hinv_inj : Function.Injective invPos := by
    intro j k hjk
    apply Subtype.ext
    have h1 := hinvPos j
    have h2 := hinvPos k
    rw [← h1, ← h2, hjk]
  have hmax : (H.partialHypergraph J).maxStarCard ≤ 2 := by
    unfold maxStarCard
    apply Finset.sup_le
    intro x _
    have himg_sub : ((H.partialHypergraph J).star x).image invPos ⊆
        Finset.univ.filter (fun i : Fin β.n => x ∈ H.edge (β.e i)) := by
      intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hxedge : x ∈ H.edge j.val := by
        rw [MultiHypergraph.star] at hj
        exact (Finset.mem_filter.mp hj).2
      rw [hinvPos j]
      exact hxedge
    have hcard := Finset.card_le_card himg_sub
    have hcardimg : (((H.partialHypergraph J).star x).image invPos).card =
        ((H.partialHypergraph J).star x).card :=
      Finset.card_image_of_injective _ hinv_inj
    have hpos := β.positions_card_le_two x
    omega
  have hq_le2 : (H.partialHypergraph J).chromaticIndex ≤ 2 := by
    have hEq : (H.partialHypergraph J).chromaticIndex =
        (H.partialHypergraph J).maxStarCard := hH J
    exact hEq.trans_le hmax
  obtain ⟨c, hc⟩ := HasHyperedgeKColoring.mono hq_le2
    (chromaticIndex_spec (H.partialHypergraph J))
  let idx : Fin β.n → ↥J := fun i =>
    ⟨β.e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let f : Fin β.n → Fin 2 := fun i => c (idx i)
  have hnpos : 0 < β.n := Nat.lt_of_lt_of_le (by norm_num) β.hn
  have hn2 : 2 ≤ β.n := le_trans (by norm_num) β.hn
  apply no_two_coloring_odd_cycle β.hn β.hodd f
  intro i
  have hne_idx : idx i ≠ idx (cycNext hnpos i) := by
    intro hEq
    have hval := congrArg Subtype.val hEq
    have heqpos := β.e_inj hval
    exact (cycNext_ne_self hn2 i).symm heqpos
  have hinter : ((H.partialHypergraph J).edge (idx i) ∩
      (H.partialHypergraph J).edge (idx (cycNext hnpos i))).Nonempty := by
    refine ⟨β.v (cycNext hnpos i), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · change β.v (cycNext hnpos i) ∈ H.edge (β.e i)
      exact β.mem_next i
    · change β.v (cycNext hnpos i) ∈ H.edge (β.e (cycNext hnpos i))
      exact β.mem _
  exact hc (idx i) (idx (cycNext hnpos i)) hne_idx hinter

/-- Colour flip on `Fin 2`. -/
private def flip2 (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

private lemma flip2_ne (a : Fin 2) : flip2 a ≠ a := by
  fin_cases a <;> decide

private lemma flip2_inj : Function.Injective flip2 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [flip2] at h ⊢

/-- Colour of `v` after flipping all vertices in `S` relative to `c0`. -/
private def colorOf (c0 : V → Fin 2) (S : Finset V) (v : V) : Fin 2 :=
  if v ∈ S then flip2 (c0 v) else c0 v

private lemma colorOf_pos {c0 : V → Fin 2} {S : Finset V} {v : V} (hv : v ∈ S) :
    colorOf c0 S v = flip2 (c0 v) := by
  simp [colorOf, hv]

private lemma colorOf_neg {c0 : V → Fin 2} {S : Finset V} {v : V} (hv : v ∉ S) :
    colorOf c0 S v = c0 v := by
  simp [colorOf, hv]

private lemma colorOf_insert_self {c0 : V → Fin 2} {S : Finset V} {w : V} (hw : w ∉ S) :
    colorOf c0 (insert w S) w = flip2 (colorOf c0 S w) := by
  rw [colorOf_pos (Finset.mem_insert_self w S), colorOf_neg hw]

private lemma colorOf_insert_of_ne {c0 : V → Fin 2} {S : Finset V} {w v : V} (hv : v ≠ w) :
    colorOf c0 (insert w S) v = colorOf c0 S v := by
  have hmem : v ∈ insert w S ↔ v ∈ S := by simp [hv]
  simp only [colorOf]
  by_cases h : v ∈ S
  · simp [h, hmem.mpr h]
  · have hnot : v ∉ insert w S := by
      rw [hmem]
      exact h
    simp [h, hnot]

/-- State of the depth-first recolouring algorithm: flipped vertex set `S`,
stack length `len`, stack vertices `sv`, and parent stack edges `se`. -/
private structure AlgoState (V : Type u) (ι : Type v) (N : ℕ) where
  S : Finset V
  len : ℕ
  sv : Fin (N + 1) → V
  se : Fin (N + 1) → ι

/-- Invertible stack invariant of the Fournier–Las Vergnas recolouring
algorithm. The stack is indexed bottom (0) to top (`len - 1`). -/
private structure AlgoInv (H : MultiHypergraph V ι) (N : ℕ)
    (i0 : ι) (x0 : V) (c0 : V → Fin 2) (st : AlgoState V ι N) : Prop where
  hlenN : st.len ≤ N
  len_le_S : st.len ≤ st.S.card
  S_sub : st.S ⊆ H.verts
  bot_v : 0 < st.len → st.sv ⟨0, Nat.succ_pos N⟩ = x0
  bot_e : 0 < st.len → st.se ⟨0, Nat.succ_pos N⟩ = i0
  stack_sub : ∀ (i : ℕ) (hi : i < st.len), st.sv ⟨i, by omega⟩ ∈ st.S
  stack_nodup : ∀ (i j : ℕ) (hi : i < st.len) (hj : j < st.len),
    st.sv ⟨i, by omega⟩ = st.sv ⟨j, by omega⟩ → i = j
  edge_mem : ∀ (i : ℕ) (hi : i < st.len),
    st.sv ⟨i, by omega⟩ ∈ H.edge (st.se ⟨i, by omega⟩)
  edge_prev : ∀ (i : ℕ) (hi : i + 1 < st.len),
    st.sv ⟨i, by omega⟩ ∈ H.edge (st.se ⟨i + 1, by omega⟩)
  unique_col : ∀ (i : ℕ) (hi : i < st.len) (y : V),
    y ∈ H.edge (st.se ⟨i, by omega⟩) →
    colorOf c0 st.S y = colorOf c0 st.S (st.sv ⟨i, by omega⟩) →
    y = st.sv ⟨i, by omega⟩
  adj_inter : ∀ (i : ℕ) (hi : i + 1 < st.len),
    H.edge (st.se ⟨i, by omega⟩) ∩ H.edge (st.se ⟨i + 1, by omega⟩) =
      {st.sv ⟨i, by omega⟩}
  nonconsec_disj : ∀ (i j : ℕ) (hi : i < st.len) (hj : j < st.len),
    (i + 1 < j ∨ j + 1 < i) →
    Disjoint (H.edge (st.se ⟨i, by omega⟩)) (H.edge (st.se ⟨j, by omega⟩))
  adj_col : ∀ (i : ℕ) (hi : i + 1 < st.len),
    colorOf c0 st.S (st.sv ⟨i, by omega⟩) ≠
      colorOf c0 st.S (st.sv ⟨i + 1, by omega⟩)
  e0_inter_S : st.S ∩ H.edge i0 = {x0}
  edge_inj : ∀ (i j : ℕ) (hi : i < st.len) (hj : j < st.len),
    st.se ⟨i, by omega⟩ = st.se ⟨j, by omega⟩ → i = j
  cover_bad : ∀ (j : ι), 1 < (H.edge j).card →
    (∀ x ∈ H.edge j, ∀ y ∈ H.edge j, colorOf c0 st.S x = colorOf c0 st.S y) →
    ∃ (i : ℕ) (hi : i < st.len), st.sv ⟨i, by omega⟩ ∈ H.edge j

private def algoInit (V : Type u) (ι : Type v) (N : ℕ) (i0 : ι) (x0 : V) :
    AlgoState V ι N where
  S := {x0}
  len := 1
  sv := fun _ => x0
  se := fun _ => i0

private lemma algoInit_inv {H : MultiHypergraph V ι} {i0 : ι} {x0 : V}
    {c0 : V → Fin 2}
    (hx0 : x0 ∈ H.edge i0)
    (hc0_mono : ∀ x ∈ H.edge i0, ∀ y ∈ H.edge i0, c0 x = c0 y)
    (hc0_other : ∀ j : ι, j ≠ i0 → 1 < (H.edge j).card →
      ∃ x ∈ H.edge j, ∃ y ∈ H.edge j, c0 x ≠ c0 y) :
    AlgoInv H H.verts.card i0 x0 c0
      (algoInit V ι H.verts.card i0 x0) := by
  classical
  refine
    { hlenN := ?_
      len_le_S := ?_
      S_sub := ?_
      bot_v := ?_
      bot_e := ?_
      stack_sub := ?_
      stack_nodup := ?_
      edge_mem := ?_
      edge_prev := ?_
      unique_col := ?_
      adj_inter := ?_
      nonconsec_disj := ?_
      adj_col := ?_
      e0_inter_S := ?_
      edge_inj := ?_
      cover_bad := ?_ }
  · have hpos : 0 < H.verts.card :=
      Finset.card_pos.mpr ⟨x0, H.edge_subset_verts i0 hx0⟩
    simpa [algoInit] using hpos
  · simp [algoInit]
  · intro z hz
    have hz' : z ∈ ({x0} : Finset V) := by simpa [algoInit] using hz
    rw [Finset.mem_singleton] at hz'
    subst hz'
    exact H.edge_subset_verts i0 hx0
  · intro _; rfl
  · intro _; rfl
  · intro i hi
    have hi0 : i = 0 := by simp [algoInit] at hi; omega
    subst hi0
    simp [algoInit]
  · intro i j hi hj heq
    simp [algoInit] at hi hj
    omega
  · intro i hi
    have hi0 : i = 0 := by simp [algoInit] at hi; omega
    subst hi0
    simpa [algoInit] using hx0
  · intro i hi
    simp [algoInit] at hi
  · intro i hi y hy hcol
    have hi0 : i = 0 := by simp [algoInit] at hi; omega
    subst hi0
    by_cases hyx : y = x0
    · exact hyx
    · exfalso
      have hyS : y ∉ ({x0} : Finset V) := by simp [hyx]
      have hxS : x0 ∈ ({x0} : Finset V) := by simp
      have hcol' : c0 y = flip2 (c0 x0) := by
        simpa [algoInit, colorOf, hyS, hxS] using hcol
      have hmono := hc0_mono x0 hx0 y hy
      have hfix : flip2 (c0 x0) = c0 x0 := by rw [← hcol', hmono]
      exact flip2_ne (c0 x0) hfix
  · intro i hi
    simp [algoInit] at hi
  · intro i j hi hj hcon
    simp [algoInit] at hi hj
    omega
  · intro i hi
    simp [algoInit] at hi
  · ext z
    constructor
    · intro hz
      exact (Finset.mem_inter.mp hz).1
    · intro hz
      have hzx : z = x0 := Finset.mem_singleton.mp hz
      rw [hzx]
      exact Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x0, hx0⟩
  · intro i j hi hj heq
    simp [algoInit] at hi hj
    omega
  · intro j hjcard hmono
    have hx0edge : x0 ∈ H.edge j := by
      by_contra hnot
      have hmono_c0 : ∀ x ∈ H.edge j, ∀ y ∈ H.edge j, c0 x = c0 y := by
        intro x hx y hy
        have hxS : x ∉ ({x0} : Finset V) := by
          rintro hxS
          have hxe : x = x0 := Finset.mem_singleton.mp hxS
          subst x
          exact hnot hx
        have hyS : y ∉ ({x0} : Finset V) := by
          rintro hyS
          have hye : y = x0 := Finset.mem_singleton.mp hyS
          subst y
          exact hnot hy
        have h := hmono x hx y hy
        simpa [algoInit, colorOf, hxS, hyS] using h
      by_cases hji : j = i0
      · subst hji
        exact hnot hx0
      · obtain ⟨x, hx, y, hy, hxy⟩ := hc0_other j hji hjcard
        exact hxy (hmono_c0 x hx y hy)
    refine ⟨0, ?_, ?_⟩
    · simp [algoInit]
    · simpa [algoInit] using hx0edge

private def algoPop {N : ℕ} (st : AlgoState V ι N) : AlgoState V ι N :=
  { st with len := st.len - 1 }

omit [DecidableEq ι] in
private lemma algoPop_inv {H : MultiHypergraph V ι} {N : ℕ} {i0 : ι} {x0 : V}
    {c0 : V → Fin 2} {st : AlgoState V ι N}
    (hinv : AlgoInv H N i0 x0 c0 st) (hlenpos : 0 < st.len)
    (htop_good : ∀ (j : ι), 1 < (H.edge j).card →
      (∀ x ∈ H.edge j, ∀ y ∈ H.edge j,
        colorOf c0 st.S x = colorOf c0 st.S y) →
      st.sv ⟨st.len - 1,
        Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le st.len 1) hinv.hlenN)⟩ ∉
        H.edge j) :
    AlgoInv H N i0 x0 c0 (algoPop st) := by
  classical
  have hk := hinv.hlenN
  refine
    { hlenN := by
        change st.len - 1 ≤ N
        exact Nat.le_trans (Nat.sub_le st.len 1) hinv.hlenN
      len_le_S := by
        change st.len - 1 ≤ st.S.card
        exact Nat.le_trans (Nat.sub_le st.len 1) hinv.len_le_S
      S_sub := hinv.S_sub
      bot_v := ?_
      bot_e := ?_
      stack_sub := ?_
      stack_nodup := ?_
      edge_mem := ?_
      edge_prev := ?_
      unique_col := ?_
      adj_inter := ?_
      nonconsec_disj := ?_
      adj_col := ?_
      e0_inter_S := hinv.e0_inter_S
      edge_inj := ?_
      cover_bad := ?_ }
  · intro hpos
    have hpos' : 0 < st.len := by simp [algoPop] at hpos; omega
    simpa [algoPop] using hinv.bot_v hpos'
  · intro hpos
    have hpos' : 0 < st.len := by simp [algoPop] at hpos; omega
    simpa [algoPop] using hinv.bot_e hpos'
  · intro i hi
    have hi' : i < st.len := by simp [algoPop] at hi; omega
    simpa [algoPop] using hinv.stack_sub i hi'
  · intro i j hi hj heq
    have hi' : i < st.len := by simp [algoPop] at hi; omega
    have hj' : j < st.len := by simp [algoPop] at hj; omega
    exact hinv.stack_nodup i j hi' hj' (by simpa [algoPop] using heq)
  · intro i hi
    have hi' : i < st.len := by simp [algoPop] at hi; omega
    simpa [algoPop] using hinv.edge_mem i hi'
  · intro i hi
    have hi' : i + 1 < st.len := by simp [algoPop] at hi; omega
    simpa [algoPop] using hinv.edge_prev i hi'
  · intro i hi y hy hcol
    have hi' : i < st.len := by simp [algoPop] at hi; omega
    exact hinv.unique_col i hi' y (by simpa [algoPop] using hy)
      (by simpa [algoPop] using hcol)
  · intro i hi
    have hi' : i + 1 < st.len := by simp [algoPop] at hi; omega
    simpa [algoPop] using hinv.adj_inter i hi'
  · intro i j hi hj hcon
    have hi' : i < st.len := by simp [algoPop] at hi; omega
    have hj' : j < st.len := by simp [algoPop] at hj; omega
    exact hinv.nonconsec_disj i j hi' hj' hcon
  · intro i hi
    have hi' : i + 1 < st.len := by simp [algoPop] at hi; omega
    simpa [algoPop] using hinv.adj_col i hi'
  · intro i j hi hj heq
    have hi' : i < st.len := by simp [algoPop] at hi; omega
    have hj' : j < st.len := by simp [algoPop] at hj; omega
    exact hinv.edge_inj i j hi' hj' (by simpa [algoPop] using heq)
  · intro j hjcard hmono
    obtain ⟨i, hi, hmem⟩ := hinv.cover_bad j hjcard (by simpa [algoPop] using hmono)
    have hine : i ≠ st.len - 1 := by
      intro hEq
      subst hEq
      exact htop_good j hjcard (by simpa [algoPop] using hmono) hmem
    have hi' : i < st.len - 1 := by omega
    refine ⟨i, by simp [algoPop]; omega, ?_⟩
    simpa [algoPop] using hmem

private def algoPush {N : ℕ} (st : AlgoState V ι N) (e : ι) (w : V)
    (hidx : st.len < N) : AlgoState V ι N where
  S := insert w st.S
  len := st.len + 1
  sv := Function.update st.sv ⟨st.len, Nat.lt_succ_of_lt hidx⟩ w
  se := Function.update st.se ⟨st.len, Nat.lt_succ_of_lt hidx⟩ e

omit [Fintype ι] [DecidableEq ι] in
private lemma algoPush_sv_of_lt {N : ℕ} {st : AlgoState V ι N} {e : ι} {w : V}
    {hidx : st.len < N} {i : ℕ} (hi : i < st.len) :
    (algoPush st e w hidx).sv ⟨i, by omega⟩ = st.sv ⟨i, by omega⟩ := by
  unfold algoPush
  apply Function.update_of_ne
  intro hEq
  have hv := congrArg Fin.val hEq
  simp at hv
  omega

omit [Fintype ι] [DecidableEq ι] in
private lemma algoPush_se_of_lt {N : ℕ} {st : AlgoState V ι N} {e : ι} {w : V}
    {hidx : st.len < N} {i : ℕ} (hi : i < st.len) :
    (algoPush st e w hidx).se ⟨i, by omega⟩ = st.se ⟨i, by omega⟩ := by
  unfold algoPush
  apply Function.update_of_ne
  intro hEq
  have hv := congrArg Fin.val hEq
  simp at hv
  omega

omit [Fintype ι] [DecidableEq ι] in
private lemma algoPush_sv_self {N : ℕ} {st : AlgoState V ι N} {e : ι} {w : V}
    {hidx : st.len < N} :
    (algoPush st e w hidx).sv ⟨st.len, by omega⟩ = w := by
  unfold algoPush
  simp

omit [Fintype ι] [DecidableEq ι] in
private lemma algoPush_se_self {N : ℕ} {st : AlgoState V ι N} {e : ι} {w : V}
    {hidx : st.len < N} :
    (algoPush st e w hidx).se ⟨st.len, by omega⟩ = e := by
  unfold algoPush
  simp

private lemma flip2_eq_of_ne {a b : Fin 2} (h : a ≠ b) : b = flip2 a := by
  fin_cases a <;> fin_cases b <;> simp [flip2] at h ⊢

private lemma flip2_flip2 (a : Fin 2) : flip2 (flip2 a) = a := by
  fin_cases a <;> decide

omit [DecidableEq ι] in
/-- Key disjointness step of the algorithm: after flipping a vertex `w` in a
monochromatic edge `e` at the top of the stack, `e` is disjoint from all
older stack edges except the immediate predecessor, since an intersection
would either contradict the alternating stack colours or produce a bad odd
cycle. -/
private lemma push_edge_disjoint_of_nonconsec {H : MultiHypergraph V ι}
    {N : ℕ} {i0 : ι} {x0 : V} {c0 : V → Fin 2} {st : AlgoState V ι N}
    (hNoBad : ¬ Nonempty (BadOddCycle H))
    (hinv : AlgoInv H N i0 x0 c0 st) (hcard0 : 1 < (H.edge i0).card)
    (e : ι)
    (hmono_e : ∀ x ∈ H.edge e, ∀ y ∈ H.edge e,
      colorOf c0 st.S x = colorOf c0 st.S y)
    (hve : st.sv ⟨st.len - 1,
      Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le st.len 1) hinv.hlenN)⟩ ∈
      H.edge e)
    {j : ℕ} (hj1 : j + 1 < st.len) :
    Disjoint (H.edge e)
      (H.edge (st.se ⟨j, Nat.lt_succ_of_le (Nat.le_trans
        (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self j) hj1)) hinv.hlenN)⟩)) := by
  classical
  have hlenN := hinv.hlenN
  let topIdx : Fin (N + 1) :=
    ⟨st.len - 1, Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le st.len 1) hlenN)⟩
  let topv : V := st.sv topIdx
  have htop_lt : st.len - 1 < st.len := by omega
  have hve' : topv ∈ H.edge e := by simpa [topv, topIdx] using hve
  let seTop : ι := st.se topIdx
  have htop_inter : H.edge seTop ∩ H.edge e = {topv} := by
    have hsub : H.edge seTop ∩ H.edge e ⊆ {topv} := by
      intro z hz
      obtain ⟨hzse, hze⟩ := Finset.mem_inter.mp hz
      have hcol : colorOf c0 st.S z = colorOf c0 st.S topv :=
        hmono_e z hze topv hve'
      have huniq := hinv.unique_col (st.len - 1) htop_lt z
        (by simpa [seTop, topIdx] using hzse)
        (by simpa [topv, topIdx] using hcol)
      have hzeq : z = topv := by simpa [topv, topIdx] using huniq
      simp [hzeq]
    have hmem : topv ∈ H.edge seTop ∩ H.edge e := by
      refine Finset.mem_inter.mpr ⟨?_, hve'⟩
      have := hinv.edge_mem (st.len - 1) htop_lt
      simpa [seTop, topIdx, topv] using this
    exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
  have htopv_not_sej : ∀ l (hl : l < st.len - 1),
      topv ∉ H.edge (st.se ⟨l, (by omega : l < N + 1)⟩) := by
    intro l hl hmem
    have hl' : l < st.len := by omega
    have hmem_top : topv ∈ H.edge seTop := by
      have := hinv.edge_mem (st.len - 1) htop_lt
      simpa [seTop, topIdx, topv] using this
    by_cases hadj : l + 1 = st.len - 1
    · have hadjint := hinv.adj_inter l (by omega)
      have hmemint : topv ∈ H.edge (st.se ⟨l, (by omega : l < N + 1)⟩) ∩
          H.edge (st.se ⟨l + 1, (by omega : l + 1 < N + 1)⟩) := by
        refine Finset.mem_inter.mpr ⟨hmem, ?_⟩
        have hidx : (⟨l + 1, (by omega : l + 1 < N + 1)⟩ : Fin (N + 1)) =
            topIdx := Fin.ext (by simp [topIdx]; omega)
        have : H.edge (st.se ⟨l + 1, (by omega : l + 1 < N + 1)⟩) =
            H.edge seTop := by rw [hidx]
        rw [this]
        exact hmem_top
      rw [hadjint] at hmemint
      have htopv_eq : topv = st.sv ⟨l, (by omega : l < N + 1)⟩ :=
        Finset.mem_singleton.mp hmemint
      have hlnat := hinv.stack_nodup l (st.len - 1) hl' htop_lt
        (by simpa [topIdx, topv] using htopv_eq.symm)
      omega
    · have hdisj_old := hinv.nonconsec_disj l (st.len - 1) hl' htop_lt
        (Or.inl (by omega))
      exact Finset.disjoint_left.mp hdisj_old hmem hmem_top

  by_contra hdisj
  rw [Finset.not_disjoint_iff] at hdisj
  let X : Finset (Fin (N + 1)) := Finset.univ.filter fun i =>
    i.val + 1 < st.len ∧ (H.edge e ∩ H.edge (st.se i)).Nonempty
  have hXne : X.Nonempty := by
    let idxj : Fin (N + 1) := ⟨j, by omega⟩
    refine ⟨idxj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simpa [idxj] using hj1
    · obtain ⟨y, hy1, hy2⟩ := hdisj
      exact ⟨y, Finset.mem_inter.mpr ⟨hy1, by simpa [idxj] using hy2⟩⟩
  let jmax : Fin (N + 1) := X.max' hXne
  let j0 : ℕ := jmax.val
  have hj0_def : j0 = jmax.val := rfl
  have hjmax_mem : jmax ∈ X := Finset.max'_mem X hXne
  obtain ⟨_, hj0_succ, hzj0_inter⟩ := Finset.mem_filter.mp hjmax_mem
  have hj0_lt : j0 < st.len := by omega
  obtain ⟨z, hz_inter⟩ := hzj0_inter
  obtain ⟨hz_e, hz_sej0⟩ := Finset.mem_inter.mp hz_inter
  change z ∈ H.edge (st.se jmax) at hz_sej0
  have hmax_empty : ∀ (l : ℕ) (hl1 : j0 < l) (hlsucc : l + 1 < st.len),
      ¬ (H.edge e ∩
        H.edge (st.se ⟨l, by omega⟩)).Nonempty := by
    intro l hj0l hlsucc hne
    let idxl : Fin (N + 1) := ⟨l, by omega⟩
    have hidxl : idxl ∈ X := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simpa [idxl] using hlsucc
      · simpa [idxl] using hne
    have hle : idxl ≤ jmax := Finset.le_max' X idxl hidxl
    have hleval : l ≤ j0 := hle
    omega
  have hz_not_stack : ∀ (l : ℕ) (hl1 : j0 ≤ l) (hllt : l < st.len),
      z ≠ st.sv ⟨l, (by omega : l < N + 1)⟩ := by
    intro l hlj0 hllt heq
    by_cases hl_eq : l = j0
    · subst l
      have hz_next : z ∈ H.edge (st.se ⟨j0 + 1,
          (by omega : j0 + 1 < N + 1)⟩) := by
        rw [heq]
        simpa using hinv.edge_prev j0 hj0_succ
      by_cases hnext_nonlast : j0 + 2 < st.len
      · exact hmax_empty (j0 + 1) (by omega) hnext_nonlast
          ⟨z, Finset.mem_inter.mpr ⟨hz_e, hz_next⟩⟩
      · have hj0last : j0 = st.len - 2 := by omega
        have hidx_next_top : (⟨j0 + 1,
            (by omega : j0 + 1 < N + 1)⟩ : Fin (N + 1)) = topIdx :=
          Fin.ext (by simp [topIdx]; omega)
        have hz_topedge : z ∈ H.edge seTop := by
          have : H.edge (st.se ⟨j0 + 1,
              (by omega : j0 + 1 < N + 1)⟩) = H.edge seTop := by
            rw [hidx_next_top]
          rw [← this]
          exact hz_next
        have hz_top : z = topv := by
          have hmem : z ∈ H.edge seTop ∩ H.edge e := Finset.mem_inter.mpr ⟨hz_topedge, hz_e⟩
          rw [htop_inter] at hmem
          exact Finset.mem_singleton.mp hmem
        have hsv_eq : st.sv ⟨j0, (by omega : j0 < N + 1)⟩ = topv := by
          rw [← heq, hz_top]
        have hlnat := hinv.stack_nodup j0 (st.len - 1) hj0_lt htop_lt
          (by simpa [topIdx, topv] using hsv_eq)
        omega
    · have hlj0' : j0 < l := by omega
      by_cases hllast : l = st.len - 1
      · subst l
        have hz_top : z = topv := by
          have hz_topedge : z ∈ H.edge seTop := by
            rw [heq]
            have := hinv.edge_mem (st.len - 1) htop_lt
            simpa [seTop, topIdx, topv] using this
          have hmem : z ∈ H.edge seTop ∩ H.edge e := Finset.mem_inter.mpr ⟨hz_topedge, hz_e⟩
          rw [htop_inter] at hmem
          exact Finset.mem_singleton.mp hmem
        have hmemj0 : topv ∈ H.edge (st.se jmax) := by rw [← hz_top]; exact hz_sej0
        -- convert `st.se jmax` to the Nat-indexed stack edge at `j0`
        have hmemj0' : topv ∈ H.edge (st.se ⟨j0,
            (by omega : j0 < N + 1)⟩) := by
          simpa [jmax, j0] using hmemj0
        exact htopv_not_sej j0 (by omega) hmemj0'
      · have hllt' : l < st.len := by omega
        have hnext_lt : l + 1 < st.len := by omega
        have hz_sel : z ∈ H.edge (st.se ⟨l, (by omega : l < N + 1)⟩) := by
          rw [heq]
          exact hinv.edge_mem l hllt'
        exact hmax_empty l hlj0' hnext_lt ⟨z, Finset.mem_inter.mpr ⟨hz_e, hz_sel⟩⟩
  -- colors on stack alternate
  have hstep : ∀ (l : ℕ) (hl : l + 1 < st.len),
      colorOf c0 st.S (st.sv ⟨l + 1, (by omega : l + 1 < N + 1)⟩) =
        flip2 (colorOf c0 st.S (st.sv ⟨l, (by omega : l < N + 1)⟩)) := by
    intro l hl
    exact flip2_eq_of_ne (hinv.adj_col l hl)
  have hpar : ∀ (d l : ℕ) (hl : l + d < st.len),
      colorOf c0 st.S (st.sv ⟨l + d, (by omega : l + d < N + 1)⟩) =
        if Even d then colorOf c0 st.S (st.sv ⟨l, (by omega : l < N + 1)⟩)
        else flip2 (colorOf c0 st.S (st.sv ⟨l, (by omega : l < N + 1)⟩)) := by
    intro d
    induction d with
    | zero =>
        intro l hl
        simp
    | succ d ih =>
        intro l hl
        have hld : l + d < st.len := by omega
        have hprev := ih l hld
        have hnext := hstep (l + d) (by omega)
        have hidx : l + (d + 1) = (l + d) + 1 := by omega
        have hidxFin : (⟨l + (d + 1), (by omega : l + (d + 1) < N + 1)⟩ : Fin (N + 1)) =
            ⟨(l + d) + 1, (by omega : (l + d) + 1 < N + 1)⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidxFin]
        rw [hnext, hprev]
        rcases Nat.even_or_odd d with hd | hd
        · obtain ⟨t, ht⟩ := hd
          have hdEven : Even d := ⟨t, ht⟩
          have hd1Not : ¬ Even (d + 1) := by
            rintro ⟨s, hs⟩; omega
          rw [ite_eq_left hdEven, ite_eq_right hd1Not]
        · obtain ⟨t, ht⟩ := hd
          have hdNot : ¬ Even d := by
            rintro ⟨s, hs⟩; omega
          have hd1Even : Even (d + 1) := ⟨t + 1, by omega⟩
          rw [ite_eq_right hdNot, flip2_flip2, ite_eq_left hd1Even]
  have hz_col_ne : colorOf c0 st.S z ≠
      colorOf c0 st.S (st.sv ⟨j0, (by omega : j0 < N + 1)⟩) := by
    intro heq
    have huniq := hinv.unique_col j0 hj0_lt z
      (by simpa [jmax, j0] using hz_sej0) heq
    exact hz_not_stack j0 (le_refl j0) hj0_lt huniq
  have hz_col_top : colorOf c0 st.S z = colorOf c0 st.S topv :=
    hmono_e z hz_e topv hve'
  have hd_odd : Odd (st.len - 1 - j0) := by
    have hpar' := hpar (st.len - 1 - j0) j0 (by omega)
    have hidxFin : (⟨j0 + (st.len - 1 - j0), (by omega : j0 + (st.len - 1 - j0) < N + 1)⟩ : Fin (N + 1)) =
        ⟨st.len - 1, (by omega : st.len - 1 < N + 1)⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidxFin] at hpar'
    have hne_top : colorOf c0 st.S (st.sv ⟨st.len - 1,
        (by omega : st.len - 1 < N + 1)⟩) ≠
        colorOf c0 st.S (st.sv ⟨j0, (by omega : j0 < N + 1)⟩) := by
      rw [show st.sv ⟨st.len - 1, (by omega : st.len - 1 < N + 1)⟩ = topv by
        simp [topv, topIdx]]
      rw [← hz_col_top]
      exact hz_col_ne
    rw [hpar'] at hne_top
    by_contra hnotodd
    have heven : Even (st.len - 1 - j0) := Nat.not_odd_iff_even.mp hnotodd
    rw [ite_eq_left heven] at hne_top
    exact hne_top rfl
  let n : ℕ := st.len - j0 + 1
  have hn_def : n = st.len - j0 + 1 := rfl
  have hn3 : 3 ≤ n := by omega
  have hodd_n : Odd n := by
    obtain ⟨t, ht⟩ := hd_odd
    exact ⟨t + 1, by omega⟩
  have hnpos : 0 < n := by omega
  let eC : Fin n → ι := fun a =>
    if h : a.val < st.len - j0 then
      st.se ⟨j0 + a.val, (by omega : _ < N + 1)⟩
    else e
  let vC : Fin n → V := fun a =>
    if h0 : a.val = 0 then z
    else st.sv ⟨j0 + a.val - 1, (by
      have ha := a.isLt
      dsimp [n] at ha
      omega : j0 + a.val - 1 < N + 1)⟩
  have hvC_zero : vC ⟨0, hnpos⟩ = z := by simp [vC]
  have hvC_pos : ∀ a : Fin n, a.val ≠ 0 →
      vC a = st.sv ⟨j0 + a.val - 1, (by
        have ha := a.isLt
        dsimp [n] at ha
        omega : j0 + a.val - 1 < N + 1)⟩ := by
    intro a ha
    unfold vC
    rw [dite_eq_right ha]
  have heC_lt : ∀ a : Fin n, a.val < st.len - j0 →
      eC a = st.se ⟨j0 + a.val, (by
        have ha := a.isLt
        dsimp [n] at ha
        omega : j0 + a.val < N + 1)⟩ := by
    intro a h
    simp [eC, h]
  have heC_last : eC ⟨n - 1, by omega⟩ = e := by
    unfold eC
    have hnot : ¬ (n - 1 < st.len - j0) := by dsimp [n]; omega
    simp [hnot]
  have hcyc_last : cycNext hnpos ⟨n - 1, by omega⟩ = ⟨0, hnpos⟩ := by
    apply cycNext_of_not_lt
    intro hlt
    have hval : (⟨n - 1, by omega⟩ : Fin n).val = n - 1 := rfl
    rw [hval] at hlt
    omega
  have hvC_inj : Function.Injective vC := by
    intro a b hab
    by_cases ha0 : a.val = 0
    · by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · exfalso
        have hbpos := hvC_pos b hb0
        have hvab : z = st.sv ⟨j0 + b.val - 1, (by
            have hb := b.isLt; dsimp [n] at hb; omega : j0 + b.val - 1 < N + 1)⟩ := by
          have ha_eq0 : a = ⟨0, hnpos⟩ := Fin.ext ha0
          rw [← hvC_zero, ← ha_eq0]
          rw [hab, hbpos]
        have hje : b.val ≤ n - 1 := by have := b.isLt; omega
        have hjrange : b.val - 1 < st.len - j0 := by
          have := b.isLt; dsimp [n] at this; omega
        exact hz_not_stack (j0 + b.val - 1) (by omega)
          (by dsimp [n] at hje; omega) hvab
    · by_cases hb0 : b.val = 0
      · exfalso
        have hapos := hvC_pos a ha0
        have hvab : z = st.sv ⟨j0 + a.val - 1, (by
            have ha := a.isLt; dsimp [n] at ha; omega : j0 + a.val - 1 < N + 1)⟩ := by
          have hb_eq0 : b = ⟨0, hnpos⟩ := Fin.ext hb0
          rw [← hvC_zero, ← hb_eq0]
          rw [← hab, hapos]
        exact hz_not_stack (j0 + a.val - 1) (by omega)
          (by have := a.isLt; dsimp [n] at this; omega) hvab
      · have hapos := hvC_pos a ha0
        have hbpos := hvC_pos b hb0
        rw [hapos, hbpos] at hab
        have hidx := hinv.stack_nodup (j0 + a.val - 1) (j0 + b.val - 1)
          (by have := a.isLt; dsimp [n] at this; omega)
          (by have := b.isLt; dsimp [n] at this; omega) hab
        exact Fin.ext (by omega)
  have old_card : ∀ l (hl : l < st.len),
      1 < (H.edge (st.se ⟨l, by omega⟩)).card := by
    intro l hl
    by_cases hl0 : l = 0
    · subst l
      have hbote : st.se ⟨0, by omega⟩ = i0 := by
        have := hinv.bot_e (show 0 < st.len by omega)
        simpa using this
      rw [hbote]
      exact hcard0
    · have hprev := hinv.edge_prev (l - 1) (by omega : l - 1 + 1 < st.len)
      have hidxprev : (⟨l - 1 + 1, by omega⟩ : Fin (N + 1)) = ⟨l, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hmem1 : st.sv ⟨l - 1, by omega⟩ ∈ H.edge (st.se ⟨l, by omega⟩) := by
        have hswap : H.edge (st.se ⟨l - 1 + 1, by omega⟩) =
            H.edge (st.se ⟨l, by omega⟩) := by rw [hidxprev]
        rw [← hswap]
        exact hprev
      have hmem2 := hinv.edge_mem l hl
      have hne : st.sv ⟨l - 1, by omega⟩ ≠ st.sv ⟨l, by omega⟩ := by
        intro heq
        have := hinv.stack_nodup (l - 1) l (by omega) hl heq
        omega
      exact Finset.one_lt_card.mpr ⟨st.sv ⟨l - 1, by omega⟩, hmem1,
        st.sv ⟨l, by omega⟩, hmem2, hne⟩
  have old_nonmono : ∀ l (hl : l < st.len),
      ¬ (∀ x ∈ H.edge (st.se ⟨l, by omega⟩),
          ∀ y ∈ H.edge (st.se ⟨l, by omega⟩),
          colorOf c0 st.S x = colorOf c0 st.S y) := by
    intro l hl hmono
    have hcard := old_card l hl
    have hsub : H.edge (st.se ⟨l, by omega⟩) ⊆ {st.sv ⟨l, by omega⟩} := by
      intro y hy
      have h1 := hmono y hy (st.sv ⟨l, by omega⟩) (hinv.edge_mem l hl)
      have hyun := hinv.unique_col l hl y hy h1
      simp [hyun]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  have heC_inj : Function.Injective eC := by
    intro a b hab
    by_cases ha_last : a.val = n - 1
    · by_cases hb_last : b.val = n - 1
      · exact Fin.ext (by omega)
      · exfalso
        have hb_lt : b.val < st.len - j0 := by
          have := b.isLt; dsimp [n] at this; omega
        have ha_eq : eC a = e := by
          have ha' : a = ⟨n - 1, by omega⟩ := Fin.ext ha_last
          rw [ha']; exact heC_last
        have hb_eq : eC b = st.se ⟨j0 + b.val, by omega⟩ := heC_lt b hb_lt
        rw [ha_eq, hb_eq] at hab
        have hmono_l : ∀ x ∈ H.edge (st.se ⟨j0 + b.val, by omega⟩),
            ∀ y ∈ H.edge (st.se ⟨j0 + b.val, by omega⟩),
            colorOf c0 st.S x = colorOf c0 st.S y := by
          have h := hmono_e
          rw [hab] at h
          exact h
        exact old_nonmono (j0 + b.val) (by omega) hmono_l
    · by_cases hb_last : b.val = n - 1
      · exfalso
        have ha_lt : a.val < st.len - j0 := by
          have := a.isLt; dsimp [n] at this; omega
        have hb_eq : eC b = e := by
          have hb' : b = ⟨n - 1, by omega⟩ := Fin.ext hb_last
          rw [hb']; exact heC_last
        have ha_eq : eC a = st.se ⟨j0 + a.val, by omega⟩ := heC_lt a ha_lt
        rw [ha_eq, hb_eq] at hab
        have hmono_l : ∀ x ∈ H.edge (st.se ⟨j0 + a.val, by omega⟩),
            ∀ y ∈ H.edge (st.se ⟨j0 + a.val, by omega⟩),
            colorOf c0 st.S x = colorOf c0 st.S y := by
          have h := hmono_e
          rw [← hab] at h
          exact h
        exact old_nonmono (j0 + a.val) (by omega) hmono_l
      · have ha_lt : a.val < st.len - j0 := by
          have := a.isLt; dsimp [n] at this; omega
        have hb_lt : b.val < st.len - j0 := by
          have := b.isLt; dsimp [n] at this; omega
        rw [heC_lt a ha_lt, heC_lt b hb_lt] at hab
        have hidx := hinv.edge_inj (j0 + a.val) (j0 + b.val) (by omega) (by omega) hab
        exact Fin.ext (by omega)
  let β : BadOddCycle H :=
    { n := n
      hn := hn3
      hodd := hodd_n
      v := vC
      e := eC
      v_inj := hvC_inj
      e_inj := heC_inj
      mem := by
        intro a
        by_cases hlt : a.val < st.len - j0
        · have he := heC_lt a hlt
          by_cases ha0 : a.val = 0
          · have hv : vC a = z := by
              unfold vC
              rw [dite_eq_left ha0]
            have hse : (⟨j0 + a.val, by omega⟩ : Fin (N + 1)) = jmax :=
              Fin.ext (by dsimp; omega)
            rw [hv, he, hse]
            exact hz_sej0
          · have hv := hvC_pos a ha0
            have hmem := hinv.edge_prev (j0 + a.val - 1) (by omega)
            have hidx : (⟨j0 + a.val - 1 + 1, by omega⟩ : Fin (N + 1)) =
                ⟨j0 + a.val, by omega⟩ := Fin.ext (by dsimp; omega)
            have hswap : H.edge (st.se ⟨j0 + a.val - 1 + 1, by omega⟩) =
                H.edge (st.se ⟨j0 + a.val, by omega⟩) := by rw [hidx]
            rw [hv, he]
            rw [← hswap]
            exact hmem
        · have haeq : a.val = st.len - j0 := by
            have ha := a.isLt; dsimp [n] at ha; omega
          have halast : a = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp [n]; omega)
          have he : eC a = e := by rw [halast]; exact heC_last
          have hv : vC a = topv := by
            have h0 : a.val ≠ 0 := by omega
            rw [hvC_pos a h0]
            congr 1
            apply Fin.ext
            simp [j0, topIdx]
            dsimp [n] at haeq
            omega
          rw [he, hv]
          exact hve'
      mem_next := by
        intro a
        by_cases hlt : a.val < st.len - j0
        · have he := heC_lt a hlt
          have ha_next_lt : a.val + 1 < n := by
            have ha := a.isLt; omega
          have hcyc_eq : cycNext hnpos a = ⟨a.val + 1, ha_next_lt⟩ :=
            cycNext_of_lt hnpos ha_next_lt
          rw [hcyc_eq]
          have hbound : j0 + a.val < st.len := by omega
          have hvnext : vC ⟨a.val + 1, ha_next_lt⟩ =
              st.sv ⟨j0 + a.val,
                Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hbound) hlenN)⟩ := by
            have hnonzero : a.val + 1 ≠ 0 := by omega
            rw [hvC_pos _ hnonzero]
            apply congrArg st.sv
            apply Fin.ext
            dsimp
          rw [hvnext, he]
          exact hinv.edge_mem (j0 + a.val) (by omega)
        · have haeq : a.val = st.len - j0 := by
            have ha := a.isLt; dsimp [n] at ha; omega
          have halast : a = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp [n]; omega)
          have hcyc0 : cycNext hnpos a = ⟨0, hnpos⟩ := by
            rw [halast]; exact hcyc_last
          have he : eC a = e := by rw [halast]; exact heC_last
          rw [hcyc0, hvC_zero, he]
          exact hz_e
      inter := by
        intro a ha_n
        have ha_lt : a.val < st.len - j0 := by
          have ha := a.isLt; dsimp [n] at ha; omega
        have he_a := heC_lt a ha_lt
        by_cases hnext_lt : a.val + 1 < st.len - j0
        · have he_anext := heC_lt ⟨a.val + 1, ha_n⟩ hnext_lt
          have hidxnext : (⟨j0 + (a.val + 1), by omega⟩ : Fin (N + 1)) =
              ⟨j0 + a.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hset : H.edge (st.se ⟨j0 + (a.val + 1), by omega⟩) =
              H.edge (st.se ⟨j0 + a.val + 1, by omega⟩) := by rw [hidxnext]
          rw [he_a, he_anext, hset]
          have hadj := hinv.adj_inter (j0 + a.val) (by omega : j0 + a.val + 1 < st.len)
          rw [hadj]
          simp
        · have hnext_eq : a.val + 1 = st.len - j0 := by omega
          have ha_idx_top : (⟨j0 + a.val, by omega⟩ : Fin (N + 1)) = topIdx :=
            Fin.ext (by simp [topIdx]; omega)
          have hanext_last : (⟨a.val + 1, ha_n⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
            Fin.ext (by dsimp [n]; omega)
          have he_anext : eC ⟨a.val + 1, ha_n⟩ = e := by
            rw [hanext_last]; exact heC_last
          have he_a' : eC a = st.se topIdx := by
            rw [he_a]
            rw [ha_idx_top]
          rw [he_a', he_anext, htop_inter]
          simp
      disj := by
        intro i j hij hjnext hinext
        by_cases hi_last : i.val = n - 1
        · have he_i : eC i = e := by
            have hi' : i = ⟨n - 1, by omega⟩ := Fin.ext hi_last
            rw [hi']; exact heC_last
          have hj_ne_last : j.val ≠ n - 1 := by
            intro hj
            exact hij (Fin.ext (by omega))
          have hj_lt : j.val < st.len - j0 := by
            have := j.isLt; dsimp [n] at this; omega
          have he_j := heC_lt j hj_lt
          have hcycj : cycNext hnpos j = ⟨j.val + 1, by
              have := j.isLt; dsimp [n] at this; omega⟩ :=
            cycNext_of_lt hnpos (by have := j.isLt; dsimp [n] at this; omega)
          have hj_pos : 0 < j.val := by
            by_contra h0
            have hj0 : j.val = 0 := by omega
            have hcyc_i : cycNext hnpos i = ⟨0, hnpos⟩ := by
              have hi' : i = ⟨n - 1, by omega⟩ := Fin.ext hi_last
              rw [hi']
              exact hcyc_last
            exact hjnext (by rw [hcyc_i]; exact Fin.ext hj0)
          have hj_not_prev : j.val ≠ n - 2 := by
            intro hprev
            have hcycj_eq : cycNext hnpos j = i := by
              rw [hcycj]
              exact Fin.ext (by dsimp; omega)
            exact hinext hcycj_eq.symm
          have hj_range : j0 < j0 + j.val ∧ j0 + j.val + 1 < st.len := by
            have := j.isLt; dsimp [n] at this; omega
          rw [he_i, he_j]
          rw [Finset.disjoint_left]
          intro z hze hzj
          have hnez : (H.edge e ∩
              H.edge (st.se ⟨j0 + j.val, by omega⟩)).Nonempty :=
            ⟨z, Finset.mem_inter.mpr ⟨hze, hzj⟩⟩
          exact hmax_empty (j0 + j.val) hj_range.1 hj_range.2 hnez
        · by_cases hj_last : j.val = n - 1
          · have he_j : eC j = e := by
              have hj' : j = ⟨n - 1, by omega⟩ := Fin.ext hj_last
              rw [hj']; exact heC_last
            have hi_lt : i.val < st.len - j0 := by
              have := i.isLt; dsimp [n] at this; omega
            have he_i := heC_lt i hi_lt
            have hcyci : cycNext hnpos i = ⟨i.val + 1, by
                have := i.isLt; dsimp [n] at this; omega⟩ :=
              cycNext_of_lt hnpos (by have := i.isLt; dsimp [n] at this; omega)
            have hi_pos : 0 < i.val := by
              by_contra h0
              have hi0 : i.val = 0 := by omega
              have hcyc_j : cycNext hnpos j = ⟨0, hnpos⟩ := by
                have hj' : j = ⟨n - 1, by omega⟩ := Fin.ext hj_last
                rw [hj']
                exact hcyc_last
              exact hinext (by rw [hcyc_j]; exact Fin.ext hi0)
            have hi_not_prev : i.val ≠ n - 2 := by
              intro hprev
              have hcyci_eq : cycNext hnpos i = j := by
                rw [hcyci]
                exact Fin.ext (by dsimp; omega)
              exact hjnext hcyci_eq.symm
            have hi_range : j0 < j0 + i.val ∧ j0 + i.val + 1 < st.len := by
              have := i.isLt; dsimp [n] at this; omega
            rw [he_i, he_j]
            rw [Finset.disjoint_right]
            intro z hze hzi
            have hnez : (H.edge e ∩
                H.edge (st.se ⟨j0 + i.val, by omega⟩)).Nonempty :=
              ⟨z, Finset.mem_inter.mpr ⟨hze, hzi⟩⟩
            exact hmax_empty (j0 + i.val) hi_range.1 hi_range.2 hnez
          · have hi_lt : i.val < st.len - j0 := by
              have := i.isLt; dsimp [n] at this; omega
            have hj_lt : j.val < st.len - j0 := by
              have := j.isLt; dsimp [n] at this; omega
            have he_i := heC_lt i hi_lt
            have he_j := heC_lt j hj_lt
            have hcyci : cycNext hnpos i = ⟨i.val + 1, by
                have := i.isLt; dsimp [n] at this; omega⟩ :=
              cycNext_of_lt hnpos (by have := i.isLt; dsimp [n] at this; omega)
            have hcycj : cycNext hnpos j = ⟨j.val + 1, by
                have := j.isLt; dsimp [n] at this; omega⟩ :=
              cycNext_of_lt hnpos (by have := j.isLt; dsimp [n] at this; omega)
            have hji : j.val ≠ i.val + 1 := by
              intro h
              apply hjnext
              rw [hcyci]; exact Fin.ext h
            have hij' : i.val ≠ j.val + 1 := by
              intro h
              apply hinext
              rw [hcycj]; exact Fin.ext h
            have hdist : j0 + i.val + 1 < j0 + j.val ∨
                j0 + j.val + 1 < j0 + i.val := by omega
            rw [he_i, he_j]
            exact hinv.nonconsec_disj (j0 + i.val) (j0 + j.val)
              (by omega) (by omega) hdist }
  exact hNoBad ⟨β⟩

omit [DecidableEq ι] in
/-- Pushing a new vertex `w` (of a monochromatic edge `e` containing the
stack top) and flipping it preserves the stack invariant. -/
private lemma algoPush_inv {H : MultiHypergraph V ι}
    {N : ℕ} {i0 : ι} {x0 : V} {c0 : V → Fin 2} {st : AlgoState V ι N}
    (hNoBad : ¬ Nonempty (BadOddCycle H))
    (hinv : AlgoInv H N i0 x0 c0 st) (hcard0 : 1 < (H.edge i0).card)
    (hlenpos : 0 < st.len)
    (e : ι) (_hcard_e : 1 < (H.edge e).card)
    (hmono_e : ∀ x ∈ H.edge e, ∀ y ∈ H.edge e,
      colorOf c0 st.S x = colorOf c0 st.S y)
    (hve : st.sv ⟨st.len - 1,
      Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le st.len 1) hinv.hlenN)⟩ ∈
      H.edge e)
    (w : V) (hwe : w ∈ H.edge e) (hwS : w ∉ st.S)
    (hidx : st.len < N) :
    AlgoInv H N i0 x0 c0 (algoPush st e w hidx) := by
  classical
  have hlenN := hinv.hlenN
  have hlenS := hinv.len_le_S
  have hlen_push : (algoPush st e w hidx).len = st.len + 1 := rfl
  have hS_push : (algoPush st e w hidx).S = insert w st.S := rfl
  let topIdx : Fin (N + 1) :=
    ⟨st.len - 1, Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le st.len 1) hlenN)⟩
  let topv : V := st.sv topIdx
  have htop_lt : st.len - 1 < st.len := by omega
  have hve' : topv ∈ H.edge e := by simpa [topv, topIdx] using hve
  have htopv_S : topv ∈ st.S := by
    have := hinv.stack_sub (st.len - 1) htop_lt
    simpa [topv, topIdx] using this
  let seTop : ι := st.se topIdx
  have htop_inter : H.edge seTop ∩ H.edge e = {topv} := by
    have hsub : H.edge seTop ∩ H.edge e ⊆ {topv} := by
      intro z hz
      obtain ⟨hzse, hze⟩ := Finset.mem_inter.mp hz
      have hcol : colorOf c0 st.S z = colorOf c0 st.S topv :=
        hmono_e z hze topv hve'
      have huniq := hinv.unique_col (st.len - 1) htop_lt z
        (by simpa [seTop, topIdx] using hzse)
        (by simpa [topv, topIdx] using hcol)
      have hzeq : z = topv := by simpa [topv, topIdx] using huniq
      simp [hzeq]
    have hmem : topv ∈ H.edge seTop ∩ H.edge e := by
      refine Finset.mem_inter.mpr ⟨?_, hve'⟩
      have := hinv.edge_mem (st.len - 1) htop_lt
      simpa [seTop, topIdx, topv] using this
    exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
  have hw_not_top : w ∉ H.edge seTop := by
    intro hwtop
    have hmem : w ∈ H.edge seTop ∩ H.edge e := Finset.mem_inter.mpr ⟨hwtop, hwe⟩
    rw [htop_inter] at hmem
    have hwv : w = topv := Finset.mem_singleton.mp hmem
    exact hwS (hwv ▸ htopv_S)
  have hdisj_new : ∀ (j : ℕ) (hj : j + 1 < st.len),
      Disjoint (H.edge e) (H.edge (st.se ⟨j, by omega⟩)) := by
    intro j hj
    simpa using push_edge_disjoint_of_nonconsec hNoBad hinv hcard0 e hmono_e hve hj
  have h_w_not_old : ∀ (j : ℕ) (hj : j < st.len),
      w ∉ H.edge (st.se ⟨j, by omega⟩) := by
    intro j hj hmem
    by_cases hlast : j = st.len - 1
    · subst j
      have hidxeq : (⟨st.len - 1, (by omega : st.len - 1 < N + 1)⟩ : Fin (N + 1)) = topIdx :=
        Fin.ext (by simp [topIdx])
      have hmemtop : w ∈ H.edge seTop := by
        have : H.edge (st.se ⟨st.len - 1, (by omega : st.len - 1 < N + 1)⟩) =
            H.edge seTop := by rw [hidxeq]
        rw [← this]
        exact hmem
      exact hw_not_top hmemtop
    · have hlt : j + 1 < st.len := by omega
      exact Finset.disjoint_left.mp (hdisj_new j hlt) hwe hmem
  have htopv_ne_w : topv ≠ w := fun h => hwS (h ▸ htopv_S)
  have htopv_not_edge_e_other : ∀ y ∈ H.edge e, y = topv ∨
      colorOf c0 st.S y = colorOf c0 st.S topv := by
    intro y hy; exact Or.inr (hmono_e y hy topv hve')
  have old_card : ∀ (l : ℕ) (hl : l < st.len),
      1 < (H.edge (st.se ⟨l, by omega⟩)).card := by
    intro l hl
    by_cases hl0 : l = 0
    · subst l
      have hbote : st.se ⟨0, by omega⟩ = i0 := by
        have := hinv.bot_e hlenpos
        simpa using this
      rw [hbote]
      exact hcard0
    · have hprev := hinv.edge_prev (l - 1) (by omega : l - 1 + 1 < st.len)
      have hidxprev : (⟨l - 1 + 1, by omega⟩ : Fin (N + 1)) = ⟨l, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hmem1 : st.sv ⟨l - 1, by omega⟩ ∈ H.edge (st.se ⟨l, by omega⟩) := by
        have hswap : H.edge (st.se ⟨l - 1 + 1, by omega⟩) =
            H.edge (st.se ⟨l, by omega⟩) := by rw [hidxprev]
        rw [← hswap]
        exact hprev
      have hmem2 := hinv.edge_mem l hl
      have hne : st.sv ⟨l - 1, by omega⟩ ≠ st.sv ⟨l, by omega⟩ := by
        intro heq
        have := hinv.stack_nodup (l - 1) l (by omega) hl heq
        omega
      exact Finset.one_lt_card.mpr ⟨st.sv ⟨l - 1, by omega⟩, hmem1,
        st.sv ⟨l, by omega⟩, hmem2, hne⟩
  have old_nonmono : ∀ (l : ℕ) (hl : l < st.len),
      ¬ (∀ x ∈ H.edge (st.se ⟨l, by omega⟩),
          ∀ y ∈ H.edge (st.se ⟨l, by omega⟩),
          colorOf c0 st.S x = colorOf c0 st.S y) := by
    intro l hl hmono
    have hcard := old_card l hl
    have hsub : H.edge (st.se ⟨l, by omega⟩) ⊆ {st.sv ⟨l, by omega⟩} := by
      intro y hy
      have h1 := hmono y hy (st.sv ⟨l, by omega⟩) (hinv.edge_mem l hl)
      have hyun := hinv.unique_col l hl y hy h1
      simp [hyun]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  let svlt : ∀ {i : ℕ} (hi : i < st.len),
      (algoPush st e w hidx).sv ⟨i, by omega⟩ = st.sv ⟨i, by omega⟩ :=
    fun {i} hi => algoPush_sv_of_lt (st := st) (e := e) (w := w) (hidx := hidx) hi
  let selt : ∀ {i : ℕ} (hi : i < st.len),
      (algoPush st e w hidx).se ⟨i, by omega⟩ = st.se ⟨i, by omega⟩ :=
    fun {i} hi => algoPush_se_of_lt (st := st) (e := e) (w := w) (hidx := hidx) hi
  let svself : (algoPush st e w hidx).sv ⟨st.len, by omega⟩ = w :=
    algoPush_sv_self (st := st) (e := e) (w := w) (hidx := hidx)
  let seself : (algoPush st e w hidx).se ⟨st.len, by omega⟩ = e :=
    algoPush_se_self (st := st) (e := e) (w := w) (hidx := hidx)
  refine
    { hlenN := by
        change st.len + 1 ≤ N
        omega
      len_le_S := by
        change st.len + 1 ≤ (insert w st.S).card
        rw [Finset.card_insert_of_notMem hwS]
        omega
      S_sub := ?_
      bot_v := ?_
      bot_e := ?_
      stack_sub := ?_
      stack_nodup := ?_
      edge_mem := ?_
      edge_prev := ?_
      unique_col := ?_
      adj_inter := ?_
      nonconsec_disj := ?_
      adj_col := ?_
      e0_inter_S := ?_
      edge_inj := ?_
      cover_bad := ?_ }
  · intro x hx
    change x ∈ insert w st.S at hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxS
    · exact H.edge_subset_verts e hwe
    · exact hinv.S_sub hxS
  · intro _hpos
    have hbot := hinv.bot_v hlenpos
    rw [← hbot]
    exact algoPush_sv_of_lt (st := st) (e := e) (w := w) (hidx := hidx)
      (i := 0) hlenpos
  · intro _hpos
    have hbot := hinv.bot_e hlenpos
    rw [← hbot]
    exact algoPush_se_of_lt (st := st) (e := e) (w := w) (hidx := hidx)
      (i := 0) hlenpos
  · intro i hi
    by_cases hilt : i < st.len
    · have hsv : (algoPush st e w hidx).sv ⟨i, by omega⟩ =
          st.sv ⟨i, by omega⟩ := svlt hilt
      rw [hsv]
      exact Finset.mem_insert_of_mem (hinv.stack_sub i hilt)
    · have hieq : i = st.len := by omega
      subst hieq
      simp only [svself]
      exact Finset.mem_insert_self w st.S
  · intro i j hi hj heq
    by_cases hilt : i < st.len
    · by_cases hjlt : j < st.len
      · have hsi := svlt hilt
        have hsj := svlt hjlt
        rw [hsi, hsj] at heq
        exact hinv.stack_nodup i j hilt hjlt heq
      · exfalso
        have hjeq : j = st.len := by omega
        subst hjeq
        have hsi := svlt hilt
        rw [hsi, svself] at heq
        exact hwS (heq ▸ hinv.stack_sub i hilt)
    · have hieq : i = st.len := by omega
      subst hieq
      by_cases hjlt : j < st.len
      · exfalso
        have hsj := svlt hjlt
        rw [svself, hsj] at heq
        exact hwS (heq.symm ▸ hinv.stack_sub j hjlt)
      · have hjeq : j = st.len := by omega
        exact hjeq.symm
  · intro i hi
    by_cases hilt : i < st.len
    · have hsi := svlt hilt
      have hsei := selt hilt
      rw [hsi, hsei]
      exact hinv.edge_mem i hilt
    · have hieq : i = st.len := by omega
      subst hieq
      rw [svself, seself]
      exact hwe
  · intro i hi
    have hilt : i < st.len := by omega
    by_cases hnext : i + 1 < st.len
    · have hsi := svlt hilt
      have hse := selt hnext
      rw [hsi, hse]
      exact hinv.edge_prev i hnext
    · have hieq : i + 1 = st.len := by omega
      have hsi : i = st.len - 1 := by omega
      have hsv : (algoPush st e w hidx).sv ⟨i, by omega⟩ =
          st.sv ⟨i, by omega⟩ := svlt hilt
      have hsv' : st.sv ⟨i, by omega⟩ = topv := by
        simp only [topv, topIdx]
        congr 1
        apply Fin.ext
        simp
        omega
      have hse : (algoPush st e w hidx).se ⟨i + 1, by omega⟩ = e := by
        have hidxeq : (⟨i + 1, by omega⟩ : Fin (N + 1)) = ⟨st.len, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hidxeq]
        exact seself
      rw [hsv, hsv', hse]
      exact hve'
  · intro i hi y hy hcol
    by_cases hilt : i < st.len
    · have hsi := svlt hilt
      have hsei := selt hilt
      have hyne : y ≠ w := fun h => h_w_not_old i hilt (h ▸ by
        rw [← hsei]; exact hy)
      have hsvold_ne : st.sv ⟨i, by omega⟩ ≠ w := by
        intro h
        exact h_w_not_old i hilt (h ▸ hinv.edge_mem i hilt)
      have hy' : y ∈ H.edge (st.se ⟨i, by omega⟩) := by
        rw [← hsei]; exact hy
      have hcol' : colorOf c0 st.S y = colorOf c0 st.S (st.sv ⟨i, by omega⟩) := by
        have hc := hcol
        rw [hsi] at hc
        rw [hS_push] at hc
        rw [colorOf_insert_of_ne hyne, colorOf_insert_of_ne hsvold_ne] at hc
        exact hc
      have hyun := hinv.unique_col i hilt y hy' hcol'
      rw [hsi]
      exact hyun
    · have hieq : i = st.len := by omega
      subst hieq
      have hsv : (algoPush st e w hidx).sv ⟨st.len, by omega⟩ = w := svself
      have hse : (algoPush st e w hidx).se ⟨st.len, by omega⟩ = e := seself
      rw [hsv] at hcol ⊢
      rw [hse] at hy
      rw [hS_push] at hcol
      by_cases hyw : y = w
      · exact hyw
      · exfalso
        have hyne : y ≠ w := hyw
        have hcol1 : colorOf c0 (insert w st.S) y = colorOf c0 st.S y :=
          colorOf_insert_of_ne hyne
        have hcol2 : colorOf c0 (insert w st.S) w =
            flip2 (colorOf c0 st.S w) := colorOf_insert_self hwS
        have hwold : colorOf c0 st.S w = c0 w := colorOf_neg hwS
        have hyold_eq : colorOf c0 st.S y = colorOf c0 st.S topv :=
          hmono_e y hy topv hve'
        have hwtop : colorOf c0 st.S w = colorOf c0 st.S topv :=
          hmono_e w hwe topv hve'
        rw [hcol1, hcol2] at hcol
        have : colorOf c0 st.S topv = flip2 (colorOf c0 st.S topv) := by
          calc colorOf c0 st.S topv = colorOf c0 st.S y := hyold_eq.symm
            _ = flip2 (colorOf c0 st.S w) := hcol
            _ = flip2 (colorOf c0 st.S topv) := by rw [hwtop]
        exact flip2_ne (colorOf c0 st.S topv) this.symm
  · intro i hi
    have hilt : i < st.len := by omega
    by_cases hnext : i + 1 < st.len
    · have hsi := svlt hilt
      have hsi1 := svlt hnext
      have hsei := selt hilt
      have hsei1 := selt hnext
      simp only [hsi, hsei, hsei1]
      exact hinv.adj_inter i hnext
    · have hieq : i + 1 = st.len := by omega
      have hse_i : (algoPush st e w hidx).se ⟨i, by omega⟩ = seTop := by
        rw [selt hilt]
        congr 1
        apply Fin.ext
        simp [topIdx]
        omega
      have hsv_i : (algoPush st e w hidx).sv ⟨i, by omega⟩ = topv := by
        rw [svlt hilt]
        congr 1
        apply Fin.ext
        simp [topIdx]
        omega
      have hse_i1 : (algoPush st e w hidx).se ⟨i + 1, by omega⟩ = e := by
        have hidxeq : (⟨i + 1, by omega⟩ : Fin (N + 1)) = ⟨st.len, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hidxeq]
        exact seself
      rw [hse_i, hsv_i, hse_i1]
      exact htop_inter
  · intro i j hi hj hcon
    by_cases hilt : i < st.len
    · by_cases hjlt : j < st.len
      · simp only [selt hilt, selt hjlt]
        exact hinv.nonconsec_disj i j hilt hjlt hcon
      · have hjeq : j = st.len := by omega
        subst hjeq
        have hilt' : i + 1 < st.len := by omega
        have hdisj := hdisj_new i hilt'
        simp only [selt hilt, seself]
        exact hdisj.symm
    · have hieq : i = st.len := by omega
      subst hieq
      have hjlt : j < st.len := by omega
      have hj' : j + 1 < st.len := by omega
      have hdisj := hdisj_new j hj'
      simp only [seself, selt hjlt]
      exact hdisj
  · intro i hi
    have hilt : i < st.len := by omega
    by_cases hnext : i + 1 < st.len
    · have hsi := svlt hilt
      have hsi1 := svlt hnext
      have hsvold_ne : st.sv ⟨i, by omega⟩ ≠ w := by
        intro h; exact h_w_not_old i hilt (h ▸ hinv.edge_mem i hilt)
      have hsvold1_ne : st.sv ⟨i + 1, by omega⟩ ≠ w := by
        intro h; exact h_w_not_old (i + 1) hnext (h ▸ hinv.edge_mem (i+1) hnext)
      have h := hinv.adj_col i hnext
      simp only [svlt hilt, svlt hnext]
      rw [hS_push]
      rw [colorOf_insert_of_ne hsvold1_ne, colorOf_insert_of_ne hsvold_ne]
      exact h
    · have hieq : i + 1 = st.len := by omega
      have hsi := svlt hilt
      have hsvne : (algoPush st e w hidx).sv ⟨i, by omega⟩ ≠ w := by
        rw [hsi]; intro h; exact h_w_not_old i hilt (h ▸ hinv.edge_mem i hilt)
      have hsvtop : (algoPush st e w hidx).sv ⟨i, by omega⟩ = topv := by
        rw [hsi]
        simp only [topv, topIdx]
        congr 1
        apply Fin.ext
        simp
        omega
      have hsvc : (algoPush st e w hidx).sv ⟨i + 1, by omega⟩ = w := by
        have hidxeq : (⟨i + 1, by omega⟩ : Fin (N + 1)) = ⟨st.len, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hidxeq]
        exact svself
      rw [hsvtop, hsvc]
      rw [hS_push]
      have hcolne : colorOf c0 (insert w st.S) topv = colorOf c0 st.S topv :=
        colorOf_insert_of_ne htopv_ne_w
      have hcolw : colorOf c0 (insert w st.S) w = flip2 (colorOf c0 st.S w) :=
        colorOf_insert_self hwS
      have hwtop : colorOf c0 st.S w = colorOf c0 st.S topv :=
        hmono_e w hwe topv hve'
      rw [hcolne, hcolw, hwtop]
      exact (flip2_ne (colorOf c0 st.S topv)).symm
  · ext z
    constructor
    · intro hz
      obtain ⟨hzS, hze⟩ := Finset.mem_inter.mp hz
      change z ∈ insert w st.S at hzS
      rcases Finset.mem_insert.mp hzS with hzw | hzS
      · exfalso
        have hbote : st.se ⟨0, by omega⟩ = i0 := by
          have := hinv.bot_e hlenpos
          simpa using this
        have hw0 : w ∉ H.edge (st.se ⟨0, by omega⟩) := h_w_not_old 0 hlenpos
        have hw0' : w ∉ H.edge i0 := by
          rwa [hbote] at hw0
        rw [hzw] at hze
        exact hw0' hze
      · have hz0 : z ∈ st.S ∩ H.edge i0 := Finset.mem_inter.mpr ⟨hzS, hze⟩
        rw [hinv.e0_inter_S] at hz0
        exact hz0
    · intro hz
      have hzx : z = x0 := Finset.mem_singleton.mp hz
      rw [hzx]
      have hxinter : x0 ∈ st.S ∩ H.edge i0 := by
        rw [hinv.e0_inter_S]
        exact Finset.mem_singleton_self x0
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hxinter).1,
          (Finset.mem_inter.mp hxinter).2⟩
  · intro i j hi hj heq
    by_cases hilt : i < st.len
    · by_cases hjlt : j < st.len
      · simp only [selt hilt, selt hjlt] at heq
        exact hinv.edge_inj i j hilt hjlt heq
      · exfalso
        have hjeq : j = st.len := by omega
        subst hjeq
        have hse := selt hilt
        rw [hse, seself] at heq
        have hmono : ∀ x ∈ H.edge (st.se ⟨i, by omega⟩),
            ∀ y ∈ H.edge (st.se ⟨i, by omega⟩),
            colorOf c0 st.S x = colorOf c0 st.S y := by
          have h := hmono_e
          rw [← heq] at h
          exact h
        exact old_nonmono i hilt hmono
    · have hieq : i = st.len := by omega
      subst hieq
      by_cases hjlt : j < st.len
      · exfalso
        have hse := selt hjlt
        rw [seself, hse] at heq
        have hmono : ∀ x ∈ H.edge (st.se ⟨j, by omega⟩),
            ∀ y ∈ H.edge (st.se ⟨j, by omega⟩),
            colorOf c0 st.S x = colorOf c0 st.S y := by
          have h := hmono_e
          rw [heq] at h
          exact h
        exact old_nonmono j hjlt hmono
      · have hjeq : j = st.len := by omega
        exact hjeq.symm
  · intro j hjcard hmono
    by_cases hwj : w ∈ H.edge j
    · refine ⟨st.len, by simp [algoPush], ?_⟩
      simpa [svself] using hwj
    · have hmono_old : ∀ x ∈ H.edge j, ∀ y ∈ H.edge j,
          colorOf c0 st.S x = colorOf c0 st.S y := by
        intro x hx y hy
        have hxne : x ≠ w := fun h => hwj (h ▸ hx)
        have hyne : y ≠ w := fun h => hwj (h ▸ hy)
        have h := hmono x hx y hy
        have h' : colorOf c0 (insert w st.S) x = colorOf c0 (insert w st.S) y := by
          simpa [hS_push] using h
        simpa [colorOf_insert_of_ne hxne, colorOf_insert_of_ne hyne] using h'
      obtain ⟨i, hi, hmem⟩ := hinv.cover_bad j hjcard hmono_old
      refine ⟨i, by simp [algoPush]; omega, ?_⟩
      rw [svlt (i := i) hi]
      exact hmem

private def algoMeasure {N : ℕ} (st : AlgoState V ι N) : ℕ :=
  2 * (N - st.S.card) + st.len

private lemma algo_search
    {H : MultiHypergraph V ι} {N : ℕ} {i0 : ι} {x0 : V} {c0 : V → Fin 2}
    (hN : N = H.verts.card)
    (hNoBad : ¬ Nonempty (BadOddCycle H))
    (hcard0 : 1 < (H.edge i0).card)
    (hc0_other : ∀ j : ι, j ≠ i0 → 1 < (H.edge j).card →
      ∃ x ∈ H.edge j, ∃ y ∈ H.edge j, c0 x ≠ c0 y) :
    ∀ (st : AlgoState V ι N), AlgoInv H N i0 x0 c0 st →
      ∃ st' : AlgoState V ι N, AlgoInv H N i0 x0 c0 st' ∧ st'.len = 0 := by
  classical
  have main : ∀ m : ℕ, ∀ (st : AlgoState V ι N),
      AlgoInv H N i0 x0 c0 st → algoMeasure st = m →
      ∃ st' : AlgoState V ι N, AlgoInv H N i0 x0 c0 st' ∧ st'.len = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro st hinv hm
      by_cases hlen0 : st.len = 0
      · exact ⟨st, hinv, hlen0⟩
      · have hlenpos : 0 < st.len := Nat.pos_of_ne_zero hlen0
        let topIdx : Fin (N + 1) :=
          ⟨st.len - 1, by have := hinv.hlenN; omega⟩
        let v := st.sv topIdx
        by_cases hbad : ∃ e : ι, 1 < (H.edge e).card ∧
            (∀ x ∈ H.edge e, ∀ y ∈ H.edge e,
              colorOf c0 st.S x = colorOf c0 st.S y) ∧
            v ∈ H.edge e
        · obtain ⟨e, hecard, hemono, hve⟩ := hbad
          have hve' : st.sv ⟨st.len - 1,
              Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le st.len 1) hinv.hlenN)⟩ ∈
              H.edge e := by simpa [v, topIdx] using hve
          by_cases hsubS : H.edge e ⊆ st.S
          · exfalso
            have hmono_c0 : ∀ x ∈ H.edge e, ∀ y ∈ H.edge e, c0 x = c0 y := by
              intro x hx y hy
              have hxS := hsubS hx
              have hyS := hsubS hy
              have hcol := hemono x hx y hy
              rw [colorOf_pos hxS, colorOf_pos hyS] at hcol
              exact flip2_inj hcol
            have heqi0 : e = i0 := by
              by_contra hne
              obtain ⟨x, hx, y, hy, hxy⟩ := hc0_other e hne hecard
              exact hxy (hmono_c0 x hx y hy)
            have hsub : H.edge e ⊆ {x0} := by
              intro z hz
              have hzS := hsubS hz
              have hzinter : z ∈ st.S ∩ H.edge i0 := Finset.mem_inter.mpr ⟨hzS, heqi0 ▸ hz⟩
              rw [hinv.e0_inter_S] at hzinter
              exact Finset.mem_singleton.mpr (Finset.mem_singleton.mp hzinter)
            have hle := Finset.card_le_card hsub
            rw [Finset.card_singleton] at hle
            omega
          · have hexw : ∃ w : V, w ∈ H.edge e ∧ w ∉ st.S := by
              by_contra hall
              apply hsubS
              intro x hx
              by_contra hxS
              exact hall ⟨x, hx, hxS⟩
            obtain ⟨w, hwe, hwS⟩ := hexw
            have hwV : w ∈ H.verts := H.edge_subset_verts e hwe
            have hssub : st.S ⊂ H.verts :=
              Finset.ssubset_iff_subset_ne.mpr
                ⟨hinv.S_sub, fun heq => hwS (heq ▸ hwV)⟩
            have hcardlt : st.S.card < H.verts.card := Finset.card_lt_card hssub
            have hlenSN : st.len ≤ st.S.card := hinv.len_le_S
            have hidx : st.len < N := by omega
            let st' := algoPush st e w hidx
            have hinv' := algoPush_inv hNoBad hinv hcard0 hlenpos e hecard hemono hve'
              w hwe hwS hidx
            have hmeasure' : algoMeasure st' < m := by
              rw [← hm]
              have hcardS : (insert w st.S).card = st.S.card + 1 :=
                Finset.card_insert_of_notMem hwS
              have hSleN : st.S.card + 1 ≤ N := by omega
              simp only [algoMeasure, st', algoPush, hcardS]
              omega
            exact ih (algoMeasure st') hmeasure' st' hinv' rfl
        · have htop_good : ∀ j : ι, 1 < (H.edge j).card →
              (∀ x ∈ H.edge j, ∀ y ∈ H.edge j,
                colorOf c0 st.S x = colorOf c0 st.S y) →
              st.sv ⟨st.len - 1,
                Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le st.len 1) hinv.hlenN)⟩ ∉
                H.edge j := by
            intro j hjcard hjmono hmem
            apply hbad
            refine ⟨j, hjcard, hjmono, ?_⟩
            simpa [v, topIdx] using hmem
          let st' := algoPop st
          have hinv' := algoPop_inv hinv hlenpos htop_good
          have hmeasure' : algoMeasure st' < m := by
            rw [← hm]
            simp only [algoMeasure, st', algoPop]
            omega
          exact ih (algoMeasure st') hmeasure' st' hinv' rfl
  intro st hinv
  exact main (algoMeasure st) st hinv rfl

/-- The Fournier–Las Vergnas theorem: a hypergraph with no bad odd cycle is
bicolorable. -/
private theorem isBicolorable_of_not_badOddCycle {H : MultiHypergraph V ι}
    (hNoBad : ¬ Nonempty (BadOddCycle H)) : H.IsBicolorable := by
  classical
  have key : ∀ (m : ℕ) (α : Type v) [Fintype α] [DecidableEq α]
      (H : MultiHypergraph V α), Fintype.card α = m →
      ¬ Nonempty (BadOddCycle H) → H.IsBicolorable := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro α _ _ H hcard hNoBadH
      by_cases hα : Nonempty α
      · have hαne : Nonempty α := hα
        obtain ⟨i0⟩ := hα
        let J : Finset α := Finset.univ.erase i0
        let HJ := H.partialHypergraph J
        have hNoBadJ : ¬ Nonempty (BadOddCycle HJ) := by
          rintro ⟨β⟩
          let βH : BadOddCycle H :=
            { n := β.n
              hn := β.hn
              hodd := β.hodd
              v := β.v
              e := fun i => (β.e i).val
              v_inj := β.v_inj
              e_inj := by
                intro i j hij
                apply β.e_inj
                apply Subtype.ext
                exact hij
              mem := fun i => by
                have := β.mem i
                simpa [HJ, MultiHypergraph.partialHypergraph] using this
              mem_next := fun i => by
                have := β.mem_next i
                simpa [HJ, MultiHypergraph.partialHypergraph] using this
              inter := fun i hi => by
                have := β.inter i hi
                simpa [HJ, MultiHypergraph.partialHypergraph] using this
              disj := fun i j hij hj hi => by
                have := β.disj i j hij hj hi
                simpa [HJ, MultiHypergraph.partialHypergraph] using this }
          exact hNoBadH ⟨βH⟩
        have hcardJ : Fintype.card ↥J = m - 1 := by
          have h1 : Fintype.card ↥J = J.card := by simp
          rw [h1]
          have h2 : J.card = m - 1 := by
            simp [J, hcard]
          rw [h2]
        have hmpos : 0 < m := by
          rw [← hcard]
          exact Fintype.card_pos_iff.mpr hαne
        have hlt : m - 1 < m := by omega
        obtain ⟨c0, hc0⟩ := ih (m - 1) hlt ↥J HJ hcardJ hNoBadJ
        have hc0_other : ∀ j : α, j ≠ i0 → 1 < (H.edge j).card →
            ∃ x ∈ H.edge j, ∃ y ∈ H.edge j, c0 x ≠ c0 y := by
          intro j hjne hjcard
          have hjJ : j ∈ J := Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩
          have hres := hc0 ⟨j, hjJ⟩
            (by simpa [HJ, MultiHypergraph.partialHypergraph] using hjcard)
          simpa [HJ, MultiHypergraph.partialHypergraph] using hres
        by_cases hbig : 1 < (H.edge i0).card
        · obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (H.edge i0).card)
          by_cases hmono0 : ∀ x ∈ H.edge i0, ∀ y ∈ H.edge i0, c0 x = c0 y
          · let st0 := algoInit V α H.verts.card i0 x0
            have hinv0 : AlgoInv H H.verts.card i0 x0 c0 st0 :=
              algoInit_inv hx0 hmono0 hc0_other
            obtain ⟨st', hinv', hlen'⟩ :=
              algo_search (H := H) (N := H.verts.card) (i0 := i0) (x0 := x0)
                (c0 := c0) rfl hNoBadH hbig hc0_other st0 hinv0
            refine ⟨colorOf c0 st'.S, ?_⟩
            intro j hjcard
            by_contra hno
            push Not at hno
            have hmono : ∀ x ∈ H.edge j, ∀ y ∈ H.edge j,
                colorOf c0 st'.S x = colorOf c0 st'.S y := by
              intro x hx y hy
              exact hno x hx y hy
            obtain ⟨i, hi, _⟩ := hinv'.cover_bad j hjcard hmono
            omega
          · refine ⟨c0, ?_⟩
            intro j hjcard
            by_cases hji : j = i0
            · subst hji
              by_contra hnone
              push Not at hnone
              apply hmono0
              intro x hx y hy
              exact hnone x hx y hy
            · exact hc0_other j hji hjcard
        · refine ⟨c0, ?_⟩
          intro j hjcard
          by_cases hji : j = i0
          · subst hji
            exact absurd hjcard hbig
          · exact hc0_other j hji hjcard
      · have hαempty : IsEmpty α := ⟨fun x => hα ⟨x⟩⟩
        refine ⟨fun _ => (0 : Fin 2), ?_⟩
        intro j _
        exact (hαempty.false j).elim
  exact key (Fintype.card ι) ι H rfl hNoBad

/-- Theorem 4.10 (§4.4, p. 69): any normal hypergraph is bicolorable. -/
@[bretto "B4.10-thm" (page := 69) (status := proved) (fidelity := faithful)]
theorem IsNormalHypergraph.isBicolorable {H : MultiHypergraph V ι}
    (hH : H.IsNormalHypergraph) : H.IsBicolorable :=
  isBicolorable_of_not_badOddCycle (isNormalHypergraph_not_badOddCycle hH)

end NormalHypergraphResults

/-! ## §4.5 Arboreal hypergraphs, acyclicity, and hypertree decomposition -/

/-- An articulation set (§4.5, p. 71): a set `A = e₁ ∩ e₂` whose removal
leaves the empty hypergraph or strictly more connected components than `H`
(the book's connected case, "not connected or reduced to the empty
hypergraph", and its disconnected generalization, unified; `docs/GAPS.md`
§20). The two hyperedges need not be distinct as printed. -/
def IsArticulationSet (H : MultiHypergraph V ι) (A : Finset V) : Prop :=
  A ⊆ H.verts ∧ (∃ e₁ e₂, A = H.edge e₁ ∩ H.edge e₂) ∧
    ((H.verts \ A) = ∅ ∨
      H.components.card <
        (H.induced (H.verts \ A) Finset.sdiff_subset).components.card)

/-- A reduced hypergraph (§4.5, p. 71): no hyperedge is contained in a
different one. After Graham's rule GR2 this is exactly Bretto-simplicity
(the antichain condition), so this is definitionally `IsSimpleHypergraph`. -/
def IsReducedHypergraph (H : MultiHypergraph V ι) : Prop :=
  H.IsSimpleHypergraph

omit [DecidableEq V] in
/-- A reduced hypergraph is a simple hypergraph, and conversely (by
definition; §4.5, p. 71). -/
theorem isReducedHypergraph_iff_isSimpleHypergraph (H : MultiHypergraph V ι) :
    H.IsReducedHypergraph ↔ H.IsSimpleHypergraph :=
  Iff.rfl

/-- The distinct traces of the edges retained by the induced construction of
`H` on `V'` (Bretto §1.1, p. 2). Equal traces coming from different edge
indices are identified as values of a finset of vertex finsets. -/
def inducedTraceSet (H : MultiHypergraph V ι) (V' : Finset V) : Finset (Finset V) :=
  (H.inducedIndices V').image fun i => H.trace V' i

/-- The inclusion-maximal traces of `H` on `V'`: the edge family of the
canonical reduced induced subhypergraph. A trace is kept iff no other retained
trace strictly contains it; in particular equal traces are deduplicated
because `inducedTraceSet` is a finset. -/
def maximalInducedTraces (H : MultiHypergraph V ι) (V' : Finset V) :
    Finset (Finset V) :=
  (H.inducedTraceSet V').filter fun s =>
    ∀ t ∈ H.inducedTraceSet V', s ⊆ t → t = s

/-- The canonical reduced induced subhypergraph of `H` on `V'` (§4.5.1, p. 72):
its vertex set is `V'` and its edges are the inclusion-maximal distinct traces
of `H` on `V'`. It is indexed by the subtype of `maximalInducedTraces` so that
it is a `MultiHypergraph V _` (there is no second hypergraph type). -/
def reducedInduced (H : MultiHypergraph V ι) (V' : Finset V)
    (_hV' : V' ⊆ H.verts) :
    MultiHypergraph V {s : Finset V // s ∈ H.maximalInducedTraces V'} where
  verts := V'
  edge := fun s => s.val
  edge_subset_verts := by
    intro s x hx
    have hs : s.val ∈ H.maximalInducedTraces V' := s.property
    have hmem : s.val ∈ H.inducedTraceSet V' := (Finset.mem_filter.mp hs).1
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    have hx' : x ∈ H.trace V' i := by rw [hi]; exact hx
    exact (Finset.mem_inter.mp hx').2

/-- `α`-acyclicity in the articulation sense (§4.5.1, p. 72). In Bretto's
set-valued convention `E` is a set of subsets, so an induced subhypergraph is
automatically reduced: equal traces are identified and traces contained in
another are deleted. We therefore test, for every `V' ⊆ H.verts`, the
canonical reduced induced subhypergraph `H.reducedInduced V' hV'`: whenever it
is connected and has at least one edge, it must have an articulation set.
The original book says "any connected reduced induced subhypergraph of `H` has
an articulation set"; `H.reducedInduced V' hV'` is the unique reduced
subhypergraph with the following canonical property. The first conjunct
remains `H.IsSimpleHypergraph`. The nonempty-edge side condition is the
convention of `docs/GAPS.md` §20 (an edgeless induced subhypergraph has no
pair of hyperedges to articulate it). -/
def IsAlphaAcyclic (H : MultiHypergraph V ι) : Prop :=
  H.IsSimpleHypergraph ∧
    ∀ (V' : Finset V) (hV' : V' ⊆ H.verts),
      (H.reducedInduced V' hV').IsConnected →
      Nonempty ↥(H.maximalInducedTraces V') →
      ∃ A, (H.reducedInduced V' hV').IsArticulationSet A

/-- Membership in the set of retained traces on `V'`. -/
theorem mem_inducedTraceSet_iff {H : MultiHypergraph V ι} {V' : Finset V}
    {s : Finset V} :
    s ∈ H.inducedTraceSet V' ↔
      ∃ i ∈ H.inducedIndices V', H.trace V' i = s := by
  simp [inducedTraceSet]

/-- Membership in the set of maximal traces on `V'`. -/
theorem mem_maximalInducedTraces_iff {H : MultiHypergraph V ι} {V' : Finset V}
    {s : Finset V} :
    s ∈ H.maximalInducedTraces V' ↔
      s ∈ H.inducedTraceSet V' ∧
        ∀ t ∈ H.inducedTraceSet V', s ⊆ t → t = s := by
  simp [maximalInducedTraces]

/-- Every retained trace is contained in a maximal retained trace. -/
theorem exists_maximalInducedTraces_superset {H : MultiHypergraph V ι}
    {V' : Finset V} {s : Finset V} (hs : s ∈ H.inducedTraceSet V') :
    ∃ u ∈ H.maximalInducedTraces V', s ⊆ u := by
  classical
  set A : Finset (Finset V) :=
    (H.inducedTraceSet V').filter fun t => s ⊆ t with hA
  have hAne : A.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs, Finset.Subset.rfl⟩⟩
  obtain ⟨u, huA, humax⟩ := Finset.exists_max_image A Finset.card hAne
  obtain ⟨huT, hsu⟩ := Finset.mem_filter.mp huA
  refine ⟨u, ?_, hsu⟩
  rw [mem_maximalInducedTraces_iff]
  refine ⟨huT, ?_⟩
  intro t ht hut
  have htA : t ∈ A := Finset.mem_filter.mpr ⟨ht, hsu.trans hut⟩
  have hcard_le : u.card ≤ t.card := Finset.card_le_card hut
  have hcard_t_le : t.card ≤ u.card := humax t htA
  have hcard_eq : u.card = t.card := le_antisymm hcard_le hcard_t_le
  exact (Finset.eq_of_subset_of_card_le hut hcard_t_le).symm

/-- Every maximal retained trace is a retained trace. -/
theorem maximalInducedTraces_subset_inducedTraceSet {H : MultiHypergraph V ι}
    {V' : Finset V} :
    H.maximalInducedTraces V' ⊆ H.inducedTraceSet V' := by
  intro s hs
  exact ((mem_maximalInducedTraces_iff.mp hs)).1

/-- Every maximal retained trace is nonempty. -/
theorem maximalInducedTraces_nonempty {H : MultiHypergraph V ι}
    {V' : Finset V} {s : Finset V} (hs : s ∈ H.maximalInducedTraces V') :
    s.Nonempty := by
  obtain ⟨i, hi, htrace⟩ :=
    (mem_inducedTraceSet_iff.mp (maximalInducedTraces_subset_inducedTraceSet hs))
  have hpos : (H.trace V' i).Nonempty := (Finset.mem_filter.mp hi).2.1
  rwa [htrace] at hpos

/-- The canonical reduced induced subhypergraph is simple (reduced). -/
theorem reducedInduced_isSimpleHypergraph (H : MultiHypergraph V ι)
    (V' : Finset V) (hV' : V' ⊆ H.verts) :
    (H.reducedInduced V' hV').IsSimpleHypergraph := by
  intro s t hst
  have hst' : s.val ⊆ t.val := hst
  have htT : t.val ∈ H.inducedTraceSet V' :=
    maximalInducedTraces_subset_inducedTraceSet t.property
  have hmax := ((mem_maximalInducedTraces_iff.mp s.property)).2
  have hts : t.val = s.val := hmax t.val htT hst'
  exact Subtype.ext hts.symm

/-- An edge of the canonical reduced induced subhypergraph comes from a
retained trace of `H` on `V'`. -/
theorem reducedInduced_edge_mem_inducedTraceSet (H : MultiHypergraph V ι)
    (V' : Finset V) (hV' : V' ⊆ H.verts)
    (s : {s : Finset V // s ∈ H.maximalInducedTraces V'}) :
    (H.reducedInduced V' hV').edge s ∈ H.inducedTraceSet V' :=
  maximalInducedTraces_subset_inducedTraceSet s.property

/-- Every retained trace is contained in an edge of the canonical reduced
induced subhypergraph. -/
theorem exists_reducedInduced_edge_superset (H : MultiHypergraph V ι)
    (V' : Finset V) (hV' : V' ⊆ H.verts) {s : Finset V}
    (hs : s ∈ H.inducedTraceSet V') :
    ∃ u : {s : Finset V // s ∈ H.maximalInducedTraces V'},
      s ⊆ (H.reducedInduced V' hV').edge u := by
  obtain ⟨u, hu, hsu⟩ := exists_maximalInducedTraces_superset hs
  exact ⟨⟨u, hu⟩, hsu⟩

/-- A pair of distinct vertices in `V'` lying in a hyperedge of `H` lies in
a common edge of the canonical reduced induced subhypergraph. -/
theorem exists_reducedInduced_edge_of_pair (H : MultiHypergraph V ι)
    {V' : Finset V} (hV' : V' ⊆ H.verts) {x y : V}
    (hx : x ∈ V') (hy : y ∈ V') (hxy : x ≠ y)
    {i : ι} (hxi : x ∈ H.edge i) (hyi : y ∈ H.edge i) :
    ∃ u : {s : Finset V // s ∈ H.maximalInducedTraces V'},
      x ∈ (H.reducedInduced V' hV').edge u ∧
        y ∈ (H.reducedInduced V' hV').edge u := by
  have hxT : x ∈ H.trace V' i := Finset.mem_inter.mpr ⟨hxi, hx⟩
  have hyT : y ∈ H.trace V' i := Finset.mem_inter.mpr ⟨hyi, hy⟩
  have hcard : 2 ≤ (H.trace V' i).card := by
    have hsub : ({x, y} : Finset V) ⊆ H.trace V' i := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxT
      · exact hyT
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hxy] at this
  have hi : i ∈ H.inducedIndices V' := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨⟨x, hxT⟩, Or.inr hcard⟩⟩
  have hmem : H.trace V' i ∈ H.inducedTraceSet V' :=
    (mem_inducedTraceSet_iff.mpr ⟨i, hi, rfl⟩)
  obtain ⟨u, hu, hsub⟩ := exists_maximalInducedTraces_superset hmem
  refine ⟨⟨u, hu⟩, hsub hxT, hsub hyT⟩

/-- Every edge of `H` on `V'` that contains a vertex of `V'` is covered by an
edge of the canonical reduced induced subhypergraph. -/
theorem exists_reducedInduced_edge_of_mem (H : MultiHypergraph V ι)
    {V' : Finset V} (hV' : V' ⊆ H.verts) {i : ι}
    (hi : i ∈ H.inducedIndices V') {x : V} (hx : x ∈ H.edge i) (hxV : x ∈ V') :
    ∃ u : {s : Finset V // s ∈ H.maximalInducedTraces V'},
      x ∈ (H.reducedInduced V' hV').edge u := by
  have hxT : x ∈ H.trace V' i := Finset.mem_inter.mpr ⟨hx, hxV⟩
  have hmem : H.trace V' i ∈ H.inducedTraceSet V' :=
    (mem_inducedTraceSet_iff.mpr ⟨i, hi, rfl⟩)
  obtain ⟨u, hu, hsub⟩ := exists_maximalInducedTraces_superset hmem
  exact ⟨⟨u, hu⟩, hsub hxT⟩

/-- If `x ∈ V'` belongs to some hyperedge of `H`, then it belongs to some edge
of the canonical reduced induced subhypergraph (provided `x` survives the
induced conditions, i.e. either its edge is a loop or the trace has another
vertex). -/
theorem exists_reducedInduced_edge_of_mem_vertex (H : MultiHypergraph V ι)
    {V' : Finset V} (hV' : V' ⊆ H.verts) {x : V} (hxV : x ∈ V')
    {i : ι} (hxi : x ∈ H.edge i)
    (hkeep : (H.trace V' i).Nonempty ∧
      ((H.edge i).card = 1 ∨ 2 ≤ (H.trace V' i).card)) :
    ∃ u : {s : Finset V // s ∈ H.maximalInducedTraces V'},
      x ∈ (H.reducedInduced V' hV').edge u := by
  have hi : i ∈ H.inducedIndices V' := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hkeep⟩
  exact exists_reducedInduced_edge_of_mem H hV' hi hxi hxV

omit [DecidableEq V] in
/-- In a connected hypergraph with at least one edge, every vertex lies in
some edge. -/
theorem exists_mem_edge_of_isConnected {H : MultiHypergraph V ι}
    (hconn : H.IsConnected) (hedge : ∃ i, (H.edge i).Nonempty)
    {x : V} (hx : x ∈ H.verts) : ∃ i, x ∈ H.edge i := by
  classical
  obtain ⟨i0, y, hy⟩ := hedge
  have hyv : y ∈ H.verts := H.edge_subset_verts i0 hy
  obtain ⟨n, hwalk⟩ := hconn x hx y hyv
  cases n with
  | zero =>
      cases hwalk with
      | zero => exact ⟨i0, hy⟩
  | succ n =>
      cases hwalk with
      | succ hxy _ =>
          obtain ⟨i, hxi, -⟩ := hxy
          exact ⟨i, hxi⟩

/-- If two vertices of `V'` lie in a common edge of the reduced induced
hypergraph, they lie in a common hyperedge of `H` (and both in `V'`). -/
theorem exists_H_edge_of_reducedInduced_edge (H : MultiHypergraph V ι)
    (V' : Finset V) (hV' : V' ⊆ H.verts)
    {u : {s : Finset V // s ∈ H.maximalInducedTraces V'}} {x y : V}
    (hx : x ∈ (H.reducedInduced V' hV').edge u)
    (hy : y ∈ (H.reducedInduced V' hV').edge u) :
    x ∈ V' ∧ y ∈ V' ∧ ∃ i, x ∈ H.edge i ∧ y ∈ H.edge i := by
  have hu : u.val ∈ H.inducedTraceSet V' := u.property |> maximalInducedTraces_subset_inducedTraceSet
  obtain ⟨i, -, hi⟩ := mem_inducedTraceSet_iff.mp hu
  have hxt : x ∈ H.trace V' i := by rw [hi]; exact hx
  have hyt : y ∈ H.trace V' i := by rw [hi]; exact hy
  exact ⟨(Finset.mem_inter.mp hxt).2, (Finset.mem_inter.mp hyt).2,
    i, (Finset.mem_inter.mp hxt).1, (Finset.mem_inter.mp hyt).1⟩

/-- Components of a connected hypergraph on a nonempty vertex set: cardinality
one. (Local copy in the basic layer.) -/
theorem components_card_eq_one_of_isConnected_basic {W κ : Type*}
    [Fintype κ] [DecidableEq W] {Γ : MultiHypergraph W κ}
    (hconn : Γ.IsConnected) (hv : Γ.verts.Nonempty) :
    Γ.components.card = 1 := by
  obtain ⟨x0, hx0⟩ := hv
  have himage : Γ.components = {Quotient.mk Γ.sameComponentSetoid x0} := by
    unfold MultiHypergraph.components
    ext q
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Quotient.eq.mpr (hconn x hx x0 hx0)
    · rintro rfl
      exact ⟨x0, hx0, rfl⟩
  rw [himage, Finset.card_singleton]

/-- A connected hypergraph with complete 2-section and no edge equal to the
whole vertex set has no articulation set. -/
theorem not_isArticulationSet_of_completeTwoSection {W κ : Type*}
    [Fintype κ] [DecidableEq W] {H : MultiHypergraph W κ}
    (hconn : H.IsConnected) (hv : H.verts.Nonempty)
    (hclique : ∀ x ∈ H.verts, ∀ y ∈ H.verts, x ≠ y →
      ∃ i, x ∈ H.edge i ∧ y ∈ H.edge i)
    (hproper : ∀ i, H.edge i ≠ H.verts) :
    ∀ A : Finset W, ¬ H.IsArticulationSet A := by
  intro A hA
  obtain ⟨hAsub, ⟨i, j, rfl⟩, hcase⟩ := hA
  set W' := H.verts \ (H.edge i ∩ H.edge j) with hW'
  have hW'sub : W' ⊆ H.verts := Finset.sdiff_subset
  have hW'ne : W'.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsub : H.verts ⊆ H.edge i ∩ H.edge j := by
      intro x hx
      by_contra hxnot
      have hmem : x ∈ W' := Finset.mem_sdiff.mpr ⟨hx, hxnot⟩
      rw [hne] at hmem
      exact Finset.notMem_empty x hmem
    have hi : H.verts ⊆ H.edge i := hsub.trans Finset.inter_subset_left
    have heq : H.edge i = H.verts :=
      Finset.Subset.antisymm (H.edge_subset_verts i) hi
    exact hproper i heq
  set K := H.induced W' hW'sub with hK
  have hKconn : K.IsConnected := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      exact ⟨0, WalkIn.zero x⟩
    · have hxH : x ∈ H.verts := (Finset.mem_sdiff.mp hx).1
      have hyH : y ∈ H.verts := (Finset.mem_sdiff.mp hy).1
      obtain ⟨k, hxk, hyk⟩ := hclique x hxH y hyH hxy
      have hxT : x ∈ H.trace W' k := Finset.mem_inter.mpr ⟨hxk, hx⟩
      have hyT : y ∈ H.trace W' k := Finset.mem_inter.mpr ⟨hyk, hy⟩
      have hcard : 2 ≤ (H.trace W' k).card := by
        have hsub : ({x, y} : Finset W) ⊆ H.trace W' k := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hxT
          · exact hyT
        have hle := Finset.card_le_card hsub
        rwa [Finset.card_pair hxy] at hle
      have hkI : k ∈ H.inducedIndices W' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨⟨x, hxT⟩, Or.inr hcard⟩⟩
      refine ⟨1, WalkIn.succ ⟨⟨k, hkI⟩, ?_, ?_⟩ (WalkIn.zero y)⟩
      · exact hxT
      · exact hyT
  have hcompH : H.components.card = 1 :=
    components_card_eq_one_of_isConnected_basic hconn hv
  have hcompK : K.components.card = 1 :=
    components_card_eq_one_of_isConnected_basic hKconn hW'ne
  rcases hcase with hempty | hlt
  · exact hW'ne.ne_empty hempty
  · rw [hcompH, hcompK] at hlt
    exact lt_irrefl 1 hlt

/-- Graham reduction GR1 (§4.5.1, p. 72): delete a vertex `x`, tracing every
hyperedge on the remaining vertex finset. -/
def grahamDeleteVertex (H : MultiHypergraph V ι) (x : V) :
    MultiHypergraph V ι where
  verts := H.verts.erase x
  edge := fun i => H.edge i ∩ H.verts.erase x
  edge_subset_verts := fun _i => Finset.inter_subset_right

/-- Graham reduction GR2 (§4.5.1, p. 72): delete hyperedge `i`, represented
over the same index type by the empty edge (`docs/GAPS.md` §20). -/
def grahamDeleteEdge [DecidableEq ι] (H : MultiHypergraph V ι) (i : ι) :
    MultiHypergraph V ι where
  verts := H.verts
  edge := Function.update H.edge i ∅
  edge_subset_verts := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp [Function.update_self]
    · rw [Function.update_of_ne hji]
      exact H.edge_subset_verts j

/-- Graham reducibility (§4.5.1, p. 72): the hypergraph can be taken to
having no hyperedge by recursively deleting vertices of degree at most `1`
(GR1) and deleting contained hyperedges (GR2). The GR1 degree is the star
cardinality `|H(x)|`, not the §1.1 loop-exception degree: under the latter a
singleton trace `{x}` would have degree `2` and could never be deleted,
falsifying Theorem 4.12(e) already for a single edge (`docs/GAPS.md` §20).
An inductive predicate, not an executable algorithm. -/
inductive GrahamReducible [DecidableEq ι] : MultiHypergraph V ι → Prop where
  | done {H : MultiHypergraph V ι} (h : ∀ i, H.edge i = ∅) :
      GrahamReducible H
  | deleteVertex {H : MultiHypergraph V ι} {x : V} (_hx : x ∈ H.verts)
      (hdeg : (H.star x).card ≤ 1)
      (h : GrahamReducible (H.grahamDeleteVertex x)) :
      GrahamReducible H
  | deleteEdge {H : MultiHypergraph V ι} {i : ι}
      (hsub : ∃ j, j ≠ i ∧ H.edge i ⊆ H.edge j)
      (h : GrahamReducible (H.grahamDeleteEdge i)) : GrahamReducible H

/-- A `β`-cycle (§4.5.1, p. 73): a cycle of length at least `3` in which every
cycle vertex lies in its two incident cycle hyperedges and in no other cycle
hyperedge. -/
def PathData.IsBetaCycle {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (pd : H.PathData x x len) : Prop :=
  3 ≤ len ∧ ∀ (i j : Fin len),
    pd.vertex i.castSucc ∈ H.edge (pd.edgeAt j) → j = i ∨ j = cyclePred i

/-- `β`-acyclicity (§4.5.1, p. 73): no `β`-cycle. The book defines `β`-cycles
in simple hypergraphs; simplicity is a hypothesis of Theorem 4.13, not of
this predicate (`docs/GAPS.md` §20). -/
def IsBetaAcyclic (H : MultiHypergraph V ι) : Prop :=
  ∀ {x : V} {len : ℕ} (pd : H.PathData x x len), ¬ pd.IsBetaCycle

/-- A `γ`-cycle (§4.5.2, p. 75): a `β`-cycle except that the base vertex
(position `0`, the last vertex of the book's listing) may lie in further
cycle hyperedges. -/
def PathData.IsGammaCycle {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (pd : H.PathData x x len) : Prop :=
  3 ≤ len ∧ ∀ (i j : Fin len), i.val ≠ 0 →
    pd.vertex i.castSucc ∈ H.edge (pd.edgeAt j) → j = i ∨ j = cyclePred i

/-- `γ`-acyclicity (§4.5.2, p. 75): no `γ`-cycle. -/
def IsGammaAcyclic (H : MultiHypergraph V ι) : Prop :=
  ∀ {x : V} {len : ℕ} (pd : H.PathData x x len), ¬ pd.IsGammaCycle

omit [DecidableEq V] in
/-- Every `β`-cycle is a `γ`-cycle (the `γ` condition exempts only the base
vertex). -/
theorem PathData.IsBetaCycle.isGammaCycle {H : MultiHypergraph V ι} {x : V}
    {len : ℕ} {pd : H.PathData x x len} (h : pd.IsBetaCycle) :
    pd.IsGammaCycle :=
  ⟨h.1, fun i j _ hmem => h.2 i j hmem⟩

omit [DecidableEq V] in
/-- `γ`-acyclicity implies `β`-acyclicity. -/
theorem IsGammaAcyclic.isBetaAcyclic {H : MultiHypergraph V ι}
    (h : H.IsGammaAcyclic) : H.IsBetaAcyclic :=
  fun pd hbeta => h pd hbeta.isGammaCycle

/-- An arboreal hypergraph (§4.5.2, p. 75): the Helly property, and every
cycle of length at least `3` contains three hyperedges with nonempty common
intersection. -/
def IsArboreal (H : MultiHypergraph V ι) : Prop :=
  H.IsHelly ∧
    ∀ {x : V} {len : ℕ} (pd : H.PathData x x len), 3 ≤ len →
      ∃ a b c : Fin len, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ((H.edge (pd.edgeAt a) ∩ H.edge (pd.edgeAt b)) ∩
          H.edge (pd.edgeAt c)).Nonempty

/-- A co-arboreal hypergraph (§4.5.2, p. 75): the dual of an arboreal
hypergraph. The book's unfolding (conformal, and three cycle vertices in one
hyperedge) is the deferred characterization in `Statements.lean`. -/
def IsCoArboreal [DecidableEq ι] (H : MultiHypergraph V ι) : Prop :=
  H.dual.IsArboreal

private def cycIndex {len : ℕ} (hlen : 0 < len) (k : Fin (len + 1)) : Fin len :=
  if hk : k.val < len then ⟨k.val, hk⟩ else ⟨0, hlen⟩

private lemma cycIndex_zero {len : ℕ} (hlen : 0 < len) :
    cycIndex hlen (0 : Fin (len + 1)) = ⟨0, hlen⟩ := by
  unfold cycIndex
  split_ifs with hk
  · exact Fin.ext rfl
  · exact absurd hlen hk

private lemma cycIndex_last {len : ℕ} (hlen : 0 < len) :
    cycIndex hlen (Fin.last len) = ⟨0, hlen⟩ := by
  unfold cycIndex
  have hnot : ¬ (Fin.last len).val < len := by simp
  rw [dite_eq_right hnot]

private lemma cycIndex_castSucc {len : ℕ} (hlen : 0 < len) (t : Fin len) :
    cycIndex hlen t.castSucc = t := by
  unfold cycIndex
  split_ifs with hk
  · exact Fin.ext rfl
  · exact absurd t.isLt hk

private lemma cycIndex_succ_lt {len : ℕ} (hlen : 0 < len) (t : Fin len)
    (h : t.val + 1 < len) :
    cycIndex hlen t.succ = ⟨t.val + 1, h⟩ := by
  unfold cycIndex
  have hv : t.succ.val = t.val + 1 := rfl
  split_ifs with hk
  · exact Fin.ext (by rw [hv])
  · exact absurd (by rw [hv]; exact h) hk

private lemma cycIndex_succ_last {len : ℕ} (hlen : 0 < len) (t : Fin len)
    (h : ¬ t.val + 1 < len) :
    cycIndex hlen t.succ = ⟨0, hlen⟩ := by
  unfold cycIndex
  have hv : t.succ.val = t.val + 1 := rfl
  split_ifs with hk
  · exfalso; exact h (by rw [← hv]; exact hk)
  · rfl

private def dualCycle {H : MultiHypergraph V ι} {x : V} {len : ℕ} (hlen : 0 < len)
    (pd : H.PathData x x len) :
    H.dual.PathData (pd.edgeAt ⟨0, hlen⟩) (pd.edgeAt ⟨0, hlen⟩) len where
  vertex := fun k => pd.edgeAt (cycIndex hlen k)
  edgeAt := fun t =>
    ⟨pd.vertex t.succ, H.edge_subset_verts (pd.edgeAt t) (pd.mem_edge t).2⟩
  vertex_zero := by
    rw [cycIndex_zero]
  vertex_last := by
    rw [cycIndex_last]
  mem_edge := fun t => by
    constructor
    · change pd.edgeAt (cycIndex hlen t.castSucc) ∈ H.star (pd.vertex t.succ)
      rw [cycIndex_castSucc]
      unfold MultiHypergraph.star
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (pd.mem_edge t).2⟩
    · change pd.edgeAt (cycIndex hlen t.succ) ∈ H.star (pd.vertex t.succ)
      by_cases hlast : t.val + 1 < len
      · rw [cycIndex_succ_lt hlen t hlast]
        have hsu : t.succ = (⟨t.val + 1, hlast⟩ : Fin len).castSucc :=
          Fin.ext (by simp)
        rw [hsu]
        unfold MultiHypergraph.star
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (pd.mem_edge ⟨t.val + 1, hlast⟩).1⟩
      · rw [cycIndex_succ_last hlen t hlast]
        have hlast' : t.val + 1 = len := by have := t.isLt; omega
        have htsucc : t.succ = Fin.last len := Fin.ext (by simp [hlast'])
        have hv : pd.vertex t.succ = pd.vertex ((⟨0, hlen⟩ : Fin len).castSucc) := by
          calc pd.vertex t.succ = pd.vertex (Fin.last len) := by rw [htsucc]
            _ = x := pd.vertex_last
            _ = pd.vertex (0 : Fin (len + 1)) := pd.vertex_zero.symm
            _ = pd.vertex ((⟨0, hlen⟩ : Fin len).castSucc) := rfl
        rw [hv]
        unfold MultiHypergraph.star
        exact Finset.mem_filter.mpr ⟨by simp, (pd.mem_edge ⟨0, hlen⟩).1⟩
  vertex_distinct := fun p q hpq => by
    by_cases hp : p.val < len <;> by_cases hq : q.val < len
    · simp only [cycIndex, hp, hq, dite_eq_left] at hpq
      have h := pd.edge_injective hpq
      left; exact Fin.ext (by simpa using congrArg Fin.val h)
    · simp only [cycIndex, hp, hq, dite_eq_left, dite_eq_right, not_false_eq_true] at hpq
      have h := pd.edge_injective hpq
      have hp0 : p.val = 0 := by have := congrArg Fin.val h; simpa using this
      right; left
      constructor
      · exact Fin.ext (by simp [hp0])
      · exact Fin.ext (by have := q.isLt; simp; omega)
    · simp only [cycIndex, hp, hq, dite_eq_left, dite_eq_right, not_false_eq_true] at hpq
      have h := pd.edge_injective hpq.symm
      have hq0 : q.val = 0 := by have := congrArg Fin.val h; simpa using this
      right; right
      constructor
      · exact Fin.ext (by have := p.isLt; simp; omega)
      · exact Fin.ext (by simp [hq0])
    · left; exact Fin.ext (by have := p.isLt; have := q.isLt; omega)
  edge_injective := fun p q hpq => by
    apply Fin.ext
    have hp := p.isLt
    have hq := q.isLt
    have hv : pd.vertex p.succ = pd.vertex q.succ := congrArg Subtype.val hpq
    rcases pd.vertex_distinct p.succ q.succ hv with h | h | h
    · have := congrArg Fin.val h; simp at this; omega
    · exfalso
      have := congrArg Fin.val h.1
      simp at this
    · exfalso
      have := congrArg Fin.val h.2
      simp at this

private lemma cycIndex_inj_cases {len : ℕ} (hlen : 0 < len) {p q : Fin (len + 1)}
    (h : cycIndex hlen p = cycIndex hlen q) :
    p = q ∨ (p = 0 ∧ q = Fin.last len) ∨ (p = Fin.last len ∧ q = 0) := by
  by_cases hp : p.val < len <;> by_cases hq : q.val < len
  · left
    have hle : p.val = q.val := by
      unfold cycIndex at h
      simp only [hp, hq, dite_eq_left] at h
      exact congrArg (fun x : Fin len => x.val) h
    exact Fin.ext hle
  · right; left
    have hp0 : p.val = 0 := by
      unfold cycIndex at h
      simp only [hp, hq, dite_eq_left, dite_eq_right, not_false_eq_true] at h
      exact congrArg (fun x : Fin len => x.val) h
    have hqlen : q.val = len := by have := q.isLt; omega
    constructor
    · exact Fin.ext (by simp [hp0])
    · exact Fin.ext (by simp [hqlen])
  · right; right
    have hq0 : q.val = 0 := by
      unfold cycIndex at h
      simp only [hp, hq, dite_eq_left, dite_eq_right, not_false_eq_true] at h
      exact (congrArg (fun x : Fin len => x.val) h).symm
    have hplen : p.val = len := by have := p.isLt; omega
    constructor
    · exact Fin.ext (by simp [hplen])
    · exact Fin.ext (by simp [hq0])
  · left
    have hpval : p.val = len := by have := p.isLt; omega
    have hqval : q.val = len := by have := q.isLt; omega
    exact Fin.ext (by omega)

private lemma cycIndex_zero_last {len : ℕ} (hlen : 0 < len) :
    cycIndex hlen (Fin.last len) = cycIndex hlen (0 : Fin (len + 1)) := by
  rw [cycIndex_zero, cycIndex_last]

private def primalCycle {H : MultiHypergraph V ι} {e : ι} {len : ℕ} (hlen : 0 < len)
    (pd : H.dual.PathData e e len) :
    H.PathData (pd.edgeAt ⟨0, hlen⟩).val (pd.edgeAt ⟨0, hlen⟩).val len where
  vertex := fun k => (pd.edgeAt (cycIndex hlen k)).val
  edgeAt := fun t => pd.vertex t.succ
  vertex_zero := by
    rw [cycIndex_zero]
  vertex_last := by
    rw [cycIndex_last]
  mem_edge := fun t => by
    constructor
    · rw [cycIndex_castSucc]
      have h := (pd.mem_edge t).2
      -- h : pd.vertex t.succ ∈ (H.dual).edge (pd.edgeAt t)
      simpa [MultiHypergraph.dual, MultiHypergraph.star, Finset.mem_filter] using h
    · by_cases hlast : t.val + 1 < len
      · rw [cycIndex_succ_lt hlen t hlast]
        have hsu : t.succ = (⟨t.val + 1, hlast⟩ : Fin len).castSucc :=
          Fin.ext (by simp)
        have h := (pd.mem_edge ⟨t.val + 1, hlast⟩).1
        rw [hsu]
        simpa [MultiHypergraph.dual, MultiHypergraph.star, Finset.mem_filter] using h
      · rw [cycIndex_succ_last hlen t hlast]
        have hlast' : t.val + 1 = len := by have := t.isLt; omega
        have htsucc : t.succ = Fin.last len := Fin.ext (by simp [hlast'])
        have hv : pd.vertex t.succ = pd.vertex (⟨0, hlen⟩ : Fin len).castSucc := by
          calc pd.vertex t.succ = pd.vertex (Fin.last len) := by rw [htsucc]
            _ = e := pd.vertex_last
            _ = pd.vertex (0 : Fin (len + 1)) := pd.vertex_zero.symm
            _ = pd.vertex ((⟨0, hlen⟩ : Fin len).castSucc) := rfl
        rw [hv]
        have h := (pd.mem_edge ⟨0, hlen⟩).1
        simpa [MultiHypergraph.dual, MultiHypergraph.star, Finset.mem_filter] using h
  vertex_distinct := fun p q hpq => by
    have hsub : pd.edgeAt (cycIndex hlen p) = pd.edgeAt (cycIndex hlen q) :=
      Subtype.ext hpq
    have hidx := pd.edge_injective hsub
    rcases cycIndex_inj_cases hlen hidx with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  edge_injective := fun p q hpq => by
    apply Fin.ext
    have hp := p.isLt
    have hq := q.isLt
    have hv : pd.vertex p.succ = pd.vertex q.succ := hpq
    rcases pd.vertex_distinct p.succ q.succ hv with h | h | h
    · have := congrArg Fin.val h; simp at this; omega
    · exfalso
      have := congrArg Fin.val h.1
      simp at this
    · exfalso
      have := congrArg Fin.val h.2
      simp at this


private def finSuccShift {len : ℕ} (hlen : 0 < len) (k : Fin len) : Fin len :=
  ⟨(k.val + 1) % len, Nat.mod_lt _ hlen⟩

private lemma finSuccShift_cyclePred {len : ℕ} (hlen : 0 < len) (k : Fin len) :
    finSuccShift hlen (cyclePred k) = k := by
  apply Fin.ext
  unfold finSuccShift cyclePred
  by_cases hk : k.val = 0
  · simp only [dite_eq_left hk]
    have hlen1 : len - 1 + 1 = len := Nat.sub_add_cancel (by omega)
    rw [hlen1, Nat.mod_self, hk]
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk
    simp only [dite_eq_right hk]
    have heq : k.val - 1 + 1 = k.val := Nat.sub_add_cancel hkpos
    rw [heq, Nat.mod_eq_of_lt k.isLt]

private lemma finSuccShift_injective {len : ℕ} (hlen : 0 < len) :
    Function.Injective (finSuccShift hlen) := by
  intro a b h
  have hv : (a.val + 1) % len = (b.val + 1) % len := congrArg Fin.val h
  have ha := a.isLt
  have hb := b.isLt
  have hmod : ∀ n, n < len → (n + 1) % len = if n + 1 = len then 0 else n + 1 := by
    intro n hn
    split_ifs with heq
    · rw [heq, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod a.val ha, hmod b.val hb] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

omit [DecidableEq V] in
private lemma PathData.vertex_succ_eq_shift {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (hlen : 0 < len) (pd : H.PathData x x len) (k : Fin len) :
    pd.vertex k.succ = pd.vertex (finSuccShift hlen k).castSucc := by
  by_cases hk : k.val + 1 < len
  · apply congrArg pd.vertex
    apply Fin.ext
    show (k.succ).val = ((finSuccShift hlen k).castSucc).val
    unfold finSuccShift
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [Nat.mod_eq_of_lt hk]
  · have hlast : k.val + 1 = len := by have := k.isLt; omega
    have hsucc : k.succ = Fin.last len := Fin.ext (by simp [hlast])
    have hcast : (finSuccShift hlen k).castSucc = (0 : Fin (len + 1)) := by
      apply Fin.ext
      show ((finSuccShift hlen k).castSucc).val = (0 : Fin (len + 1)).val
      unfold finSuccShift
      simp only [Fin.val_castSucc, Fin.val_zero]
      rw [hlast, Nat.mod_self]
    rw [hsucc, hcast]
    exact pd.vertex_last.trans pd.vertex_zero.symm

private lemma dual_cycle_triple_primal {H : MultiHypergraph V ι} {e : ι} {len : ℕ}
    [DecidableEq ι] (hlen : 3 ≤ len) (pd : H.dual.PathData e e len) :
    (∃ a b c : Fin len, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (((H.dual).edge (pd.edgeAt a) ∩ (H.dual).edge (pd.edgeAt b)) ∩
        (H.dual).edge (pd.edgeAt c)).Nonempty) ↔
    (∃ a b c : Fin len, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∃ i, (primalCycle (by omega : 0 < len) pd).vertex a.castSucc ∈ H.edge i ∧
        (primalCycle (by omega : 0 < len) pd).vertex b.castSucc ∈ H.edge i ∧
        (primalCycle (by omega : 0 < len) pd).vertex c.castSucc ∈ H.edge i) := by
  have hpos : 0 < len := by omega
  constructor
  · rintro ⟨a, b, c, hab, hac, hbc, i, hi⟩
    simp only [Finset.mem_inter] at hi
    refine ⟨a, b, c, hab, hac, hbc, i, ?_, ?_, ?_⟩
    · simpa [primalCycle, cycIndex_castSucc] using (Finset.mem_filter.mp hi.1.1).2
    · simpa [primalCycle, cycIndex_castSucc] using (Finset.mem_filter.mp hi.1.2).2
    · simpa [primalCycle, cycIndex_castSucc] using (Finset.mem_filter.mp hi.2).2
  · rintro ⟨a, b, c, hab, hac, hbc, i, ha, hb, hc⟩
    refine ⟨a, b, c, hab, hac, hbc, i, ?_⟩
    refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [primalCycle, cycIndex_castSucc] using ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [primalCycle, cycIndex_castSucc] using hb⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [primalCycle, cycIndex_castSucc] using hc⟩

private lemma dualCycle_triple_iff {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    [DecidableEq ι] (hlen : 3 ≤ len) (pd : H.PathData x x len) :
    (∃ a b c : Fin len, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (((H.dual).edge ((dualCycle (by omega : 0 < len) pd).edgeAt a) ∩
        (H.dual).edge ((dualCycle (by omega : 0 < len) pd).edgeAt b)) ∩
        (H.dual).edge ((dualCycle (by omega : 0 < len) pd).edgeAt c)).Nonempty) ↔
    (∃ a b c : Fin len, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∃ i, pd.vertex a.castSucc ∈ H.edge i ∧
        pd.vertex b.castSucc ∈ H.edge i ∧
        pd.vertex c.castSucc ∈ H.edge i) := by
  have hpos : 0 < len := by omega
  constructor
  · rintro ⟨A, B, C, hAB, hAC, hBC, i, hi⟩
    simp only [Finset.mem_inter] at hi
    have h1 : i ∈ (H.dual).edge ((dualCycle hpos pd).edgeAt A) := hi.1.1
    have h2 : i ∈ (H.dual).edge ((dualCycle hpos pd).edgeAt B) := hi.1.2
    have h3 : i ∈ (H.dual).edge ((dualCycle hpos pd).edgeAt C) := hi.2
    have hv1 : pd.vertex A.succ ∈ H.edge i := by
      have h := h1
      simp [MultiHypergraph.dual, MultiHypergraph.star, dualCycle, Finset.mem_filter] at h
      exact h
    have hv2 : pd.vertex B.succ ∈ H.edge i := by
      have h := h2
      simp [MultiHypergraph.dual, MultiHypergraph.star, dualCycle, Finset.mem_filter] at h
      exact h
    have hv3 : pd.vertex C.succ ∈ H.edge i := by
      have h := h3
      simp [MultiHypergraph.dual, MultiHypergraph.star, dualCycle, Finset.mem_filter] at h
      exact h
    have hs1 := pd.vertex_succ_eq_shift hpos A
    have hs2 := pd.vertex_succ_eq_shift hpos B
    have hs3 := pd.vertex_succ_eq_shift hpos C
    refine ⟨finSuccShift hpos A, finSuccShift hpos B, finSuccShift hpos C, ?_, ?_, ?_, i,
      ?_, ?_, ?_⟩
    · intro h; exact hAB (finSuccShift_injective hpos h)
    · intro h; exact hAC (finSuccShift_injective hpos h)
    · intro h; exact hBC (finSuccShift_injective hpos h)
    · rwa [hs1] at hv1
    · rwa [hs2] at hv2
    · rwa [hs3] at hv3
  · rintro ⟨a, b, c, hab, hac, hbc, i, ha, hb, hc⟩
    let A := cyclePred a
    let B := cyclePred b
    let C := cyclePred c
    have hA : finSuccShift hpos A = a := finSuccShift_cyclePred hpos a
    have hB : finSuccShift hpos B = b := finSuccShift_cyclePred hpos b
    have hC : finSuccShift hpos C = c := finSuccShift_cyclePred hpos c
    have hAB : A ≠ B := by
      intro h; apply hab
      rw [← hA, ← hB, h]
    have hAC : A ≠ C := by
      intro h; apply hac
      rw [← hA, ← hC, h]
    have hBC : B ≠ C := by
      intro h; apply hbc
      rw [← hB, ← hC, h]
    have hs1 := pd.vertex_succ_eq_shift hpos A
    have hs2 := pd.vertex_succ_eq_shift hpos B
    have hs3 := pd.vertex_succ_eq_shift hpos C
    rw [hA] at hs1
    rw [hB] at hs2
    rw [hC] at hs3
    refine ⟨A, B, C, hAB, hAC, hBC, i, ?_⟩
    refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      show pd.vertex A.succ ∈ H.edge i
      rwa [hs1]
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      show pd.vertex B.succ ∈ H.edge i
      rwa [hs2]
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      show pd.vertex C.succ ∈ H.edge i
      rwa [hs3]

private def CycleHasTriple {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (pd : H.PathData x x len) : Prop :=
  ∃ t : Fin len, 3 ≤ (H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd).card

private def TripleVerts {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (pd : H.PathData x x len) : Prop :=
  ∃ t a b c : Fin len, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    pd.vertex a.castSucc ∈ H.edge (pd.edgeAt t) ∧
    pd.vertex b.castSucc ∈ H.edge (pd.edgeAt t) ∧
    pd.vertex c.castSucc ∈ H.edge (pd.edgeAt t)

private def TripleEdges {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (pd : H.PathData x x len) : Prop :=
  ∃ s a b c : Fin len, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    pd.vertex s.castSucc ∈ H.edge (pd.edgeAt a) ∧
    pd.vertex s.castSucc ∈ H.edge (pd.edgeAt b) ∧
    pd.vertex s.castSucc ∈ H.edge (pd.edgeAt c)

private lemma finSuccShift_ne_self {len : ℕ} (hlen : 3 ≤ len) (k : Fin len) :
    finSuccShift (by omega : 0 < len) k ≠ k := by
  intro h
  have hv := congrArg (fun x : Fin len => x.val) h
  dsimp only [finSuccShift] at hv
  by_cases hlt : k.val + 1 < len
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have hlast : k.val + 1 = len := by have := k.isLt; omega
    rw [hlast, Nat.mod_self] at hv
    omega

private lemma cyclePred_ne_self {len : ℕ} (hlen : 3 ≤ len) (s : Fin len) :
    cyclePred s ≠ s := by
  intro h
  unfold cyclePred at h
  split_ifs at h with hs
  · have hv := congrArg (fun x : Fin len => x.val) h
    simp at hv
    omega
  · have hv := congrArg (fun x : Fin len => x.val) h
    simp at hv
    omega

omit [DecidableEq V] in
private lemma PathData.vertex_castSucc_ne {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (pd : H.PathData x x len) {a b : Fin len} (hab : a ≠ b) :
    pd.vertex a.castSucc ≠ pd.vertex b.castSucc := by
  intro h
  rcases pd.vertex_distinct _ _ h with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hv := congrArg (fun x : Fin (len + 1) => x.val) h'
    exact hab (Fin.ext (by simpa using hv))
  · have := congrArg (fun x : Fin (len + 1) => x.val) h2
    simp at this
    omega
  · have := congrArg (fun x : Fin (len + 1) => x.val) h1
    simp at this
    omega

private lemma three_distinct_exists_avoids {α : Type*} [DecidableEq α]
    {a b c t1 t2 : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ s ∈ ({a, b, c} : Finset α), s ≠ t1 ∧ s ≠ t2 := by
  by_contra h
  push Not at h
  have hcard3 : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hsub : ({a, b, c} : Finset α) ⊆ {t1, t2} := by
    intro s hs
    by_cases h1 : s = t1
    · simp [h1]
    · have h2 : s = t2 := h s hs h1
      simp [h2]
  have hle := Finset.card_le_card hsub
  have hcard2 : ({t1, t2} : Finset α).card ≤ 2 := by
    have := Finset.card_insert_le t1 ({t2} : Finset α)
    simpa using this
  omega

omit [DecidableEq V] in
private lemma tripleVerts_iff_tripleEdges {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (hlen : 3 ≤ len) (pd : H.PathData x x len) :
    TripleVerts pd ↔ TripleEdges pd := by
  have hpos : 0 < len := by omega
  constructor
  · rintro ⟨t, a, b, c, hab, hac, hbc, ha, hb, hc⟩
    let next := finSuccShift hpos t
    obtain ⟨s, hs_mem, hs_t, hs_next⟩ :=
      three_distinct_exists_avoids hab hac hbc (t1 := t) (t2 := next)
    have hv_s : pd.vertex s.castSucc ∈ H.edge (pd.edgeAt t) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have htc : t ≠ cyclePred s := by
      intro h
      apply hs_next
      show s = finSuccShift hpos t
      rw [h, finSuccShift_cyclePred]
    have hv_cyc : pd.vertex s.castSucc ∈ H.edge (pd.edgeAt (cyclePred s)) := by
      have h := (pd.mem_edge (cyclePred s)).2
      rw [pd.vertex_succ_eq_shift hpos (cyclePred s), finSuccShift_cyclePred] at h
      exact h
    refine ⟨s, t, s, cyclePred s, hs_t.symm, htc,
      (cyclePred_ne_self hlen s).symm, hv_s, (pd.mem_edge s).1, hv_cyc⟩
  · rintro ⟨s, a, b, c, hab, hac, hbc, ha, hb, hc⟩
    obtain ⟨i, hi_mem, hi_s, hi_pred⟩ :=
      three_distinct_exists_avoids hab hac hbc (t1 := s) (t2 := cyclePred s)
    have hv_i : pd.vertex s.castSucc ∈ H.edge (pd.edgeAt i) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
      rcases hi_mem with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    let next := finSuccShift hpos i
    have hs_next : s ≠ next := by
      intro h
      have h' : finSuccShift hpos i = finSuccShift hpos (cyclePred s) := by
        rw [finSuccShift_cyclePred]
        exact h.symm
      exact hi_pred (finSuccShift_injective hpos h')
    have hi_next : i ≠ next := by
      exact (finSuccShift_ne_self hlen i).symm
    have hv_next : pd.vertex next.castSucc ∈ H.edge (pd.edgeAt i) := by
      have h := (pd.mem_edge i).2
      rw [pd.vertex_succ_eq_shift hpos i] at h
      exact h
    exact ⟨i, s, i, next, hi_s.symm, hs_next, hi_next,
      hv_i, (pd.mem_edge i).1, hv_next⟩

private lemma three_le_cycle_card_iff {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (pd : H.PathData x x len) (i : ι) :
    3 ≤ (H.edge i ∩ cycleVertexFinset pd).card ↔
      ∃ a b c : Fin len, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        pd.vertex a.castSucc ∈ H.edge i ∧
        pd.vertex b.castSucc ∈ H.edge i ∧
        pd.vertex c.castSucc ∈ H.edge i := by
  have hcast_ne_last : ∀ k : Fin len, k.castSucc ≠ Fin.last len := by
    intro k h
    have := congrArg Fin.val h
    simp at this
    omega
  constructor
  · intro h
    obtain ⟨u, hrest1⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < (H.edge i ∩ cycleVertexFinset pd).card)
    obtain ⟨v, hrest2⟩ := hrest1
    obtain ⟨w, hrest3⟩ := hrest2
    obtain ⟨hu, hv, hw, huv, huw, hvw⟩ := hrest3
    have idx : ∀ z ∈ cycleVertexFinset pd, ∃ k : Fin len, pd.vertex k.castSucc = z := by
      intro z hz
      obtain ⟨k, hk, hkz⟩ := Finset.mem_image.mp hz
      have hkne : k ≠ Fin.last len := (Finset.mem_filter.mp hk).2
      have hklt : k.val < len := by
        have h1 := k.isLt
        have h2 : k.val ≠ len := fun h => hkne (Fin.ext h)
        omega
      refine ⟨⟨k.val, hklt⟩, ?_⟩
      have hcast : (⟨k.val, hklt⟩ : Fin len).castSucc = k := Fin.ext rfl
      rw [hcast, hkz]
    obtain ⟨a, ha⟩ := idx u (Finset.mem_inter.mp hu).2
    obtain ⟨b, hb⟩ := idx v (Finset.mem_inter.mp hv).2
    obtain ⟨c, hc⟩ := idx w (Finset.mem_inter.mp hw).2
    refine ⟨a, b, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hab
      have : u = v := by rw [← ha, ← hb, hab]
      exact huv this
    · intro hac
      have : u = w := by rw [← ha, ← hc, hac]
      exact huw this
    · intro hbc
      have : v = w := by rw [← hb, ← hc, hbc]
      exact hvw this
    · rw [ha]; exact (Finset.mem_inter.mp hu).1
    · rw [hb]; exact (Finset.mem_inter.mp hv).1
    · rw [hc]; exact (Finset.mem_inter.mp hw).1
  · rintro ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
    let S : Finset V := {pd.vertex a.castSucc, pd.vertex b.castSucc, pd.vertex c.castSucc}
    have hSsub : S ⊆ H.edge i ∩ cycleVertexFinset pd := by
      intro z hz
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · refine Finset.mem_inter.mpr ⟨ha, ?_⟩
        exact Finset.mem_image.mpr ⟨a.castSucc,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast_ne_last a⟩, rfl⟩
      · refine Finset.mem_inter.mpr ⟨hb, ?_⟩
        exact Finset.mem_image.mpr ⟨b.castSucc,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast_ne_last b⟩, rfl⟩
      · refine Finset.mem_inter.mpr ⟨hc, ?_⟩
        exact Finset.mem_image.mpr ⟨c.castSucc,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast_ne_last c⟩, rfl⟩
    have hv_ab : pd.vertex a.castSucc ≠ pd.vertex b.castSucc := by
      intro h
      rcases pd.vertex_distinct _ _ h with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hv := congrArg (fun x : Fin (len + 1) => x.val) h'
        exact hab (Fin.ext (by simpa using hv))
      · have := congrArg (fun x : Fin (len + 1) => x.val) h2; simp at this; omega
      · have := congrArg (fun x : Fin (len + 1) => x.val) h1; simp at this; omega
    have hv_ac : pd.vertex a.castSucc ≠ pd.vertex c.castSucc := by
      intro h
      rcases pd.vertex_distinct _ _ h with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hv := congrArg (fun x : Fin (len + 1) => x.val) h'
        exact hac (Fin.ext (by simpa using hv))
      · have := congrArg (fun x : Fin (len + 1) => x.val) h2; simp at this; omega
      · have := congrArg (fun x : Fin (len + 1) => x.val) h1; simp at this; omega
    have hv_bc : pd.vertex b.castSucc ≠ pd.vertex c.castSucc := by
      intro h
      rcases pd.vertex_distinct _ _ h with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hv := congrArg (fun x : Fin (len + 1) => x.val) h'
        exact hbc (Fin.ext (by simpa using hv))
      · have := congrArg (fun x : Fin (len + 1) => x.val) h2; simp at this; omega
      · have := congrArg (fun x : Fin (len + 1) => x.val) h1; simp at this; omega
    have hcard3 : S.card = 3 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem (by simp [hv_ab, hv_ac]),
        Finset.card_insert_of_notMem (by simp [hv_bc]), Finset.card_singleton]
    have hle := Finset.card_le_card hSsub
    omega


private lemma cycleHasTriple_iff_tripleVerts {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (pd : H.PathData x x len) :
    CycleHasTriple pd ↔ TripleVerts pd := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ :=
      (three_le_cycle_card_iff pd (pd.edgeAt t)).mp ht
    exact ⟨t, a, b, c, hab, hac, hbc, ha, hb, hc⟩
  · rintro ⟨t, a, b, c, hab, hac, hbc, ha, hb, hc⟩
    exact ⟨t, (three_le_cycle_card_iff pd (pd.edgeAt t)).mpr
      ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩⟩

private lemma mem_dual_edge_iff {H : MultiHypergraph V ι} (q : ↥H.verts) (i : ι) :
    i ∈ (H.dual).edge q ↔ q.val ∈ H.edge i := by
  simp [MultiHypergraph.dual, MultiHypergraph.star, Finset.mem_filter]

private lemma tripleVerts_dualCycle_iff_tripleEdges {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (hlen : 3 ≤ len) (pd : H.PathData x x len) :
    TripleVerts (dualCycle (by omega : 0 < len) pd) ↔ TripleEdges pd := by
  have hpos : 0 < len := by omega
  let pds := dualCycle hpos pd
  have hvert : ∀ k : Fin len, pds.vertex k.castSucc = pd.edgeAt k := by
    intro k
    dsimp [pds, dualCycle]
    rw [cycIndex_castSucc]
  have hmem : ∀ (r i : Fin len),
      pds.vertex i.castSucc ∈ (H.dual).edge (pds.edgeAt r) ↔
        pd.vertex (finSuccShift hpos r).castSucc ∈ H.edge (pd.edgeAt i) := by
    intro r i
    rw [mem_dual_edge_iff]
    have h1 : (pds.edgeAt r).val = pd.vertex r.succ := rfl
    have h2 : pds.vertex i.castSucc = pd.edgeAt i := hvert i
    rw [h1, pd.vertex_succ_eq_shift hpos r, h2]
  constructor
  · rintro ⟨t, a, b, c, hab, hac, hbc, h1, h2, h3⟩
    exact ⟨finSuccShift hpos t, a, b, c, hab, hac, hbc,
      (hmem t a).mp h1, (hmem t b).mp h2, (hmem t c).mp h3⟩
  · rintro ⟨s, a, b, c, hab, hac, hbc, h1, h2, h3⟩
    refine ⟨cyclePred s, a, b, c, hab, hac, hbc, ?_, ?_, ?_⟩
    · apply (hmem (cyclePred s) a).mpr
      rwa [finSuccShift_cyclePred]
    · apply (hmem (cyclePred s) b).mpr
      rwa [finSuccShift_cyclePred]
    · apply (hmem (cyclePred s) c).mpr
      rwa [finSuccShift_cyclePred]

private lemma tripleVerts_primalCycle_iff_tripleEdges {H : MultiHypergraph V ι} {e : ι} {len : ℕ}
    [DecidableEq ι] (hlen : 3 ≤ len) (pd : (H.dual).PathData e e len) :
    TripleVerts (primalCycle (by omega : 0 < len) pd) ↔ TripleEdges pd := by
  have hpos : 0 < len := by omega
  let q := primalCycle hpos pd
  have hmem : ∀ (t i : Fin len),
      q.vertex i.castSucc ∈ H.edge (q.edgeAt t) ↔
        pd.vertex (finSuccShift hpos t).castSucc ∈ (H.dual).edge (pd.edgeAt i) := by
    intro t i
    rw [mem_dual_edge_iff]
    have hL : q.vertex i.castSucc = (pd.edgeAt i).val := by
      dsimp [q, primalCycle]
      rw [cycIndex_castSucc]
    have hE : q.edgeAt t = pd.vertex t.succ := rfl
    rw [hL, hE, pd.vertex_succ_eq_shift hpos t]
  constructor
  · rintro ⟨t, a, b, c, hab, hac, hbc, h1, h2, h3⟩
    exact ⟨finSuccShift hpos t, a, b, c, hab, hac, hbc,
      (hmem t a).mp h1, (hmem t b).mp h2, (hmem t c).mp h3⟩
  · rintro ⟨s, a, b, c, hab, hac, hbc, h1, h2, h3⟩
    refine ⟨cyclePred s, a, b, c, hab, hac, hbc, ?_, ?_, ?_⟩
    · apply (hmem (cyclePred s) a).mpr
      rwa [finSuccShift_cyclePred]
    · apply (hmem (cyclePred s) b).mpr
      rwa [finSuccShift_cyclePred]
    · apply (hmem (cyclePred s) c).mpr
      rwa [finSuccShift_cyclePred]

private lemma cycleHasTriple_dualCycle_iff {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    [DecidableEq ι] (hlen : 3 ≤ len) (pd : H.PathData x x len) :
    CycleHasTriple (dualCycle (by omega : 0 < len) pd) ↔ CycleHasTriple pd := by
  constructor
  · intro h
    have hTV := (cycleHasTriple_iff_tripleVerts _).mp h
    have hTE := (tripleVerts_dualCycle_iff_tripleEdges hlen pd).mp hTV
    exact (cycleHasTriple_iff_tripleVerts pd).mpr ((tripleVerts_iff_tripleEdges hlen pd).mpr hTE)
  · intro h
    have hTV := (cycleHasTriple_iff_tripleVerts pd).mp h
    have hTE := (tripleVerts_iff_tripleEdges hlen pd).mp hTV
    exact (cycleHasTriple_iff_tripleVerts _).mpr
      ((tripleVerts_dualCycle_iff_tripleEdges hlen pd).mpr hTE)

private lemma cycleHasTriple_primalCycle_iff {H : MultiHypergraph V ι} {e : ι} {len : ℕ}
    [DecidableEq ι] (hlen : 3 ≤ len) (pd : (H.dual).PathData e e len) :
    CycleHasTriple (primalCycle (by omega : 0 < len) pd) ↔ CycleHasTriple pd := by
  constructor
  · intro h
    have hTV := (cycleHasTriple_iff_tripleVerts _).mp h
    have hTE := (tripleVerts_primalCycle_iff_tripleEdges hlen pd).mp hTV
    exact (cycleHasTriple_iff_tripleVerts pd).mpr ((tripleVerts_iff_tripleEdges hlen pd).mpr hTE)
  · intro h
    have hTV := (cycleHasTriple_iff_tripleVerts pd).mp h
    have hTE := (tripleVerts_iff_tripleEdges hlen pd).mp hTV
    exact (cycleHasTriple_iff_tripleVerts _).mpr
      ((tripleVerts_primalCycle_iff_tripleEdges hlen pd).mpr hTE)

section BalancedDual

variable [DecidableEq ι]

/-- Proposition 4.4 (§4.3, p. 66): `H` is totally balanced iff its dual is. -/
@[bretto "B4.4-prop-totally" (page := 66) (status := proved) (fidelity := faithful)]
theorem isTotallyBalanced_iff_isTotallyBalanced_dual (H : MultiHypergraph V ι) :
    H.IsTotallyBalanced ↔ (H.dual).IsTotallyBalanced := by
  constructor
  · intro hbal x len pd hlen
    have hpos : 0 < len := by omega
    exact (cycleHasTriple_primalCycle_iff hlen pd).mp (hbal (primalCycle hpos pd) hlen)
  · intro hbal x len pd hlen
    have hpos : 0 < len := by omega
    exact (cycleHasTriple_dualCycle_iff hlen pd).mp (hbal (dualCycle hpos pd) hlen)

/-- Proposition 4.4 (§4.3, p. 66): `H` is balanced iff its dual is. -/
@[bretto "B4.4-prop" (page := 66) (status := proved) (fidelity := faithful)]
theorem isBalanced_iff_isBalanced_dual (H : MultiHypergraph V ι) :
    H.IsBalanced ↔ (H.dual).IsBalanced := by
  constructor
  · intro hbal x len pd hodd hlen
    have hpos : 0 < len := by omega
    exact (cycleHasTriple_primalCycle_iff hlen pd).mp (hbal (primalCycle hpos pd) hodd hlen)
  · intro hbal x len pd hodd hlen
    have hpos : 0 < len := by omega
    exact (cycleHasTriple_dualCycle_iff hlen pd).mp (hbal (dualCycle hpos pd) hodd hlen)

end BalancedDual

section ConformalOfBalanced

variable [DecidableEq ι]

/-- Proposition 4.5, conformal part (§4.3, p. 66): a balanced hypergraph
without isolated vertices is conformal. -/
@[bretto "B4.5-prop-conformal" (page := 66) (status := proved) (fidelity := strengthenedHyp)
  (note := "no-isolated-vertex hypothesis added by audit; edgeless and loop counterexamples in Examples")]
theorem IsBalanced.isConformal {H : MultiHypergraph V ι}
    (hbal : H.IsBalanced) (hv : H.verts.Nonempty)
    (hiso : H.IsWithoutIsolatedVertex) : H.IsConformal := by
  classical
  have hne : Nonempty ι := by
    obtain ⟨x, hx⟩ := hv
    have hxU : x ∈ H.edgeUnion := by rw [hiso]; exact hx
    obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hxU
    exact ⟨i⟩
  have hvdual : (H.dual).verts.Nonempty := by
    obtain ⟨i⟩ := hne
    exact ⟨i, by simp [MultiHypergraph.dual]⟩
  have hbalD : (H.dual).IsBalanced := (isBalanced_iff_isBalanced_dual H).mp hbal
  have hhellyD : (H.dual).IsHelly := hbalD.isHelly hvdual
  exact (isConformal_iff_isHelly_dual hiso).mpr hhellyD

end ConformalOfBalanced

private lemma cyclePred_finSuccShift {len : ℕ} (hlen : 0 < len) (k : Fin len) :
    cyclePred (finSuccShift hlen k) = k := by
  apply finSuccShift_injective hlen
  rw [finSuccShift_cyclePred]

omit [DecidableEq V] in
private lemma not_isBetaCycle_iff_tripleVerts {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (hlen : 3 ≤ len) (pd : H.PathData x x len) :
    ¬ pd.IsBetaCycle ↔ TripleVerts pd := by
  have hpos : 0 < len := by omega
  constructor
  · intro hβ
    have hnot : ¬ (∀ (i j : Fin len),
        pd.vertex i.castSucc ∈ H.edge (pd.edgeAt j) → j = i ∨ j = cyclePred i) := by
      intro hall
      exact hβ ⟨hlen, hall⟩
    push Not at hnot
    obtain ⟨i, j, hij, hji, hjc⟩ := hnot
    have hv_i : pd.vertex i.castSucc ∈ H.edge (pd.edgeAt j) := hij
    have hv_j : pd.vertex j.castSucc ∈ H.edge (pd.edgeAt j) := (pd.mem_edge j).1
    have hv_next : pd.vertex (finSuccShift hpos j).castSucc ∈ H.edge (pd.edgeAt j) := by
      have h := (pd.mem_edge j).2
      rw [pd.vertex_succ_eq_shift hpos j] at h
      exact h
    have hi_next : i ≠ finSuccShift hpos j := by
      intro h
      apply hjc
      rw [h, cyclePred_finSuccShift]
    have hj_next : j ≠ finSuccShift hpos j :=
      (finSuccShift_ne_self hlen j).symm
    have hij' : i ≠ j := fun h => hji h.symm
    exact ⟨j, i, j, finSuccShift hpos j, hij', hi_next, hj_next,
      hv_i, hv_j, hv_next⟩
  · intro hTV hβ
    obtain ⟨t, a, b, c, hab, hac, hbc, ha, hb, hc⟩ := hTV
    let next := finSuccShift hpos t
    obtain ⟨s, hs_mem, hs_t, hs_next⟩ :=
      three_distinct_exists_avoids hab hac hbc (t1 := t) (t2 := next)
    have hv_s : pd.vertex s.castSucc ∈ H.edge (pd.edgeAt t) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have hor := hβ.2 s t hv_s
    rcases hor with hst | hcp
    · exact hs_t hst.symm
    · apply hs_next
      change s = finSuccShift hpos t
      rw [hcp, finSuccShift_cyclePred]

/-- Theorem 4.13 (§4.5.1, p. 73), properties (a)⇔(b): `β`-acyclicity is
equivalent to total balancedness. -/
@[bretto "B4.13-thm-ab" (page := 73) (status := proved) (fidelity := faithful)]
theorem isBetaAcyclic_iff_isTotallyBalanced (H : MultiHypergraph V ι)
    (_hsimple : H.IsSimpleHypergraph) :
    H.IsBetaAcyclic ↔ H.IsTotallyBalanced := by
  constructor
  · intro hβ x len pd hlen
    have hnot := hβ pd
    exact (cycleHasTriple_iff_tripleVerts pd).mpr
      ((not_isBetaCycle_iff_tripleVerts hlen pd).mp hnot)
  · intro htot x len pd hβ
    have hTV := (cycleHasTriple_iff_tripleVerts pd).mp (htot pd hβ.1)
    exact (not_isBetaCycle_iff_tripleVerts hβ.1 pd).mpr hTV hβ

/-- Co-arboreal characterization (§4.5.2, p. 75): `H` is co-arboreal iff it
is conformal and every cycle of length at least `3` has three vertices in a
common hyperedge. -/
@[bretto "B4.5-coarboreal" (page := 75) (status := proved) (fidelity := strengthenedHyp)
  (note := "nonempty-edge and no-isolated-vertex hypotheses added by audit")]
theorem isCoArboreal_iff_isConformal_and_forall_cycle
    (H : MultiHypergraph V ι) [DecidableEq ι]
    (_hne : ∀ i, (H.edge i).Nonempty) (hiso : H.IsWithoutIsolatedVertex) :
    H.IsCoArboreal ↔ H.IsConformal ∧
      ∀ {x : V} {len : ℕ} (pd : H.PathData x x len), 3 ≤ len →
        ∃ a b c : Fin len, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          ∃ i, pd.vertex a.castSucc ∈ H.edge i ∧
            pd.vertex b.castSucc ∈ H.edge i ∧
            pd.vertex c.castSucc ∈ H.edge i := by
  classical
  by_cases hι : Nonempty ι
  · have : Nonempty ι := hι
    unfold IsCoArboreal IsArboreal
    constructor
    · rintro ⟨hhelly, hcyc⟩
      refine ⟨(isConformal_iff_isHelly_dual hiso).mpr hhelly, ?_⟩
      intro x len pd hlen
      have hpos : 0 < len := by omega
      have htr := hcyc (dualCycle hpos pd) hlen
      exact (dualCycle_triple_iff hlen pd).mp htr
    · rintro ⟨hconf, hcyc⟩
      refine ⟨(isConformal_iff_isHelly_dual hiso).mp hconf, ?_⟩
      intro e len pd hlen
      have hpos : 0 < len := by omega
      have htr := hcyc (primalCycle hpos pd) hlen
      exact (dual_cycle_triple_primal hlen pd).mpr htr
  · have hempty : IsEmpty ι := not_nonempty_iff.mp hι
    have hverts : H.verts = ∅ := by
      have huniv : (Finset.univ : Finset ι) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i _
        exact hempty.false i
      calc H.verts = H.edgeUnion := hiso.symm
        _ = ∅ := by simp [MultiHypergraph.edgeUnion]
    have hmax : H.IsMaximalTwoSectionClique ∅ := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [hverts]
      · intro x hx; exact absurd hx (Finset.notMem_empty x)
      · intro C' hC' _
        simpa [hverts] using hC'.1
    have hnotconf : ¬ H.IsConformal := by
      intro hconf
      obtain ⟨i, -⟩ := hconf ∅ hmax
      exact hempty.false i
    constructor
    · intro hco
      have hhelly : (H.dual).IsHelly := by
        unfold IsCoArboreal IsArboreal at hco
        exact hco.1
      obtain ⟨z, hz⟩ := hhelly ∅ (by
        intro i hi
        exact absurd hi (Finset.notMem_empty _))
      exact (hempty.false z).elim
    · intro h
      exact (hnotconf h.1).elim



private lemma exists_nonconsecutive_of_three_distinct {len : ℕ} (hlen : 4 ≤ len)
    {a b c : Fin len} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ u v : Fin len, u ≠ v ∧
      (u.val + 1) % len ≠ v.val ∧ (v.val + 1) % len ≠ u.val ∧
      ((u = a ∧ v = b) ∨ (u = a ∧ v = c) ∨ (u = b ∧ v = c)) := by
  by_cases h1 : (a.val + 1) % len ≠ b.val ∧ (b.val + 1) % len ≠ a.val
  · exact ⟨a, b, hab, h1.1, h1.2, Or.inl ⟨rfl, rfl⟩⟩
  by_cases h2 : (a.val + 1) % len ≠ c.val ∧ (c.val + 1) % len ≠ a.val
  · exact ⟨a, c, hac, h2.1, h2.2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  by_cases h3 : (b.val + 1) % len ≠ c.val ∧ (c.val + 1) % len ≠ b.val
  · exact ⟨b, c, hbc, h3.1, h3.2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  exfalso
  push Not at h1 h2 h3
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hacv : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have hbcv : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have hmod : ∀ n, n < len → (n + 1) % len = if n + 1 = len then 0 else n + 1 := by
    intro n hn
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod a.val ha, hmod b.val hb] at h1
  rw [hmod a.val ha, hmod c.val hc] at h2
  rw [hmod b.val hb, hmod c.val hc] at h3
  split_ifs at h1 h2 h3 <;> omega

/-- Helper for Prop. 4.10: in a Helly hypergraph with chordal line graph,
every cycle of length `≥ 3` in `L(H)` contains three distinct vertices whose
hyperedges have a nonempty common intersection. -/
private lemma finSuccShift_iterate_val {len : ℕ} (hlen : 0 < len) (k : ℕ) (s : Fin len) :
    (((finSuccShift hlen)^[k]) s).val = (s.val + k) % len := by
  induction k with
  | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.add_zero]
      rw [Nat.mod_eq_of_lt s.isLt]
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      show ((((finSuccShift hlen)^[k]) s).val + 1) % len = (s.val + (k + 1)) % len
      rw [ih]
      have h1 := Nat.mod_add_mod (s.val + k) len 1
      rw [h1]
      congr 1

private lemma finSuccShift_iterate_ne_self {len : ℕ} (hlen : 0 < len) {k : ℕ}
    (hk0 : 0 < k) (hklt : k < len) (s : Fin len) :
    (((finSuccShift hlen)^[k]) s) ≠ s := by
  intro h
  have hv := congrArg Fin.val h
  rw [finSuccShift_iterate_val hlen k s] at hv
  have hs := s.isLt
  rcases lt_or_ge (s.val + k) len with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · rw [Nat.mod_eq_sub_mod hge] at hv
    have hlt2 : s.val + k - len < len := by omega
    rw [Nat.mod_eq_of_lt hlt2] at hv
    omega

private lemma nonconsecutive_iff_ne_finSuccShift {len : ℕ} (hlen : 0 < len)
    (a b : Fin len) :
    ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
        (a.val = 0 ∧ b.val = len - 1) ∨ (b.val = 0 ∧ a.val = len - 1)) ↔
      b ≠ finSuccShift hlen a ∧ a ≠ finSuccShift hlen b := by
  constructor
  · intro h
    constructor
    · intro hb
      have hv : b.val = (a.val + 1) % len := congrArg Fin.val hb
      have ha := a.isLt
      have hb' := b.isLt
      rcases lt_or_ge (a.val + 1) len with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hv
        exact h (Or.inl hv.symm)
      · have hale : a.val + 1 = len := by omega
        rw [hale, Nat.mod_self] at hv
        have hb0 : b.val = 0 := hv
        exact h (Or.inr (Or.inr (Or.inr ⟨hb0, by omega⟩)))
    · intro ha
      have hv : a.val = (b.val + 1) % len := congrArg Fin.val ha
      have ha' := a.isLt
      have hb' := b.isLt
      rcases lt_or_ge (b.val + 1) len with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hv
        exact h (Or.inr (Or.inl hv.symm))
      · have hble : b.val + 1 = len := by omega
        rw [hble, Nat.mod_self] at hv
        have ha0 : a.val = 0 := hv
        exact h (Or.inr (Or.inr (Or.inl ⟨ha0, by omega⟩)))
  · intro ⟨h1, h2⟩ hnc
    rcases hnc with h | h | ⟨ha0, hbl⟩ | ⟨hb0, hal⟩
    · apply h1
      apply Fin.ext
      show b.val = (a.val + 1) % len
      rw [h, Nat.mod_eq_of_lt b.isLt]
    · apply h2
      apply Fin.ext
      show a.val = (b.val + 1) % len
      rw [h, Nat.mod_eq_of_lt a.isLt]
    · apply h2
      apply Fin.ext
      show a.val = (b.val + 1) % len
      rw [ha0, hbl]
      have hlen1 : len - 1 + 1 = len := Nat.sub_add_cancel (by omega : 1 ≤ len)
      rw [hlen1, Nat.mod_self]
    · apply h1
      apply Fin.ext
      show b.val = (a.val + 1) % len
      rw [hb0, hal]
      have hlen1 : len - 1 + 1 = len := Nat.sub_add_cancel (by omega : 1 ≤ len)
      rw [hlen1, Nat.mod_self]

private lemma exists_nonconsecutive_to_shift_or_self {len : ℕ} (hlen : 4 ≤ len)
    (s r : Fin len) (hrs : r ≠ s) (hrp : r ≠ cyclePred s) :
    ∃ p : Fin len, (p = r ∨ p = finSuccShift (by omega : 0 < len) r) ∧
      p ≠ s ∧
      ¬ (s.val + 1 = p.val ∨ p.val + 1 = s.val ∨
        (s.val = 0 ∧ p.val = len - 1) ∨ (p.val = 0 ∧ s.val = len - 1)) := by
  have hpos : 0 < len := by omega
  by_cases hform : (s.val + 1 = r.val ∨ r.val + 1 = s.val ∨
        (s.val = 0 ∧ r.val = len - 1) ∨ (r.val = 0 ∧ s.val = len - 1))
  · -- `r` is adjacent to `s`; it must be the successor, and `shift r` gives
    -- a nonconsecutive position.
    have hnot : ¬ (r ≠ finSuccShift hpos s ∧ s ≠ finSuccShift hpos r) := by
      intro hconj
      exact absurd hform ((nonconsecutive_iff_ne_finSuccShift hpos s r).mpr hconj)
    have hsr : r = finSuccShift hpos s := by
      rcases (not_and_or.mp hnot) with h1 | h2
      · exact not_not.mp h1
      · exfalso
        apply hrp
        apply finSuccShift_injective hpos
        rw [finSuccShift_cyclePred]
        exact (not_not.mp h2).symm
    refine ⟨finSuccShift hpos r, Or.inr rfl, ?_, ?_⟩
    · intro heq
      rw [hsr] at heq
      exact finSuccShift_iterate_ne_self hpos (k := 2) (by norm_num) (by omega) s heq
    · rw [nonconsecutive_iff_ne_finSuccShift hpos s (finSuccShift hpos r)]
      constructor
      · intro heq
        rw [hsr] at heq
        have hstep := finSuccShift_injective hpos heq
        exact finSuccShift_ne_self (by omega : 3 ≤ len) s hstep
      · intro heq
        rw [hsr] at heq
        exact finSuccShift_iterate_ne_self hpos (k := 3) (by norm_num) (by omega) s
          heq.symm
  · -- `r` itself is nonconsecutive to `s`.
    exact ⟨r, Or.inl rfl, hrs, hform⟩

private lemma isChordal_lineGraph_of_isTotallyBalanced {H : MultiHypergraph V ι}
    [DecidableEq ι] (hbal : H.IsTotallyBalanced) : H.lineGraph.IsChordal := by
  classical
  intro x len pd hlen
  have h4 : 4 ≤ len := by omega
  have hpos : 0 < len := by omega
  have hstep_ne : ∀ k : Fin len,
      (H.edge (pd.vertex k.castSucc) ∩ H.edge (pd.vertex k.succ)).Nonempty := by
    intro k
    have hm := pd.mem_edge k
    have hne_v : pd.vertex k.castSucc ≠ pd.vertex k.succ := by
      intro heq
      rcases pd.vertex_distinct k.castSucc k.succ heq with h | h | h
      · have := congrArg Fin.val h; simp at this
      · have h1 := congrArg Fin.val h.1; have h2 := congrArg Fin.val h.2
        simp at h1 h2; omega
      · have h1 := congrArg Fin.val h.1; have h2 := congrArg Fin.val h.2
        simp at h1 h2
    exact lineGraph_edge_inter hm.1 hm.2 hne_v
  have hadj_of_common : ∀ {a b : Fin len} {w : V}, a ≠ b →
      w ∈ H.edge (pd.vertex a.castSucc) → w ∈ H.edge (pd.vertex b.castSucc) →
      H.lineGraph.Adjacent (pd.vertex a.castSucc) (pd.vertex b.castSucc) := by
    intro a b w hab ha hb
    have hne_ab : pd.vertex a.castSucc ≠ pd.vertex b.castSucc := by
      intro heq
      rcases pd.vertex_distinct a.castSucc b.castSucc heq with h | h | h
      · exact hab (Fin.ext (by simpa using congrArg Fin.val h))
      · have := congrArg Fin.val h.2; simp at this; have := b.isLt; omega
      · have := congrArg Fin.val h.1; simp at this; have := a.isLt; omega
    exact exists_lineGraph_edge hne_ab ⟨w, Finset.mem_inter.mpr ⟨ha, hb⟩⟩
  choose w hw using hstep_ne
  have hwa : ∀ k : Fin len, w k ∈ H.edge (pd.vertex k.castSucc) :=
    fun k => (Finset.mem_inter.mp (hw k)).1
  have hwb : ∀ k : Fin len, w k ∈ H.edge (pd.vertex k.succ) :=
    fun k => (Finset.mem_inter.mp (hw k)).2
  have hwb_cast : ∀ k : Fin len,
      w k ∈ H.edge (pd.vertex (finSuccShift hpos k).castSucc) := by
    intro k
    have h := hwb k
    rwa [pd.vertex_succ_eq_shift hpos k] at h
  by_cases hinj : Function.Injective w
  · -- Distinct witnesses form a cycle in `H`; total balancedness yields a chord.
    let vtx : Fin (len + 1) → V := fun k =>
      if hk : k.val < len then w ⟨k.val, hk⟩ else w ⟨0, by omega⟩
    let edg : Fin len → ι := fun k => pd.vertex (finSuccShift hpos k).castSucc
    have hvtx_cast : ∀ k : Fin len, vtx k.castSucc = w k := by
      intro k
      simp [vtx, k.isLt]
    have hvtx_zero : vtx 0 = w ⟨0, by omega⟩ := by
      simp [vtx, hpos]
    have hvtx_last : vtx (Fin.last len) = w ⟨0, by omega⟩ := by
      simp [vtx, Fin.last]
    have hvtx_succ : ∀ k : Fin len, vtx k.succ = w (finSuccShift hpos k) := by
      intro k
      by_cases hlt : k.val + 1 < len
      · have hk : k.succ.val < len := by simpa using hlt
        have hmod : (k.val + 1) % len = k.val + 1 := Nat.mod_eq_of_lt hlt
        simp only [vtx, dite_eq_left hk, finSuccShift]
        congr 1
        exact Fin.ext (by simp [hmod])
      · have hlast : k.val + 1 = len := by have := k.isLt; omega
        have hk : ¬ k.succ.val < len := by simp [Fin.val_succ]; omega
        simp only [vtx, dite_eq_right hk, finSuccShift]
        congr 1
        exact Fin.ext (by simp [hlast])
    have hcast_inj : ∀ a b : Fin len,
        pd.vertex a.castSucc = pd.vertex b.castSucc → a = b := by
      intro a b hab
      rcases pd.vertex_distinct a.castSucc b.castSucc hab with h | h | h
      · exact Fin.ext (by simpa using congrArg Fin.val h)
      · have h1 := congrArg Fin.val h.1
        have h2 := congrArg Fin.val h.2
        simp at h1 h2
        have := b.isLt
        omega
      · have h1 := congrArg Fin.val h.1
        have h2 := congrArg Fin.val h.2
        simp at h1 h2
        have := a.isLt
        omega
    let pdH : H.PathData (w ⟨0, by omega⟩) (w ⟨0, by omega⟩) len :=
      { vertex := vtx
        edgeAt := edg
        vertex_zero := hvtx_zero
        vertex_last := hvtx_last
        mem_edge := fun k => by
          constructor
          · show vtx k.castSucc ∈ H.edge (pd.vertex (finSuccShift hpos k).castSucc)
            rw [hvtx_cast k]
            exact hwb_cast k
          · show vtx k.succ ∈ H.edge (pd.vertex (finSuccShift hpos k).castSucc)
            rw [hvtx_succ k]
            exact hwa (finSuccShift hpos k)
        vertex_distinct := fun p q hpq => by
          by_cases hp : p.val < len <;> by_cases hq : q.val < len
          · simp only [vtx, hp, hq, dite_eq_left] at hpq
            have := congrArg Fin.val (hinj hpq)
            left; exact Fin.ext this
          · simp only [vtx, hp, hq, dite_eq_left, dite_eq_right, not_false_eq_true] at hpq
            have hval := congrArg Fin.val (hinj hpq)
            right; left
            exact ⟨Fin.ext hval, Fin.ext (by have := q.isLt; simp; omega)⟩
          · simp only [vtx, hp, hq, dite_eq_left, dite_eq_right, not_false_eq_true] at hpq
            have hval := congrArg Fin.val (hinj hpq.symm)
            right; right
            exact ⟨Fin.ext (by have := p.isLt; simp; omega), Fin.ext hval⟩
          · left; exact Fin.ext (by have := p.isLt; have := q.isLt; omega)
        edge_injective := fun p q hpq => by
          exact finSuccShift_injective hpos (hcast_inj _ _ hpq) }
    obtain ⟨t, a, b, c, hab, hac, hbc, ha, hb, hc⟩ :=
      (cycleHasTriple_iff_tripleVerts pdH).mp (hbal pdH (by omega))
    let s : Fin len := finSuccShift hpos t
    have hwa_s : w a ∈ H.edge (pd.vertex s.castSucc) := by
      change vtx a.castSucc ∈ H.edge (pd.vertex (finSuccShift hpos t).castSucc) at ha
      rw [hvtx_cast a] at ha
      exact ha
    have hwb_s : w b ∈ H.edge (pd.vertex s.castSucc) := by
      change vtx b.castSucc ∈ H.edge (pd.vertex (finSuccShift hpos t).castSucc) at hb
      rw [hvtx_cast b] at hb
      exact hb
    have hwc_s : w c ∈ H.edge (pd.vertex s.castSucc) := by
      change vtx c.castSucc ∈ H.edge (pd.vertex (finSuccShift hpos t).castSucc) at hc
      rw [hvtx_cast c] at hc
      exact hc
    obtain ⟨r, hr_mem, hr_s, hr_pred⟩ :=
      three_distinct_exists_avoids (a := a) (b := b) (c := c)
        (t1 := s) (t2 := cyclePred s) hab hac hbc
    have hwr_s : w r ∈ H.edge (pd.vertex s.castSucc) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
      rcases hr_mem with rfl | rfl | rfl
      · exact hwa_s
      · exact hwb_s
      · exact hwc_s
    obtain ⟨p, hp_mem, hp_ne_s, hp_nc⟩ :=
      exists_nonconsecutive_to_shift_or_self h4 s r hr_s hr_pred
    have hwr_p : w r ∈ H.edge (pd.vertex p.castSucc) := by
      rcases hp_mem with hp_r | hp_shift
      · rw [hp_r]; exact hwa r
      · rw [hp_shift]; exact hwb_cast r
    refine ⟨s, p, hp_ne_s.symm, hp_nc, ?_⟩
    exact hadj_of_common hp_ne_s.symm hwr_s hwr_p
  · -- Two positions share a vertex: that common vertex yields the chord.
    rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨a, b, hwa_eq, hab⟩ := hinj
    let sa : Fin len := finSuccShift hpos a
    let sb : Fin len := finSuccShift hpos b
    have hmem_a : w a ∈ H.edge (pd.vertex a.castSucc) := hwa a
    have hmem_sa : w a ∈ H.edge (pd.vertex sa.castSucc) := hwb_cast a
    have hmem_b : w a ∈ H.edge (pd.vertex b.castSucc) := hwa_eq ▸ hwa b
    have hmem_sb : w a ∈ H.edge (pd.vertex sb.castSucc) := hwa_eq ▸ hwb_cast b
    by_cases h1 : pd.NonconsecutiveVertices a b
    · exact ⟨a, b, hab, h1, hadj_of_common hab hmem_a hmem_b⟩
    by_cases h2 : a ≠ sb ∧ pd.NonconsecutiveVertices a sb
    · exact ⟨a, sb, h2.1, h2.2, hadj_of_common h2.1 hmem_a hmem_sb⟩
    by_cases h3 : sa ≠ b ∧ pd.NonconsecutiveVertices sa b
    · exact ⟨sa, b, h3.1, h3.2, hadj_of_common h3.1 hmem_sa hmem_b⟩
    have hmod_succ : ∀ n, n < len → (n + 1) % len = if n + 1 = len then 0 else n + 1 := by
      intro n hn
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    by_cases h4 : pd.NonconsecutiveVertices sa sb
    · have hsab : sa ≠ sb := by
        intro h; apply hab
        have hm : (a.val + 1) % len = (b.val + 1) % len := by
          have := congrArg Fin.val h
          simpa [sa, sb, finSuccShift] using this
        have ha := a.isLt; have hb := b.isLt
        rw [hmod_succ a.val ha, hmod_succ b.val hb] at hm
        split_ifs at hm <;> exact Fin.ext (by omega)
      exact ⟨sa, sb, hsab, h4, hadj_of_common hsab hmem_sa hmem_sb⟩
    exfalso
    unfold PathData.NonconsecutiveVertices at h1 h2 h3 h4
    have ha := a.isLt; have hb := b.isLt
    have hhab : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hsav : sa.val = if a.val + 1 = len then 0 else a.val + 1 := by
      dsimp [sa, finSuccShift]; exact hmod_succ a.val ha
    have hsbv : sb.val = if b.val + 1 = len then 0 else b.val + 1 := by
      dsimp [sb, finSuccShift]; exact hmod_succ b.val hb
    split_ifs at hsav hsbv <;> omega

/-- Theorem 4.8 (§4.3, p. 66): every *totally* balanced hypergraph is a
subtree hypergraph. Deferred: via Corollary 4.1, Lemma 4.3 (line graphs
chordal — chordality now defined in `Chapter4/Basic.lean`), and Theorem 2.2
(deferred). The book states this for "(totally) balanced" hypergraphs; for
plain balanced it is **false** — the 4-cycle `C₄` is balanced but not a
subtree hypergraph (counterexample in `Bretto/Chapter4/Examples.lean`;
`docs/ERRATA.md` E1). Audit (§2.2): audited in its corrected (totally balanced) form — the balanced form is false (`C₄` counterexamples in `Bretto/Chapter4/Examples.lean`, `docs/ERRATA.md` E1). Independent audit F3: the book's standing hypotheses (§1, p. 1: nonempty vertices, no empty hyperedge) must also be explicit — the single empty edge is totally balanced vacuously but not a subtree hypergraph (counterexample `emptyEdgeHypergraph` in `Bretto/Chapter4/Examples.lean`).
-/
@[bretto "B4.8-thm" (page := 66) (status := proved) (fidelity := corrected)
  (note := "book parentheses: false for balanced (C4); ERRATA E1; standing hyps explicit (F3)")]
theorem IsTotallyBalanced.isSubtreeHypergraph {H : MultiHypergraph V ι}
    [DecidableEq ι] (hbal : H.IsTotallyBalanced) (hv : H.verts.Nonempty)
    (hne : ∀ i, (H.edge i).Nonempty) : H.IsSubtreeHypergraph := by
  have hbal' : H.IsBalanced := fun pd _ hlen => hbal pd hlen
  exact (isSubtreeHypergraph_iff_isHelly_and_isChordal_lineGraph H hne).mpr
    ⟨hbal'.isHelly hv, isChordal_lineGraph_of_isTotallyBalanced hbal⟩

/-- Helper for Prop. 4.10: in a Helly hypergraph with chordal line graph,
every cycle of length `≥ 3` in `L(H)` contains three distinct vertices whose
hyperedges have a nonempty common intersection. -/
private lemma lineGraph_triple_of_isChordal {H : MultiHypergraph V ι} [DecidableEq ι]
    (hhelly : H.IsHelly) (hch : H.lineGraph.IsChordal) :
    ∀ (len : ℕ) {i : ι} (pd : H.lineGraph.PathData i i len), 3 ≤ len →
      ∃ a b c : Fin len, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ((H.edge (pd.vertex a.castSucc) ∩ H.edge (pd.vertex b.castSucc)) ∩
          H.edge (pd.vertex c.castSucc)).Nonempty := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro i pd hlen
    by_cases h3 : len = 3
    · subst h3
      have hne_pair : ∀ (p q : Fin 3), p ≠ q →
          (H.edge (pd.vertex p.castSucc) ∩ H.edge (pd.vertex q.castSucc)).Nonempty := by
        intro p q hpq
        have hstep : ∀ k : Fin 3,
            (H.edge (pd.vertex k.castSucc) ∩ H.edge (pd.vertex k.succ)).Nonempty := by
          intro k
          have hm := pd.mem_edge k
          have hne_v : pd.vertex k.castSucc ≠ pd.vertex k.succ := by
            intro heq
            rcases pd.vertex_distinct k.castSucc k.succ heq with h | h | h
            · have := congrArg Fin.val h; simp at this
            · have h1 := congrArg Fin.val h.1; have h2 := congrArg Fin.val h.2
              simp at h1 h2; exact absurd (h1 ▸ h2) (by decide)
            · have h1 := congrArg Fin.val h.1; have h2 := congrArg Fin.val h.2
              simp at h1 h2
          exact lineGraph_edge_inter hm.1 hm.2 hne_v
        have hv3 : pd.vertex (Fin.last 3) = pd.vertex 0 :=
          pd.vertex_last.trans pd.vertex_zero.symm
        fin_cases p <;> fin_cases q
        · exact absurd rfl hpq
        · exact hstep 0
        · have := hstep 2; rw [show (2 : Fin 3).succ = Fin.last 3 from rfl, hv3] at this
          simpa [Finset.inter_comm] using this
        · have := hstep 0; simpa [Finset.inter_comm] using this
        · exact absurd rfl hpq
        · exact hstep 1
        · have := hstep 2; rw [show (2 : Fin 3).succ = Fin.last 3 from rfl, hv3] at this
          exact this
        · have := hstep 1; simpa [Finset.inter_comm] using this
        · exact absurd rfl hpq
      let J : Finset ι := {pd.vertex 0, pd.vertex 1, pd.vertex 2}
      have hJ : H.IsIntersectingFamily J := by
        intro a ha b hb
        simp only [J, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hne_pair 0 1 (by decide)).mono Finset.inter_subset_left |>.imp
            (fun x hx => Finset.mem_inter.mpr ⟨hx, hx⟩)
        · exact hne_pair 0 1 (by decide)
        · exact hne_pair 0 2 (by decide)
        · exact hne_pair 1 0 (by decide)
        · exact (hne_pair 1 0 (by decide)).mono Finset.inter_subset_left |>.imp
            (fun x hx => Finset.mem_inter.mpr ⟨hx, hx⟩)
        · exact hne_pair 1 2 (by decide)
        · exact hne_pair 2 0 (by decide)
        · exact hne_pair 2 1 (by decide)
        · exact (hne_pair 2 0 (by decide)).mono Finset.inter_subset_left |>.imp
            (fun x hx => Finset.mem_inter.mpr ⟨hx, hx⟩)
      obtain ⟨w, hw⟩ := hhelly J hJ
      have hmemJ := (Finset.mem_filter.mp hw).2
      refine ⟨0, 1, 2, by decide, by decide, by decide, w, ?_⟩
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr
          ⟨hmemJ ⟨pd.vertex 0, by simp [J]⟩, hmemJ ⟨pd.vertex 1, by simp [J]⟩⟩,
         hmemJ ⟨pd.vertex 2, by simp [J]⟩⟩
    · have h4 : 4 ≤ len := by omega
      obtain ⟨a₀, b₀, hab₀, hnc₀, hadj₀⟩ := hch pd (by omega)
      -- WLOG `a.val < b.val`
      obtain ⟨a, b, hab_lt, hnc, hadj⟩ :
          ∃ a b : Fin len, a.val < b.val ∧ pd.NonconsecutiveVertices a b ∧
            H.lineGraph.Adjacent (pd.vertex a.castSucc) (pd.vertex b.castSucc) := by
        rcases lt_or_gt_of_ne (fun h => hab₀ (Fin.ext h)) with hlt | hgt
        · exact ⟨a₀, b₀, hlt, hnc₀, hadj₀⟩
        · refine ⟨b₀, a₀, hgt, ?_, ?_⟩
          · intro h; apply hnc₀
            rcases h with h | h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr h))
            · exact Or.inr (Or.inr (Or.inl h))
          · obtain ⟨p, hp1, hp2⟩ := hadj₀
            exact ⟨p, hp2, hp1⟩
      have hdiff_ge : 2 ≤ b.val - a.val := by
        by_contra hlt; push Not at hlt
        exact hnc (Or.inl (by omega))
      have hdiff_le : b.val - a.val ≤ len - 2 := by
        by_contra hgt; push Not at hgt
        have := b.isLt
        exact hnc (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      have hne_ab : pd.vertex a.castSucc ≠ pd.vertex b.castSucc := by
        intro heq
        rcases pd.vertex_distinct a.castSucc b.castSucc heq with h | h | h
        · have := congrArg Fin.val h; simp at this; omega
        · have := congrArg Fin.val h.2; simp at this; have := b.isLt; omega
        · have := congrArg Fin.val h.1; simp at this; have := a.isLt; omega
      obtain ⟨ech, hcha, hchb⟩ := hadj
      have hcard_line : ∀ e, (H.lineGraph.edge e).card = 2 :=
        fun e => (Finset.mem_filter.mp e.property).2.1
      have hpair_eq : ∀ {u v : ι} {e}, u ≠ v → u ∈ H.lineGraph.edge e →
          v ∈ H.lineGraph.edge e → H.lineGraph.edge e = {u, v} := by
        intro u v e huv hu hv
        have hsub : ({u, v} : Finset ι) ⊆ H.lineGraph.edge e := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hu
          · exact (Finset.mem_singleton.mp hx) ▸ hv
        exact (Finset.eq_of_subset_of_card_le hsub
          (by rw [hcard_line e, Finset.card_pair huv])).symm
      have hch_eq : H.lineGraph.edge ech = {pd.vertex a.castSucc, pd.vertex b.castSucc} :=
        hpair_eq hne_ab hcha hchb
      -- Vertex distinctness helper for `Fin len`
      have hv_inj : ∀ p q : Fin len, pd.vertex p.castSucc = pd.vertex q.castSucc → p = q := by
        intro p q hpq
        rcases pd.vertex_distinct p.castSucc q.castSucc hpq with h | h | h
        · exact Fin.ext (by simpa using congrArg Fin.val h)
        · have := congrArg Fin.val h.2; simp at this; have := q.isLt; omega
        · have := congrArg Fin.val h.1; simp at this; omega
      -- Chord edge is distinct from every cycle edge in `[a, b)`
      have hch_ne : ∀ r : Fin len, pd.edgeAt r ≠ ech := by
        intro r hr
        have hm := pd.mem_edge r
        rw [hr, hch_eq] at hm
        have h1 : pd.vertex r.castSucc = pd.vertex a.castSucc ∨
            pd.vertex r.castSucc = pd.vertex b.castSucc := by
          simpa [Finset.mem_insert, Finset.mem_singleton] using hm.1
        have h2 : pd.vertex r.succ = pd.vertex a.castSucc ∨
            pd.vertex r.succ = pd.vertex b.castSucc := by
          simpa [Finset.mem_insert, Finset.mem_singleton] using hm.2
        have hne_rs : pd.vertex r.castSucc ≠ pd.vertex r.succ := by
          intro heq
          rcases pd.vertex_distinct r.castSucc r.succ heq with h | h | h
          · have := congrArg Fin.val h; simp at this
          · have h1 := congrArg Fin.val h.1; have h2 := congrArg Fin.val h.2
            simp at h1 h2; omega
          · have h1 := congrArg Fin.val h.1; have h2 := congrArg Fin.val h.2
            simp at h1 h2
        have hr_next : ∀ c : Fin len, pd.vertex r.succ = pd.vertex c.castSucc →
            (r.val + 1 = c.val) ∨ (r.val = len - 1 ∧ c.val = 0) := by
          intro c hc
          by_cases hlast : r.val + 1 < len
          · left
            have : pd.vertex (⟨r.val + 1, hlast⟩ : Fin len).castSucc = pd.vertex c.castSucc := hc
            have := congrArg Fin.val (hv_inj _ c this)
            simpa using this
          · right
            have hrlast : r.succ = Fin.last len := Fin.ext (by simp; have := r.isLt; omega)
            have hlast0 : pd.vertex (Fin.last len) = pd.vertex 0 :=
              pd.vertex_last.trans pd.vertex_zero.symm
            rw [hrlast, hlast0] at hc
            have : pd.vertex (⟨0, by omega⟩ : Fin len).castSucc = pd.vertex c.castSucc := hc
            have := congrArg Fin.val (hv_inj _ c this)
            exact ⟨by have := r.isLt; omega, by simpa using this.symm⟩
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hne_rs (h1.trans h2.symm)
        · have hra := congrArg Fin.val (hv_inj r a h1)
          rcases hr_next b h2 with hstep | ⟨hlast, h0⟩
          · exact hnc (Or.inl (by omega))
          · exact hnc (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · have hrb := congrArg Fin.val (hv_inj r b h1)
          rcases hr_next a h2 with hstep | ⟨hlast, h0⟩
          · exact hnc (Or.inr (Or.inl (by omega)))
          · exact hnc (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
        · exact hne_rs (h1.trans h2.symm)
      set m : ℕ := b.val - a.val + 1 with hm_def
      let vtx : Fin (m + 1) → ι := fun k =>
        if hk : k.val < m then
          pd.vertex (⟨a.val + k.val, by have := b.isLt; omega⟩ : Fin len).castSucc
        else pd.vertex a.castSucc
      let edg : Fin m → _ := fun k =>
        if hk : k.val + 1 < m then
          pd.edgeAt ⟨a.val + k.val, by have := b.isLt; omega⟩
        else ech
      let pd' : H.lineGraph.PathData (pd.vertex a.castSucc) (pd.vertex a.castSucc) m :=
        { vertex := vtx
          edgeAt := edg
          vertex_zero := by
            simp only [vtx, Fin.val_zero, Nat.add_zero]
            exact dite_eq_left (by omega)
          vertex_last := by simp [vtx, Fin.last]
          mem_edge := fun k => by
            by_cases hk : k.val + 1 < m
            · have hk1 : k.val < m := by omega
              have hk2 : k.val + 1 < m := hk
              simp only [edg, vtx, hk, hk1, dite_eq_left, Fin.val_castSucc, Fin.val_succ]
              have heq_succ : (⟨a.val + (k.val + 1), by have := b.isLt; omega⟩ : Fin len).castSucc =
                  (⟨a.val + k.val, by have := b.isLt; omega⟩ : Fin len).succ :=
                Fin.ext (by simp [Nat.add_assoc])
              rw [heq_succ]
              exact pd.mem_edge _
            · have hk1 : k.val < m := k.isLt
              have hklast : k.val = b.val - a.val := by omega
              have hnot : ¬ (k.val + 1 < m) := hk
              simp only [edg, vtx, hk1, hnot, dite_eq_left,
                Fin.val_castSucc, Fin.val_succ]
              have hb_eq : (⟨a.val + k.val, by have := b.isLt; omega⟩ : Fin len) = b :=
                Fin.ext (by simp; omega)
              rw [hb_eq]
              exact ⟨hchb, hcha⟩
          vertex_distinct := fun p q hpq => by
            by_cases hp : p.val < m <;> by_cases hq : q.val < m
            · simp only [vtx, hp, hq, dite_eq_left] at hpq
              have := congrArg Fin.val (hv_inj _ _ hpq)
              left; exact Fin.ext (by simp at this; omega)
            · simp only [vtx, hp, hq] at hpq
              have := congrArg Fin.val (hv_inj _ a hpq)
              right; left
              exact ⟨Fin.ext (by simp at this; omega), Fin.ext (by have := q.isLt; simp; omega)⟩
            · simp only [vtx, hp, hq, dite_eq_left] at hpq
              have := congrArg Fin.val (hv_inj _ a hpq.symm)
              right; right
              exact ⟨Fin.ext (by have := p.isLt; simp; omega), Fin.ext (by simp at this; omega)⟩
            · left; exact Fin.ext (by have := p.isLt; have := q.isLt; omega)
          edge_injective := fun p q hpq => by
            by_cases hp : p.val + 1 < m <;> by_cases hq : q.val + 1 < m
            · simp only [edg, hp, hq, dite_eq_left] at hpq
              have := congrArg Fin.val (pd.edge_injective hpq)
              exact Fin.ext (by simp at this; omega)
            · simp only [edg, hp, hq, dite_eq_left] at hpq
              exact absurd hpq (hch_ne _)
            · simp only [edg, hp, hq, dite_eq_left] at hpq
              exact absurd hpq.symm (hch_ne _)
            · exact Fin.ext (by have := p.isLt; have := q.isLt; omega) }
      obtain ⟨p, q, r, hpq, hpr, hqr, hne⟩ := ih m (by omega) pd' (by omega)
      refine ⟨⟨a.val + p.val, by have := b.isLt; have := p.isLt; omega⟩,
              ⟨a.val + q.val, by have := b.isLt; have := q.isLt; omega⟩,
              ⟨a.val + r.val, by have := b.isLt; have := r.isLt; omega⟩,
              fun h => hpq (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)),
              fun h => hpr (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)),
              fun h => hqr (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)),
              ?_⟩
      simpa [pd', vtx, p.isLt, q.isLt, r.isLt] using hne

/-- Proposition 4.10 (§4.5.2, p. 75): a hypergraph is arboreal iff it has the
Helly property and its line graph is chordal. -/
@[bretto "B4.10-prop" (page := 75) (status := proved) (fidelity := faithful)
  (note := "chordality requires a != b (F1); no extra hypothesis")]
theorem isArboreal_iff_isHelly_and_isChordal_lineGraph
    (H : MultiHypergraph V ι) [DecidableEq ι] :
    H.IsArboreal ↔ H.IsHelly ∧ H.lineGraph.IsChordal := by
  constructor
  · rintro ⟨hhelly, htriple⟩
    refine ⟨hhelly, ?_⟩
    intro i0 len pd hlen
    have hstep_ne : ∀ k : Fin len,
        (H.edge (pd.vertex k.castSucc) ∩ H.edge (pd.vertex k.succ)).Nonempty := by
      intro k
      have hm := pd.mem_edge k
      have hne_v : pd.vertex k.castSucc ≠ pd.vertex k.succ := by
        intro heq
        rcases pd.vertex_distinct k.castSucc k.succ heq with h | h | h
        · have := congrArg Fin.val h; simp at this
        · have h1 := congrArg Fin.val h.1; have h2 := congrArg Fin.val h.2
          simp at h1 h2; omega
        · have h1 := congrArg Fin.val h.1; have h2 := congrArg Fin.val h.2
          simp at h1 h2
      exact lineGraph_edge_inter hm.1 hm.2 hne_v
    have hadj_of_common : ∀ {a b : Fin len} {w : V}, a ≠ b →
        w ∈ H.edge (pd.vertex a.castSucc) → w ∈ H.edge (pd.vertex b.castSucc) →
        H.lineGraph.Adjacent (pd.vertex a.castSucc) (pd.vertex b.castSucc) := by
      intro a b w hab ha hb
      have hne_ab : pd.vertex a.castSucc ≠ pd.vertex b.castSucc := by
        intro heq
        rcases pd.vertex_distinct a.castSucc b.castSucc heq with h | h | h
        · exact hab (Fin.ext (by simpa using congrArg Fin.val h))
        · have := congrArg Fin.val h.2; simp at this; have := b.isLt; omega
        · have := congrArg Fin.val h.1; simp at this; have := a.isLt; omega
      exact exists_lineGraph_edge hne_ab ⟨w, Finset.mem_inter.mpr ⟨ha, hb⟩⟩
    choose w hw using hstep_ne
    have hwa : ∀ k : Fin len, w k ∈ H.edge (pd.vertex k.castSucc) :=
      fun k => (Finset.mem_inter.mp (hw k)).1
    have hwb : ∀ k : Fin len, w k ∈ H.edge (pd.vertex k.succ) :=
      fun k => (Finset.mem_inter.mp (hw k)).2
    have hwb_cast : ∀ k : Fin len,
        w k ∈ H.edge (pd.vertex (⟨(k.val + 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len).castSucc) := by
      intro k
      by_cases hlast : k.val + 1 < len
      · have hmod : (k.val + 1) % len = k.val + 1 := Nat.mod_eq_of_lt hlast
        have heq : (⟨(k.val + 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len).castSucc = k.succ :=
          Fin.ext (by simp [hmod])
        rw [heq]; exact hwb k
      · have hmod : (k.val + 1) % len = 0 := by
          have := k.isLt; have hk : k.val + 1 = len := by omega
          rw [hk, Nat.mod_self]
        have hklast : k.succ = Fin.last len := Fin.ext (by simp; have := k.isLt; omega)
        have heq : (⟨(k.val + 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len).castSucc = 0 :=
          Fin.ext (by simp [hmod])
        rw [heq]
        have := hwb k
        rwa [hklast, pd.vertex_last, ← pd.vertex_zero] at this
    by_cases hinj : Function.Injective w
    · -- Case 2: distinct vertices `w k` form a cycle of length `len` in `H`
      let vtx : Fin (len + 1) → V := fun k =>
        if hk : k.val < len then w ⟨k.val, hk⟩ else w ⟨0, by omega⟩
      let edg : Fin len → ι := fun k =>
        pd.vertex (⟨(k.val + 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len).castSucc
      let pdH : H.PathData (w ⟨0, by omega⟩) (w ⟨0, by omega⟩) len :=
        { vertex := vtx
          edgeAt := edg
          vertex_zero := by simp [vtx, show (0 : ℕ) < len by omega]
          vertex_last := by simp [vtx, Fin.last]
          mem_edge := fun k => by
            have hk : k.val < len := k.isLt
            refine ⟨?_, ?_⟩
            · simp only [vtx, hk, dite_eq_left, Fin.val_castSucc, edg]
              exact hwb_cast k
            · by_cases hlast : k.val + 1 < len
              · simp only [vtx, hlast, dite_eq_left, Fin.val_succ, edg]
                have hmod : (k.val + 1) % len = k.val + 1 := Nat.mod_eq_of_lt hlast
                have := hwa ⟨k.val + 1, hlast⟩
                convert this using 1
                congr 2; exact Fin.ext (by simp [hmod])
              · have hnot : ¬ (k.val + 1 < len) := hlast
                simp only [vtx, hnot, Fin.val_succ, edg]
                have hmod : (k.val + 1) % len = 0 := by
                  have := k.isLt; have : k.val + 1 = len := by omega
                  rw [this, Nat.mod_self]
                have := hwa ⟨0, by omega⟩
                simp only [dite_false]
                convert this using 2
                congr 1; exact Fin.ext (by simp [hmod])
          vertex_distinct := fun p q hpq => by
            by_cases hp : p.val < len <;> by_cases hq : q.val < len
            · simp only [vtx, hp, hq, dite_eq_left] at hpq
              have := congrArg Fin.val (hinj hpq)
              left; exact Fin.ext this
            · simp only [vtx, hp, hq, dite_eq_left] at hpq
              have := congrArg Fin.val (hinj hpq)
              right; left
              exact ⟨Fin.ext this, Fin.ext (by have := q.isLt; simp; omega)⟩
            · simp only [vtx, hp, hq, dite_eq_left] at hpq
              have := congrArg Fin.val (hinj hpq.symm)
              right; right
              exact ⟨Fin.ext (by have := p.isLt; simp; omega), Fin.ext this⟩
            · left; exact Fin.ext (by have := p.isLt; have := q.isLt; omega)
          edge_injective := fun p q hpq => by
            have hv : (⟨(p.val + 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len).castSucc =
                (⟨(q.val + 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len).castSucc := by
              rcases pd.vertex_distinct _ _ hpq with h | h | h
              · exact h
              · have := congrArg Fin.val h.2; simp at this
                have := Nat.mod_lt (q.val + 1) (show 0 < len by omega); omega
              · have := congrArg Fin.val h.1; simp at this
                have := Nat.mod_lt (p.val + 1) (show 0 < len by omega); omega
            have hmod : (p.val + 1) % len = (q.val + 1) % len := by
              simpa using congrArg Fin.val hv
            have hp := p.isLt; have hq := q.isLt
            have hmod_s : ∀ n, n < len → (n + 1) % len = if n + 1 = len then 0 else n + 1 := by
              intro n hn; split_ifs with h
              · rw [h, Nat.mod_self]
              · exact Nat.mod_eq_of_lt (by omega)
            rw [hmod_s p.val hp, hmod_s q.val hq] at hmod
            split_ifs at hmod <;> exact Fin.ext (by omega) }
      obtain ⟨a, b, c, hab, hac, hbc, z, hz⟩ := htriple pdH (by omega)
      simp only [Finset.mem_inter] at hz
      let shift : Fin len → Fin len :=
        fun k => ⟨(k.val + 1) % len, Nat.mod_lt _ (by omega)⟩
      have hshift_inj : Function.Injective shift := by
        intro p q hpq
        have hmod : (p.val + 1) % len = (q.val + 1) % len := congrArg Fin.val hpq
        have hp := p.isLt; have hq := q.isLt
        have hmod_s : ∀ n, n < len → (n + 1) % len = if n + 1 = len then 0 else n + 1 := by
          intro n hn; split_ifs with h
          · rw [h, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [hmod_s p.val hp, hmod_s q.val hq] at hmod
        split_ifs at hmod <;> exact Fin.ext (by omega)
      obtain ⟨u, v, huv, h1, h2, hcases⟩ :=
        exists_nonconsecutive_of_three_distinct hlen
          (fun h => hab (hshift_inj h))
          (fun h => hac (hshift_inj h))
          (fun h => hbc (hshift_inj h))
      have hnc_uv : pd.NonconsecutiveVertices u v := by
        intro h
        have hu := u.isLt; have hv := v.isLt
        rcases h with h | h | h | h
        · exact h1 (by rw [h]; exact Nat.mod_eq_of_lt hv)
        · exact h2 (by rw [h]; exact Nat.mod_eq_of_lt hu)
        · exact h2 (by rw [h.2, Nat.sub_add_cancel (by omega : 1 ≤ len), Nat.mod_self, h.1])
        · exact h1 (by rw [h.2, Nat.sub_add_cancel (by omega : 1 ≤ len), Nat.mod_self, h.1])
      refine ⟨u, v, huv, hnc_uv, ?_⟩
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj_of_common huv hz.1.1 hz.1.2
      · exact hadj_of_common huv hz.1.1 hz.2
      · exact hadj_of_common huv hz.1.2 hz.2
    · -- Case 1: two distinct positions share a vertex `w a = w b`
      rw [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨a, b, hwa_eq, hab⟩ := hinj
      let sa : Fin len := ⟨(a.val + 1) % len, Nat.mod_lt _ (by omega)⟩
      let sb : Fin len := ⟨(b.val + 1) % len, Nat.mod_lt _ (by omega)⟩
      have hmem_a : w a ∈ H.edge (pd.vertex a.castSucc) := hwa a
      have hmem_sa : w a ∈ H.edge (pd.vertex sa.castSucc) := hwb_cast a
      have hmem_b : w a ∈ H.edge (pd.vertex b.castSucc) := hwa_eq ▸ hwa b
      have hmem_sb : w a ∈ H.edge (pd.vertex sb.castSucc) := hwa_eq ▸ hwb_cast b
      have htry : ∀ (u v : Fin len), u ≠ v →
          w a ∈ H.edge (pd.vertex u.castSucc) → w a ∈ H.edge (pd.vertex v.castSucc) →
          ¬ (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
            (u.val = 0 ∧ v.val = len - 1) ∨ (v.val = 0 ∧ u.val = len - 1)) →
          ∃ p q : Fin len, p ≠ q ∧ pd.NonconsecutiveVertices p q ∧
            H.lineGraph.Adjacent (pd.vertex p.castSucc) (pd.vertex q.castSucc) :=
        fun u v huv hu hv hnc => ⟨u, v, huv, hnc, hadj_of_common huv hu hv⟩
      by_cases h1 : pd.NonconsecutiveVertices a b
      · exact ⟨a, b, hab, h1, hadj_of_common hab hmem_a hmem_b⟩
      by_cases h2 : a ≠ sb ∧ pd.NonconsecutiveVertices a sb
      · exact ⟨a, sb, h2.1, h2.2, hadj_of_common h2.1 hmem_a hmem_sb⟩
      by_cases h3 : sa ≠ b ∧ pd.NonconsecutiveVertices sa b
      · exact ⟨sa, b, h3.1, h3.2, hadj_of_common h3.1 hmem_sa hmem_b⟩
      have hmod_succ : ∀ n, n < len → (n + 1) % len = if n + 1 = len then 0 else n + 1 := by
        intro n hn
        split_ifs with h
        · rw [h, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      by_cases h4 : pd.NonconsecutiveVertices sa sb
      · have hsab : sa ≠ sb := by
          intro h; apply hab
          have hm : (a.val + 1) % len = (b.val + 1) % len := congrArg Fin.val h
          have ha := a.isLt; have hb := b.isLt
          rw [hmod_succ a.val ha, hmod_succ b.val hb] at hm
          split_ifs at hm <;> exact Fin.ext (by omega)
        exact ⟨sa, sb, hsab, h4, hadj_of_common hsab hmem_sa hmem_sb⟩
      exfalso
      unfold PathData.NonconsecutiveVertices at h1 h2 h3 h4
      have ha := a.isLt; have hb := b.isLt
      have hhab : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have hsav : sa.val = if a.val + 1 = len then 0 else a.val + 1 :=
        hmod_succ a.val ha
      have hsbv : sb.val = if b.val + 1 = len then 0 else b.val + 1 :=
        hmod_succ b.val hb
      split_ifs at hsav hsbv <;> omega
  · rintro ⟨hhelly, hch⟩
    refine ⟨hhelly, ?_⟩
    intro x len pd hlen
    let vtx : Fin (len + 1) → ι := fun k =>
      if hk : k.val < len then pd.edgeAt ⟨k.val, hk⟩ else pd.edgeAt ⟨0, by omega⟩
    have hedge_exists : ∀ k : Fin len,
        ∃ e, (if hk : k.val < len then pd.edgeAt ⟨k.val, hk⟩ else pd.edgeAt ⟨0, by omega⟩) ∈
            H.lineGraph.edge e ∧
          (if hk : k.val + 1 < len then pd.edgeAt ⟨k.val + 1, hk⟩ else pd.edgeAt ⟨0, by omega⟩) ∈
            H.lineGraph.edge e := by
      intro k
      have hk : k.val < len := k.isLt
      simp only [hk, dite_eq_left]
      by_cases hlast : k.val + 1 < len
      · simp only [hlast, dite_eq_left]
        have hne_e : pd.edgeAt ⟨k.val, hk⟩ ≠ pd.edgeAt ⟨k.val + 1, hlast⟩ := by
          intro h; have := congrArg Fin.val (pd.edge_injective h); simp at this
        have hmem_v : pd.vertex ⟨k.val + 1, by omega⟩ ∈
            H.edge (pd.edgeAt ⟨k.val, hk⟩) ∩ H.edge (pd.edgeAt ⟨k.val + 1, hlast⟩) :=
          Finset.mem_inter.mpr ⟨(pd.mem_edge ⟨k.val, hk⟩).2, (pd.mem_edge ⟨k.val + 1, hlast⟩).1⟩
        exact exists_lineGraph_edge hne_e ⟨_, hmem_v⟩
      · simp only [hlast]
        have hne_e : pd.edgeAt ⟨k.val, hk⟩ ≠ pd.edgeAt ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val (pd.edge_injective h); simp at this; omega
        have hklast : k.succ = Fin.last len := Fin.ext (by simp; omega)
        have hmem_v : pd.vertex 0 ∈
            H.edge (pd.edgeAt ⟨k.val, hk⟩) ∩ H.edge (pd.edgeAt ⟨0, by omega⟩) := by
          refine Finset.mem_inter.mpr ⟨?_, (pd.mem_edge ⟨0, by omega⟩).1⟩
          have := (pd.mem_edge ⟨k.val, hk⟩).2
          have hseq : (⟨k.val, hk⟩ : Fin len).succ = Fin.last len := hklast
          have hlast0 : pd.vertex (Fin.last len) = pd.vertex 0 :=
            pd.vertex_last.trans pd.vertex_zero.symm
          rwa [hseq, hlast0] at this
        exact exists_lineGraph_edge hne_e ⟨_, hmem_v⟩
    choose edg hedg using hedge_exists
    have hcard_line : ∀ e, (H.lineGraph.edge e).card = 2 :=
      fun e => (Finset.mem_filter.mp e.property).2.1
    let pdL : H.lineGraph.PathData (pd.edgeAt ⟨0, by omega⟩) (pd.edgeAt ⟨0, by omega⟩) len :=
      { vertex := vtx
        edgeAt := edg
        vertex_zero := by simp [vtx, show (0 : ℕ) < len by omega]
        vertex_last := by simp [vtx, Fin.last]
        mem_edge := fun k => by
          simpa only [vtx, Fin.val_castSucc, Fin.val_succ] using hedg k
        vertex_distinct := fun p q hpq => by
          by_cases hp : p.val < len <;> by_cases hq : q.val < len
          · simp only [vtx, hp, hq, dite_eq_left] at hpq
            left; exact Fin.ext (by simpa using congrArg Fin.val (pd.edge_injective hpq))
          · simp only [vtx, hp, hq, dite_eq_left] at hpq
            right; left
            exact ⟨Fin.ext (by simpa using congrArg Fin.val (pd.edge_injective hpq)),
              Fin.ext (by have := q.isLt; simp; omega)⟩
          · simp only [vtx, hp, hq, dite_eq_left] at hpq
            right; right
            exact ⟨Fin.ext (by have := p.isLt; simp; omega),
              Fin.ext (by simpa using congrArg Fin.val (pd.edge_injective hpq.symm))⟩
          · left; exact Fin.ext (by have := p.isLt; have := q.isLt; omega)
        edge_injective := fun p q hpq => by
          have hp := hedg p; have hq := hedg q
          rw [hpq] at hp
          simp only [p.isLt, q.isLt, dite_eq_left] at hp hq
          have hp_pair : H.lineGraph.edge (edg q) =
              {pd.edgeAt ⟨p.val, p.isLt⟩,
               if hk : p.val + 1 < len then pd.edgeAt ⟨p.val + 1, hk⟩ else pd.edgeAt ⟨0, by omega⟩} := by
            have hne : pd.edgeAt ⟨p.val, p.isLt⟩ ≠
                (if hk : p.val + 1 < len then pd.edgeAt ⟨p.val + 1, hk⟩ else pd.edgeAt ⟨0, by omega⟩) := by
              by_cases hlast : p.val + 1 < len
              · simp only [hlast, dite_eq_left]; intro h
                have := congrArg Fin.val (pd.edge_injective h); simp at this
              · simp only [hlast]; intro h
                have := congrArg Fin.val (pd.edge_injective h); simp at this; omega
            have hsub : ({pd.edgeAt ⟨p.val, p.isLt⟩,
                if hk : p.val + 1 < len then pd.edgeAt ⟨p.val + 1, hk⟩
                else pd.edgeAt ⟨0, by omega⟩} : Finset ι) ⊆ H.lineGraph.edge (edg q) := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact hp.1
              · exact (Finset.mem_singleton.mp hz) ▸ hp.2
            exact (Finset.eq_of_subset_of_card_le hsub
              (by rw [hcard_line, Finset.card_pair hne])).symm
          have hq1 : pd.edgeAt ⟨q.val, q.isLt⟩ ∈
              ({pd.edgeAt ⟨p.val, p.isLt⟩,
                if hk : p.val + 1 < len then pd.edgeAt ⟨p.val + 1, hk⟩
                else pd.edgeAt ⟨0, by omega⟩} : Finset ι) := by
            rw [← hp_pair]; exact hq.1
          have hq2 : (if hk : q.val + 1 < len then pd.edgeAt ⟨q.val + 1, hk⟩
                else pd.edgeAt ⟨0, by omega⟩) ∈
              ({pd.edgeAt ⟨p.val, p.isLt⟩,
                if hk : p.val + 1 < len then pd.edgeAt ⟨p.val + 1, hk⟩
                else pd.edgeAt ⟨0, by omega⟩} : Finset ι) := by
            rw [← hp_pair]; exact hq.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
          rcases hq1 with hq1 | hq1
          · exact Fin.ext (by simpa using (congrArg Fin.val (pd.edge_injective hq1)).symm)
          · exfalso
            by_cases hpl : p.val + 1 < len <;> by_cases hql : q.val + 1 < len
            · simp only [hpl, hql, dite_eq_left] at hq1 hq2
              have hv1 := congrArg Fin.val (pd.edge_injective hq1); simp at hv1
              rcases hq2 with hq2 | hq2 <;>
                (have hv2 := congrArg Fin.val (pd.edge_injective hq2); simp at hv2; omega)
            · simp only [hpl, hql, dite_eq_left] at hq1 hq2
              have hv1 := congrArg Fin.val (pd.edge_injective hq1); simp at hv1
              rcases hq2 with hq2 | hq2
              · have hv2 := congrArg Fin.val (pd.edge_injective hq2); simp at hv2; omega
              · have hv2 := congrArg Fin.val (pd.edge_injective hq2); simp at hv2
            · simp only [hpl, hql, dite_eq_left] at hq1 hq2
              have hv1 := congrArg Fin.val (pd.edge_injective hq1); simp at hv1
              rcases hq2 with hq2 | hq2
              · have hv2 := congrArg Fin.val (pd.edge_injective hq2); simp at hv2; omega
              · have hv2 := congrArg Fin.val (pd.edge_injective hq2); simp at hv2
            · simp only [hpl, hql] at hq1 hq2
              have hv1 := congrArg Fin.val (pd.edge_injective hq1); simp at hv1
              omega }
    obtain ⟨a, b, c, hab, hac, hbc, hne⟩ := lineGraph_triple_of_isChordal hhelly hch len pdL hlen
    refine ⟨a, b, c, hab, hac, hbc, ?_⟩
    simpa [pdL, vtx, a.isLt, b.isLt, c.isLt] using hne

/-- A tree-decomposition (§4.5.3, p. 75): a tree with bags of vertices
covering every hyperedge, with the bags containing any vertex inducing a
nonempty connected subtree. The root is carried (it matters for hypertree
decompositions) although the two axioms do not use it. -/
structure TreeDecomposition (H : MultiHypergraph V ι) where
  node : Type u
  [nodeFintype : Fintype node]
  tree : SimpleGraph node
  isTree : tree.IsTree
  root : node
  bag : node → Finset V
  covers : ∀ i, ∃ t, H.edge i ⊆ bag t
  connected : ∀ x ∈ H.verts, ∃ t, x ∈ bag t ∧ ∀ u v, x ∈ bag u → x ∈ bag v →
    ∃ p : tree.Walk u v, ∀ w ∈ p.support, x ∈ bag w

/-- The width of a tree-decomposition (§4.5.3, p. 76):
`sup {|Bₜ| − 1}` (natural subtraction, so an empty bag contributes `0`). -/
def TreeDecomposition.width {H : MultiHypergraph V ι}
    (d : TreeDecomposition H) : ℕ := by
  letI := d.nodeFintype
  exact Finset.univ.sup fun t => (d.bag t).card - 1

/-- The treewidth `tw(H)` (§4.5.3, p. 76): the minimum width over all
tree-decompositions. -/
noncomputable def treewidth (H : MultiHypergraph V ι) : ℕ :=
  sInf {k | ∃ d : TreeDecomposition H, d.width = k}

omit [DecidableEq V] in
/-- The treewidth is at most the width of any tree-decomposition. -/
theorem treewidth_le {H : MultiHypergraph V ι} (d : TreeDecomposition H) :
    H.treewidth ≤ d.width :=
  Nat.sInf_le ⟨d, rfl⟩

/-- Membership in the rooted subtree at `t`: `s` is reachable from the root
by a walk passing through `t` (§4.5.3, p. 77; in a tree this is descent). -/
def TreeDecomposition.InRootedSubtree {H : MultiHypergraph V ι}
    (d : TreeDecomposition H) (t s : d.node) : Prop :=
  ∃ p : d.tree.Walk d.root s, t ∈ p.support

/-- The union of the bags in the rooted subtree at `t` (§4.5.3, p. 77). -/
noncomputable def TreeDecomposition.subtreeBagUnion {H : MultiHypergraph V ι}
    (d : TreeDecomposition H) (t : d.node) : Finset V := by
  letI := d.nodeFintype
  classical
  exact (Finset.univ.filter fun s => d.InRootedSubtree t s).biUnion d.bag

/-- A hypertree-decomposition (§4.5.3, p. 76): a tree-decomposition together
with, at each node `t`, a family `Cₜ` of hyperedges covering the bag `Bₜ`
(condition (a)) and meeting the bags below `t` only inside `Bₜ`
(condition (b)). -/
structure HypertreeDecomposition (H : MultiHypergraph V ι) where
  decomp : TreeDecomposition H
  cover : decomp.node → Finset ι
  bag_subset : ∀ t, decomp.bag t ⊆ (cover t).biUnion H.edge
  subtree_subset : ∀ t, ((cover t).biUnion H.edge) ∩
    decomp.subtreeBagUnion t ⊆ decomp.bag t

/-- The width of a hypertree-decomposition (§4.5.3, p. 77):
`sup {|Cₜ|}` over the tree nodes. -/
def HypertreeDecomposition.width {H : MultiHypergraph V ι}
    (d : HypertreeDecomposition H) : ℕ := by
  letI := d.decomp.nodeFintype
  exact Finset.univ.sup fun t => (d.cover t).card

/-- The hypertree width `hw(H)` (§4.5.3, p. 77): the minimum width over all
hypertree-decompositions (`sInf` is `0` when none exists; see
`docs/GAPS.md` §20). -/
noncomputable def hypertreeWidth (H : MultiHypergraph V ι) : ℕ :=
  sInf {k | ∃ d : HypertreeDecomposition H, d.width = k}

/-- The hypertree width is at most the width of any
hypertree-decomposition. -/
theorem hypertreeWidth_le {H : MultiHypergraph V ι}
    (d : HypertreeDecomposition H) : H.hypertreeWidth ≤ d.width :=
  Nat.sInf_le ⟨d, rfl⟩

/-- A join tree for `H`: a tree on the edge index type in which, for every
vertex `x` of `H`, the star `H.star x` (set of hyperedges containing `x`) is a
nonempty subtree. -/
def HasJoinTree (H : MultiHypergraph V ι) : Prop :=
  ∃ Γ : SimpleGraph ι, Γ.IsTree ∧
    ∀ x : ↥H.verts, (H.star x.val).Nonempty ∧
      ∀ i ∈ H.star x.val, ∀ j ∈ H.star x.val,
        ∃ p : Γ.Walk i j, ∀ k ∈ p.support, k ∈ H.star x.val

theorem isDualSubtreeHypergraph_iff_hasJoinTree (H : MultiHypergraph V ι) :
    H.IsDualSubtreeHypergraph ↔ H.HasJoinTree := by
  classical
  let e : ↥(H.dual).verts ≃ ι :=
    Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
  have he_apply : ∀ a : ↥(H.dual).verts, e a = a.val := fun _ => rfl
  have he_symm_val : ∀ i : ι, (e.symm i).val = i := fun _ => rfl
  constructor
  · rintro ⟨Γ, hΓtree, hΓedge⟩
    let Γ' : SimpleGraph ι := Γ.comap e.symm
    have hiso : Γ ≃g Γ' :=
      ⟨e, by intro a b; simp [Γ']⟩
    let hhom : Γ →g Γ' :=
      { toFun := e
        map_rel' := by
          intro a b hab
          show Γ.Adj (e.symm (e a)) (e.symm (e b))
          rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] }
    refine ⟨Γ', hiso.isTree_iff.mp hΓtree, ?_⟩
    intro x
    have hx := hΓedge x
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi⟩ := hx.1
      exact ⟨i, hi⟩
    · intro i hi j hj
      have hi' : (e.symm i).val ∈ (H.dual).edge x := by
        rw [he_symm_val]; exact hi
      have hj' : (e.symm j).val ∈ (H.dual).edge x := by
        rw [he_symm_val]; exact hj
      obtain ⟨p, hp⟩ := hx.2 (e.symm i) (e.symm j) hi' hj'
      let p' : Γ'.Walk i j := (p.map hhom).copy
        (by show e (e.symm i) = i; exact Equiv.apply_symm_apply e i)
        (by show e (e.symm j) = j; exact Equiv.apply_symm_apply e j)
      refine ⟨p', ?_⟩
      intro k hk
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hk
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hk
      have hw' : w.val ∈ H.star x.val := hp w hw
      have hw'' : e w ∈ H.star x.val := by rw [he_apply w]; exact hw'
      simpa [hhom] using hw''
  · rintro ⟨Γ, hΓtree, hΓ⟩
    let Γ' : SimpleGraph ↥(H.dual).verts := Γ.comap e
    have hiso : Γ' ≃g Γ :=
      ⟨e, by intro a b; simp [Γ']⟩
    let hhom : Γ →g Γ' :=
      { toFun := e.symm
        map_rel' := by
          intro a b hab
          show Γ.Adj (e (e.symm a)) (e (e.symm b))
          rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
    refine ⟨Γ', hiso.isTree_iff.mpr hΓtree, ?_⟩
    intro x
    have hx := hΓ x
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi⟩ := hx.1
      refine ⟨e.symm i, ?_⟩
      rw [he_symm_val]
      exact hi
    · intro u v hu hv
      have hu' : e u ∈ H.star x.val := by rw [he_apply]; exact hu
      have hv' : e v ∈ H.star x.val := by rw [he_apply]; exact hv
      obtain ⟨p, hp⟩ := hx.2 (e u) hu' (e v) hv'
      let p' : Γ'.Walk u v := (p.map hhom).copy
        (by show e.symm (e u) = u; exact Equiv.symm_apply_apply e u)
        (by show e.symm (e v) = v; exact Equiv.symm_apply_apply e v)
      refine ⟨p', ?_⟩
      intro w hw
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hw
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
      have hz' : z ∈ H.star x.val := hp z hz
      have hz'' : (e.symm z).val ∈ (H.dual).edge x := by
        rw [he_symm_val]
        exact hz'
      simpa [hhom] using hz''

private lemma two_le_components_of_not_sameComponent {W κ : Type*}
    [Fintype κ] [DecidableEq W] {Γ : MultiHypergraph W κ} {x y : W}
    (hx : x ∈ Γ.verts) (hy : y ∈ Γ.verts)
    (hno : ¬ Γ.SameComponent x y) : 2 ≤ Γ.components.card := by
  classical
  have hsub : ({Quotient.mk Γ.sameComponentSetoid x,
      Quotient.mk Γ.sameComponentSetoid y} : Finset (Quotient Γ.sameComponentSetoid)) ⊆
      Γ.components := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨x, hx, rfl⟩
    · exact (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨y, hy, rfl⟩
  have hcard := Finset.card_le_card hsub
  have hne : Quotient.mk Γ.sameComponentSetoid x ≠
      Quotient.mk Γ.sameComponentSetoid y := by
    intro heq
    exact hno (Quotient.exact heq)
  rw [Finset.card_pair hne] at hcard
  exact hcard

omit [DecidableEq V] in
private lemma mem_edge_of_unique_index_of_walkIn {H : MultiHypergraph V ι}
    {i0 : ι} (hsub : ∀ i, i = i0) {x y : V} {n : ℕ}
    (hw : H.WalkIn n x y) (hy : y ∈ H.edge i0) : x ∈ H.edge i0 := by
  cases hw with
  | zero => exact hy
  | succ hxy _ =>
      obtain ⟨j, hxj, -⟩ := hxy
      rwa [hsub j] at hxj

private lemma WalkIn.imp {W κ : Type*} [Fintype κ] [DecidableEq W]
    {H : MultiHypergraph W κ} {P : W → Prop}
    (hstep : ∀ a b : W, (∃ i, a ∈ H.edge i ∧ b ∈ H.edge i) → P a → P b) :
    ∀ {n : ℕ} {a b : W}, H.WalkIn n a b → P a → P b := by
  intro n a b hw
  induction hw with
  | zero x => intro h; exact h
  | succ hxy hrest ih =>
      intro h
      exact ih (hstep _ _ hxy h)

private lemma exists_isArticulationSet_of_hasJoinTree_aux
    {H : MultiHypergraph V ι} [DecidableEq ι]
    (hsimple : H.IsSimpleHypergraph) (hconn : H.IsConnected)
    (hv : H.verts.Nonempty) (hne : ∀ i, (H.edge i).Nonempty)
    (hjoin : H.HasJoinTree) :
    ∃ A, H.IsArticulationSet A := by
  classical
  obtain ⟨Γ, hΓtree, hΓ⟩ := hjoin
  obtain ⟨i0⟩ := hΓtree.connected.nonempty
  by_cases hcard : Fintype.card ι ≤ 1
  · have hsub : ∀ i : ι, i = i0 := by
      intro i
      exact (Fintype.card_le_one_iff.mp hcard) i i0
    have hverts_eq : H.verts = H.edge i0 := by
      apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨y, hy⟩ := hne i0
        obtain ⟨n, hw⟩ := hconn x hx y (H.edge_subset_verts i0 hy)
        exact mem_edge_of_unique_index_of_walkIn hsub hw hy
      · exact H.edge_subset_verts i0
    refine ⟨H.edge i0, ?_, ⟨i0, i0, by simp⟩, Or.inl ?_⟩
    · rw [hverts_eq]
    · rw [hverts_eq]
      simp
  · have hlt : 1 < Fintype.card ι := by omega
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hlt
    obtain ⟨ℓ, hdeg⟩ := hΓtree.exists_vert_degree_one_of_nontrivial
    obtain ⟨m, hm_adj, hm_unique⟩ :=
      (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hdeg
    have hℓm : ℓ ≠ m := hm_adj.ne
    have hnotsub : ¬ H.edge ℓ ⊆ H.edge m := by
      intro hs
      exact hℓm (hsimple ℓ m hs)
    have hnotsub' : ¬ H.edge m ⊆ H.edge ℓ := by
      intro hs
      exact hℓm.symm (hsimple m ℓ hs)
    obtain ⟨x, hxℓ, hxm⟩ := Finset.not_subset.mp hnotsub
    obtain ⟨y, hym, hyℓ⟩ := Finset.not_subset.mp hnotsub'
    have hstar_singleton : ∀ z, z ∈ H.edge ℓ → z ∉ H.edge m →
        ∀ k, z ∈ H.edge k → k = ℓ := by
      intro z hzℓ hzm k hzk
      by_contra hk
      have hzv : z ∈ H.verts := H.edge_subset_verts ℓ hzℓ
      have hzℓS : ℓ ∈ H.star z := by
        simpa [MultiHypergraph.star] using hzℓ
      have hzkS : k ∈ H.star z := by
        simpa [MultiHypergraph.star] using hzk
      obtain ⟨p, hp⟩ := (hΓ ⟨z, hzv⟩).2 ℓ hzℓS k hzkS
      cases p with
      | nil => exact hk rfl
      | cons hadj q =>
          rename_i v
          have hv_supp : v ∈ (SimpleGraph.Walk.cons hadj q).support := by
            simp [SimpleGraph.Walk.support_cons]
          have hv_star := hp v hv_supp
          have hvm : v = m := hm_unique v hadj
          have hzmem : z ∈ H.edge m := by
            have := hv_star
            simpa [MultiHypergraph.star] using (hvm ▸ this : _ ∈ H.star z)
          exact hzm hzmem
    let A : Finset V := H.edge ℓ ∩ H.edge m
    have hx_notA : x ∉ A := fun h => hxm (Finset.mem_inter.mp h).2
    have hy_notA : y ∉ A := fun h => hyℓ (Finset.mem_inter.mp h).1
    have hxK : x ∈ H.verts \ A :=
      Finset.mem_sdiff.mpr ⟨H.edge_subset_verts ℓ hxℓ, hx_notA⟩
    have hyK : y ∈ H.verts \ A :=
      Finset.mem_sdiff.mpr ⟨H.edge_subset_verts m hym, hy_notA⟩
    have hxy : x ≠ y := by
      intro h
      exact hyℓ (h ▸ hxℓ)
    set K := H.induced (H.verts \ A) Finset.sdiff_subset with hK
    have hno : ¬ K.SameComponent x y := by
      rintro ⟨n, hw⟩
      have hstay : ∀ {n : ℕ} {a b : V}, K.WalkIn n a b →
          (a ∈ H.edge ℓ ∧ a ∉ H.edge m) →
          (b ∈ H.edge ℓ ∧ b ∉ H.edge m) := by
        apply WalkIn.imp
        intro a c hstep haP
        obtain ⟨j, haj, hcj⟩ := hstep
        obtain ⟨hajH, haW⟩ := Finset.mem_inter.mp haj
        obtain ⟨hcjH, hcW⟩ := Finset.mem_inter.mp hcj
        obtain ⟨haℓ, ham⟩ := haP
        have hjℓ : j.val = ℓ := hstar_singleton a haℓ ham j.val hajH
        have hcℓ : c ∈ H.edge ℓ := by
          have : c ∈ H.edge j.val := hcjH
          rwa [hjℓ] at this
        have hcA : c ∉ A := by
          intro hmem
          exact (Finset.mem_sdiff.mp hcW).2 hmem
        have hcm : c ∉ H.edge m := by
          intro hm
          exact hcA (Finset.mem_inter.mpr ⟨hcℓ, hm⟩)
        exact ⟨hcℓ, hcm⟩
      obtain ⟨hyℓ', -⟩ := hstay hw ⟨hxℓ, hxm⟩
      exact hyℓ hyℓ'
    have hKcomp : 2 ≤ K.components.card :=
      two_le_components_of_not_sameComponent hxK hyK hno
    have hHcomp : H.components.card = 1 :=
      components_card_eq_one_of_isConnected_basic hconn hv
    refine ⟨A, Finset.inter_subset_left.trans (H.edge_subset_verts ℓ),
      ⟨ℓ, m, rfl⟩, Or.inr ?_⟩
    show H.components.card < K.components.card
    rw [hHcomp]
    omega

/-- A connected simple dual-subtree hypergraph with nonempty edge family and
nonempty edges has an articulation set. -/
theorem exists_isArticulationSet_of_isDualSubtreeHypergraph
    {H : MultiHypergraph V ι} [DecidableEq ι]
    (hsimple : H.IsSimpleHypergraph) (hconn : H.IsConnected)
    (hv : H.verts.Nonempty) (hne : ∀ i, (H.edge i).Nonempty)
    (hdual : H.IsDualSubtreeHypergraph) :
    ∃ A, H.IsArticulationSet A :=
  exists_isArticulationSet_of_hasJoinTree_aux hsimple hconn hv hne
    ((isDualSubtreeHypergraph_iff_hasJoinTree H).mp hdual)


/-- Adjacency in the 2-section is equivalent to lying together in a hyperedge. -/
theorem twoSection_adjacent_iff {H : MultiHypergraph V ι} {x y : V}
    (hx : x ∈ H.verts) (hy : y ∈ H.verts) (hxy : x ≠ y) :
    H.twoSection.Adjacent x y ↔ ∃ i, x ∈ H.edge i ∧ y ∈ H.edge i := by
  constructor
  · rintro ⟨p, hxp, hyp⟩
    have hp := p.property
    rw [Finset.mem_filter] at hp
    obtain ⟨-, -, i, hi⟩ := hp
    have hxp' : x ∈ p.val := hxp
    have hyp' : y ∈ p.val := hyp
    exact ⟨i, hi hxp', hi hyp'⟩
  · rintro ⟨i, hxi, hyi⟩
    have hmem : ({x, y} : Finset V) ∈ H.verts.powerset.filter
        (fun p : Finset V => p.card = 2 ∧ ∃ j, p ⊆ H.edge j) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, i, ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      · rw [Finset.card_pair hxy]
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hxi
        · exact hyi
    refine ⟨⟨{x, y}, hmem⟩, ?_, ?_⟩
    · show x ∈ ({x, y} : Finset V); simp
    · show y ∈ ({x, y} : Finset V); simp

/-- Chordality of the 2-section is inherited by canonical reduced induced
subhypergraphs. -/
theorem reducedInduced_twoSection_isChordal (H : MultiHypergraph V ι)
    (V' : Finset V) (hV' : V' ⊆ H.verts) (hch : H.twoSection.IsChordal) :
    (H.reducedInduced V' hV').twoSection.IsChordal := by
  classical
  intro x len pd hlen
  let K := H.reducedInduced V' hV'
  have hlift : ∀ t : Fin len, ∃ e : ↥(H.verts.powerset.filter fun p : Finset V =>
      p.card = 2 ∧ ∃ i, p ⊆ H.edge i), e.val = (pd.edgeAt t).val := by
    intro t
    have hprop := (pd.edgeAt t).property
    rw [Finset.mem_filter] at hprop
    obtain ⟨hpPower, hcard, u, hpu⟩ := hprop
    have hpV : (pd.edgeAt t).val ⊆ V' := by
      have h := Finset.mem_powerset.mp hpPower
      simpa [K, reducedInduced] using h
    have huT : u.val ∈ H.inducedTraceSet V' :=
      maximalInducedTraces_subset_inducedTraceSet u.property
    obtain ⟨i, -, hi⟩ := mem_inducedTraceSet_iff.mp huT
    refine ⟨⟨(pd.edgeAt t).val, ?_⟩, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hcard, i, ?_⟩
    · intro z hz; exact hV' (hpV hz)
    · intro z hz
      have hzu : z ∈ u.val := hpu hz
      have hzT : z ∈ H.trace V' i := by rw [hi]; exact hzu
      exact (Finset.mem_inter.mp hzT).1
  choose e he using hlift
  let pdH : H.twoSection.PathData x x len :=
    { vertex := pd.vertex
      edgeAt := e
      vertex_zero := pd.vertex_zero
      vertex_last := pd.vertex_last
      mem_edge := fun t => by
        have hm := pd.mem_edge t
        have hEq : (e t).val = (pd.edgeAt t).val := he t
        constructor
        · show pd.vertex t.castSucc ∈ (e t).val
          rw [hEq]; exact hm.1
        · show pd.vertex t.succ ∈ (e t).val
          rw [hEq]; exact hm.2
      vertex_distinct := pd.vertex_distinct
      edge_injective := fun a b hab => by
        apply pd.edge_injective
        apply Subtype.ext
        have hv : (e a).val = (e b).val := congrArg Subtype.val hab
        rw [he a, he b] at hv
        exact hv }
  obtain ⟨a, b, hab, hnc, hadjH⟩ := hch pdH hlen
  have hvaK : pd.vertex a.castSucc ∈ K.verts :=
    K.twoSection.edge_subset_verts (pd.edgeAt a) (pd.mem_edge a).1
  have hvbK : pd.vertex b.castSucc ∈ K.verts :=
    K.twoSection.edge_subset_verts (pd.edgeAt b) (pd.mem_edge b).1
  have hvaH : pd.vertex a.castSucc ∈ H.verts := hV' hvaK
  have hvbH : pd.vertex b.castSucc ∈ H.verts := hV' hvbK
  have hne : pd.vertex a.castSucc ≠ pd.vertex b.castSucc := by
    intro h
    rcases pd.vertex_distinct a.castSucc b.castSucc h with h' | h' | h'
    · have hv := congrArg Fin.val h'
      simp only [Fin.val_castSucc] at hv
      exact hab (Fin.ext hv)
    · have hi := congrArg Fin.val h'.2
      simp only [Fin.val_castSucc, Fin.val_last] at hi
      have := b.isLt
      omega
    · have hi := congrArg Fin.val h'.1
      simp only [Fin.val_castSucc, Fin.val_last] at hi
      have := a.isLt
      omega
  have hHedge : ∃ i, pd.vertex a.castSucc ∈ H.edge i ∧
      pd.vertex b.castSucc ∈ H.edge i := by
    obtain ⟨q, hqa, hqb⟩ := hadjH
    have hqa' : pd.vertex a.castSucc ∈ q.val := hqa
    have hqb' : pd.vertex b.castSucc ∈ q.val := hqb
    have hqp := q.property
    rw [Finset.mem_filter] at hqp
    obtain ⟨-, hcard, i, hi⟩ := hqp
    exact ⟨i, hi hqa', hi hqb'⟩
  obtain ⟨i0, hvaE, hvbE⟩ := hHedge
  obtain ⟨u, hvaU, hvbU⟩ :=
    exists_reducedInduced_edge_of_pair H hV' hvaK hvbK hne hvaE hvbE
  have hpairMem : ({pd.vertex a.castSucc, pd.vertex b.castSucc} : Finset V) ∈
      K.verts.powerset.filter
        (fun p : Finset V => p.card = 2 ∧ ∃ u, p ⊆ K.edge u) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, u, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hvaK
      · exact hvbK
    · rw [Finset.card_pair hne]
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hvaU
      · exact hvbU
  refine ⟨a, b, hab, hnc, ?_⟩
  refine ⟨⟨{pd.vertex a.castSucc, pd.vertex b.castSucc}, hpairMem⟩, ?_, ?_⟩
  · simp [MultiHypergraph.twoSection]
  · simp [MultiHypergraph.twoSection]

/-- Every retained trace on `V'` is a 2-section clique of the canonical reduced
induced subhypergraph. -/
theorem inducedTrace_isTwoSectionClique (H : MultiHypergraph V ι)
    (V' : Finset V) (hV' : V' ⊆ H.verts) {t : Finset V}
    (ht : t ∈ H.inducedTraceSet V') :
    (H.reducedInduced V' hV').IsTwoSectionClique t := by
  classical
  let K := H.reducedInduced V' hV'
  obtain ⟨j, -, hjt⟩ := mem_inducedTraceSet_iff.mp ht
  refine ⟨?_, ?_⟩
  · intro z hz
    have hzT : z ∈ H.trace V' j := by rw [hjt]; exact hz
    have hzV : z ∈ V' := (Finset.mem_inter.mp hzT).2
    change z ∈ V'
    exact hzV
  · intro x hx y hy hxy
    have hxT : x ∈ H.trace V' j := by rw [hjt]; exact hx
    have hyT : y ∈ H.trace V' j := by rw [hjt]; exact hy
    exact exists_reducedInduced_edge_of_pair H hV'
      (Finset.mem_inter.mp hxT).2 (Finset.mem_inter.mp hyT).2 hxy
      (Finset.mem_inter.mp hxT).1 (Finset.mem_inter.mp hyT).1

/-- A 2-section clique of the canonical reduced induced subhypergraph is a
2-section clique of `H`. -/
theorem reducedInduced_clique_isTwoSectionClique (H : MultiHypergraph V ι)
    (V' : Finset V) (hV' : V' ⊆ H.verts) {C : Finset V}
    (hC : (H.reducedInduced V' hV').IsTwoSectionClique C) :
    H.IsTwoSectionClique C := by
  classical
  let K := H.reducedInduced V' hV'
  refine ⟨?_, ?_⟩
  · intro x hx
    have hxK : x ∈ K.verts := hC.1 hx
    exact hV' hxK
  · intro x hx y hy hxy
    obtain ⟨u, hxu, hyu⟩ := hC.2 x hx y hy hxy
    obtain ⟨-, -, i, hxi, hyi⟩ :=
      exists_H_edge_of_reducedInduced_edge H V' hV' hxu hyu
    exact ⟨i, hxi, hyi⟩

/-- Conformality is inherited by canonical reduced induced subhypergraphs of a
conformal hypergraph, provided the induced hypergraph has no isolated
vertices (which rules out a singleton maximal clique of a non-loop trace). -/
theorem reducedInduced_isConformal (H : MultiHypergraph V ι)
    (V' : Finset V) (hV' : V' ⊆ H.verts) (hconf : H.IsConformal)
    (hvK : (H.reducedInduced V' hV').verts.Nonempty)
    (hisoK : (H.reducedInduced V' hV').IsWithoutIsolatedVertex) :
    (H.reducedInduced V' hV').IsConformal := by
  classical
  let K := H.reducedInduced V' hV'
  have htraceClique : ∀ t ∈ H.inducedTraceSet V', K.IsTwoSectionClique t :=
    fun _ ht => inducedTrace_isTwoSectionClique H V' hV' ht
  intro C hCmax
  have hCKclique : K.IsTwoSectionClique C := hCmax.1
  have hCHclique : H.IsTwoSectionClique C :=
    reducedInduced_clique_isTwoSectionClique H V' hV' hCKclique
  obtain ⟨C', hC'max, hCC'⟩ := exists_isMaximalTwoSectionClique_sup hCHclique
  obtain ⟨i, hi⟩ := hconf C' hC'max
  have hi' : H.trace V' i = C' ∩ V' := by
    unfold MultiHypergraph.trace
    rw [hi]
  -- `C = C' ∩ V'`
  have hC'V'K : K.IsTwoSectionClique (C' ∩ V') := by
    refine ⟨?_, ?_⟩
    · intro x hx
      have hxV : x ∈ V' := (Finset.mem_inter.mp hx).2
      change x ∈ V'
      exact hxV
    · intro x hx y hy hxy
      have hxC' : x ∈ C' := (Finset.mem_inter.mp hx).1
      have hyC' : y ∈ C' := (Finset.mem_inter.mp hy).1
      have hxV : x ∈ V' := (Finset.mem_inter.mp hx).2
      have hyV : y ∈ V' := (Finset.mem_inter.mp hy).2
      obtain ⟨j, hxj, hyj⟩ := hC'max.1.2 x hxC' y hyC' hxy
      exact exists_reducedInduced_edge_of_pair H hV' hxV hyV hxy hxj hyj
  have hCC'V' : C ⊆ C' ∩ V' := by
    intro x hx
    refine Finset.mem_inter.mpr ⟨hCC' hx, ?_⟩
    exact hCKclique.1 hx
  have hCeq : C = C' ∩ V' := by
    apply Finset.Subset.antisymm hCC'V'
    exact hCmax.2 (C' ∩ V') hC'V'K hCC'V'
  have hCtrace : H.trace V' i = C := by
    rw [hi', ← hCeq]
  have hCmaxTrace : ∀ t ∈ H.inducedTraceSet V', C ⊆ t → t = C := by
    intro t ht hCt
    have htk : K.IsTwoSectionClique t := htraceClique t ht
    have hsub : t ⊆ C := hCmax.2 t htk hCt
    exact (Finset.Subset.antisymm hsub hCt)
  have hCne : C.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨c, hc⟩ := hvK
    have hsingle : K.IsTwoSectionClique {c} := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rw [Finset.mem_singleton] at hz
        subst hz
        exact hc
      · intro x hx y hy hxy
        rw [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy
    have hCsubS : C ⊆ ({c} : Finset V) := by
      rw [hne]
      exact Finset.empty_subset _
    have hsingleSub : ({c} : Finset V) ⊆ C := hCmax.2 {c} hsingle hCsubS
    have hcC : c ∈ C := hsingleSub (Finset.mem_singleton_self c)
    rw [hne] at hcC
    exact Finset.notMem_empty c hcC
  have hCmem : C ∈ H.maximalInducedTraces V' := by
    rcases lt_or_ge C.card 2 with hlt | hge
    · -- singleton maximal clique
      have hpos : 0 < C.card := Finset.card_pos.mpr hCne
      obtain ⟨c, hCc⟩ := Finset.card_eq_one.mp (by omega : C.card = 1)
      have hcC : c ∈ C := by rw [hCc]; simp
      have hcK : c ∈ K.verts := hCKclique.1 hcC
      have hcUnion : c ∈ K.edgeUnion := by rw [hisoK]; exact hcK
      obtain ⟨u, -, hcu⟩ := Finset.mem_biUnion.mp hcUnion
      have huT : u.val ∈ H.inducedTraceSet V' :=
        reducedInduced_edge_mem_inducedTraceSet H V' hV' u
      have huK : K.IsTwoSectionClique u.val := htraceClique u.val huT
      have hCsubU : C ⊆ u.val := by
        intro z hz
        have hz' : z ∈ ({c} : Finset V) := by
          rw [← hCc]; exact hz
        rw [Finset.mem_singleton] at hz'
        exact hz' ▸ hcu
      have huSubC : u.val ⊆ C := hCmax.2 u.val huK hCsubU
      have huEq : u.val = C := Finset.Subset.antisymm huSubC hCsubU
      obtain ⟨j, hjI, hjt⟩ :=
        mem_inducedTraceSet_iff.mp (reducedInduced_edge_mem_inducedTraceSet H V' hV' u)
      have htraceC : H.trace V' j = C := by
        rw [← huEq]; exact hjt
      have hjCond := (Finset.mem_filter.mp hjI).2.2
      rw [mem_maximalInducedTraces_iff]
      refine ⟨?_, ?_⟩
      · exact mem_inducedTraceSet_iff.mpr ⟨j, hjI, htraceC⟩
      · intro t ht hCt
        exact hCmaxTrace t ht hCt
    · have hiI : i ∈ H.inducedIndices V' := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, Or.inr ?_⟩
        · rw [hCtrace]; exact hCne
        · rw [hCtrace]; exact hge
      rw [mem_maximalInducedTraces_iff]
      refine ⟨?_, ?_⟩
      · exact mem_inducedTraceSet_iff.mpr ⟨i, hiI, hCtrace⟩
      · intro t ht hCt
        exact hCmaxTrace t ht hCt
  exact ⟨⟨C, hCmem⟩, rfl⟩

/-- A connected hypergraph with at least one nonempty edge has no isolated
vertices. -/
theorem isWithoutIsolatedVertex_of_isConnected_of_exists_edge
    {H : MultiHypergraph V ι} (hconn : H.IsConnected)
    (hedge : ∃ i, (H.edge i).Nonempty) :
    H.IsWithoutIsolatedVertex := by
  unfold IsWithoutIsolatedVertex
  apply Finset.Subset.antisymm
  · exact Finset.biUnion_subset.mpr fun i _ => H.edge_subset_verts i
  · intro x hx
    obtain ⟨i, hxi⟩ := exists_mem_edge_of_isConnected hconn hedge hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩

/-- Theorem 4.12, `(b) ⇒ (a)`: a simple connected dual-subtree hypergraph
(with the standing hypotheses) is `α`-acyclic in the articulation sense. For
each `V'`, the canonical reduced induced subhypergraph is conformal and has a
chordal 2-section, hence is itself a dual-subtree hypergraph, and a connected
dual-subtree hypergraph with an edge has an articulation set. -/
theorem isAlphaAcyclic_of_isDualSubtreeHypergraph (H : MultiHypergraph V ι)
    [DecidableEq ι]
    (hsimple : H.IsSimpleHypergraph) (_hconn : H.IsConnected)
    (hiso : H.IsWithoutIsolatedVertex) (_hne : ∀ i, (H.edge i).Nonempty)
    (hv : H.verts.Nonempty) (hdual : H.IsDualSubtreeHypergraph) :
    H.IsAlphaAcyclic := by
  classical
  have : Nonempty ι := by
    obtain ⟨x, hx⟩ := hv
    have hxU : x ∈ H.edgeUnion := by rw [hiso]; exact hx
    obtain ⟨i, -, -⟩ := Finset.mem_biUnion.mp hxU
    exact ⟨i⟩
  obtain ⟨hconfH, hchH⟩ :=
    (isDualSubtreeHypergraph_iff_isConformal_and_isChordal_twoSection
      (H := H) hv hiso).mp hdual
  refine ⟨hsimple, ?_⟩
  intro V' hV' hconnK hI
  let K := H.reducedInduced V' hV'
  have hI' : Nonempty {s : Finset V // s ∈ H.maximalInducedTraces V'} := hI
  obtain ⟨s, hs⟩ := hI
  have hsne : s.Nonempty := maximalInducedTraces_nonempty hs
  have hedgeK : ∃ u, (K.edge u).Nonempty := by
    refine ⟨⟨s, hs⟩, ?_⟩
    exact hsne
  have hvK : K.verts.Nonempty := by
    obtain ⟨u, hu⟩ := hedgeK
    obtain ⟨z, hz⟩ := hu
    exact ⟨z, K.edge_subset_verts u hz⟩
  have hKiso : K.IsWithoutIsolatedVertex :=
    isWithoutIsolatedVertex_of_isConnected_of_exists_edge hconnK hedgeK
  have hconfK := reducedInduced_isConformal H V' hV' hconfH hvK hKiso
  have hchK : (H.reducedInduced V' hV').twoSection.IsChordal :=
    reducedInduced_twoSection_isChordal (H := H) (V' := V') (hV' := hV') (hch := hchH)
  have hdualK : K.IsDualSubtreeHypergraph :=
    (isDualSubtreeHypergraph_iff_isConformal_and_isChordal_twoSection
      (H := K) hvK hKiso).mpr ⟨hconfK, hchK⟩
  have hKsimple : K.IsSimpleHypergraph :=
    reducedInduced_isSimpleHypergraph H V' hV'
  have hKne : ∀ u, (K.edge u).Nonempty := fun u =>
    maximalInducedTraces_nonempty u.property
  exact exists_isArticulationSet_of_isDualSubtreeHypergraph
    (H := K) hKsimple hconnK hvK hKne hdualK


/-- Delete all vertices in a finset `D`, tracing every hyperedge on the
remaining vertex set. -/
private def deleteVerts {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    (H : MultiHypergraph V ι) (D : Finset V) : MultiHypergraph V ι where
  verts := H.verts \ D
  edge := fun i => H.edge i ∩ (H.verts \ D)
  edge_subset_verts := fun _ => Finset.inter_subset_right

private lemma grahamDeleteVertex_deleteVerts {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V] (H : MultiHypergraph V ι) (D : Finset V)
    {x : V} (hxD : x ∉ D) :
    (deleteVerts H D).grahamDeleteVertex x = deleteVerts H (insert x D) := by
  rw [MultiHypergraph.mk.injEq]
  constructor
  · ext z
    simp only [grahamDeleteVertex, deleteVerts, Finset.mem_erase, Finset.mem_sdiff,
      Finset.mem_insert]
    constructor
    · rintro ⟨hzx, hzH, hzD⟩
      exact ⟨hzH, by rintro (rfl | hzD') <;> contradiction⟩
    · rintro ⟨hzH, hznot⟩
      exact ⟨by rintro rfl; exact hznot (Or.inl rfl), hzH,
        by rintro hzD'; exact hznot (Or.inr hzD')⟩
  · funext i
    ext z
    simp only [grahamDeleteVertex, deleteVerts, Finset.mem_inter, Finset.mem_erase,
      Finset.mem_sdiff, Finset.mem_insert]
    tauto

private lemma deleteVerts_empty {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    (H : MultiHypergraph V ι) : deleteVerts H ∅ = H := by
  rw [MultiHypergraph.mk.injEq]
  constructor
  · ext z; simp [deleteVerts]
  · funext i
    simp only [deleteVerts, Finset.sdiff_empty]
    exact Finset.inter_eq_left.mpr (H.edge_subset_verts i)

private theorem grahamReducible_of_deleteVertexFinset {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V] [DecidableEq ι]
    (H : MultiHypergraph V ι) (D : Finset V) (hD : D ⊆ H.verts)
    (hdeg : ∀ x ∈ D, (H.star x).card ≤ 1)
    (hred : GrahamReducible (deleteVerts H D)) : GrahamReducible H := by
  classical
  induction D using Finset.induction_on with
  | empty =>
      rw [← deleteVerts_empty H]
      exact hred
  | @insert x D hxD ih =>
      have hxH : x ∈ H.verts := hD (Finset.mem_insert_self x D)
      have hDsub : D ⊆ H.verts := (Finset.subset_insert x D).trans hD
      have hdegD : ∀ y ∈ D, (H.star y).card ≤ 1 :=
        fun y hy => hdeg y (Finset.mem_insert_of_mem hy)
      have hxH0 : x ∈ (deleteVerts H D).verts := by
        simp [deleteVerts, Finset.mem_sdiff, hxH, hxD]
      have hdegH0 : ((deleteVerts H D).star x).card ≤ 1 := by
        have hstarEq : (deleteVerts H D).star x = H.star x := by
          ext i
          simp only [MultiHypergraph.star, deleteVerts, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · rintro ⟨hxi, -⟩
            exact hxi
          · intro hxi
            exact ⟨hxi, H.edge_subset_verts i hxi, hxD⟩
        rw [hstarEq]
        exact hdeg x (Finset.mem_insert_self x D)
      have hredH0 : GrahamReducible (deleteVerts H D) := by
        refine GrahamReducible.deleteVertex (x := x) hxH0 hdegH0 ?_
        rw [grahamDeleteVertex_deleteVerts H D hxD]
        exact hred
      exact ih hDsub hdegD hredH0

private def withoutIndex {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    [DecidableEq ι] (H : MultiHypergraph V ι) (i0 : ι) :
    MultiHypergraph V {j : ι // j ≠ i0} where
  verts := H.verts
  edge := fun j => H.edge j.val
  edge_subset_verts := fun j => H.edge_subset_verts j.val

private lemma withoutIndex_grahamDeleteVertex {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V] [DecidableEq ι] (H : MultiHypergraph V ι) (i0 : ι) (x : V) :
    withoutIndex (H.grahamDeleteVertex x) i0 =
      (withoutIndex H i0).grahamDeleteVertex x := by
  rw [MultiHypergraph.mk.injEq]
  constructor
  · rfl
  · funext j
    ext z
    simp only [withoutIndex, grahamDeleteVertex, Finset.mem_inter, Finset.mem_erase]

private lemma withoutIndex_grahamDeleteEdge {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V] [DecidableEq ι]
    (H : MultiHypergraph V ι) (i0 : ι) {i : ι} (hi : i ≠ i0) :
    withoutIndex (H.grahamDeleteEdge i) i0 =
      (withoutIndex H i0).grahamDeleteEdge ⟨i, hi⟩ := by
  rw [MultiHypergraph.mk.injEq]
  constructor
  · rfl
  · funext j
    by_cases hji : j.val = i
    · have hjeq : j = ⟨i, hi⟩ := Subtype.ext hji
      subst hjeq
      simp [withoutIndex, grahamDeleteEdge, Function.update]
    · have hne : j ≠ (⟨i, hi⟩ : {j : ι // j ≠ i0}) := by
        intro h; exact hji (congrArg Subtype.val h)
      simp [withoutIndex, grahamDeleteEdge, Function.update_of_ne hne, hji]

private theorem grahamReducible_lift_withoutIndex {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V] [DecidableEq ι] {i0 : ι} :
    ∀ (K : MultiHypergraph V ι), K.edge i0 = ∅ →
      GrahamReducible (withoutIndex K i0) → GrahamReducible K := by
  classical
  have key : ∀ (H0 : MultiHypergraph V {j : ι // j ≠ i0}),
      GrahamReducible H0 →
      ∀ K : MultiHypergraph V ι, withoutIndex K i0 = H0 →
        K.edge i0 = ∅ → GrahamReducible K := by
    intro H0 h
    induction h with
    | done hdone =>
        intro K hEq hempty
        apply GrahamReducible.done
        intro i
        by_cases hi : i = i0
        · subst hi; exact hempty
        · have hdi := hdone ⟨i, hi⟩
          have hEqEdge := congrArg
            (fun H : MultiHypergraph V {j : ι // j ≠ i0} => H.edge ⟨i, hi⟩) hEq
          exact hEqEdge.trans hdi
    | @deleteVertex Hcur x hx hdeg hrest ih =>
        intro K hEq hempty
        have hverts : K.verts = Hcur.verts :=
          congrArg (fun H : MultiHypergraph V {j : ι // j ≠ i0} => H.verts) hEq
        have hxK : x ∈ K.verts := by rw [hverts]; exact hx
        have hstar : (K.star x).card = (Hcur.star x).card := by
          have hstarEq : K.star x = (Hcur.star x).image Subtype.val := by
            ext i
            simp only [MultiHypergraph.star, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_image]
            constructor
            · intro hxi
              by_cases hii : i = i0
              · subst hii
                exact absurd hxi (by simp [hempty])
              · refine ⟨⟨i, hii⟩, ?_, rfl⟩
                have hEqEdge := congrArg
                  (fun H : MultiHypergraph V {j : ι // j ≠ i0} => H.edge ⟨i, hii⟩) hEq
                exact hEqEdge ▸ hxi
            · rintro ⟨j, hj, rfl⟩
              have hEqEdge := congrArg
                (fun H : MultiHypergraph V {j : ι // j ≠ i0} => H.edge j) hEq
              have hmem : x ∈ (withoutIndex K i0).edge j := by
                rw [hEqEdge]; exact hj
              exact hmem
          rw [hstarEq, Finset.card_image_of_injective _ Subtype.val_injective]
        have hdegK : (K.star x).card ≤ 1 := by
          rw [hstar]; exact hdeg
        refine GrahamReducible.deleteVertex (x := x) hxK hdegK ?_
        apply ih (K.grahamDeleteVertex x)
        · rw [withoutIndex_grahamDeleteVertex, hEq]
        · simp [grahamDeleteVertex, hempty]
    | @deleteEdge Hcur i hsub hrest ih =>
        intro K hEq hempty
        let K1 := K.grahamDeleteEdge i.val
        have hi0 : i.val ≠ i0 := i.property
        have hempty1 : K1.edge i0 = ∅ := by
          simp [K1, grahamDeleteEdge, Function.update_of_ne (Ne.symm hi0), hempty]
        have hred1 : GrahamReducible K1 := by
          apply ih K1
          · rw [withoutIndex_grahamDeleteEdge K i0 hi0, hEq]
          · exact hempty1
        obtain ⟨j, hji, hsube⟩ := hsub
        have hjine : j ≠ i := hji
        have hji_val : j.val ≠ i.val := fun h => hji (Subtype.ext h)
        have hsubK : K.edge i.val ⊆ K.edge j.val := by
          intro z hz
          have hiEdge := congrArg
            (fun H : MultiHypergraph V {j : ι // j ≠ i0} => H.edge i) hEq
          have hjEdge := congrArg
            (fun H : MultiHypergraph V {j : ι // j ≠ i0} => H.edge j) hEq
          have hzi : z ∈ Hcur.edge i := hiEdge ▸ hz
          have hzj : z ∈ Hcur.edge j := hsube hzi
          exact hjEdge.symm ▸ hzj
        exact GrahamReducible.deleteEdge (i := i.val)
          ⟨j.val, hji_val, hsubK⟩ hred1
  intro K hempty hK
  exact key (withoutIndex K i0) hK K rfl hempty

private lemma treePath_support_subset_of_walk_connected {α : Type*} [DecidableEq α]
    {Γ : SimpleGraph α} (hΓ : Γ.IsTree) {S : Finset α}
    (hS : ∀ u ∈ S, ∀ v ∈ S, ∃ q : Γ.Walk u v, ∀ w ∈ q.support, w ∈ S)
    {u v : α} (hu : u ∈ S) (hv : v ∈ S) :
    ∀ w ∈ (treePath Γ hΓ u v).support, w ∈ S := by
  obtain ⟨q, hq⟩ := hS u hu v hv
  have hp : (↑q.toPath : Γ.Walk u v).IsPath := SimpleGraph.Path.isPath q.toPath
  have heq : (↑q.toPath : Γ.Walk u v) = treePath Γ hΓ u v := eq_treePath hp
  have hsub : (↑q.toPath : Γ.Walk u v).support ⊆ q.support :=
    SimpleGraph.Walk.support_toPath_subset_support q
  intro w hw
  rw [← heq] at hw
  exact hq w (hsub hw)

private theorem grahamReducible_of_hasJoinTree_aux :
    ∀ (N : ℕ) {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
      [DecidableEq ι] (H : MultiHypergraph V ι),
      Fintype.card ι = N → H.HasJoinTree → GrahamReducible H := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro V ι _ _ _ H hN hjoin
    classical
    obtain ⟨Γ, hΓtree, hΓ⟩ := hjoin
    by_cases hN0 : N = 0
    · have hcard0 : Fintype.card ι = 0 := by omega
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
      apply GrahamReducible.done
      intro i
      exact (IsEmpty.false i).elim
    · by_cases hN1 : N = 1
      · have hcard_le : Fintype.card ι ≤ 1 := by omega
        apply grahamReducible_of_deleteVertexFinset H H.verts Finset.Subset.rfl
        · intro x _
          have hsub : H.star x ⊆ (Finset.univ : Finset ι) := Finset.subset_univ _
          have hle := Finset.card_le_card hsub
          simp only [Finset.card_univ] at hle
          omega
        · apply GrahamReducible.done
          intro i
          ext z
          simp [deleteVerts]
      · have hcardgt : 1 < Fintype.card ι := by omega
        have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hcardgt
        obtain ⟨ℓ, hdegℓ⟩ := hΓtree.exists_vert_degree_one_of_nontrivial
        obtain ⟨m, hm_adj, hm_unique⟩ :=
          (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hdegℓ
        have hℓm : ℓ ≠ m := hm_adj.ne
        let D : Finset V := H.edge ℓ \ H.edge m
        have hDsub : D ⊆ H.verts := fun x hx =>
          H.edge_subset_verts ℓ (Finset.mem_sdiff.mp hx).1
        have hstar_leaf : ∀ z, z ∈ H.edge ℓ → z ∉ H.edge m →
            ∀ k, z ∈ H.edge k → k = ℓ := by
          intro z hzℓ hzm k hzk
          by_contra hk
          have hzv : z ∈ H.verts := H.edge_subset_verts ℓ hzℓ
          have hzℓS : ℓ ∈ H.star z := by
            simpa [MultiHypergraph.star] using hzℓ
          have hzkS : k ∈ H.star z := by
            simpa [MultiHypergraph.star] using hzk
          obtain ⟨p, hp⟩ := (hΓ ⟨z, hzv⟩).2 ℓ hzℓS k hzkS
          cases p with
          | nil => exact hk rfl
          | cons hadj q =>
              rename_i v
              have hv_supp : v ∈ (SimpleGraph.Walk.cons hadj q).support := by
                simp [SimpleGraph.Walk.support_cons]
              have hv_star := hp v hv_supp
              have hvm : v = m := hm_unique v hadj
              have hzmem : z ∈ H.edge m := by
                have := hv_star
                simpa [MultiHypergraph.star] using (hvm ▸ this : _ ∈ H.star z)
              exact hzm hzmem
        have hdegD : ∀ x ∈ D, (H.star x).card ≤ 1 := by
          intro x hx
          obtain ⟨hxℓ, hxm⟩ := Finset.mem_sdiff.mp hx
          have hsub : H.star x ⊆ {ℓ} := by
            intro k hk
            have hxk : x ∈ H.edge k := by
              simpa [MultiHypergraph.star] using hk
            have := hstar_leaf x hxℓ hxm k hxk
            simp [this]
          have hle := Finset.card_le_card hsub
          simpa using hle
        apply grahamReducible_of_deleteVertexFinset H D hDsub hdegD
        let HD : MultiHypergraph V ι := deleteVerts H D
        have hsubLM : HD.edge ℓ ⊆ HD.edge m := by
          intro z hz
          obtain ⟨hzℓ, hzW⟩ := Finset.mem_inter.mp hz
          have hzm : z ∈ H.edge m := by
            by_contra hzm
            have hzD : z ∈ D := Finset.mem_sdiff.mpr ⟨hzℓ, hzm⟩
            exact (Finset.mem_sdiff.mp hzW).2 hzD
          exact Finset.mem_inter.mpr ⟨hzm, hzW⟩
        have hsubLM' : ∃ j, j ≠ ℓ ∧ HD.edge ℓ ⊆ HD.edge j :=
          ⟨m, hℓm.symm, hsubLM⟩
        refine GrahamReducible.deleteEdge (H := HD) (i := ℓ) hsubLM' ?_
        let s : Set ι := {ℓ}ᶜ
        let Γcomp : SimpleGraph ↥s := SimpleGraph.induce s Γ
        have hΓcomp_tree : Γcomp.IsTree := by
          refine SimpleGraph.IsTree.mk ?_ ?_
          · exact hΓtree.connected.induce_compl_singleton_of_degree_eq_one hdegℓ
          · exact hΓtree.isAcyclic.induce s
        let Γ'' : SimpleGraph {j : ι // j ≠ ℓ} := Γ.comap Subtype.val
        have hΓ''tree : Γ''.IsTree := by
          let e : ↥s ≃ {j : ι // j ≠ ℓ} :=
            Equiv.subtypeEquivRight (by intro x; simp [s])
          have hiso : Γcomp ≃g Γ'' := by
            refine ⟨e, ?_⟩
            intro a b
            simp only [Γcomp, Γ'', SimpleGraph.comap_adj]
            rfl
          exact hiso.isTree_iff.mp hΓcomp_tree
        let W : Finset V := H.verts \ D
        let K' : MultiHypergraph V {j : ι // j ≠ ℓ} :=
          { verts := W
            edge := fun j => H.edge j.val ∩ W
            edge_subset_verts := fun _ => Finset.inter_subset_right }
        have hjoin' : K'.HasJoinTree := by
          refine ⟨Γ'', hΓ''tree, ?_⟩
          intro x
          have hxW : x.val ∈ W := x.property
          have hxH : x.val ∈ H.verts := (Finset.mem_sdiff.mp hxW).1
          let hxHsub : ↥H.verts := ⟨x.val, hxH⟩
          have hΓx := hΓ hxHsub
          have hxKstar : ∀ (j : {j : ι // j ≠ ℓ}), j ∈ K'.star x.val ↔
              x.val ∈ H.edge j.val := by
            intro j
            simp only [MultiHypergraph.star, K', Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_inter]
            constructor
            · intro h; exact h.1
            · intro h; exact ⟨h, hxW⟩
          have hxHstar : ∀ (j : ι), j ∈ H.star x.val ↔
              x.val ∈ H.edge j := by
            intro j
            simp [MultiHypergraph.star]
          constructor
          · -- nonempty
            obtain ⟨i, hiS⟩ := hΓx.1
            have hiS' : i ∈ H.star x.val := hiS
            have hxi : x.val ∈ H.edge i := (hxHstar i).mp hiS'
            by_cases hiℓ : i = ℓ
            · subst hiℓ
              have hxnotD : x.val ∉ D := (Finset.mem_sdiff.mp hxW).2
              have hxm : x.val ∈ H.edge m := by
                by_contra hxm
                exact hxnotD (Finset.mem_sdiff.mpr ⟨hxi, hxm⟩)
              refine ⟨⟨m, hℓm.symm⟩, ?_⟩
              exact (hxKstar ⟨m, hℓm.symm⟩).mpr hxm
            · exact ⟨⟨i, hiℓ⟩, (hxKstar ⟨i, hiℓ⟩).mpr hxi⟩
          · -- connected
            intro j hj k hk
            have hjE : x.val ∈ H.edge j.val := (hxKstar j).mp hj
            have hkE : x.val ∈ H.edge k.val := (hxKstar k).mp hk
            have hjS : j.val ∈ H.star x.val := (hxHstar j.val).mpr hjE
            have hkS : k.val ∈ H.star x.val := (hxHstar k.val).mpr hkE
            have hSwalk : ∀ u ∈ H.star x.val, ∀ v ∈ H.star x.val,
                ∃ q : Γ.Walk u v, ∀ w ∈ q.support, w ∈ H.star x.val := hΓx.2
            have hpathS := treePath_support_subset_of_walk_connected
              hΓtree (S := H.star x.val) hSwalk hjS hkS
            let hhom : Γ'' →g Γ :=
              { toFun := Subtype.val
                map_rel' := fun hab => hab }
            let p' : Γ''.Walk j k := treePath Γ'' hΓ''tree j k
            have hmapPath : (p'.map hhom).IsPath :=
              (treePath_isPath (Γ := Γ'') (hΓ := hΓ''tree) (a := j) (b := k)).map
                Subtype.val_injective
            have heq := eq_treePath (Γ := Γ) (hΓ := hΓtree) (a := j.val)
              (b := k.val) (p := p'.map hhom) hmapPath
            refine ⟨p', ?_⟩
            intro w hw
            have hwS : w.val ∈ H.star x.val := by
              have hwmap : w.val ∈ (p'.map hhom).support := by
                rw [SimpleGraph.Walk.support_map]
                exact List.mem_map.mpr ⟨w, hw, rfl⟩
              rw [heq] at hwmap
              exact hpathS w.val hwmap
            exact (hxKstar w).mpr ((hxHstar w.val).mp hwS)
        have hcard_s : Fintype.card {j : ι // j ≠ ℓ} = Fintype.card ι - 1 := by
          have h := Fintype.card_subtype_compl (α := ι) (p := fun j : ι => j = ℓ)
          have h1 : Fintype.card {x : ι // x = ℓ} = 1 := by
            rw [Fintype.card_eq_one_iff]
            exact ⟨⟨ℓ, rfl⟩, fun y => Subtype.ext y.property⟩
          rw [h1] at h
          simp
        have hcard_lt : Fintype.card {j : ι // j ≠ ℓ} < N := by
          rw [hcard_s]
          omega
        have hredK' : GrahamReducible K' :=
          ih (Fintype.card {j : ι // j ≠ ℓ}) hcard_lt K' rfl hjoin'
        have hEqK' : withoutIndex (HD.grahamDeleteEdge ℓ) ℓ = K' := by
          rw [MultiHypergraph.mk.injEq]
          constructor
          · rfl
          · funext j
            ext z
            simp [withoutIndex, HD, deleteVerts, W, MultiHypergraph.grahamDeleteEdge,
              Function.update, j.property, Finset.mem_sdiff]
        have hemptyHe : (HD.grahamDeleteEdge ℓ).edge ℓ = ∅ := by
          simp [MultiHypergraph.grahamDeleteEdge]
        have hredHe : GrahamReducible (HD.grahamDeleteEdge ℓ) :=
          grahamReducible_lift_withoutIndex (i0 := ℓ) (HD.grahamDeleteEdge ℓ)
            hemptyHe (by rw [hEqK']; exact hredK')
        exact hredHe

theorem grahamReducible_of_hasJoinTree {V : Type u} {ι : Type v} [Fintype ι]
    [DecidableEq V] [DecidableEq ι] {H : MultiHypergraph V ι}
    (hjoin : H.HasJoinTree) : GrahamReducible H :=
  grahamReducible_of_hasJoinTree_aux (Fintype.card ι) H rfl hjoin

theorem grahamReducible_of_isDualSubtreeHypergraph {V : Type u} {ι : Type v} [Fintype ι]
    [DecidableEq V] [DecidableEq ι] {H : MultiHypergraph V ι}
    (hdual : H.IsDualSubtreeHypergraph) : GrahamReducible H :=
  grahamReducible_of_hasJoinTree ((isDualSubtreeHypergraph_iff_hasJoinTree H).mp hdual)


private def Good {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    (H : MultiHypergraph V ι) : Prop :=
  (H.verts = ∅ ∨ H.IsConformal) ∧ H.twoSection.IsChordal

private lemma twoSection_isChordal_of_verts_empty {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V] {H : MultiHypergraph V ι}
    (hverts : H.verts = ∅) : H.twoSection.IsChordal := by
  intro x len pd hlen
  have hlt : 0 < len := by omega
  let q : ↥(H.verts.powerset.filter fun p : Finset V =>
      p.card = 2 ∧ ∃ i, p ⊆ H.edge i) := pd.edgeAt ⟨0, hlt⟩
  have hq := q.property
  rw [Finset.mem_filter] at hq
  obtain ⟨hpPower, hcard, -⟩ := hq
  have hsub : q.val ⊆ H.verts := Finset.mem_powerset.mp hpPower
  have hnot : ∀ z ∈ q.val, False := by
    intro z hz
    have hzH : z ∈ H.verts := hsub hz
    rw [hverts] at hzH
    exact Finset.notMem_empty z hzH
  have hempty : q.val = ∅ := Finset.eq_empty_of_forall_notMem hnot
  rw [hempty] at hcard
  simp at hcard

private lemma twoSection_adjacent_of_K_edge_subset {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V] {H : MultiHypergraph V ι}
    {x y : V} (hx : x ∈ H.verts) (hy : y ∈ H.verts) (hxy : x ≠ y)
    {i : ι} (hxi : x ∈ H.edge i) (hyi : y ∈ H.edge i) :
    H.twoSection.Adjacent x y :=
  (twoSection_adjacent_iff hx hy hxy).mpr ⟨i, hxi, hyi⟩

private def nextPos {len : ℕ} (hlen : 0 < len) (k : Fin len) : Fin len :=
  ⟨(k.val + 1) % len, Nat.mod_lt _ hlen⟩

private lemma vertex_succ_eq_nextPos {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {H : MultiHypergraph V ι} {x : V} {len : ℕ} (hlen : 0 < len)
    (pd : H.PathData x x len) (k : Fin len) :
    pd.vertex k.succ = pd.vertex (nextPos hlen k).castSucc := by
  by_cases hlast : k.val + 1 < len
  · apply congrArg pd.vertex
    apply Fin.ext
    show (k.succ).val = ((nextPos hlen k).castSucc).val
    simp [Fin.val_succ, nextPos, Nat.mod_eq_of_lt hlast]
  · have hlast' : k.val + 1 = len := by have := k.isLt; omega
    have hsucc : k.succ = Fin.last len := Fin.ext (by simp [Fin.val_succ, hlast'])
    have hcast : (nextPos hlen k).castSucc = (0 : Fin (len + 1)) := by
      apply Fin.ext
      show (nextPos hlen k).val = 0
      simp [nextPos, hlast', Nat.mod_self]
    rw [hsucc, hcast, pd.vertex_last, pd.vertex_zero]

private lemma nextPos_cyclePred {len : ℕ} (hlen : 0 < len) (k : Fin len) :
    nextPos hlen (cyclePred k) = k := by
  apply Fin.ext
  unfold nextPos cyclePred
  by_cases hk : k.val = 0
  · simp only [dite_eq_left hk]
    have hlen1 : len - 1 + 1 = len := Nat.sub_add_cancel (by omega)
    rw [hlen1, Nat.mod_self, hk]
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk
    simp only [dite_eq_right hk]
    have heq : k.val - 1 + 1 = k.val := Nat.sub_add_cancel hkpos
    rw [heq, Nat.mod_eq_of_lt k.isLt]

private lemma cyclePred_nextPos_facts {len : ℕ} (hlen : 4 ≤ len) (k : Fin len) :
    cyclePred k ≠ nextPos (by omega : 0 < len) k ∧
    ¬ ((cyclePred k).val + 1 = (nextPos (by omega : 0 < len) k).val ∨
      (nextPos (by omega : 0 < len) k).val + 1 = (cyclePred k).val ∨
      ((cyclePred k).val = 0 ∧ (nextPos (by omega : 0 < len) k).val = len - 1) ∨
      ((nextPos (by omega : 0 < len) k).val = 0 ∧ (cyclePred k).val = len - 1)) := by
  have hklt := k.isLt
  let a : Fin len := cyclePred k
  let b : Fin len := nextPos (by omega : 0 < len) k
  have hb_val : b.val = (k.val + 1) % len := rfl
  have ha_val : a.val = if k.val = 0 then len - 1 else k.val - 1 := by
    unfold a cyclePred
    split_ifs with hk0 <;> rfl
  have hgo : (∀ hlast : k.val + 1 = len,
      (k.val = 0 → a.val = len - 1 ∧ b.val = 0) ∧
      (k.val ≠ 0 → a.val = k.val - 1 ∧ b.val = 0)) ∧
      (k.val + 1 ≠ len →
      (k.val = 0 → a.val = len - 1 ∧ b.val = k.val + 1) ∧
      (k.val ≠ 0 → a.val = k.val - 1 ∧ b.val = k.val + 1)) := by
    constructor
    · intro hlast
      have hb : b.val = 0 := by
        show (k.val + 1) % len = 0
        rw [hlast, Nat.mod_self]
      constructor <;> intro hk0
      · rw [ha_val, ite_eq_left hk0]; exact ⟨rfl, hb⟩
      · rw [ha_val, ite_eq_right hk0]; exact ⟨rfl, hb⟩
    · intro hlast
      have hlt : k.val + 1 < len := by omega
      have hb : b.val = k.val + 1 := by
        show (k.val + 1) % len = k.val + 1
        exact Nat.mod_eq_of_lt hlt
      constructor <;> intro hk0
      · rw [ha_val, ite_eq_left hk0]; exact ⟨rfl, hb⟩
      · rw [ha_val, ite_eq_right hk0]; exact ⟨rfl, hb⟩
  have hnon : ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
      (a.val = 0 ∧ b.val = len - 1) ∨ (b.val = 0 ∧ a.val = len - 1)) := by
    by_cases hlast : k.val + 1 = len
    · obtain ⟨h0, h1⟩ := hgo.1 hlast
      by_cases hk0 : k.val = 0
      · obtain ⟨ha, hb⟩ := h0 hk0
        omega
      · obtain ⟨ha, hb⟩ := h1 hk0
        omega
    · obtain ⟨h0, h1⟩ := hgo.2 hlast
      by_cases hk0 : k.val = 0
      · obtain ⟨ha, hb⟩ := h0 hk0
        omega
      · obtain ⟨ha, hb⟩ := h1 hk0
        omega
  constructor
  · intro heq
    have hv : a.val = b.val := congrArg Fin.val heq
    exact hnon (Or.inl (by omega))
  · exact hnon

private lemma Good_of_grahamDeleteEdge {V : Type u} {ι : Type v} [Fintype ι]
    [DecidableEq V] [DecidableEq ι] {H : MultiHypergraph V ι} {i : ι}
    (hsub : ∃ j, j ≠ i ∧ H.edge i ⊆ H.edge j)
    (hgood : Good (H.grahamDeleteEdge i)) : Good H := by
  classical
  let K := H.grahamDeleteEdge i
  have hKverts : K.verts = H.verts := rfl
  have hKedge : ∀ k, K.edge k = Function.update H.edge i ∅ k := fun _ => rfl
  have hKedge_of_ne : ∀ {k : ι}, k ≠ i → K.edge k = H.edge k := by
    intro k hk
    show Function.update H.edge i ∅ k = H.edge k
    exact Function.update_of_ne hk ∅ H.edge
  have hKedge_i : K.edge i = ∅ := by
    show Function.update H.edge i ∅ i = ∅
    exact Function.update_self i ∅ H.edge
  have hAdj : ∀ x y : V, H.Adjacent x y ↔ K.Adjacent x y := by
    intro x y
    constructor
    · rintro ⟨k, hxk, hyk⟩
      by_cases hki : k = i
      · subst hki
        obtain ⟨j, hji, hsubij⟩ := hsub
        refine ⟨j, ?_, ?_⟩
        · show x ∈ Function.update H.edge k ∅ j
          rw [Function.update_of_ne hji]
          exact hsubij hxk
        · show y ∈ Function.update H.edge k ∅ j
          rw [Function.update_of_ne hji]
          exact hsubij hyk
      · refine ⟨k, ?_, ?_⟩
        · show x ∈ Function.update H.edge i ∅ k
          rw [Function.update_of_ne hki]
          exact hxk
        · show y ∈ Function.update H.edge i ∅ k
          rw [Function.update_of_ne hki]
          exact hyk
    · rintro ⟨k, hxk, hyk⟩
      by_cases hki : k = i
      · subst hki
        have hxempty : x ∈ K.edge k := hxk
        rw [hKedge_i] at hxempty
        exact False.elim (Finset.notMem_empty x hxempty)
      · refine ⟨k, ?_, ?_⟩
        · have hxk' := hxk
          have hEq := hKedge_of_ne hki
          rw [hEq] at hxk'
          exact hxk'
        · have hyk' := hyk
          have hEq := hKedge_of_ne hki
          rw [hEq] at hyk'
          exact hyk'
  have hChordal : H.twoSection.IsChordal := by
    intro x len pd hlen
    have hlt : 0 < len := by omega
    have hlift : ∀ t : Fin len, ∃ q : ↥(K.verts.powerset.filter fun p : Finset V =>
        p.card = 2 ∧ ∃ k, p ⊆ K.edge k), q.val = (pd.edgeAt t).val := by
      intro t
      have hpprop := (pd.edgeAt t).property
      rw [Finset.mem_filter] at hpprop
      obtain ⟨hpPower, hcard, i0, hpi⟩ := hpprop
      refine ⟨⟨(pd.edgeAt t).val, ?_⟩, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hcard, ?_⟩
      · simpa [hKverts] using Finset.mem_powerset.mp hpPower
      · by_cases hi0i : i0 = i
        · obtain ⟨j, hji, hsubij⟩ := hsub
          refine ⟨j, ?_⟩
          intro z hz
          have hzj : z ∈ H.edge i := by rw [← hi0i]; exact hpi hz
          have hz_inter : z ∈ K.edge j := by
            show z ∈ Function.update H.edge i ∅ j
            rw [Function.update_of_ne hji]
            exact hsubij hzj
          exact hz_inter
        · refine ⟨i0, ?_⟩
          intro z hz
          show z ∈ Function.update H.edge i ∅ i0
          rw [Function.update_of_ne hi0i]
          exact hpi hz
    choose eK heK using hlift
    let pdK : K.twoSection.PathData x x len :=
      { vertex := pd.vertex
        edgeAt := eK
        vertex_zero := pd.vertex_zero
        vertex_last := pd.vertex_last
        mem_edge := fun t => by
          have hm := pd.mem_edge t
          have hEq : (eK t).val = (pd.edgeAt t).val := heK t
          constructor
          · show pd.vertex t.castSucc ∈ (eK t).val
            rw [hEq]; exact hm.1
          · show pd.vertex t.succ ∈ (eK t).val
            rw [hEq]; exact hm.2
        vertex_distinct := pd.vertex_distinct
        edge_injective := fun a b hab => by
          apply pd.edge_injective
          apply Subtype.ext
          have hv : (eK a).val = (eK b).val := congrArg Subtype.val hab
          rw [heK a, heK b] at hv
          exact hv }
    obtain ⟨a, b, hab, hnc, hadjK⟩ := hgood.2 pdK hlen
    have hvaH : pd.vertex a.castSucc ∈ H.verts := by
      have := H.twoSection.edge_subset_verts (pd.edgeAt a) (pd.mem_edge a).1
      simpa [MultiHypergraph.twoSection] using this
    have hvbH : pd.vertex b.castSucc ∈ H.verts := by
      have := H.twoSection.edge_subset_verts (pd.edgeAt b) (pd.mem_edge b).1
      simpa [MultiHypergraph.twoSection] using this
    have hne : pd.vertex a.castSucc ≠ pd.vertex b.castSucc := by
      intro h
      rcases pd.vertex_distinct a.castSucc b.castSucc h with h' | h' | h'
      · have hv := congrArg Fin.val h'
        simp only [Fin.val_castSucc] at hv
        exact hab (Fin.ext hv)
      · have hi := congrArg Fin.val h'.2
        simp only [Fin.val_castSucc, Fin.val_last] at hi
        have := b.isLt
        omega
      · have hi := congrArg Fin.val h'.1
        simp only [Fin.val_castSucc, Fin.val_last] at hi
        have := a.isLt
        omega
    have hHadj : ∃ i, pd.vertex a.castSucc ∈ H.edge i ∧
        pd.vertex b.castSucc ∈ H.edge i := by
      obtain ⟨q, hqa, hqb⟩ := hadjK
      have hqa' : pd.vertex a.castSucc ∈ q.val := hqa
      have hqb' : pd.vertex b.castSucc ∈ q.val := hqb
      have hqp := q.property
      rw [Finset.mem_filter] at hqp
      obtain ⟨-, hcard, kH, hi⟩ := hqp
      have hi1 : pd.vertex a.castSucc ∈ K.edge kH := hi hqa'
      have hi2 : pd.vertex b.castSucc ∈ K.edge kH := hi hqb'
      have hKsubset : K.edge kH ⊆ H.edge kH := by
        intro z hz
        by_cases hkH : kH = i
        · subst hkH
          rw [hKedge_i] at hz
          exact False.elim (Finset.notMem_empty z hz)
        · have hEq : K.edge kH = H.edge kH := hKedge_of_ne hkH
          rwa [hEq] at hz
      exact ⟨kH, hKsubset hi1, hKsubset hi2⟩
    exact ⟨a, b, hab, hnc,
      (twoSection_adjacent_iff hvaH hvbH hne).mpr hHadj⟩
  have hconfOrEmpty : H.verts = ∅ ∨ H.IsConformal := by
    by_cases hHempty : H.verts = ∅
    · exact Or.inl hHempty
    · right
      have hKvertsEmpty_false : K.verts ≠ ∅ := by
        intro hk0
        apply hHempty
        rw [← hKverts]
        exact hk0
      have hconfK : K.IsConformal := by
        rcases hgood.1 with h0 | hcf
        · exact absurd h0 hKvertsEmpty_false
        · exact hcf
      have hvertsH : H.verts.Nonempty := Finset.nonempty_iff_ne_empty.mpr hHempty
      intro C hCmax
      have hCne : C.Nonempty := by
        by_contra hneC
        rw [Finset.not_nonempty_iff_eq_empty] at hneC
        obtain ⟨z, hz⟩ := hvertsH
        have hsingle : H.IsTwoSectionClique {z} := by
          refine ⟨?_, ?_⟩
          · intro u hu
            rw [Finset.mem_singleton] at hu
            rw [hu]; exact hz
          · intro u hu w hw huw
            rw [Finset.mem_singleton] at hu hw
            exact absurd (hu.trans hw.symm) huw
        have hsub : ({z} : Finset V) ⊆ C :=
          hCmax.2 {z} hsingle (by rw [hneC]; exact Finset.empty_subset _)
        have hzC := hsub (Finset.mem_singleton_self z)
        rw [hneC] at hzC
        exact Finset.notMem_empty z hzC
      have hCKmax : K.IsMaximalTwoSectionClique C := by
        constructor
        · constructor
          · intro z hz
            have hzH : z ∈ H.verts := hCmax.1.1 hz
            simpa [hKverts] using hzH
          · intro u hu v hv huv
            obtain ⟨k, huk, hvk⟩ := hCmax.1.2 u hu v hv huv
            exact (hAdj u v).mp ⟨k, huk, hvk⟩
        · intro C' hC' hsub
          have hC'H : H.IsTwoSectionClique C' := by
            refine ⟨?_, ?_⟩
            · intro z hz
              have hzKverts : z ∈ K.verts := hC'.1 hz
              rw [hKverts] at hzKverts
              exact hzKverts
            · intro u hu v hv huv
              exact (hAdj u v).mpr (hC'.2 u hu v hv huv)
          exact hCmax.2 C' hC'H hsub
      obtain ⟨k, hk⟩ := hconfK C hCKmax
      by_cases hki : k = i
      · subst hki
        have hCempty : C = ∅ := by
          rw [← hk]
          show K.edge k = ∅
          exact hKedge_i
        exact (hCne.ne_empty hCempty).elim
      · refine ⟨k, ?_⟩
        have hKk : K.edge k = H.edge k := hKedge_of_ne hki
        rw [← hKk, hk]
  exact ⟨hconfOrEmpty, hChordal⟩

private lemma Good_of_grahamDeleteVertex {V : Type u} {ι : Type v} [Fintype ι]
    [DecidableEq V] [DecidableEq ι] {H : MultiHypergraph V ι} {w : V}
    (hw : w ∈ H.verts) (hdeg : (H.star w).card ≤ 1)
    (hiso : H.IsWithoutIsolatedVertex)
    (hgood : Good (H.grahamDeleteVertex w)) : Good H := by
  classical
  let K := H.grahamDeleteVertex w
  have hKverts : K.verts = H.verts.erase w := rfl
  have hKedge : ∀ j, K.edge j = H.edge j ∩ H.verts.erase w := fun _ => rfl
  have hwUnion : w ∈ H.edgeUnion := by rw [hiso]; exact hw
  obtain ⟨i0, -, hwi0⟩ := Finset.mem_biUnion.mp hwUnion
  have hstar_pos : 0 < (H.star w).card :=
    Finset.card_pos.mpr ⟨i0, by simpa [MultiHypergraph.star] using hwi0⟩
  have hstar_one : (H.star w).card = 1 := le_antisymm hdeg hstar_pos
  have huniq : ∀ j, w ∈ H.edge j → j = i0 := by
    intro j hwj
    by_contra hji
    have hsub : ({j, i0} : Finset ι) ⊆ H.star w := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · simpa [MultiHypergraph.star] using hwj
      · simpa [MultiHypergraph.star] using hwi0
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hji] at hcard
    omega
  by_cases hKempty : K.verts = ∅
  · -- H.verts = {w}
    have hHsub : H.verts ⊆ {w} := by
      intro z hz
      by_contra hzw
      have hzK : z ∈ K.verts :=
        Finset.mem_erase.mpr ⟨fun h => hzw (by rw [h]; simp), hz⟩
      rw [hKempty] at hzK
      exact Finset.notMem_empty z hzK
    have hHverts : H.verts = {w} :=
      Finset.Subset.antisymm hHsub (Finset.singleton_subset_iff.mpr hw)
    have hedge_i0 : H.edge i0 = {w} :=
      Finset.Subset.antisymm (by
        intro z hz
        have hzH : z ∈ H.verts := H.edge_subset_verts i0 hz
        rw [hHverts] at hzH
        exact hzH)
        (Finset.singleton_subset_iff.mpr hwi0)
    have hconfH : H.IsConformal := by
      intro C hCmax
      have hCne : C.Nonempty := by
        by_contra hneC
        rw [Finset.not_nonempty_iff_eq_empty] at hneC
        have hsingle : H.IsTwoSectionClique {w} := by
          refine ⟨?_, ?_⟩
          · intro z hz
            rw [Finset.mem_singleton] at hz
            rw [hz]; exact hw
          · intro u hu v hv huv
            rw [Finset.mem_singleton] at hu hv
            exact absurd (hu.trans hv.symm) huv
        have hsub : ({w} : Finset V) ⊆ C :=
          hCmax.2 {w} hsingle (by rw [hneC]; exact Finset.empty_subset _)
        have hwC := hsub (Finset.mem_singleton_self w)
        rw [hneC] at hwC
        exact Finset.notMem_empty w hwC
      have hCsubw : C ⊆ {w} := by
        intro z hz
        have hzH : z ∈ H.verts := hCmax.1.1 hz
        rw [hHverts] at hzH
        exact hzH
      have hCeq : C = {w} := by
        apply Finset.Subset.antisymm hCsubw
        obtain ⟨z, hz⟩ := hCne
        have hzw : z = w := by
          have := hCsubw hz
          rwa [Finset.mem_singleton] at this
        rw [hzw] at hz
        exact Finset.singleton_subset_iff.mpr hz
      exact ⟨i0, by rw [hCeq, hedge_i0]⟩
    have hchH : H.twoSection.IsChordal := by
      intro z len pd hlen
      have hlt : 0 < len := by omega
      let q : ↥(H.verts.powerset.filter fun p : Finset V =>
          p.card = 2 ∧ ∃ i, p ⊆ H.edge i) := pd.edgeAt ⟨0, hlt⟩
      have hq := q.property
      rw [Finset.mem_filter] at hq
      obtain ⟨hpPower, hcard, -⟩ := hq
      have hsub : q.val ⊆ H.verts := Finset.mem_powerset.mp hpPower
      have hcardle : q.val.card ≤ 1 := by
        have := Finset.card_le_card hsub
        simpa [hHverts] using this
      omega
    exact ⟨Or.inr hconfH, hchH⟩
  · have hKvertsNe : K.verts.Nonempty := Finset.nonempty_iff_ne_empty.mpr hKempty
    have hconfK : K.IsConformal := by
      rcases hgood.1 with h0 | hcf
      · exact absurd h0 hKempty
      · exact hcf
    have hchK : K.twoSection.IsChordal := hgood.2
    -- chordality
    have hChordal : H.twoSection.IsChordal := by
      intro z len pd hlen
      have hlt : 0 < len := by omega
      have hadj_step : ∀ t : Fin len, ∃ j, pd.vertex t.castSucc ∈ H.edge j ∧
          pd.vertex t.succ ∈ H.edge j := by
        intro t
        let q := pd.edgeAt t
        have hq := q.property
        rw [Finset.mem_filter] at hq
        obtain ⟨-, hcardq, j, hj⟩ := hq
        have h1 : pd.vertex t.castSucc ∈ q.val := (pd.mem_edge t).1
        have h2 : pd.vertex t.succ ∈ q.val := (pd.mem_edge t).2
        exact ⟨j, hj h1, hj h2⟩
      by_cases hwcyc : ∃ k : Fin len, pd.vertex k.castSucc = w
      · obtain ⟨k, hkw⟩ := hwcyc
        let p : Fin len := cyclePred k
        let s : Fin len := nextPos hlt k
        have hps := cyclePred_nextPos_facts hlen k
        have hp_ne_s : p ≠ s := by
          change cyclePred k ≠ nextPos hlt k
          exact hps.1
        have hnc : pd.NonconsecutiveVertices p s := by
          change ¬ ((cyclePred k).val + 1 = (nextPos hlt k).val ∨
            (nextPos hlt k).val + 1 = (cyclePred k).val ∨
            ((cyclePred k).val = 0 ∧ (nextPos hlt k).val = len - 1) ∨
            ((nextPos hlt k).val = 0 ∧ (cyclePred k).val = len - 1))
          exact hps.2
        have hv_p_ne_s : pd.vertex p.castSucc ≠ pd.vertex s.castSucc := by
          intro h
          rcases pd.vertex_distinct p.castSucc s.castSucc h with h' | h' | h'
          · have hv := congrArg Fin.val h'
            simp only [Fin.val_castSucc] at hv
            exact hp_ne_s (Fin.ext hv)
          · have hi := congrArg Fin.val h'.2
            simp only [Fin.val_castSucc, Fin.val_last] at hi
            have := s.isLt; omega
          · have hi := congrArg Fin.val h'.1
            simp only [Fin.val_castSucc, Fin.val_last] at hi
            have := p.isLt; omega
        obtain ⟨jp, hjp1, hjp2⟩ := hadj_step p
        obtain ⟨jk, hjk1, hjk2⟩ := hadj_step k
        have hp_next : nextPos hlt p = k := by
          change nextPos hlt (cyclePred k) = k
          exact nextPos_cyclePred hlt k
        have hpsucc_w : pd.vertex p.succ = w := by
          rw [vertex_succ_eq_nextPos hlt pd p, hp_next, hkw]
        have hjpi0 : jp = i0 := huniq jp (by rw [← hpsucc_w]; exact hjp2)
        have hp_i0 : pd.vertex p.castSucc ∈ H.edge i0 := by
          rwa [hjpi0] at hjp1
        have hksucc_s : pd.vertex k.succ = pd.vertex s.castSucc :=
          vertex_succ_eq_nextPos hlt pd k
        have hjki0 : jk = i0 := huniq jk (by rw [← hkw]; exact hjk1)
        have hs_i0 : pd.vertex s.castSucc ∈ H.edge i0 := by
          rw [← hksucc_s]
          have := hjk2
          rwa [hjki0] at this
        refine ⟨p, s, hp_ne_s, hnc, ?_⟩
        exact (twoSection_adjacent_iff (H.edge_subset_verts i0 hp_i0)
          (H.edge_subset_verts i0 hs_i0) hv_p_ne_s).mpr ⟨i0, hp_i0, hs_i0⟩
      · have hcastAvoid : ∀ t : Fin len, pd.vertex t.castSucc ≠ w :=
          fun t ht => hwcyc ⟨t, ht⟩
        have hsuccAvoid : ∀ t : Fin len, pd.vertex t.succ ≠ w := by
          intro t ht
          rw [vertex_succ_eq_nextPos hlt pd t] at ht
          exact hwcyc ⟨nextPos hlt t, ht⟩
        have hne_step : ∀ t : Fin len, pd.vertex t.castSucc ≠ pd.vertex t.succ := by
          intro t h
          rcases pd.vertex_distinct t.castSucc t.succ h with h' | h' | h'
          · have hv := congrArg Fin.val h'
            simp only [Fin.val_castSucc, Fin.val_succ] at hv
            omega
          · have h1 := congrArg Fin.val h'.1
            have h2 := congrArg Fin.val h'.2
            simp only [Fin.val_castSucc, Fin.val_zero] at h1
            simp only [Fin.val_succ, Fin.val_last] at h2
            omega
          · have h1 := congrArg Fin.val h'.1
            simp only [Fin.val_castSucc, Fin.val_last] at h1
            have := t.isLt; omega
        have hlift : ∀ t : Fin len, ∃ q : ↥(K.verts.powerset.filter fun p : Finset V =>
            p.card = 2 ∧ ∃ j, p ⊆ K.edge j), q.val = (pd.edgeAt t).val := by
          intro t
          let q0 := pd.edgeAt t
          have hq := q0.property
          rw [Finset.mem_filter] at hq
          obtain ⟨hpPower, hcard, j, hj⟩ := hq
          have hq0sub : q0.val ⊆ H.verts := Finset.mem_powerset.mp hpPower
          have hpair_eq : q0.val = {pd.vertex t.castSucc, pd.vertex t.succ} := by
            have hsubpair : ({pd.vertex t.castSucc, pd.vertex t.succ} : Finset V) ⊆ q0.val := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact (pd.mem_edge t).1
              · exact (pd.mem_edge t).2
            symm
            exact Finset.eq_of_subset_of_card_le hsubpair (by
              rw [hcard, Finset.card_pair (hne_step t)])
          have hqKverts : q0.val ⊆ K.verts := by
            intro a ha
            have haH : a ∈ H.verts := hq0sub ha
            have haw : a ≠ w := by
              rw [hpair_eq] at ha
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl
              · exact hcastAvoid t
              · exact hsuccAvoid t
            exact Finset.mem_erase.mpr ⟨haw, haH⟩
          refine ⟨⟨q0.val, ?_⟩, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hqKverts, hcard, j, ?_⟩
          intro a ha
          exact Finset.mem_inter.mpr ⟨hj ha, hqKverts ha⟩
        choose eK heK using hlift
        let pdK : K.twoSection.PathData z z len :=
          { vertex := pd.vertex
            edgeAt := eK
            vertex_zero := pd.vertex_zero
            vertex_last := pd.vertex_last
            mem_edge := fun t => by
              have hm := pd.mem_edge t
              have hEq : (eK t).val = (pd.edgeAt t).val := heK t
              constructor
              · show pd.vertex t.castSucc ∈ (eK t).val
                rw [hEq]; exact hm.1
              · show pd.vertex t.succ ∈ (eK t).val
                rw [hEq]; exact hm.2
            vertex_distinct := pd.vertex_distinct
            edge_injective := fun a b hab => by
              apply pd.edge_injective
              apply Subtype.ext
              have hv : (eK a).val = (eK b).val := congrArg Subtype.val hab
              rw [heK a, heK b] at hv
              exact hv }
        obtain ⟨a, b, hab, hnc, hadjK⟩ := hchK pdK hlen
        have hvaH : pd.vertex a.castSucc ∈ H.verts := by
          have := H.twoSection.edge_subset_verts (pd.edgeAt a) (pd.mem_edge a).1
          simpa [MultiHypergraph.twoSection] using this
        have hvbH : pd.vertex b.castSucc ∈ H.verts := by
          have := H.twoSection.edge_subset_verts (pd.edgeAt b) (pd.mem_edge b).1
          simpa [MultiHypergraph.twoSection] using this
        have hv_ab_ne : pd.vertex a.castSucc ≠ pd.vertex b.castSucc := by
          intro h
          rcases pd.vertex_distinct a.castSucc b.castSucc h with h' | h' | h'
          · have hv := congrArg Fin.val h'
            simp only [Fin.val_castSucc] at hv
            exact hab (Fin.ext hv)
          · have hi := congrArg Fin.val h'.2
            simp only [Fin.val_castSucc, Fin.val_last] at hi
            have := b.isLt; omega
          · have hi := congrArg Fin.val h'.1
            simp only [Fin.val_castSucc, Fin.val_last] at hi
            have := a.isLt; omega
        have hHadj : ∃ j, pd.vertex a.castSucc ∈ H.edge j ∧
            pd.vertex b.castSucc ∈ H.edge j := by
          obtain ⟨q, hqa, hqb⟩ := hadjK
          have hqa' : pd.vertex a.castSucc ∈ q.val := hqa
          have hqb' : pd.vertex b.castSucc ∈ q.val := hqb
          have hq := q.property
          rw [Finset.mem_filter] at hq
          obtain ⟨-, hcardq, j, hj⟩ := hq
          have hj1 : pd.vertex a.castSucc ∈ K.edge j := hj hqa'
          have hj2 : pd.vertex b.castSucc ∈ K.edge j := hj hqb'
          exact ⟨j, (Finset.mem_inter.mp hj1).1, (Finset.mem_inter.mp hj2).1⟩
        exact ⟨a, b, hab, hnc,
          (twoSection_adjacent_iff hvaH hvbH hv_ab_ne).mpr hHadj⟩
    -- conformality
    have hconfH : H.IsConformal := by
      intro C hCmax
      by_cases hwC : w ∈ C
      · have hCsub : C ⊆ H.edge i0 := by
          intro y hy
          by_cases hyw : y = w
          · subst hyw; exact hwi0
          · obtain ⟨j, hwj, hyj⟩ := hCmax.1.2 w hwC y hy (fun h => hyw h.symm)
            have hji := huniq j hwj
            rwa [hji] at hyj
        have hedge_clique : H.IsTwoSectionClique (H.edge i0) := by
          refine ⟨H.edge_subset_verts i0, ?_⟩
          intro y hy z hz hyz
          exact ⟨i0, hy, hz⟩
        have hmaxsub : H.edge i0 ⊆ C := hCmax.2 (H.edge i0) hedge_clique hCsub
        exact ⟨i0, Finset.Subset.antisymm hmaxsub hCsub⟩
      · have hCKmax : K.IsMaximalTwoSectionClique C := by
          constructor
          · constructor
            · intro y hy
              have hyH : y ∈ H.verts := hCmax.1.1 hy
              have hyw : y ≠ w := fun h => hwC (h ▸ hy)
              exact Finset.mem_erase.mpr ⟨hyw, hyH⟩
            · intro y hy z hz hyz
              obtain ⟨j, hyj, hzj⟩ := hCmax.1.2 y hy z hz hyz
              have hyw : y ≠ w := fun h => hwC (h ▸ hy)
              have hzw : z ≠ w := fun h => hwC (h ▸ hz)
              exact ⟨j, Finset.mem_inter.mpr ⟨hyj, Finset.mem_erase.mpr ⟨hyw, H.edge_subset_verts j hyj⟩⟩,
                Finset.mem_inter.mpr ⟨hzj, Finset.mem_erase.mpr ⟨hzw, H.edge_subset_verts j hzj⟩⟩⟩
          · intro C' hC' hsub
            have hC'H : H.IsTwoSectionClique C' := by
              refine ⟨?_, ?_⟩
              · intro y hy
                have hyK : y ∈ K.verts := hC'.1 hy
                exact (Finset.mem_erase.mp hyK).2
              · intro y hy z hz hyz
                obtain ⟨j, hyj, hzj⟩ := hC'.2 y hy z hz hyz
                exact ⟨j, (Finset.mem_inter.mp hyj).1, (Finset.mem_inter.mp hzj).1⟩
            exact hCmax.2 C' hC'H hsub
        obtain ⟨k, hk⟩ := hconfK C hCKmax
        by_cases hwk : w ∈ H.edge k
        · have hki : k = i0 := huniq k hwk
          have hwk0 : w ∈ H.edge i0 := by rwa [hki] at hwk
          have hk0 : K.edge i0 = C := by rwa [hki] at hk
          have hCw : C ⊆ H.edge i0 := by
            intro y hy
            have hyK : y ∈ K.edge i0 := by rw [hk0]; exact hy
            exact (Finset.mem_inter.mp hyK).1
          have hedge_clique : H.IsTwoSectionClique (H.edge i0) := by
            refine ⟨H.edge_subset_verts i0, ?_⟩
            intro y hy z hz hyz
            exact ⟨i0, hy, hz⟩
          have hmaxsub : H.edge i0 ⊆ C := hCmax.2 (H.edge i0) hedge_clique hCw
          exact absurd (hmaxsub hwk0) hwC
        · refine ⟨k, ?_⟩
          have hKk : K.edge k = H.edge k := by
            ext y
            simp only [hKedge, Finset.mem_inter, Finset.mem_erase]
            constructor
            · rintro ⟨hy, -, -⟩; exact hy
            · intro hy
              exact ⟨hy, fun h => hwk (h ▸ hy), H.edge_subset_verts k hy⟩
          rw [← hKk, hk]
    exact ⟨Or.inr hconfH, hChordal⟩

private lemma Good_of_all_edges_empty {V : Type u} {ι : Type v} [Fintype ι]
    [DecidableEq V] {H : MultiHypergraph V ι}
    (hempty : ∀ i, H.edge i = ∅) (hiso : H.IsWithoutIsolatedVertex) : Good H := by
  have hverts : H.verts = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have hxU : x ∈ H.edgeUnion := by rw [hiso]; exact hx
    obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hxU
    rw [hempty i] at hxi
    exact Finset.notMem_empty x hxi
  exact ⟨Or.inl hverts, twoSection_isChordal_of_verts_empty hverts⟩

private lemma isWithoutIsolatedVertex_grahamDeleteVertex {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V] {H : MultiHypergraph V ι} {x : V}
    (hiso : H.IsWithoutIsolatedVertex) :
    (H.grahamDeleteVertex x).IsWithoutIsolatedVertex := by
  unfold IsWithoutIsolatedVertex at *
  apply Finset.Subset.antisymm
  · exact Finset.biUnion_subset.mpr fun i _ => (H.grahamDeleteVertex x).edge_subset_verts i
  · intro y hy
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyH : y ∈ H.verts := (Finset.mem_erase.mp hy).2
    have hyU : y ∈ H.edgeUnion := by rw [hiso]; exact hyH
    obtain ⟨i, -, hyi⟩ := Finset.mem_biUnion.mp hyU
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_inter.mpr ⟨hyi, hy⟩⟩

private lemma isWithoutIsolatedVertex_grahamDeleteEdge {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V] [DecidableEq ι]
    {H : MultiHypergraph V ι} {i : ι}
    (hsub : ∃ j, j ≠ i ∧ H.edge i ⊆ H.edge j)
    (hiso : H.IsWithoutIsolatedVertex) :
    (H.grahamDeleteEdge i).IsWithoutIsolatedVertex := by
  unfold IsWithoutIsolatedVertex at *
  apply Finset.Subset.antisymm
  · exact Finset.biUnion_subset.mpr fun j _ => (H.grahamDeleteEdge i).edge_subset_verts j
  · intro x hx
    have hxU : x ∈ H.edgeUnion := by rw [hiso]; exact hx
    obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hxU
    by_cases hji : j = i
    · obtain ⟨k, hki, hsubik⟩ := hsub
      have hxj' : x ∈ H.edge i := by rwa [hji] at hxj
      have hxk : x ∈ H.edge k := hsubik hxj'
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩
      show x ∈ Function.update H.edge i ∅ k
      rw [Function.update_of_ne hki]
      exact hxk
    · refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
      show x ∈ Function.update H.edge i ∅ j
      rw [Function.update_of_ne hji]
      exact hxj

private theorem good_of_grahamReducible {V : Type u} {ι : Type v} [Fintype ι]
    [DecidableEq V] [DecidableEq ι] :
    ∀ {H : MultiHypergraph V ι}, H.IsWithoutIsolatedVertex →
      GrahamReducible H → Good H := by
  intro H hiso hred
  induction hred with
  | done hdone => exact Good_of_all_edges_empty hdone hiso
  | @deleteVertex Hcur x hx hdeg hrest ih =>
      exact Good_of_grahamDeleteVertex hx hdeg hiso
        (ih (isWithoutIsolatedVertex_grahamDeleteVertex hiso))
  | @deleteEdge Hcur i hsub hrest ih =>
      exact Good_of_grahamDeleteEdge hsub
        (ih (isWithoutIsolatedVertex_grahamDeleteEdge hsub hiso))

theorem grahamReducible_conformal_or_empty_and_chordal {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V] [DecidableEq ι] {H : MultiHypergraph V ι}
    (hiso : H.IsWithoutIsolatedVertex) (hred : GrahamReducible H) :
    (H.verts = ∅ ∨ H.IsConformal) ∧ H.twoSection.IsChordal :=
  good_of_grahamReducible hiso hred


private lemma isConformal_of_isAlphaAcyclic {V : Type u} {ι : Type v} [Fintype ι]
    [DecidableEq V] [DecidableEq ι] {H : MultiHypergraph V ι}
    (hα : H.IsAlphaAcyclic) (hv : H.verts.Nonempty)
    (hiso : H.IsWithoutIsolatedVertex) : H.IsConformal := by
  classical
  by_contra hnotconf
  unfold IsConformal at hnotconf
  push Not at hnotconf
  obtain ⟨C, hCmax, hnoedge⟩ := hnotconf
  have hCsub := hCmax.1.1
  have hCne : C.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨z, hz⟩ := hv
    have hsingle : H.IsTwoSectionClique {z} := by
      refine ⟨?_, ?_⟩
      · intro u hu
        rw [Finset.mem_singleton] at hu
        rw [hu]; exact hz
      · intro u hu v hv huv
        rw [Finset.mem_singleton] at hu hv
        exact absurd (hu.trans hv.symm) huv
    have hsub : ({z} : Finset V) ⊆ C :=
      hCmax.2 {z} hsingle (by rw [hne]; exact Finset.empty_subset _)
    have hzC := hsub (Finset.mem_singleton_self z)
    rw [hne] at hzC
    exact Finset.notMem_empty z hzC
  have hCcard2 : 2 ≤ C.card := by
    by_contra hge
    have hpos : 0 < C.card := Finset.card_pos.mpr hCne
    have hcard1 : C.card = 1 := by omega
    obtain ⟨c, hCeq⟩ := Finset.card_eq_one.mp hcard1
    have hcC : c ∈ C := by rw [hCeq]; simp
    have hcH : c ∈ H.verts := hCsub hcC
    have hcU : c ∈ H.edgeUnion := by rw [hiso]; exact hcH
    obtain ⟨i, -, hci⟩ := Finset.mem_biUnion.mp hcU
    have hedge_clique : H.IsTwoSectionClique (H.edge i) := by
      refine ⟨H.edge_subset_verts i, ?_⟩
      intro z hz w hw hzw
      exact ⟨i, hz, hw⟩
    have hCsubedge : C ⊆ H.edge i := by
      intro z hz
      rw [hCeq] at hz
      rw [Finset.mem_singleton] at hz
      rw [hz]
      exact hci
    have hmaxsub : H.edge i ⊆ C := hCmax.2 (H.edge i) hedge_clique hCsubedge
    exact hnoedge i (Finset.Subset.antisymm hmaxsub hCsubedge)
  let K := H.reducedInduced C hCsub
  have hKconn : K.IsConnected := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      exact ⟨0, WalkIn.zero x⟩
    · have hxC : x ∈ C := hx
      have hyC : y ∈ C := hy
      obtain ⟨i, hxi, hyi⟩ := hCmax.1.2 x hxC y hyC hxy
      obtain ⟨u, hxu, hyu⟩ :=
        exists_reducedInduced_edge_of_pair H hCsub hxC hyC hxy hxi hyi
      exact ⟨1, WalkIn.succ ⟨u, hxu, hyu⟩ (WalkIn.zero y)⟩
  have hI : Nonempty ↥(H.maximalInducedTraces C) := by
    have hlt : 1 < C.card := by omega
    obtain ⟨x, hxC, y, hyC, hxy⟩ := Finset.one_lt_card.mp hlt
    obtain ⟨i, hxi, hyi⟩ := hCmax.1.2 x hxC y hyC hxy
    obtain ⟨u, -, -⟩ :=
      exists_reducedInduced_edge_of_pair H hCsub hxC hyC hxy hxi hyi
    exact ⟨⟨u.val, u.property⟩⟩
  obtain ⟨A, hA⟩ := hα.2 C hCsub hKconn hI
  have hvK : K.verts.Nonempty := by
    obtain ⟨x, hxC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    exact ⟨x, hxC⟩
  have hKclique : ∀ x ∈ K.verts, ∀ y ∈ K.verts, x ≠ y →
      ∃ u, x ∈ K.edge u ∧ y ∈ K.edge u := by
    intro x hx y hy hxy
    have hxC : x ∈ C := hx
    have hyC : y ∈ C := hy
    obtain ⟨i, hxi, hyi⟩ := hCmax.1.2 x hxC y hyC hxy
    exact exists_reducedInduced_edge_of_pair H hCsub hxC hyC hxy hxi hyi
  have hKproper : ∀ u, K.edge u ≠ K.verts := by
    intro u heq
    have hu := maximalInducedTraces_subset_inducedTraceSet u.property
    obtain ⟨i, -, htrace⟩ := mem_inducedTraceSet_iff.mp hu
    have heqC : H.trace C i = C := by
      rw [htrace]
      exact heq
    have hCsubedge : C ⊆ H.edge i := by
      intro z hz
      have hzt : z ∈ H.trace C i := by rw [heqC]; exact hz
      exact (Finset.mem_inter.mp hzt).1
    have hedge_clique : H.IsTwoSectionClique (H.edge i) := by
      refine ⟨H.edge_subset_verts i, ?_⟩
      intro z hz w hw hzw
      exact ⟨i, hz, hw⟩
    have hmaxsub : H.edge i ⊆ C := hCmax.2 (H.edge i) hedge_clique hCsubedge
    exact hnoedge i (Finset.Subset.antisymm hmaxsub hCsubedge)
  exact not_isArticulationSet_of_completeTwoSection hKconn hvK hKclique hKproper A hA

private def nxt {len : ℕ} (hlen : 0 < len) (a : Fin len) : Fin len :=
  ⟨(a.val + 1) % len, Nat.mod_lt _ hlen⟩

private def fwd {len : ℕ} (hlen : 0 < len) (a : Fin len) (k : ℕ) : Fin len :=
  ⟨(a.val + k) % len, Nat.mod_lt _ hlen⟩

private lemma mod_add_mod_left (x y n : ℕ) : (x % n + y) % n = (x + y) % n := by
  rw [Nat.add_mod (x % n) y n, Nat.mod_mod, ← Nat.add_mod x y n]

private lemma fwd_zero {len : ℕ} (hlen : 0 < len) (a : Fin len) :
    fwd hlen a 0 = a := by
  apply Fin.ext
  simp [fwd, Nat.mod_eq_of_lt a.isLt]

private lemma fwd_add {len : ℕ} (hlen : 0 < len) (a : Fin len) (k l : ℕ) :
    fwd hlen a (k + l) = fwd hlen (fwd hlen a k) l := by
  apply Fin.ext
  simp only [fwd]
  rw [mod_add_mod_left]
  congr 1
  omega

private lemma fwd_one {len : ℕ} (hlen : 0 < len) (a : Fin len) :
    fwd hlen a 1 = nxt hlen a := by
  apply Fin.ext
  simp [fwd, nxt]

private lemma fwd_nxt {len : ℕ} (hlen : 0 < len) (a : Fin len) (k : ℕ) :
    fwd hlen (nxt hlen a) k = fwd hlen a (k + 1) := by
  apply Fin.ext
  simp only [fwd, nxt]
  rw [mod_add_mod_left]
  congr 1
  omega

private lemma fwd_len {len : ℕ} (hlen : 0 < len) (a : Fin len) :
    fwd hlen a len = a := by
  apply Fin.ext
  simp only [fwd]
  rw [Nat.add_mod]
  have hlenmod : len % len = 0 := Nat.mod_self len
  simp [hlenmod, Nat.mod_eq_of_lt a.isLt]

private lemma fwd_add_len {len : ℕ} (hlen : 0 < len) (a : Fin len) (k : ℕ) :
    fwd hlen a (k + len) = fwd hlen a k := by
  rw [fwd_add hlen a k len, fwd_len hlen (fwd hlen a k)]

private lemma fwd_inj_of_lt {len : ℕ} (hlen : 0 < len) (a : Fin len)
    {k l : ℕ} (hk : k < len) (hl : l < len)
    (h : fwd hlen a k = fwd hlen a l) : k = l := by
  have hv : (a.val + k) % len = (a.val + l) % len := congrArg Fin.val h
  have hmod : a.val + k ≡ a.val + l [MOD len] := by
    have h1 : a.val + k ≡ (a.val + k) % len [MOD len] :=
      (Nat.mod_modEq (a.val + k) len).symm
    have h2 : (a.val + l) % len ≡ a.val + l [MOD len] :=
      Nat.mod_modEq (a.val + l) len
    exact h1.trans (hv ▸ h2)
  have hkl : k ≡ l [MOD len] :=
    (Nat.ModEq.add_iff_left (Nat.ModEq.refl a.val)).mp hmod
  exact Nat.ModEq.eq_of_lt_of_lt hkl hk hl

private def fwdDist {len : ℕ} (a b : Fin len) : ℕ :=
  (b.val + len - a.val) % len

private lemma fwdDist_lt {len : ℕ} (a b : Fin len) : fwdDist a b < len :=
  Nat.mod_lt _ (by
    by_cases h : len = 0
    · subst h; exact absurd a.isLt (by simp)
    · omega)

private lemma fwdDist_spec {len : ℕ} (hlen : 0 < len) (a b : Fin len) :
    fwd hlen a (fwdDist a b) = b := by
  apply Fin.ext
  simp only [fwd, fwdDist]
  rw [Nat.add_mod_mod]
  have hsum : a.val + (b.val + len - a.val) = b.val + len := by
    have ha := a.isLt
    omega
  rw [hsum, Nat.add_mod]
  simp [Nat.mod_self, Nat.mod_eq_of_lt b.isLt]

private lemma fwd_nxt_pred {len : ℕ} (hlen : 0 < len) (a : Fin len) :
    fwd hlen (nxt hlen a) (len - 1) = a := by
  have h1 : fwd hlen (nxt hlen a) (len - 1) = fwd hlen a ((len - 1) + 1) :=
    fwd_nxt hlen a (len - 1)
  have h2 : (len - 1) + 1 = len := Nat.sub_add_cancel (by omega)
  rw [h1, h2, fwd_len hlen a]

private lemma fwd_nxt_nxt_pred {len : ℕ} (hlen : 4 ≤ len) (a : Fin len) :
    fwd (by omega : 0 < len) (nxt (by omega : 0 < len) (nxt (by omega : 0 < len) a)) (len - 2) = a := by
  have hpos : 0 < len := by omega
  rw [fwd_nxt hpos, fwd_nxt hpos]
  have h2 : len - 2 + 1 + 1 = len := by omega
  rw [h2, fwd_len hpos a]

private lemma fwd_nxt_nxt_to_nxt {len : ℕ} (hlen : 4 ≤ len) (a : Fin len) :
    fwd (by omega : 0 < len) (nxt (by omega : 0 < len) (nxt (by omega : 0 < len) a)) (len - 1) =
      nxt (by omega : 0 < len) a := by
  have hpos : 0 < len := by omega
  rw [fwd_nxt hpos, fwd_nxt hpos]
  have h2 : len - 1 + 1 + 1 = len + 1 := by omega
  rw [h2]
  -- fwd a (len+1) = fwd a 1 = nxt a
  have h3 : len + 1 = 1 + len := by omega
  rw [h3, fwd_add_len hpos, fwd_one hpos]

private lemma fwdDist_eq_of_fwd {len : ℕ} (hlen : 0 < len) (a t : Fin len) {d : ℕ}
    (hd : d < len) (hf : fwd hlen a d = t) : fwdDist a t = d := by
  apply fwd_inj_of_lt hlen a (fwdDist_lt a t) hd
  rw [fwdDist_spec hlen a t, hf]

private lemma fwdDist_nxt_pred {len : ℕ} (hlen : 4 ≤ len) (a : Fin len) :
    fwdDist (nxt (by omega : 0 < len) a) a = len - 1 := by
  have hpos : 0 < len := by omega
  apply fwdDist_eq_of_fwd hpos (nxt hpos a) a (d := len - 1) (by omega)
  exact fwd_nxt_pred hpos a

private lemma fwdDist_nxt_nxt_pred {len : ℕ} (hlen : 4 ≤ len) (a : Fin len) :
    fwdDist (nxt (by omega : 0 < len) (nxt (by omega : 0 < len) a)) a = len - 2 := by
  have hpos : 0 < len := by omega
  apply fwdDist_eq_of_fwd hpos _ a (d := len - 2) (by omega)
  exact fwd_nxt_nxt_pred hlen a

private lemma fwdDist_nxt_nxt_to_nxt {len : ℕ} (hlen : 4 ≤ len) (a : Fin len) :
    fwdDist (nxt (by omega : 0 < len) (nxt (by omega : 0 < len) a))
      (nxt (by omega : 0 < len) a) = len - 1 := by
  have hpos : 0 < len := by omega
  apply fwdDist_eq_of_fwd hpos _ _ (d := len - 1) (by omega)
  exact fwd_nxt_nxt_to_nxt hlen a

private lemma cycle_induced_connected_of_subset_adjacent_pair
    {V : Type u} {κ : Type v} [Fintype κ] [DecidableEq V]
    {len : ℕ} (hlen : 4 ≤ len)
    (v : Fin len → V) (hv_inj : Function.Injective v)
    {K : MultiHypergraph V κ}
    (hverts : K.verts = Finset.univ.image v)
    (hpair : ∀ t : Fin len, ∃ u : κ,
      K.edge u = {v t, v (nxt (by omega : 0 < len) t)})
    {A : Finset V} (hA : ∃ p : Fin len,
      A ⊆ {v p, v (nxt (by omega : 0 < len) p)}) :
    (K.induced (K.verts \ A) Finset.sdiff_subset).IsConnected := by
  classical
  have hpos : 0 < len := by omega
  set K' := K.induced (K.verts \ A) Finset.sdiff_subset with hK'
  obtain ⟨p0, hAsub⟩ := hA
  let q : Fin len := nxt hpos p0
  let r : Fin len := nxt hpos q
  have hApos : ∀ t : Fin len, v t ∈ A → t = p0 ∨ t = q := by
    intro t ht
    have hmem := hAsub ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · left; exact hv_inj h
    · right; exact hv_inj h
  let start : Fin len :=
    if v p0 ∈ A then (if v q ∈ A then r else q) else r
  let M : ℕ := len - (if v p0 ∈ A then 1 else 0) - (if v q ∈ A then 1 else 0)
  have hdist_r_lt : ∀ a : Fin len, a ≠ p0 → a ≠ q → fwdDist r a < len - 2 := by
    intro a hap haq
    have hlt := fwdDist_lt r a
    by_contra hge
    have hcases : fwdDist r a = len - 2 ∨ fwdDist r a = len - 1 := by omega
    rcases hcases with hd | hd
    · apply hap
      have hf := fwdDist_spec hpos r a
      rw [hd] at hf
      have h2 := fwd_nxt_nxt_pred hlen p0
      change fwd hpos r (len - 2) = p0 at h2
      rw [h2] at hf
      exact hf.symm
    · apply haq
      have hf := fwdDist_spec hpos r a
      rw [hd] at hf
      have h2 := fwd_nxt_nxt_to_nxt hlen p0
      change fwd hpos r (len - 1) = q at h2
      rw [h2] at hf
      exact hf.symm
  have hdist_r_to_q_lt : ∀ a : Fin len, a ≠ q → fwdDist r a < len - 1 := by
    intro a haq
    have hlt := fwdDist_lt r a
    by_contra hge
    have hd : fwdDist r a = len - 1 := by omega
    apply haq
    have hf := fwdDist_spec hpos r a
    rw [hd] at hf
    have h2 := fwd_nxt_nxt_to_nxt hlen p0
    change fwd hpos r (len - 1) = q at h2
    rw [h2] at hf
    exact hf.symm
  have hdist_q_to_p_lt : ∀ a : Fin len, a ≠ p0 → fwdDist q a < len - 1 := by
    intro a hap
    have hlt := fwdDist_lt q a
    by_contra hge
    have hd : fwdDist q a = len - 1 := by omega
    apply hap
    have hf := fwdDist_spec hpos q a
    rw [hd] at hf
    have h2 := fwd_nxt_pred hpos p0
    change fwd hpos q (len - 1) = p0 at h2
    rw [h2] at hf
    exact hf.symm
  have hdistM : ∀ a : Fin len, v a ∉ A → fwdDist start a < M := by
    intro a ha
    by_cases h1 : v p0 ∈ A <;> by_cases h2 : v q ∈ A
    · have hstart : start = r := by simp [start, h1, h2]
      have hM : M = len - 2 := by simp only [M, ite_eq_left h1, ite_eq_left h2]; omega
      have hap : a ≠ p0 := fun h => ha (h ▸ h1)
      have haq : a ≠ q := fun h => ha (h ▸ h2)
      rw [hstart, hM]
      exact hdist_r_lt a hap haq
    · have hstart : start = q := by simp [start, h1, h2]
      have hM : M = len - 1 := by simp only [M, ite_eq_left h1, ite_eq_right h2]; omega
      have hap : a ≠ p0 := fun h => ha (h ▸ h1)
      rw [hstart, hM]
      exact hdist_q_to_p_lt a hap
    · have hstart : start = r := by simp [start, h1]
      have hM : M = len - 1 := by simp only [M, ite_eq_right h1, ite_eq_left h2]; omega
      have haq : a ≠ q := fun h => ha (h ▸ h2)
      rw [hstart, hM]
      exact hdist_r_to_q_lt a haq
    · have hstart : start = r := by simp [start, h1]
      have hM : M = len := by simp only [M, ite_eq_right h1, ite_eq_right h2]; omega
      rw [hstart, hM]
      exact fwdDist_lt r a
  have hdist_ge : ∀ t : Fin len, v t ∈ A → M ≤ fwdDist start t := by
    intro t ht
    by_cases h1 : v p0 ∈ A <;> by_cases h2 : v q ∈ A
    · have hstart : start = r := by simp [start, h1, h2]
      have hM : M = len - 2 := by simp only [M, ite_eq_left h1, ite_eq_left h2]; omega
      rcases hApos t ht with ht0 | htq
      · rw [hstart, hM, ht0]
        have hd := fwdDist_nxt_nxt_pred hlen p0
        change fwdDist r p0 = len - 2 at hd
        rw [hd]
      · rw [hstart, hM, htq]
        have hd := fwdDist_nxt_nxt_to_nxt hlen p0
        change fwdDist r q = len - 1 at hd
        rw [hd]; omega
    · have hstart : start = q := by simp [start, h1, h2]
      have hM : M = len - 1 := by simp only [M, ite_eq_left h1, ite_eq_right h2]; omega
      rcases hApos t ht with ht0 | htq
      · rw [hstart, hM, ht0]
        have hd := fwdDist_nxt_pred hlen p0
        change fwdDist q p0 = len - 1 at hd
        rw [hd]
      · exact absurd (htq.symm ▸ ht) h2
    · have hstart : start = r := by simp [start, h1]
      have hM : M = len - 1 := by simp only [M, ite_eq_right h1, ite_eq_left h2]; omega
      rcases hApos t ht with ht0 | htq
      · exact absurd (ht0.symm ▸ ht) h1
      · rw [hstart, hM, htq]
        have hd := fwdDist_nxt_nxt_to_nxt hlen p0
        change fwdDist r q = len - 1 at hd
        rw [hd]
    · exfalso
      rcases hApos t ht with ht0 | htq
      · exact h1 (ht0.symm ▸ ht)
      · exact h2 (htq.symm ▸ ht)
  have hnotmem_pos : ∀ k : ℕ, k < M → v (fwd hpos start k) ∉ A := by
    intro k hk hmem
    have hdistk : M ≤ fwdDist start (fwd hpos start k) := hdist_ge _ hmem
    have hk_eq : fwdDist start (fwd hpos start k) = k := by
      apply fwd_inj_of_lt hpos start (fwdDist_lt start _) (by omega)
      rw [fwdDist_spec]
    rw [hk_eq] at hdistk
    omega
  have hstep : ∀ k : ℕ, k + 1 < M →
      ∃ u : {i : κ // i ∈ K.inducedIndices (K.verts \ A)},
        v (fwd hpos start k) ∈ K'.edge u ∧
        v (fwd hpos start (k + 1)) ∈ K'.edge u := by
    intro k hk
    have hkM : k < M := by omega
    have hnot_k : v (fwd hpos start k) ∉ A := hnotmem_pos k hkM
    have hnot_k1 : v (fwd hpos start (k + 1)) ∉ A := hnotmem_pos (k + 1) hk
    let t : Fin len := fwd hpos start k
    have htnext : nxt hpos t = fwd hpos start (k + 1) := by
      have hadd : fwd hpos start (k + 1) = fwd hpos (fwd hpos start k) 1 := by
        rw [fwd_add hpos start k 1]
      rw [hadd, fwd_one hpos]
    obtain ⟨u, hu⟩ := hpair t
    have hvinK : v t ∈ K.verts := by
      rw [hverts]; exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
    have hvnextK : v (nxt hpos t) ∈ K.verts := by
      rw [hverts]; exact Finset.mem_image.mpr ⟨nxt hpos t, Finset.mem_univ _, rfl⟩
    have htW : v t ∈ K.verts \ A := Finset.mem_sdiff.mpr ⟨hvinK, hnot_k⟩
    have htnextW : v (nxt hpos t) ∈ K.verts \ A := by
      refine Finset.mem_sdiff.mpr ⟨hvnextK, ?_⟩
      rw [htnext]; exact hnot_k1
    have hne_nxt : nxt hpos t ≠ t := by
      intro h
      have hf1 : fwd hpos t 1 = t := by rw [fwd_one hpos t]; exact h
      have hf0 : fwd hpos t 0 = t := fwd_zero hpos t
      have := fwd_inj_of_lt hpos t (k := 1) (l := 0) (by omega) (by omega) (by rw [hf1, hf0])
      omega
    have hne_v : v t ≠ v (nxt hpos t) := fun h => hne_nxt (hv_inj h).symm
    have htrace_mem : v t ∈ K.trace (K.verts \ A) u := by
      refine Finset.mem_inter.mpr ⟨?_, htW⟩
      rw [hu]; simp
    have htrace_mem2 : v (nxt hpos t) ∈ K.trace (K.verts \ A) u := by
      refine Finset.mem_inter.mpr ⟨?_, htnextW⟩
      rw [hu]; simp
    have htrace_card : 2 ≤ (K.trace (K.verts \ A) u).card := by
      have hsub : ({v t, v (nxt hpos t)} : Finset V) ⊆ K.trace (K.verts \ A) u := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact htrace_mem
        · exact htrace_mem2
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair hne_v] at hle
    have huI : u ∈ K.inducedIndices (K.verts \ A) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        ⟨⟨v t, htrace_mem⟩, Or.inr htrace_card⟩⟩
    refine ⟨⟨u, huI⟩, ?_, ?_⟩
    · exact htrace_mem
    · rw [← htnext]; exact htrace_mem2
  have hwalk : ∀ (k d : ℕ), k + d < M →
      ∃ n, K'.WalkIn n (v (fwd hpos start k)) (v (fwd hpos start (k + d))) := by
    intro k d
    induction d with
    | zero =>
        intro _
        exact ⟨0, WalkIn.zero _⟩
    | succ d ih =>
        intro hkd
        obtain ⟨n, hn⟩ := ih (by omega : k + d < M)
        obtain ⟨u, h1, h2⟩ := hstep (k + d) (by omega)
        have hcast : k + (d + 1) = (k + d) + 1 := by omega
        have hwstep : K'.WalkIn 1 (v (fwd hpos start (k + d)))
            (v (fwd hpos start ((k + d) + 1))) :=
          WalkIn.succ ⟨u, h1, h2⟩ (WalkIn.zero _)
        exact ⟨n + 1, by
          have hcomb := hn.append hwstep
          rw [hcast]
          exact hcomb⟩
  intro x hx y hy
  have hxK : x ∈ K.verts := (Finset.mem_sdiff.mp hx).1
  have hyK : y ∈ K.verts := (Finset.mem_sdiff.mp hy).1
  have hxnotA : x ∉ A := (Finset.mem_sdiff.mp hx).2
  have hynotA : y ∉ A := (Finset.mem_sdiff.mp hy).2
  rw [hverts] at hxK hyK
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hxK
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hyK
  have ha_lt : fwdDist start a < M := hdistM a hxnotA
  have hb_lt : fwdDist start b < M := hdistM b hynotA
  have hfa : fwd hpos start (fwdDist start a) = a := fwdDist_spec hpos start a
  have hfb : fwd hpos start (fwdDist start b) = b := fwdDist_spec hpos start b
  by_cases hle : fwdDist start a ≤ fwdDist start b
  · obtain ⟨n, hn⟩ := hwalk (fwdDist start a) (fwdDist start b - fwdDist start a)
      (by omega)
    have hsum : fwdDist start a + (fwdDist start b - fwdDist start a) = fwdDist start b := by omega
    rw [hfa, hsum, hfb] at hn
    exact ⟨n, hn⟩
  · obtain ⟨n, hn⟩ := hwalk (fwdDist start b) (fwdDist start a - fwdDist start b)
      (by omega)
    have hsum : fwdDist start b + (fwdDist start a - fwdDist start b) = fwdDist start a := by omega
    rw [hfb, hsum, hfa] at hn
    exact ⟨n, hn.symm⟩


private lemma vertex_succ_eq_nxt {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {H : MultiHypergraph V ι} {x : V} {len : ℕ} (hlen : 0 < len)
    (pd : H.PathData x x len) (k : Fin len) :
    pd.vertex k.succ = pd.vertex (nxt hlen k).castSucc := by
  by_cases hlast : k.val + 1 < len
  · apply congrArg pd.vertex
    apply Fin.ext
    show (k.succ).val = ((nxt hlen k).castSucc).val
    simp [Fin.val_succ, nxt, Nat.mod_eq_of_lt hlast]
  · have hlast' : k.val + 1 = len := by have := k.isLt; omega
    have hsucc : k.succ = Fin.last len := Fin.ext (by simp [Fin.val_succ, hlast'])
    have hcast : (nxt hlen k).castSucc = (0 : Fin (len + 1)) := by
      apply Fin.ext
      show (nxt hlen k).val = 0
      simp [nxt, hlast', Nat.mod_self]
    rw [hsucc, hcast, pd.vertex_last, pd.vertex_zero]

private lemma exists_nonconsecutive_of_three_distinct_local {len : ℕ} (hlen : 4 ≤ len)
    {a b c : Fin len} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ u v : Fin len, u ≠ v ∧
      (u.val + 1) % len ≠ v.val ∧ (v.val + 1) % len ≠ u.val ∧
      ((u = a ∧ v = b) ∨ (u = a ∧ v = c) ∨ (u = b ∧ v = c)) := by
  by_cases h1 : (a.val + 1) % len ≠ b.val ∧ (b.val + 1) % len ≠ a.val
  · exact ⟨a, b, hab, h1.1, h1.2, Or.inl ⟨rfl, rfl⟩⟩
  by_cases h2 : (a.val + 1) % len ≠ c.val ∧ (c.val + 1) % len ≠ a.val
  · exact ⟨a, c, hac, h2.1, h2.2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  by_cases h3 : (b.val + 1) % len ≠ c.val ∧ (c.val + 1) % len ≠ b.val
  · exact ⟨b, c, hbc, h3.1, h3.2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  exfalso
  push Not at h1 h2 h3
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hacv : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have hbcv : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have hmod : ∀ n, n < len → (n + 1) % len = if n + 1 = len then 0 else n + 1 := by
    intro n hn
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod a.val ha, hmod b.val hb] at h1
  rw [hmod a.val ha, hmod c.val hc] at h2
  rw [hmod b.val hb, hmod c.val hc] at h3
  split_ifs at h1 h2 h3 <;> omega

private lemma nxt_ne {len : ℕ} (hlen : 0 < len) (hlen1 : 1 < len) (t : Fin len) :
    nxt hlen t ≠ t := by
  intro h
  have hf1 : fwd hlen t 1 = t := by rw [fwd_one hlen t]; exact h
  have hf0 : fwd hlen t 0 = t := fwd_zero hlen t
  have := fwd_inj_of_lt hlen t (k := 1) (l := 0) (by omega) (by omega)
    (by rw [hf1, hf0])
  omega

private lemma nonconsecutive_of_mod_ne {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {H : MultiHypergraph V ι} {x : V} {len : ℕ} (hlen : 4 ≤ len)
    (pd : H.PathData x x len) {u v : Fin len}
    (h1 : (u.val + 1) % len ≠ v.val) (h2 : (v.val + 1) % len ≠ u.val) :
    pd.NonconsecutiveVertices u v := by
  intro h
  rcases h with h | h | ⟨hu0, hvlast⟩ | ⟨hv0, hulast⟩
  · exact h1 (by rw [h, Nat.mod_eq_of_lt v.isLt])
  · exact h2 (by rw [h, Nat.mod_eq_of_lt u.isLt])
  · apply h2
    have hvlast' : v.val = len - 1 := hvlast
    have hmod : (v.val + 1) % len = 0 := by
      rw [hvlast', Nat.sub_add_cancel (by omega), Nat.mod_self]
    rw [hmod, hu0]
  · apply h1
    have hulast' : u.val = len - 1 := hulast
    have hmod : (u.val + 1) % len = 0 := by
      rw [hulast', Nat.sub_add_cancel (by omega), Nat.mod_self]
    rw [hmod, hv0]

private lemma twoSection_isChordal_of_isAlphaAcyclic {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V] [DecidableEq ι] {H : MultiHypergraph V ι}
    (hα : H.IsAlphaAcyclic) : H.twoSection.IsChordal := by
  classical
  by_contra hnotch
  unfold IsChordal at hnotch
  push Not at hnotch
  obtain ⟨x, len, pd, hlen, hnochord⟩ := hnotch
  have hlen4 : 4 ≤ len := by omega
  have hpos : 0 < len := by omega
  let v : Fin len → V := fun t => pd.vertex t.castSucc
  have hv_inj : Function.Injective v := by
    intro a b h
    rcases pd.vertex_distinct a.castSucc b.castSucc h with h' | h' | h'
    · have hv := congrArg Fin.val h'
      simp only [Fin.val_castSucc] at hv
      exact Fin.ext hv
    · have h1 := congrArg Fin.val h'.1
      have h2 := congrArg Fin.val h'.2
      simp only [Fin.val_castSucc, Fin.val_last] at h1 h2
      have := a.isLt; omega
    · have h1 := congrArg Fin.val h'.1
      have h2 := congrArg Fin.val h'.2
      simp only [Fin.val_castSucc, Fin.val_last] at h1 h2
      have := b.isLt; omega
  let V' : Finset V := cycleVertexFinset pd
  have hV'sub : V' ⊆ H.verts := by
    intro z hz
    change z ∈ cycleVertexFinset pd at hz
    rw [cycleVertexFinset] at hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨-, hkne⟩ := Finset.mem_filter.mp hk
    by_cases hkl : k = Fin.last len
    · subst hkl
      rw [pd.vertex_last, ← pd.vertex_zero]
      have h0 := (pd.mem_edge ⟨0, hpos⟩).1
      have h0' : (⟨0, hpos⟩ : Fin len).castSucc = (0 : Fin (len + 1)) := Fin.ext rfl
      rw [h0'] at h0
      have hmem := H.twoSection.edge_subset_verts (pd.edgeAt ⟨0, hpos⟩) h0
      simpa [MultiHypergraph.twoSection] using hmem
    · have hkval : k.val < len := by
        have hlt := k.isLt
        have hne : k.val ≠ len := fun h => hkne (Fin.ext h)
        omega
      let t : Fin len := ⟨k.val, hkval⟩
      have hkt : t.castSucc = k := Fin.ext rfl
      rw [← hkt]
      have hmem := H.twoSection.edge_subset_verts (pd.edgeAt t) (pd.mem_edge t).1
      simpa [MultiHypergraph.twoSection] using hmem
  have hV'img : V' = Finset.univ.image v := by
    ext z
    constructor
    · intro hz
      change z ∈ cycleVertexFinset pd at hz
      rw [cycleVertexFinset] at hz
      obtain ⟨k, hk, hkz⟩ := Finset.mem_image.mp hz
      obtain ⟨-, hkne⟩ := Finset.mem_filter.mp hk
      have hkval : k.val < len := by
        have hlt := k.isLt
        have hne : k.val ≠ len := fun h => hkne (Fin.ext h)
        omega
      refine Finset.mem_image.mpr ⟨⟨k.val, hkval⟩, Finset.mem_univ _, ?_⟩
      have hcast : (⟨k.val, hkval⟩ : Fin len).castSucc = k := Fin.ext rfl
      simp only [v, hcast, hkz]
    · intro hz
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
      change v t ∈ cycleVertexFinset pd
      rw [cycleVertexFinset]
      refine Finset.mem_image.mpr ⟨t.castSucc, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at hv
      have := t.isLt; omega
  have hV'card : V'.card = len := by
    rw [hV'img, Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
  have hposOfMem : ∀ z ∈ V', ∃ t : Fin len, v t = z := by
    intro z hz
    rw [hV'img] at hz
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨t, rfl⟩
  have hvaH : ∀ t : Fin len, v t ∈ H.verts := fun t =>
    hV'sub (by rw [hV'img]; exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
  have hnochordH : ∀ a b : Fin len, a ≠ b → pd.NonconsecutiveVertices a b →
      ¬ ∃ i, v a ∈ H.edge i ∧ v b ∈ H.edge i := by
    intro a b hab hnc hadj
    apply hnochord a b hab hnc
    have hne : v a ≠ v b := fun h => hab (hv_inj h)
    exact (twoSection_adjacent_iff (hvaH a) (hvaH b) hne).mpr hadj
  have htrace_le_two : ∀ i : ι, (H.edge i ∩ V').card ≤ 2 := by
    intro i
    by_contra hgt
    have h2 : 2 < (H.edge i ∩ V').card := by omega
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h2
    have haE : a ∈ H.edge i := (Finset.mem_inter.mp ha).1
    have haV : a ∈ V' := (Finset.mem_inter.mp ha).2
    have hbE : b ∈ H.edge i := (Finset.mem_inter.mp hb).1
    have hbV : b ∈ V' := (Finset.mem_inter.mp hb).2
    have hcE : c ∈ H.edge i := (Finset.mem_inter.mp hc).1
    have hcV : c ∈ V' := (Finset.mem_inter.mp hc).2
    obtain ⟨ia, hia⟩ := hposOfMem a haV
    obtain ⟨ib, hib⟩ := hposOfMem b hbV
    obtain ⟨ic, hic⟩ := hposOfMem c hcV
    have hiab : ia ≠ ib := fun h => hab (by rw [← hia, ← hib, h])
    have hiac : ia ≠ ic := fun h => hac (by rw [← hia, ← hic, h])
    have hibc : ib ≠ ic := fun h => hbc (by rw [← hib, ← hic, h])
    obtain ⟨u, w, huw, hu, hw, hcases⟩ :=
      exists_nonconsecutive_of_three_distinct_local hlen4 hiab hiac hibc
    have hnc : pd.NonconsecutiveVertices u w :=
      nonconsecutive_of_mod_ne hlen4 pd hu hw
    have huE : v u ∈ H.edge i := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hia]; exact haE
      · rw [hia]; exact haE
      · rw [hib]; exact hbE
    have hwE : v w ∈ H.edge i := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hib]; exact hbE
      · rw [hic]; exact hcE
      · rw [hic]; exact hcE
    exact hnochordH u w huw hnc ⟨i, huE, hwE⟩
  have hpairK : ∀ t : Fin len, ∃ u : {s : Finset V // s ∈ H.maximalInducedTraces V'},
      (H.reducedInduced V' hV'sub).edge u =
        {v t, v (nxt hpos t)} := by
    intro t
    let q := pd.edgeAt t
    have hq := q.property
    rw [Finset.mem_filter] at hq
    obtain ⟨hqPower, hqcard, i, hqi⟩ := hq
    have hvt : v t ∈ q.val := (pd.mem_edge t).1
    have hvs : v (nxt hpos t) ∈ q.val := by
      have := (pd.mem_edge t).2
      rwa [vertex_succ_eq_nxt hpos pd t] at this
    have hvt_ne : v t ≠ v (nxt hpos t) :=
      fun h => nxt_ne hpos (by omega) t (hv_inj h).symm
    have hqeq : q.val = {v t, v (nxt hpos t)} := by
      have hsub : ({v t, v (nxt hpos t)} : Finset V) ⊆ q.val := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hvt
        · exact hvs
      symm
      exact Finset.eq_of_subset_of_card_le hsub (by
        rw [hqcard, Finset.card_pair hvt_ne])
    have hqV : q.val ⊆ V' := by
      rw [hqeq]
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · rw [hV'img]; exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
      · rw [hV'img]; exact Finset.mem_image.mpr ⟨nxt hpos t, Finset.mem_univ _, rfl⟩
    have htrace : H.trace V' i = {v t, v (nxt hpos t)} := by
      have hsub : ({v t, v (nxt hpos t)} : Finset V) ⊆ H.trace V' i := by
        rw [← hqeq]
        intro z hz
        exact Finset.mem_inter.mpr ⟨hqi hz, hqV hz⟩
      have hcardle := htrace_le_two i
      have hcard2 : ({v t, v (nxt hpos t)} : Finset V).card = 2 :=
        Finset.card_pair hvt_ne
      have htracecard_le : (H.trace V' i).card ≤ 2 := hcardle
      have hsub2 : H.trace V' i ⊆ {v t, v (nxt hpos t)} := by
        have hle := Finset.card_le_card hsub
        have hge : (H.trace V' i).card = 2 := by omega
        intro z hz
        by_contra hznot
        have he : ({v t, v (nxt hpos t)} : Finset V) ⊆ (H.trace V' i).erase z := by
          intro w hw
          refine Finset.mem_erase.mpr ⟨fun hwz => hznot (hwz ▸ hw), hsub hw⟩
        have hcardle2 := Finset.card_le_card he
        rw [Finset.card_erase_of_mem hz, hge, hcard2] at hcardle2
        omega
      exact Finset.Subset.antisymm hsub2 hsub
    have hiI : i ∈ H.inducedIndices V' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, Or.inr ?_⟩
      · rw [htrace]
        exact ⟨v t, by simp⟩
      · rw [htrace, Finset.card_pair hvt_ne]
    have htraceT : H.trace V' i ∈ H.inducedTraceSet V' :=
      mem_inducedTraceSet_iff.mpr ⟨i, hiI, rfl⟩
    have hmax : H.trace V' i ∈ H.maximalInducedTraces V' := by
      rw [mem_maximalInducedTraces_iff]
      refine ⟨htraceT, ?_⟩
      intro s' hs' hsub
      obtain ⟨j, -, hj⟩ := mem_inducedTraceSet_iff.mp hs'
      have hscardle : s'.card ≤ 2 := by
        have hle := htrace_le_two j
        have hle' : (H.trace V' j).card ≤ 2 := by
          simpa [MultiHypergraph.trace] using hle
        rwa [hj] at hle' 
      have htracecard : (H.trace V' i).card = 2 := by
        rw [htrace, Finset.card_pair hvt_ne]
      have hs'card : 2 ≤ s'.card := by
        have := Finset.card_le_card hsub
        omega
      have hs'eq : s'.card = 2 := by omega
      have hTwo : H.trace V' i ⊆ s' := hsub
      exact (Finset.eq_of_subset_of_card_le hTwo (by omega)).symm
    refine ⟨⟨H.trace V' i, hmax⟩, ?_⟩
    show H.trace V' i = {v t, v (nxt hpos t)}
    exact htrace
  have hKedge_consecutive : ∀ u : {s : Finset V // s ∈ H.maximalInducedTraces V'},
      ∃ t : Fin len, (H.reducedInduced V' hV'sub).edge u =
        {v t, v (nxt hpos t)} := by
    intro u
    have huT : u.val ∈ H.inducedTraceSet V' :=
      maximalInducedTraces_subset_inducedTraceSet u.property
    obtain ⟨i, -, htracei⟩ := mem_inducedTraceSet_iff.mp huT
    have hcardle : u.val.card ≤ 2 := by
      have hle := htrace_le_two i
      have hle' : (H.trace V' i).card ≤ 2 := by
        simpa [MultiHypergraph.trace] using hle
      rwa [htracei] at hle' 
    have hne_nonempty : u.val.Nonempty := maximalInducedTraces_nonempty u.property
    have hcard_eq2 : u.val.card = 2 := by
      have hposcard : 0 < u.val.card := Finset.card_pos.mpr hne_nonempty
      by_contra hne2
      have hcard1 : u.val.card = 1 := by omega
      obtain ⟨z, hz⟩ := hne_nonempty
      have hzV : z ∈ V' := by
        have hzT : z ∈ H.trace V' i := by rw [htracei]; exact hz
        exact (Finset.mem_inter.mp hzT).2
      obtain ⟨t, ht⟩ := hposOfMem z hzV
      obtain ⟨ut, hut⟩ := hpairK t
      have hpairT : (H.reducedInduced V' hV'sub).edge ut ∈ H.inducedTraceSet V' :=
        maximalInducedTraces_subset_inducedTraceSet ut.property
      have hsub_uz : u.val ⊆ ({z} : Finset V) := by
        intro w hw
        rw [Finset.mem_singleton]
        by_contra hwz
        have hsub2 : ({z, w} : Finset V) ⊆ u.val := by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hz
          · exact hw
        have hle := Finset.card_le_card hsub2
        rw [Finset.card_pair (Ne.symm hwz), hcard1] at hle
        omega
      have hsub_single : u.val = {z} :=
        Finset.Subset.antisymm hsub_uz (Finset.singleton_subset_iff.mpr hz)
      have hsub_ut : u.val ⊆ (H.reducedInduced V' hV'sub).edge ut := by
        intro w hw
        have hwz : w ∈ ({z} : Finset V) := by rwa [← hsub_single]
        rw [Finset.mem_singleton] at hwz
        rw [hwz, hut]
        simp [ht]
      have hmaxu := ((mem_maximalInducedTraces_iff.mp u.property)).2
      have heq := hmaxu _ hpairT hsub_ut
      have hpaircard : ((H.reducedInduced V' hV'sub).edge ut).card = 2 := by
        rw [hut, Finset.card_pair]
        intro h
        exact nxt_ne hpos (by omega) t (hv_inj h).symm
      have hc := congrArg Finset.card heq
      rw [hpaircard, hcard1] at hc
      omega
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard_eq2
    have haU : a ∈ u.val := by rw [hset]; simp
    have hbU : b ∈ u.val := by rw [hset]; simp
    have haV : a ∈ V' := by
      have hm := (Finset.mem_inter.mp (by rw [htracei]; exact haU : a ∈ H.trace V' i)).2
      exact hm
    have hbV : b ∈ V' := by
      have hm := (Finset.mem_inter.mp (by rw [htracei]; exact hbU : b ∈ H.trace V' i)).2
      exact hm
    have haE : a ∈ H.edge i := by
      have hm := (Finset.mem_inter.mp (by rw [htracei]; exact haU : a ∈ H.trace V' i)).1
      exact hm
    have hbE : b ∈ H.edge i := by
      have hm := (Finset.mem_inter.mp (by rw [htracei]; exact hbU : b ∈ H.trace V' i)).1
      exact hm
    obtain ⟨ia, hia⟩ := hposOfMem a haV
    obtain ⟨ib, hib⟩ := hposOfMem b hbV
    have hiab : ia ≠ ib := by
      intro h
      apply hab
      rw [← hia, ← hib, h]
    have hnc_not : ¬ pd.NonconsecutiveVertices ia ib := by
      intro hnc
      apply hnochordH ia ib hiab hnc
      exact ⟨i, by rw [hia]; exact haE, by rw [hib]; exact hbE⟩
    unfold PathData.NonconsecutiveVertices at hnc_not
    push Not at hnc_not
    have huval : u.val = {v ia, v ib} := by
      rw [hset, ← hia, ← hib]
    rcases hnc_not with h1 | h2 | ⟨h0a, hbl⟩ | ⟨h0b, hal⟩
    · refine ⟨ia, ?_⟩
      have hnxt : nxt hpos ia = ib := by
        apply Fin.ext
        show (ia.val + 1) % len = ib.val
        rw [h1, Nat.mod_eq_of_lt ib.isLt]
      show u.val = {v ia, v (nxt hpos ia)}
      rw [huval, hnxt]
    · refine ⟨ib, ?_⟩
      have hnxt : nxt hpos ib = ia := by
        apply Fin.ext
        show (ib.val + 1) % len = ia.val
        rw [h2, Nat.mod_eq_of_lt ia.isLt]
      show u.val = {v ib, v (nxt hpos ib)}
      rw [huval, hnxt, Finset.pair_comm]
    · refine ⟨ib, ?_⟩
      have hnxt : nxt hpos ib = ia := by
        apply Fin.ext
        show (ib.val + 1) % len = ia.val
        rw [hbl, h0a]
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      show u.val = {v ib, v (nxt hpos ib)}
      rw [huval, hnxt, Finset.pair_comm]
    · refine ⟨ia, ?_⟩
      have hnxt : nxt hpos ia = ib := by
        apply Fin.ext
        show (ia.val + 1) % len = ib.val
        rw [hal, h0b]
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      show u.val = {v ia, v (nxt hpos ia)}
      rw [huval, hnxt]
  let K := H.reducedInduced V' hV'sub
  have hconnZero := cycle_induced_connected_of_subset_adjacent_pair hlen4 v hv_inj
    (K := K) hV'img hpairK (A := ∅) ⟨⟨0, hpos⟩, by simp⟩
  have hconnK : K.IsConnected := by
    intro a ha b hb
    have ha' : a ∈ (K.induced (K.verts \ ∅) Finset.sdiff_subset).verts := by
      change a ∈ K.verts \ ∅
      exact Finset.mem_sdiff.mpr ⟨ha, by simp⟩
    have hb' : b ∈ (K.induced (K.verts \ ∅) Finset.sdiff_subset).verts := by
      change b ∈ K.verts \ ∅
      exact Finset.mem_sdiff.mpr ⟨hb, by simp⟩
    obtain ⟨n, hw⟩ := hconnZero a ha' b hb'
    have hmap : ∀ {m : ℕ} {p q : V},
        (K.induced (K.verts \ ∅) Finset.sdiff_subset).WalkIn m p q → K.WalkIn m p q := by
      intro m p q hw
      induction hw with
      | zero z => exact WalkIn.zero z
      | succ hstep hrest ih =>
          obtain ⟨e, hpe, hqe⟩ := hstep
          exact WalkIn.succ ⟨e.val, (Finset.mem_inter.mp hpe).1, (Finset.mem_inter.mp hqe).1⟩ ih
    exact ⟨n, hmap hw⟩
  have hI : Nonempty {s : Finset V // s ∈ H.maximalInducedTraces V'} := by
    obtain ⟨u, -⟩ := hpairK ⟨0, hpos⟩
    exact ⟨u⟩
  obtain ⟨A, hA⟩ := hα.2 V' hV'sub hconnK hI
  obtain ⟨hAsub, ⟨e1, e2, hAeq⟩, hcase⟩ := hA
  have hAform : ∃ p : Fin len, A ⊆ {v p, v (nxt hpos p)} := by
    obtain ⟨p, hp⟩ := hKedge_consecutive e1
    refine ⟨p, ?_⟩
    intro z hz
    rw [hAeq] at hz
    have hzE1 : z ∈ K.edge e1 := (Finset.mem_inter.mp hz).1
    rwa [hp] at hzE1
  have hconnA := cycle_induced_connected_of_subset_adjacent_pair hlen4 v hv_inj
    (K := K) hV'img hpairK hAform
  have hA_le_two : A.card ≤ 2 := by
    obtain ⟨p, hp⟩ := hAform
    have hle := Finset.card_le_card hp
    have hpaircard : ({v p, v (nxt hpos p)} : Finset V).card = 2 := by
      rw [Finset.card_pair]
      intro h
      exact nxt_ne hpos (by omega) p (hv_inj h).symm
    omega
  have hKcard : K.verts.card = len := hV'card
  have hWne : (K.verts \ A).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsub : K.verts ⊆ A := by
      intro z hz
      by_contra hzA
      have hzW : z ∈ K.verts \ A := Finset.mem_sdiff.mpr ⟨hz, hzA⟩
      rw [hne] at hzW
      exact Finset.notMem_empty z hzW
    have hcle := Finset.card_le_card hsub
    omega
  have hKnonempty : K.verts.Nonempty := Finset.card_pos.mp (by omega)
  have hcompK : K.components.card = 1 :=
    components_card_eq_one_of_isConnected_basic hconnK hKnonempty
  have hWne' : (K.induced (K.verts \ A) Finset.sdiff_subset).verts.Nonempty := by
    change (K.verts \ A).Nonempty
    exact hWne
  have hcompA : (K.induced (K.verts \ A) Finset.sdiff_subset).components.card = 1 :=
    components_card_eq_one_of_isConnected_basic hconnA hWne' 
  rcases hcase with hempty | hlt
  · exact hWne.ne_empty hempty
  · rw [hcompK, hcompA] at hlt
    exact lt_irrefl 1 hlt



private lemma isAlphaAcyclic_of_verts_empty {V : Type u} {ι : Type v} [Fintype ι]
    [DecidableEq V] {H : MultiHypergraph V ι} (hsimple : H.IsSimpleHypergraph)
    (hverts : H.verts = ∅) : H.IsAlphaAcyclic := by
  refine ⟨hsimple, ?_⟩
  intro V' hV' _ hI
  obtain ⟨s, hs⟩ := hI
  have hV'empty : V' = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    have hzH : z ∈ H.verts := hV' hz
    rw [hverts] at hzH
    exact Finset.notMem_empty z hzH
  have hIempty : H.inducedIndices V' = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have hprop := (Finset.mem_filter.mp hi).2
    obtain ⟨z, hz⟩ := hprop.1
    have hzV : z ∈ V' := (Finset.mem_inter.mp hz).2
    rw [hV'empty] at hzV
    exact Finset.notMem_empty z hzV
  have hTempty : H.inducedTraceSet V' = ∅ := by
    simp [inducedTraceSet, hIempty]
  have hs' : s ∈ (∅ : Finset (Finset V)) := by
    simp [maximalInducedTraces, hTempty] at hs
  exact False.elim (Finset.notMem_empty s hs')

private lemma nonempty_index_of_verts_nonempty_of_without_isolated
    {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    {H : MultiHypergraph V ι} (hv : H.verts.Nonempty)
    (hiso : H.IsWithoutIsolatedVertex) : Nonempty ι := by
  obtain ⟨x, hx⟩ := hv
  have hxU : x ∈ H.edgeUnion := by rw [hiso]; exact hx
  obtain ⟨i, -, -⟩ := Finset.mem_biUnion.mp hxU
  exact ⟨i⟩

/-- Theorem 4.12 (§4.5.1, p. 72), properties (a)⇔(b): `α`-acyclicity
(articulation sense, with the book-faithful canonical reduced induced
subhypergraphs) is equivalent to being a dual subtree hypergraph, under the
standing assumptions (simple, connected, no isolated vertex, nonempty edges,
nonempty vertices). -/
@[bretto "B4.12-thm-ab" (page := 72) (status := proved) (fidelity := strengthenedHyp)
  (note := "verts.Nonempty hypothesis added by audit; a-acyclicity uses canonical reduced induced subhypergraphs")]
theorem isAlphaAcyclic_iff_isDualSubtreeHypergraph {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V] [DecidableEq ι] (H : MultiHypergraph V ι)
    (hsimple : H.IsSimpleHypergraph) (hconn : H.IsConnected)
    (hiso : H.IsWithoutIsolatedVertex) (hne : ∀ i, (H.edge i).Nonempty)
    (hv : H.verts.Nonempty) :
    H.IsAlphaAcyclic ↔ H.IsDualSubtreeHypergraph := by
  have : Nonempty ι := nonempty_index_of_verts_nonempty_of_without_isolated hv hiso
  constructor
  · intro hα
    have hconf := isConformal_of_isAlphaAcyclic hα hv hiso
    have hch : H.twoSection.IsChordal := twoSection_isChordal_of_isAlphaAcyclic (H := H) hα
    exact (isDualSubtreeHypergraph_iff_isConformal_and_isChordal_twoSection
      (H := H) hv hiso).mpr ⟨hconf, hch⟩
  · intro hdual
    exact isAlphaAcyclic_of_isDualSubtreeHypergraph H hsimple hconn hiso hne hv hdual

/-- Theorem 4.12 (§4.5.1, p. 72), properties (a)⇔(d), in the corrected
Beeri–Fagin–Maier–Yannakakis form: `α`-acyclicity is equivalent to being
conformal with a chordal 2-section. The `verts.Nonempty` hypothesis is
required: the empty-vertex edgeless hypergraph is `α`-acyclic vacuously, but
is not conformal (its unique maximal 2-section clique `∅` is not an edge).
As printed, (d) only quantifies over cycles of length `> 3` and does not
characterise `α`-acyclicity (`K₃` is chordal in the printed sense, yet not
`α`-acyclic, `docs/ERRATA.md` E10). -/
@[bretto "B4.12-thm-ad" (page := 72) (status := proved) (fidelity := corrected)
  (note := "printed (d) (>3) and earlier >=3 fix both false (ERRATA E10); true BFM-Y form is conformal + chordal 2-section; verts.Nonempty added because empty-vertex edgeless hypergraph is a-acyclic but not conformal")]
theorem isAlphaAcyclic_iff_isConformal_and_isChordal_twoSection {V : Type u}
    {ι : Type v} [Fintype ι] [DecidableEq V] [DecidableEq ι]
    (H : MultiHypergraph V ι)
    (hsimple : H.IsSimpleHypergraph) (hconn : H.IsConnected)
    (hiso : H.IsWithoutIsolatedVertex) (hne : ∀ i, (H.edge i).Nonempty)
    (hv : H.verts.Nonempty) :
    H.IsAlphaAcyclic ↔ H.IsConformal ∧ H.twoSection.IsChordal := by
  have : Nonempty ι := nonempty_index_of_verts_nonempty_of_without_isolated hv hiso
  exact (isAlphaAcyclic_iff_isDualSubtreeHypergraph H hsimple hconn hiso hne hv).trans
    (isDualSubtreeHypergraph_iff_isConformal_and_isChordal_twoSection (H := H) hv hiso)

/-- Theorem 4.12 (§4.5.1, p. 72), properties (a)⇔(e): `α`-acyclicity is
equivalent to Graham reducibility. The statement needs no `verts.Nonempty`
hypothesis: on the empty vertex set all edges are empty, so both sides hold
(`GrahamReducible.done` and the vacuous induced-subhypergraph clause). -/
@[bretto "B4.12-thm-ae" (page := 72) (status := proved) (fidelity := faithful)
  (note := "a-acyclicity uses canonical reduced induced subhypergraphs; via join tree <-> Graham reduction")]
theorem isAlphaAcyclic_iff_grahamReducible {V : Type u} {ι : Type v}
    [Fintype ι] [DecidableEq V] [DecidableEq ι] (H : MultiHypergraph V ι)
    (hsimple : H.IsSimpleHypergraph) (hconn : H.IsConnected)
    (hiso : H.IsWithoutIsolatedVertex) (hne : ∀ i, (H.edge i).Nonempty) :
    H.IsAlphaAcyclic ↔ GrahamReducible H := by
  constructor
  · intro hα
    by_cases hv : H.verts.Nonempty
    · have hconf := isConformal_of_isAlphaAcyclic hα hv hiso
      have hch : H.twoSection.IsChordal := twoSection_isChordal_of_isAlphaAcyclic (H := H) hα
      have : Nonempty ι := nonempty_index_of_verts_nonempty_of_without_isolated hv hiso
      have hdual : H.IsDualSubtreeHypergraph :=
        (isDualSubtreeHypergraph_iff_isConformal_and_isChordal_twoSection
          (H := H) hv hiso).mpr ⟨hconf, hch⟩
      exact grahamReducible_of_isDualSubtreeHypergraph hdual
    · have hverts : H.verts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hv
      apply GrahamReducible.done
      intro i
      have hsub := H.edge_subset_verts i
      rw [hverts] at hsub
      exact Finset.subset_empty.mp hsub
  · intro hred
    by_cases hv : H.verts.Nonempty
    · obtain ⟨hconfOrEmpty, hch⟩ :=
        grahamReducible_conformal_or_empty_and_chordal hiso hred
      have hconf : H.IsConformal := by
        rcases hconfOrEmpty with h0 | hcf
        · exact absurd h0 hv.ne_empty
        · exact hcf
      have : Nonempty ι := nonempty_index_of_verts_nonempty_of_without_isolated hv hiso
      have hdual : H.IsDualSubtreeHypergraph :=
        (isDualSubtreeHypergraph_iff_isConformal_and_isChordal_twoSection
          (H := H) hv hiso).mpr ⟨hconf, hch⟩
      exact isAlphaAcyclic_of_isDualSubtreeHypergraph H hsimple hconn hiso hne hv hdual
    · have hverts : H.verts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hv
      exact isAlphaAcyclic_of_verts_empty hsimple hverts

/-- Proposition 4.11, construction: a join tree on the hyperedge indices yields
a hypertree decomposition whose nodes are the hyperedges, with singleton bags
and singleton covers. The node type is the support of `H` (a subtype of
`Finset V`, hence in the vertex universe). -/
private theorem exists_singleton_hypertreeDecomposition_of_hasJoinTree
    {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V] [DecidableEq ι]
    {H : MultiHypergraph V ι} (hsimple : H.IsSimpleHypergraph)
    (hjoin : H.HasJoinTree) :
    ∃ d : HypertreeDecomposition H,
      ∀ t, ∃ e : ι, d.cover t = {e} ∧ d.decomp.bag t = H.edge e := by
  classical
  obtain ⟨Γ, hΓtree, hΓconn⟩ := hjoin
  have hinj : Function.Injective H.edge := hsimple.hasNoRepeatedHyperedge
  let node := ↥H.support
  let e : node ≃ ι :=
    { toFun := fun s => Classical.choose (Finset.mem_image.mp s.property)
      invFun := fun i =>
        ⟨H.edge i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      left_inv := by
        intro s
        apply Subtype.ext
        exact (Classical.choose_spec (Finset.mem_image.mp s.property)).2
      right_inv := by
        intro i
        apply hinj
        exact (Classical.choose_spec (Finset.mem_image.mp
          (show H.edge i ∈ H.support from
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))).2 }
  let tree : SimpleGraph node := Γ.comap e
  have htree : tree.IsTree := by
    let hiso : tree ≃g Γ := ⟨e, by intro a b; rfl⟩
    exact hiso.isTree_iff.mpr hΓtree
  obtain ⟨i0⟩ := hΓtree.connected.nonempty
  let d0 : TreeDecomposition H :=
    { node := node
      tree := tree
      isTree := htree
      root := e.symm i0
      bag := fun s => H.edge (e s)
      covers := by
        intro i
        refine ⟨e.symm i, ?_⟩
        show H.edge i ⊆ H.edge (e (e.symm i))
        rw [e.apply_symm_apply]
      connected := by
        intro x hx
        obtain ⟨hstarne, hstarconn⟩ := hΓconn ⟨x, hx⟩
        obtain ⟨ix, hix⟩ := hstarne
        refine ⟨e.symm ix, ?_, ?_⟩
        · show x ∈ H.edge (e (e.symm ix))
          rw [e.apply_symm_apply]
          exact (Finset.mem_filter.mp hix).2
        · intro u v hu hv
          have hsu : e u ∈ H.star x :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hu' : x ∈ H.edge (e u) := hu
              exact hu'⟩
          have hsv : e v ∈ H.star x :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hv' : x ∈ H.edge (e v) := hv
              exact hv'⟩
          obtain ⟨p, hp⟩ := hstarconn (e u) hsu (e v) hsv
          let hhom : Γ →g tree :=
            { toFun := fun i => e.symm i
              map_rel' := by
                intro a b hab
                show Γ.Adj (e (e.symm a)) (e (e.symm b))
                rwa [e.apply_symm_apply, e.apply_symm_apply] }
          let p' : tree.Walk u v := (p.map hhom).copy
            (by show e.symm (e u) = u; exact e.symm_apply_apply u)
            (by show e.symm (e v) = v; exact e.symm_apply_apply v)
          refine ⟨p', ?_⟩
          intro w hw
          rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hw
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
          have hzstar := hp z hz
          have hzedge : x ∈ H.edge z := (Finset.mem_filter.mp hzstar).2
          show x ∈ H.edge (e (e.symm z))
          rwa [e.apply_symm_apply] }
  let d : HypertreeDecomposition H :=
    { decomp := d0
      cover := fun s => {e s}
      bag_subset := by
        intro s x hx
        have hx' : x ∈ ({e s} : Finset ι).biUnion H.edge := by
          simp only [Finset.mem_biUnion, Finset.mem_singleton]
          exact ⟨e s, rfl, hx⟩
        exact hx'
      subtree_subset := by
        intro s x hx
        have hx1 := (Finset.mem_inter.mp hx).1
        simpa using hx1 }
  refine ⟨d, ?_⟩
  intro s
  exact ⟨e s, rfl, rfl⟩

/-- A hypertree decomposition whose covers have cardinality at most one has
clique bags (each bag lies in a single hyperedge), hence gives conformality and
a chordal 2-section by the Helly property of subtrees and `no_cycle_of_subtrees`. -/
private theorem isConformal_and_isChordal_twoSection_of_hypertreeDecomposition
    {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V] [DecidableEq ι]
    {H : MultiHypergraph V ι} (hv : H.verts.Nonempty)
    (hiso : H.IsWithoutIsolatedVertex)
    (d : HypertreeDecomposition H)
    (hd : ∀ t, (d.cover t).card ≤ 1) :
    H.IsConformal ∧ H.twoSection.IsChordal := by
  classical
  have : Nonempty ι := nonempty_index_of_verts_nonempty_of_without_isolated hv hiso
  let : Fintype d.decomp.node := d.decomp.nodeFintype
  have hbag_edge : ∀ t : d.decomp.node, ∃ i : ι, d.decomp.bag t ⊆ H.edge i := by
    intro t
    by_cases hne : (d.cover t).Nonempty
    · obtain ⟨i, hi⟩ := hne
      have hcover : d.cover t = {i} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        exact ⟨hi, fun j hj => (Finset.card_le_one.mp (hd t)) j hj i hi⟩
      refine ⟨i, ?_⟩
      have h := d.bag_subset t
      rw [hcover] at h
      simpa using h
    · have hempty : d.cover t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      obtain ⟨i0⟩ := ‹Nonempty ι›
      refine ⟨i0, ?_⟩
      have h := d.bag_subset t
      rw [hempty] at h
      have h' : d.decomp.bag t ⊆ (∅ : Finset V) := by simpa using h
      have hb : d.decomp.bag t = ∅ := Finset.subset_empty.mp h'
      rw [hb]
      exact Finset.empty_subset _
  have hconf : H.IsConformal := by
    intro C hCmax
    have hCsub : C ⊆ H.verts := hCmax.1.1
    have hCne : C.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      obtain ⟨z, hz⟩ := hv
      have hsingle : H.IsTwoSectionClique {z} := by
        refine ⟨?_, ?_⟩
        · intro w hw
          rw [Finset.mem_singleton] at hw
          subst hw
          exact hz
        · intro x hx y hy hxy
          rw [Finset.mem_singleton] at hx hy
          exact absurd (hx.trans hy.symm) hxy
      have hsub : ({z} : Finset V) ⊆ C :=
        hCmax.2 {z} hsingle (by rw [hne]; exact Finset.empty_subset _)
      have hzC : z ∈ C := hsub (Finset.mem_singleton_self z)
      rw [hne] at hzC
      exact Finset.notMem_empty z hzC
    let eSub : ↥(Finset.univ : Finset d.decomp.node) ≃ d.decomp.node :=
      Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
    let K : MultiHypergraph d.decomp.node ↥C :=
      { verts := Finset.univ
        edge := fun x => Finset.univ.filter fun t : d.decomp.node =>
          x.val ∈ d.decomp.bag t
        edge_subset_verts := fun _ => Finset.subset_univ _ }
    have hKsub : K.IsSubtreeHypergraph := by
      let tree' : SimpleGraph ↥(Finset.univ : Finset d.decomp.node) :=
        d.decomp.tree.comap eSub
      have htree' : tree'.IsTree := by
        let hiso : tree' ≃g d.decomp.tree := ⟨eSub, by intro a b; simp [tree']⟩
        exact hiso.isTree_iff.mpr d.decomp.isTree
      refine ⟨tree', htree', ?_⟩
      intro x
      constructor
      · obtain ⟨t, ht, -⟩ := d.decomp.connected x.val (hCsub x.property)
        exact ⟨t, by simp [K, ht]⟩
      · intro u v hu hv
        have hxu : x.val ∈ d.decomp.bag u.val := (Finset.mem_filter.mp hu).2
        have hxv : x.val ∈ d.decomp.bag v.val := (Finset.mem_filter.mp hv).2
        obtain ⟨t0, -, hconn_t⟩ := d.decomp.connected x.val (hCsub x.property)
        obtain ⟨W, hW⟩ := hconn_t u.val v.val hxu hxv
        let hhom : d.decomp.tree →g tree' :=
          { toFun := fun t => ⟨t, Finset.mem_univ t⟩
            map_rel' := by intro a b hab; simpa [tree', eSub] using hab }
        let W' : tree'.Walk u v := (W.map hhom).copy
          (by apply Subtype.ext; rfl) (by apply Subtype.ext; rfl)
        refine ⟨W', ?_⟩
        intro w hw
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hw
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
        have hxz : x.val ∈ d.decomp.bag z := hW z hz
        simpa [K, hhom] using hxz
    have hKhelly : K.IsHelly :=
      hKsub.isHelly ⟨d.decomp.root, Finset.mem_univ _⟩
    have hKint : K.IsIntersectingFamily Finset.univ := by
      intro x hx y hy
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨t, ht, -⟩ := d.decomp.connected x.val (hCsub x.property)
        exact ⟨t, Finset.mem_inter.mpr ⟨by simp [K, ht], by simp [K, ht]⟩⟩
      · have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
        obtain ⟨i, hxi, hyi⟩ :=
          hCmax.1.2 x.val x.property y.val y.property hne
        obtain ⟨t, ht⟩ := d.decomp.covers i
        exact ⟨t, Finset.mem_inter.mpr
          ⟨by simp [K, ht hxi], by simp [K, ht hyi]⟩⟩
    obtain ⟨w, hw⟩ := hKhelly Finset.univ hKint
    obtain ⟨-, hwall⟩ := Finset.mem_filter.mp hw
    have hCbag : C ⊆ d.decomp.bag w := by
      intro z hz
      let zx : ↥C := ⟨z, hz⟩
      have hmem := hwall ⟨zx, Finset.mem_univ zx⟩
      exact (Finset.mem_filter.mp hmem).2
    obtain ⟨i, hbag⟩ := hbag_edge w
    have hCsubE : C ⊆ H.edge i := hCbag.trans hbag
    have hEclique : H.IsTwoSectionClique (H.edge i) := by
      refine ⟨H.edge_subset_verts i, ?_⟩
      intro a ha b hb _
      exact ⟨i, ha, hb⟩
    have hEsubC : H.edge i ⊆ C := hCmax.2 (H.edge i) hEclique hCsubE
    exact ⟨i, Finset.Subset.antisymm hEsubC hCsubE⟩
  have hch : H.twoSection.IsChordal := by
    intro x len pd hlen
    have hlen4 : 4 ≤ len := by omega
    have hpos : 0 < len := by omega
    let v : Fin len → V := fun k => pd.vertex k.castSucc
    have hvH : ∀ k, v k ∈ H.verts := fun k =>
      H.twoSection.edge_subset_verts (pd.edgeAt k) (pd.mem_edge k).1
    have hv_inj : Function.Injective v := by
      intro a b hab
      by_contra hne
      exact (PathData.vertex_castSucc_ne pd hne) hab
    let S : Fin len → Finset d.decomp.node := fun k =>
      Finset.univ.filter fun t => v k ∈ d.decomp.bag t
    have hSne : ∀ k, (S k).Nonempty := by
      intro k
      obtain ⟨t, ht, -⟩ := d.decomp.connected (v k) (hvH k)
      exact ⟨t, by simp [S, ht]⟩
    have hSpath : ∀ k, ∀ u ∈ S k, ∀ w ∈ S k,
        ∃ q : d.decomp.tree.Walk u w, ∀ z ∈ q.support, z ∈ S k := by
      intro k u hu w hw
      obtain ⟨t0, -, hconn_t⟩ := d.decomp.connected (v k) (hvH k)
      obtain ⟨q, hq⟩ := hconn_t u w
        (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2
      exact ⟨q, fun z hz => by simp [S, hq z hz]⟩
    have hconnE : ∀ k, ∀ u v, u ∈ S k → v ∈ S k →
        ∀ z ∈ (treePath d.decomp.tree d.decomp.isTree u v).support, z ∈ S k := by
      intro k u v hu hv z hz
      exact treePath_support_subset_of_walk_connected
        d.decomp.isTree (hSpath k) hu hv z hz
    have hconsecE : ∀ k : Fin len,
        ((S k) ∩ S (nxt hpos k)).Nonempty := by
      intro k
      have hm := pd.mem_edge k
      have hsucc : pd.vertex k.succ = pd.vertex (nxt hpos k).castSucc :=
        vertex_succ_eq_nxt hpos pd k
      have hv_next : v (nxt hpos k) ∈ (H.twoSection).edge (pd.edgeAt k) := by
        change pd.vertex (nxt hpos k).castSucc ∈ H.twoSection.edge (pd.edgeAt k)
        rw [← hsucc]
        exact hm.2
      have hv_cur : v k ∈ (H.twoSection).edge (pd.edgeAt k) := hm.1
      have hp := (pd.edgeAt k).property
      rw [Finset.mem_filter] at hp
      obtain ⟨-, -, i, hi⟩ := hp
      obtain ⟨t, ht⟩ := d.decomp.covers i
      refine ⟨t, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · simp [S, ht (hi hv_cur)]
      · simp [S, ht (hi hv_next)]
    by_contra hnochord
    have hdisj : ∀ i j : Fin len, i ≠ j →
        ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
          (i.val = 0 ∧ j.val = len - 1) ∨ (j.val = 0 ∧ i.val = len - 1)) →
        Disjoint (S i) (S j) := by
      intro i j hij hnc
      rw [Finset.disjoint_left]
      intro t hti htj
      have hti' : v i ∈ d.decomp.bag t := (Finset.mem_filter.mp hti).2
      have htj' : v j ∈ d.decomp.bag t := (Finset.mem_filter.mp htj).2
      obtain ⟨e, hbe⟩ := hbag_edge t
      have hviE : v i ∈ H.edge e := hbe hti'
      have hvjE : v j ∈ H.edge e := hbe htj'
      have hvne : v i ≠ v j := fun h => hij (hv_inj h)
      have hadj : H.twoSection.Adjacent (v i) (v j) :=
        (twoSection_adjacent_iff (hvH i) (hvH j) hvne).mpr ⟨e, hviE, hvjE⟩
      have hnc' : pd.NonconsecutiveVertices i j := hnc
      exact hnochord ⟨i, j, hij, hnc', hadj⟩
    exact no_cycle_of_subtrees d.decomp.isTree len S hlen4 hSne hconnE hconsecE hdisj
  exact ⟨hconf, hch⟩

/-- Proposition 4.11 (§4.5.3, pp. 76–78): `H` is `α`-acyclic iff it has a
hypertree decomposition in which every bag `Bₜ` is a hyperedge `e` and
`Cₜ = {e}`. Stated under the standing assumptions of Theorem 4.12. -/
@[bretto "B4.11-prop" (page := 77) (status := proved) (fidelity := strengthenedHyp)
  (note := "verts.Nonempty hypothesis added by audit")]
theorem isAlphaAcyclic_iff_exists_hypertreeDecomposition_singleton
    {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V] [DecidableEq ι]
    (H : MultiHypergraph V ι)
    (hsimple : H.IsSimpleHypergraph) (hconn : H.IsConnected)
    (hiso : H.IsWithoutIsolatedVertex) (hne : ∀ i, (H.edge i).Nonempty)
    (hv : H.verts.Nonempty) :
    H.IsAlphaAcyclic ↔ ∃ d : HypertreeDecomposition H,
      ∀ t, ∃ e : ι, d.cover t = {e} ∧ d.decomp.bag t = H.edge e := by
  constructor
  · intro hα
    have hdual : H.IsDualSubtreeHypergraph :=
      (isAlphaAcyclic_iff_isDualSubtreeHypergraph H hsimple hconn hiso hne hv).mp hα
    exact exists_singleton_hypertreeDecomposition_of_hasJoinTree hsimple
      ((isDualSubtreeHypergraph_iff_hasJoinTree H).mp hdual)
  · rintro ⟨d, hd⟩
    have hd1 : ∀ t, (d.cover t).card ≤ 1 := by
      intro t
      obtain ⟨e, he, -⟩ := hd t
      rw [he, Finset.card_singleton]
    obtain ⟨hconf, hch⟩ :=
      isConformal_and_isChordal_twoSection_of_hypertreeDecomposition hv hiso d hd1
    exact (isAlphaAcyclic_iff_isConformal_and_isChordal_twoSection
      H hsimple hconn hiso hne hv).mpr ⟨hconf, hch⟩

/-- Corollary 4.3 (§4.5.3, p. 78): `H` is `α`-acyclic iff its hypertree
width is at most `1`. -/
@[bretto "B4.3-cor" (page := 78) (status := proved) (fidelity := faithful)]
theorem isAlphaAcyclic_iff_hypertreeWidth_le_one
    {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V] [DecidableEq ι]
    (H : MultiHypergraph V ι)
    (hsimple : H.IsSimpleHypergraph) (hconn : H.IsConnected)
    (hiso : H.IsWithoutIsolatedVertex) (hne : ∀ i, (H.edge i).Nonempty)
    (hv : H.verts.Nonempty) :
    H.IsAlphaAcyclic ↔ H.hypertreeWidth ≤ 1 := by
  constructor
  · intro hα
    obtain ⟨d, hd⟩ :=
      (isAlphaAcyclic_iff_exists_hypertreeDecomposition_singleton
        H hsimple hconn hiso hne hv).mp hα
    have hw : d.width ≤ 1 := by
      let : Fintype d.decomp.node := d.decomp.nodeFintype
      change (Finset.univ.sup fun t => (d.cover t).card) ≤ 1
      apply Finset.sup_le
      intro t _
      obtain ⟨e, he, -⟩ := hd t
      rw [he, Finset.card_singleton]
    exact le_trans (hypertreeWidth_le d) hw
  · intro hw
    let root0 : PUnit.{u + 1} := PUnit.unit
    let tree0 : SimpleGraph PUnit.{u + 1} := SimpleGraph.starGraph root0
    let d0 : TreeDecomposition H :=
      { node := PUnit.{u + 1}
        tree := tree0
        isTree := SimpleGraph.isTree_starGraph root0
        root := root0
        bag := fun _ => H.verts
        covers := by
          intro i
          exact ⟨root0, H.edge_subset_verts i⟩
        connected := by
          intro x hx
          refine ⟨root0, hx, ?_⟩
          intro u v _ _
          have huv : u = v := Subsingleton.elim u v
          subst huv
          refine ⟨SimpleGraph.Walk.nil, ?_⟩
          intro w hw
          simp only [SimpleGraph.Walk.support_nil] at hw
          obtain rfl := List.mem_singleton.mp hw
          exact hx }
    let dtriv : HypertreeDecomposition H :=
      { decomp := d0
        cover := fun _ => Finset.univ
        bag_subset := by
          intro t x hx
          change x ∈ H.edgeUnion
          rw [hiso]
          exact hx
        subtree_subset := by
          intro t x hx
          have hx1 : x ∈ H.edgeUnion := (Finset.mem_inter.mp hx).1
          obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hx1
          exact H.edge_subset_verts i hxi }
    have hSne : ({(k : ℕ) | ∃ d : HypertreeDecomposition H, d.width = k} : Set ℕ).Nonempty :=
      ⟨dtriv.width, dtriv, rfl⟩
    obtain ⟨d, hdw⟩ := Nat.sInf_mem hSne
    have hdwle : d.width ≤ 1 := by
      have h1 : sInf {(k : ℕ) | ∃ d : HypertreeDecomposition H, d.width = k} ≤ 1 := hw
      rw [hdw]
      exact h1
    have hd1 : ∀ t, (d.cover t).card ≤ 1 := by
      intro t
      let : Fintype d.decomp.node := d.decomp.nodeFintype
      have hle : (d.cover t).card ≤ d.width := by
        change (d.cover t).card ≤
          (Finset.univ : Finset d.decomp.node).sup (fun s => (d.cover s).card)
        exact Finset.le_sup (f := fun s : d.decomp.node => (d.cover s).card)
          (Finset.mem_univ t)
      omega
    obtain ⟨hconf, hch⟩ :=
      isConformal_and_isChordal_twoSection_of_hypertreeDecomposition hv hiso d hd1
    exact (isAlphaAcyclic_iff_isConformal_and_isChordal_twoSection
      H hsimple hconn hiso hne hv).mpr ⟨hconf, hch⟩

/-! ## §4.6 Planar hypergraphs -/

/-- A planar curve embedding of the incidence graph (§4.6, p. 80, property
(iii) of Theorem 4.14): distinct points for the vertices and hyperedges,
and for each incidence `(i, x)` a continuous injective curve on `[0, 1]`
from the point of `x` to the point of `i`, with two distinct curves meeting
only at a common endpoint point. The disk and black/white-face formulations
(Definitions 4.2–4.3, properties (i)–(ii)) are not formalised; see
`docs/GAPS.md` §21.

The point space is `↥H.verts ⊕ ι`, not `V ⊕ ι`: vertices outside
`H.verts` are not part of the incidence graph, and `V` may be uncountable
while `H.dual` has vertex type `ι` and vertex finset `Finset.univ`. The
disjointness clause carries the distinct-curve guard `q ≠ q'`; without it
`q = q'` would force every interior curve point to be an endpoint. -/
def HasIncidencePlanarEmbedding (H : MultiHypergraph V ι) : Prop :=
  ∃ (pt : (↥H.verts ⊕ ι) → (Fin 2 → ℝ))
    (curve : (Σ i : ι, ↥(H.edge i)) → ℝ → (Fin 2 → ℝ)),
    Function.Injective pt ∧ ∀ q, Continuous (curve q) ∧
      curve q 0 = pt (Sum.inl ⟨q.2.val, H.edge_subset_verts q.1 q.2.property⟩) ∧
      curve q 1 = pt (Sum.inr q.1) ∧
      Set.InjOn (curve q) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ p, curve q t ≠ pt p) ∧
      ∀ (q' : Σ i : ι, ↥(H.edge i)) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → q ≠ q' → curve q t = curve q' s →
          (curve q t = pt (Sum.inl ⟨q.2.val, H.edge_subset_verts q.1 q.2.property⟩) ∧
              q.2.val = q'.2.val) ∨
            (curve q t = pt (Sum.inr q.1) ∧ q.1 = q'.1)

/-- A planar hypergraph (§4.6, p. 78): by the convention of `docs/GAPS.md`
§21, planarity is the incidence-graph curve embedding above (Theorem
4.14(iii) taken as the definition). Simplicity, assumed by Bretto's
Definitions 4.2–4.3, is a hypothesis of the §4.6 theorems, not of this
predicate. -/
def IsPlanarHypergraph (H : MultiHypergraph V ι) : Prop :=
  H.HasIncidencePlanarEmbedding

/-- Proposition 4.12 (§4.6, p. 80): a simple hypergraph is planar iff its
dual is planar (the incidence graph of `H*` swaps the bipartition of
`I(H)`); the curve reparametrization `t ↦ 1 − t` transfers the embedding. -/
@[bretto "B4.12-prop" (page := 80) (status := proved) (fidelity := faithful)]
theorem isPlanarHypergraph_iff_isPlanarHypergraph_dual
    (H : MultiHypergraph V ι) (_hsimple : H.IsSimpleHypergraph) :
    H.IsPlanarHypergraph ↔ H.dual.IsPlanarHypergraph := by
  constructor
  · rintro ⟨pt, curve, hpt, hcurve⟩
    let pt' : (↥(H.dual).verts ⊕ ↥H.verts) → (Fin 2 → ℝ) := fun s =>
      match s with
      | Sum.inl i => pt (Sum.inr i.val)
      | Sum.inr x => pt (Sum.inl x)
    have hpt' : Function.Injective pt' := by
      intro a b hab
      cases a with
      | inl i =>
          cases b with
          | inl j =>
              have hij : (i : ι) = (j : ι) := Sum.inr.inj (hpt hab)
              exact congrArg Sum.inl (Subtype.ext hij)
          | inr y => exact absurd (hpt hab) (by simp)
      | inr x =>
          cases b with
          | inl i => exact absurd (hpt hab).symm (by simp)
          | inr y =>
              exact congrArg Sum.inr (Sum.inl.inj (hpt hab))
    have hposs : ∀ q : Σ i : ↥H.verts, ↥((H.dual).edge i),
        q.1.val ∈ H.edge q.2.val := by
      intro q
      have hq := q.2.property
      change q.2.val ∈ H.star q.1.val at hq
      simpa only [star, Finset.mem_filter, Finset.mem_univ, true_and] using hq
    let toH : (Σ i : ↥H.verts, ↥((H.dual).edge i)) →
        (Σ i : ι, ↥(H.edge i)) := fun q =>
      ⟨q.2.val, ⟨q.1.val, hposs q⟩⟩
    have htoH_inj : Function.Injective toH := by
      rintro ⟨i, ⟨j, hj⟩⟩ ⟨i', ⟨j', hj'⟩⟩ h
      have hfst : (toH ⟨i, ⟨j, hj⟩⟩).1 = (toH ⟨i', ⟨j', hj'⟩⟩).1 :=
        congrArg Sigma.fst h
      have hval : (toH ⟨i, ⟨j, hj⟩⟩).2.val = (toH ⟨i', ⟨j', hj'⟩⟩).2.val :=
        congrArg (fun x => x.2.val) h
      change j = j' at hfst
      change i.val = i'.val at hval
      have hi : i = i' := Subtype.ext hval
      subst hfst
      subst hi
      rfl
    refine ⟨pt', fun q t => curve (toH q) (1 - t), hpt', ?_⟩
    intro q
    refine ⟨(hcurve (toH q)).1.comp (continuous_const.sub continuous_id), ?_, ?_, ?_, ?_, ?_⟩
    · have h0 := (hcurve (toH q)).2.2.1
      show curve (toH q) (1 - 0) =
        pt' (Sum.inl ⟨q.2.val, (H.dual).edge_subset_verts q.1 q.2.property⟩)
      rw [sub_zero, h0]
    · have h1 := (hcurve (toH q)).2.1
      show curve (toH q) (1 - 1) = pt' (Sum.inr q.1)
      rw [sub_self, h1]
    · intro t ht s hs hts
      have hm1 : (1 - t) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      have hm2 : (1 - s) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      have h' : curve (toH q) (1 - t) = curve (toH q) (1 - s) := hts
      have := (hcurve (toH q)).2.2.2.1 hm1 hm2 h'
      linarith
    · intro t ht p
      have hm : (1 - t) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      cases p with
      | inl i => exact (hcurve (toH q)).2.2.2.2.1 (1 - t) hm (Sum.inr i.val)
      | inr x => exact (hcurve (toH q)).2.2.2.2.1 (1 - t) hm (Sum.inl x)
    · intro q' t ht s hs hne heq
      have hinj : toH q ≠ toH q' := fun h => hne (htoH_inj h)
      have hm1 : (1 - t) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      have hm2 : (1 - s) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      have hex := (hcurve (toH q)).2.2.2.2.2 (toH q') (1 - t) hm1
        (1 - s) hm2 hinj heq
      rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        refine ⟨?_, ?_⟩
        · show curve (toH q) (1 - t) = pt' (Sum.inr q.1)
          rw [h1]
        · exact Subtype.ext h2
      · left
        refine ⟨?_, ?_⟩
        · show curve (toH q) (1 - t) =
              pt' (Sum.inl ⟨q.2.val, (H.dual).edge_subset_verts q.1 q.2.property⟩)
          rw [h1]
        · exact h2
  · rintro ⟨pt, curve, hpt, hcurve⟩
    let ptH : (↥H.verts ⊕ ι) → (Fin 2 → ℝ) := fun s =>
      match s with
      | Sum.inl x => pt (Sum.inr x)
      | Sum.inr i => pt (Sum.inl ⟨i, by simp [dual]⟩)
    have hptH : Function.Injective ptH := by
      intro a b hab
      cases a with
      | inl x =>
          cases b with
          | inl y =>
              exact congrArg Sum.inl (Sum.inr.inj (hpt hab))
          | inr i => exact absurd (hpt hab) (by simp)
      | inr i =>
          cases b with
          | inl x => exact absurd (hpt hab).symm (by simp)
          | inr j =>
              have h := Sum.inl.inj (hpt hab)
              exact congrArg Sum.inr (congrArg Subtype.val h)
    let toDual (q : Σ i : ι, ↥(H.edge i)) :
        (Σ i : ↥H.verts, ↥((H.dual).edge i)) :=
      ⟨⟨q.2.val, H.edge_subset_verts q.1 q.2.property⟩,
       ⟨q.1, by
          change q.1 ∈ H.star q.2.val
          simpa only [star, Finset.mem_filter, Finset.mem_univ, true_and] using
            q.2.property⟩⟩
    have htoDual_inj : Function.Injective toDual := by
      rintro ⟨i, ⟨x, hx⟩⟩ ⟨i', ⟨x', hx'⟩⟩ h
      have hfst : (toDual ⟨i, ⟨x, hx⟩⟩).1 = (toDual ⟨i', ⟨x', hx'⟩⟩).1 :=
        congrArg Sigma.fst h
      have hval : (toDual ⟨i, ⟨x, hx⟩⟩).2.val = (toDual ⟨i', ⟨x', hx'⟩⟩).2.val :=
        congrArg (fun y => y.2.val) h
      change (⟨x, H.edge_subset_verts i hx⟩ : ↥H.verts) =
        ⟨x', H.edge_subset_verts i' hx'⟩ at hfst
      change i = i' at hval
      have hx : x = x' := congrArg Subtype.val hfst
      subst hx
      subst hval
      apply Sigma.ext rfl
      exact heq_of_eq (Subtype.ext rfl)
    refine ⟨ptH, fun q t => curve (toDual q) (1 - t), hptH, ?_⟩
    intro q
    refine ⟨(hcurve (toDual q)).1.comp (continuous_const.sub continuous_id), ?_, ?_, ?_, ?_, ?_⟩
    · have h0 := (hcurve (toDual q)).2.2.1
      show curve (toDual q) (1 - 0) =
        ptH (Sum.inl ⟨q.2.val, H.edge_subset_verts q.1 q.2.property⟩)
      rw [sub_zero, h0]
    · have h1 := (hcurve (toDual q)).2.1
      show curve (toDual q) (1 - 1) = ptH (Sum.inr q.1)
      rw [sub_self, h1]
    · intro t ht s hs hts
      have hm1 : (1 - t) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      have hm2 : (1 - s) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      have h' : curve (toDual q) (1 - t) = curve (toDual q) (1 - s) := hts
      have := (hcurve (toDual q)).2.2.2.1 hm1 hm2 h'
      linarith
    · intro t ht p
      have hm : (1 - t) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      cases p with
      | inl x => exact (hcurve (toDual q)).2.2.2.2.1 (1 - t) hm (Sum.inr x)
      | inr i => exact (hcurve (toDual q)).2.2.2.2.1 (1 - t) hm (Sum.inl ⟨i, by simp [dual]⟩)
    · intro q' t ht s hs hne heq
      have hinj : toDual q ≠ toDual q' := fun h => hne (htoDual_inj h)
      have hm1 : (1 - t) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      have hm2 : (1 - s) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      have hex := (hcurve (toDual q)).2.2.2.2.2 (toDual q') (1 - t) hm1
        (1 - s) hm2 hinj heq
      rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        refine ⟨?_, ?_⟩
        · show curve (toDual q) (1 - t) = ptH (Sum.inr q.1)
          rw [h1]
        · exact h2
      · left
        refine ⟨?_, ?_⟩
        · show curve (toDual q) (1 - t) =
              ptH (Sum.inl ⟨q.2.val, H.edge_subset_verts q.1 q.2.property⟩)
          rw [h1]
        · exact congrArg Subtype.val h2

private def betaNext {len : ℕ} (hlen : 0 < len) (k : Fin len) : Fin len :=
  ⟨(k.val + 1) % len, Nat.mod_lt _ hlen⟩

private lemma betaNext_cyclePred {len : ℕ} (hlen : 0 < len) (k : Fin len) :
    betaNext hlen (cyclePred k) = k := by
  apply Fin.ext
  unfold betaNext cyclePred
  by_cases hk : k.val = 0
  · simp only [dite_eq_left hk]
    have hlen1 : len - 1 + 1 = len := Nat.sub_add_cancel (by omega)
    rw [hlen1, Nat.mod_self, hk]
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk
    simp only [dite_eq_right hk]
    have heq : k.val - 1 + 1 = k.val := Nat.sub_add_cancel hkpos
    rw [heq, Nat.mod_eq_of_lt k.isLt]

private lemma betaNext_injective {len : ℕ} (hlen : 0 < len) :
    Function.Injective (betaNext hlen) := by
  intro a b h
  have hv : (a.val + 1) % len = (b.val + 1) % len := congrArg Fin.val h
  have ha := a.isLt
  have hb := b.isLt
  have hmod : ∀ n, n < len → (n + 1) % len = if n + 1 = len then 0 else n + 1 := by
    intro n hn
    split_ifs with heq
    · rw [heq, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod a.val ha, hmod b.val hb] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

private lemma betaNext_ne_self {len : ℕ} (hlen : 3 ≤ len) (k : Fin len) :
    betaNext (by omega : 0 < len) k ≠ k := by
  intro h
  have hv := congrArg (fun x : Fin len => x.val) h
  dsimp only [betaNext] at hv
  by_cases hlt : k.val + 1 < len
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have hlast : k.val + 1 = len := by have := k.isLt; omega
    rw [hlast, Nat.mod_self] at hv
    omega

omit [DecidableEq V] in
private lemma PathData.vertex_succ_eq_betaNext {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (hlen : 0 < len) (pd : H.PathData x x len) (k : Fin len) :
    pd.vertex k.succ = pd.vertex (betaNext hlen k).castSucc := by
  by_cases hk : k.val + 1 < len
  · apply congrArg pd.vertex
    apply Fin.ext
    show (k.succ).val = ((betaNext hlen k).castSucc).val
    unfold betaNext
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [Nat.mod_eq_of_lt hk]
  · have hlast : k.val + 1 = len := by have := k.isLt; omega
    have hsucc : k.succ = Fin.last len := Fin.ext (by simp [hlast])
    have hcast : (betaNext hlen k).castSucc = (0 : Fin (len + 1)) := by
      apply Fin.ext
      show (betaNext hlen k).val = 0
      unfold betaNext
      simp only
      rw [hlast, Nat.mod_self]
    rw [hsucc, hcast, pd.vertex_last, pd.vertex_zero]

private lemma mem_cycleVertexFinset_castSucc {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (pd : H.PathData x x len) (i : Fin len) :
    pd.vertex i.castSucc ∈ cycleVertexFinset pd := by
  rw [cycleVertexFinset]
  refine Finset.mem_image.mpr ⟨i.castSucc, ?_, rfl⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at hv
  have := i.isLt
  omega

private lemma betaCycle_edge_inter_cycleVertexFinset {H : MultiHypergraph V ι} {x : V}
    {len : ℕ} (hlen : 3 ≤ len) (pd : H.PathData x x len)
    (hbeta : pd.IsBetaCycle) (t : Fin len) :
    H.edge (pd.edgeAt t) ∩ cycleVertexFinset pd =
      {pd.vertex t.castSucc,
        pd.vertex (betaNext (by omega : 0 < len) t).castSucc} := by
  have hpos : 0 < len := by omega
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨hzE, hzC⟩ := Finset.mem_inter.mp hz
    rw [cycleVertexFinset] at hzC
    obtain ⟨k, hk, hkz⟩ := Finset.mem_image.mp hzC
    obtain ⟨-, hkmem⟩ := Finset.mem_filter.mp hk
    have hklt : k.val < len := by
      have hlt := k.isLt
      have hne : k.val ≠ len := fun h => hkmem (Fin.ext h)
      omega
    let i : Fin len := ⟨k.val, hklt⟩
    have hcast : i.castSucc = k := Fin.ext rfl
    have hzEq : z = pd.vertex i.castSucc := by
      rw [← hkz, ← hcast]
    have hmem : pd.vertex i.castSucc ∈ H.edge (pd.edgeAt t) := by
      rw [← hzEq]; exact hzE
    have hor := hbeta.2 i t hmem
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hor with hij | hcp
    · left
      rw [hzEq, hij]
    · right
      have hiNext : i = betaNext hpos t := by
        rw [← betaNext_cyclePred hpos i, hcp]
      rw [hzEq, hiNext]
  · intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr
        ⟨(pd.mem_edge t).1, mem_cycleVertexFinset_castSucc pd t⟩
    · refine Finset.mem_inter.mpr
        ⟨?_, mem_cycleVertexFinset_castSucc pd (betaNext hpos t)⟩
      rw [← pd.vertex_succ_eq_betaNext hpos t]
      exact (pd.mem_edge t).2





private lemma betaNext_iterate_val {len : ℕ} (hlen : 0 < len) (k : ℕ) (s : Fin len) :
    (((betaNext hlen)^[k]) s).val = (s.val + k) % len := by
  induction k with
  | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.add_zero]
      rw [Nat.mod_eq_of_lt s.isLt]
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      show ((((betaNext hlen)^[k]) s).val + 1) % len = (s.val + (k + 1)) % len
      rw [ih]
      have h1 := Nat.mod_add_mod (s.val + k) len 1
      rw [h1]
      congr 1

private lemma betaNext_iterate_ne_self {len : ℕ} (hlen : 0 < len) {k : ℕ}
    (hk0 : 0 < k) (hklt : k < len) (s : Fin len) :
    (((betaNext hlen)^[k]) s) ≠ s := by
  intro h
  have hv := congrArg Fin.val h
  rw [betaNext_iterate_val hlen k s] at hv
  have hs := s.isLt
  rcases lt_or_ge (s.val + k) len with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · rw [Nat.mod_eq_sub_mod hge] at hv
    have hlt2 : s.val + k - len < len := by omega
    rw [Nat.mod_eq_of_lt hlt2] at hv
    omega

private lemma betaNext_two_ne_self {len : ℕ} (hlen : 3 ≤ len) (s : Fin len) :
    betaNext (by omega : 0 < len) (betaNext (by omega : 0 < len) s) ≠ s := by
  have h : ((betaNext (by omega : 0 < len))^[2]) s ≠ s :=
    betaNext_iterate_ne_self (by omega : 0 < len)
      (k := 2) (by norm_num) (by omega) s
  simpa [Function.iterate_succ_apply, Function.iterate_zero] using h

private lemma betaNext_val_cases {len : ℕ} (hlen : 0 < len) (s : Fin len) :
    (betaNext hlen s).val = s.val + 1 ∨
      (s.val = len - 1 ∧ (betaNext hlen s).val = 0) := by
  by_cases hlt : s.val + 1 < len
  · left
    show (s.val + 1) % len = s.val + 1
    exact Nat.mod_eq_of_lt hlt
  · right
    have hlast : s.val + 1 = len := by have := s.isLt; omega
    refine ⟨by omega, ?_⟩
    show (s.val + 1) % len = 0
    rw [hlast, Nat.mod_self]

private lemma mem_pair_consecutive {len : ℕ} (hlen : 0 < len) {a b s : Fin len}
    (ha : a = s ∨ a = betaNext hlen s)
    (hb : b = s ∨ b = betaNext hlen s) (hab : a ≠ b) :
    a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
      (a.val = 0 ∧ b.val = len - 1) ∨ (b.val = 0 ∧ a.val = len - 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · rcases betaNext_val_cases hlen a with hsucc | ⟨hs, hnext0⟩
    · left; exact hsucc.symm
    · right; right; right; exact ⟨hnext0, hs⟩
  · rcases betaNext_val_cases hlen b with hsucc | ⟨hs, hnext0⟩
    · right; left
      exact hsucc.symm
    · right; right; left; exact ⟨hnext0, hs⟩
  · exact absurd rfl hab





private theorem not_isAlphaAcyclic_partial_of_betaCycle [DecidableEq ι]
    {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (pd : H.PathData x x len) (hbeta : pd.IsBetaCycle) :
    ¬ (H.partialHypergraph (Finset.univ.image pd.edgeAt)).IsAlphaAcyclic := by
  classical
  intro hα
  have hlen : 3 ≤ len := hbeta.1
  have hpos : 0 < len := by omega
  let J : Finset ι := Finset.univ.image pd.edgeAt
  let HJ := H.partialHypergraph J
  let v : Fin len → V := fun t => pd.vertex t.castSucc
  have hv_inj : Function.Injective v := by
    intro a b h
    rcases pd.vertex_distinct a.castSucc b.castSucc h with h' | h' | h'
    · have hval := congrArg Fin.val h'
      simp only [Fin.val_castSucc] at hval
      exact Fin.ext hval
    · have h1 := congrArg Fin.val h'.1
      have h2 := congrArg Fin.val h'.2
      simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_last] at h1 h2
      have := a.isLt
      omega
    · have h1 := congrArg Fin.val h'.1
      have h2 := congrArg Fin.val h'.2
      simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_last] at h1 h2
      have := b.isLt
      omega
  have hS_eq : cycleVertexFinset pd = Finset.univ.image v := by
    ext z
    constructor
    · intro hz
      rw [cycleVertexFinset] at hz
      obtain ⟨k, hk, hkz⟩ := Finset.mem_image.mp hz
      obtain ⟨-, hkne⟩ := Finset.mem_filter.mp hk
      have hklt : k.val < len := by
        have hlt := k.isLt
        have hne : k.val ≠ len := fun h => hkne (Fin.ext h)
        omega
      refine Finset.mem_image.mpr ⟨⟨k.val, hklt⟩, Finset.mem_univ _, ?_⟩
      have hcast : (⟨k.val, hklt⟩ : Fin len).castSucc = k := Fin.ext rfl
      simp only [v, hcast, hkz]
    · intro hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
      exact mem_cycleVertexFinset_castSucc pd i
  have hScard : (cycleVertexFinset pd).card = len := by
    rw [hS_eq, Finset.card_image_of_injective _ hv_inj, Finset.card_univ,
      Fintype.card_fin]
  have hvH : ∀ t, v t ∈ HJ.verts := by
    intro t
    show v t ∈ J.biUnion H.edge
    exact Finset.mem_biUnion.mpr ⟨pd.edgeAt t, by simp [J], (pd.mem_edge t).1⟩
  have hmem_pair : ∀ t, v t ∈ H.edge (pd.edgeAt t) ∧
      v (betaNext hpos t) ∈ H.edge (pd.edgeAt t) := by
    intro t
    constructor
    · exact (pd.mem_edge t).1
    · have hs := pd.vertex_succ_eq_betaNext hpos t
      change pd.vertex (betaNext hpos t).castSucc ∈ H.edge (pd.edgeAt t)
      rw [← hs]
      exact (pd.mem_edge t).2
  by_cases hlen3 : len = 3
  · have hvHJ : HJ.verts.Nonempty := ⟨v ⟨0, hpos⟩, hvH ⟨0, hpos⟩⟩
    have hisoHJ : HJ.IsWithoutIsolatedVertex := by
      unfold IsWithoutIsolatedVertex
      apply Finset.Subset.antisymm
      · intro z hz
        obtain ⟨i, -, hzi⟩ := Finset.mem_biUnion.mp hz
        exact Finset.mem_biUnion.mpr ⟨i.val, i.property, hzi⟩
      · intro z hz
        obtain ⟨j, hjJ, hzj⟩ := Finset.mem_biUnion.mp hz
        exact Finset.mem_biUnion.mpr ⟨⟨j, hjJ⟩, Finset.mem_univ _, hzj⟩
    have hnext_cases : ∀ i j : Fin len, i ≠ j →
        j = betaNext hpos i ∨ i = betaNext hpos j := by
      intro i j hij
      have hi0 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
        have := i.isLt; omega
      have hj0 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by
        have := j.isLt; omega
      rcases hi0 with hi0 | hi0 | hi0 <;> rcases hj0 with hj0 | hj0 | hj0
      · exact (hij (Fin.ext (by omega))).elim
      · left; apply Fin.ext; change j.val = (i.val + 1) % len
        norm_num [hj0, hi0, hlen3]
      · right; apply Fin.ext; change i.val = (j.val + 1) % len
        norm_num [hi0, hj0, hlen3]
      · right; apply Fin.ext; change i.val = (j.val + 1) % len
        norm_num [hi0, hj0, hlen3]
      · exact (hij (Fin.ext (by omega))).elim
      · left; apply Fin.ext; change j.val = (i.val + 1) % len
        norm_num [hj0, hi0, hlen3]
      · left; apply Fin.ext; change j.val = (i.val + 1) % len
        norm_num [hj0, hi0, hlen3]
      · right; apply Fin.ext; change i.val = (j.val + 1) % len
        norm_num [hi0, hj0, hlen3]
      · exact (hij (Fin.ext (by omega))).elim
    have hcliqueS : HJ.IsTwoSectionClique (cycleVertexFinset pd) := by
      constructor
      · intro z hz
        rw [hS_eq] at hz
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
        exact hvH t
      · intro a ha b hb hab
        rw [hS_eq] at ha hb
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
        have hij : i ≠ j := fun h => hab (by rw [h])
        rcases hnext_cases i j hij with hji | hij'
        · refine ⟨⟨pd.edgeAt i, by simp [J]⟩, ?_, ?_⟩
          · exact (hmem_pair i).1
          · rw [hji]
            exact (hmem_pair i).2
        · refine ⟨⟨pd.edgeAt j, by simp [J]⟩, ?_, ?_⟩
          · rw [hij']
            exact (hmem_pair j).2
          · exact (hmem_pair j).1
    obtain ⟨C, hCmax, hSC⟩ := exists_isMaximalTwoSectionClique_sup hcliqueS
    have hconf := isConformal_of_isAlphaAcyclic hα hvHJ hisoHJ
    obtain ⟨k, hk⟩ := hconf C hCmax
    have hSsubK : cycleVertexFinset pd ⊆ HJ.edge k := by
      rw [hk]
      exact hSC
    have hkJ : k.val ∈ J := k.property
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hkJ
    have hSsubE : cycleVertexFinset pd ⊆ H.edge (pd.edgeAt s) := by
      intro z hz
      have hzK := hSsubK hz
      change z ∈ H.edge k.val at hzK
      rwa [← hs] at hzK
    have hInter : H.edge (pd.edgeAt s) ∩ cycleVertexFinset pd = cycleVertexFinset pd :=
      Finset.inter_eq_right.mpr hSsubE
    have hinter := betaCycle_edge_inter_cycleVertexFinset hlen pd hbeta s
    have hcard3 : (cycleVertexFinset pd).card = 3 := by rw [hScard, hlen3]
    have hpaircard : ({pd.vertex s.castSucc,
        pd.vertex (betaNext hpos s).castSucc} : Finset V).card = 2 := by
      rw [Finset.card_pair]
      intro h
      have hse : s = betaNext hpos s := hv_inj h
      exact betaNext_ne_self hlen s hse.symm
    have hcardEq := congrArg Finset.card hinter
    rw [hInter, hcard3, hpaircard] at hcardEq
    norm_num at hcardEq
  · have hlen4 : 4 ≤ len := by omega
    let pairF : Fin len → Finset V := fun t => {v t, v (betaNext hpos t)}
    have hpair_ne : ∀ t, v t ≠ v (betaNext hpos t) := by
      intro t h
      have hts : t = betaNext hpos t := hv_inj h
      exact betaNext_ne_self hlen t hts.symm
    have hpair_mem : ∀ t, pairF t ∈ HJ.verts.powerset.filter
        (fun p : Finset V => p.card = 2 ∧ ∃ i, p ⊆ HJ.edge i) := by
      intro t
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
      · intro z hz
        simp only [pairF, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hvH t
        · exact hvH (betaNext hpos t)
      · show (pairF t).card = 2
        dsimp [pairF]
        rw [Finset.card_pair (hpair_ne t)]
      · refine ⟨⟨pd.edgeAt t, by simp [J]⟩, ?_⟩
        intro z hz
        simp only [pairF, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (hmem_pair t).1
        · exact (hmem_pair t).2
    let edgeAt2 : Fin len → ↥(HJ.verts.powerset.filter
        (fun p : Finset V => p.card = 2 ∧ ∃ i, p ⊆ HJ.edge i)) :=
      fun t => ⟨pairF t, hpair_mem t⟩
    have hedgeAt2_inj : Function.Injective edgeAt2 := by
      intro a b hab
      have hp : pairF a = pairF b := congrArg Subtype.val hab
      have hma : v a ∈ pairF b := by rw [← hp]; simp [pairF]
      simp only [pairF, Finset.mem_insert, Finset.mem_singleton] at hma
      rcases hma with hab_eq | hanext
      · exact hv_inj hab_eq
      · have haeq : a = betaNext hpos b := hv_inj hanext
        have hmb : v (betaNext hpos a) ∈ pairF b := by rw [← hp]; simp [pairF]
        simp only [pairF, Finset.mem_insert, Finset.mem_singleton] at hmb
        rcases hmb with hna | hnna
        · have hsh : betaNext hpos a = b := hv_inj hna
          have htwo : betaNext hpos (betaNext hpos b) = b := by
            rw [← haeq]
            exact hsh
          exact absurd htwo (betaNext_two_ne_self hlen b)
        · have hts : betaNext hpos a = betaNext hpos b := hv_inj hnna
          exact betaNext_injective hpos hts
    let pd2 : HJ.twoSection.PathData x x len :=
      { vertex := pd.vertex
        edgeAt := edgeAt2
        vertex_zero := pd.vertex_zero
        vertex_last := pd.vertex_last
        mem_edge := by
          intro t
          constructor
          · show pd.vertex t.castSucc ∈ pairF t
            simp [v, pairF]
          · show pd.vertex t.succ ∈ pairF t
            rw [pd.vertex_succ_eq_betaNext hpos t]
            simp [v, pairF]
        vertex_distinct := pd.vertex_distinct
        edge_injective := hedgeAt2_inj }
    have hch : HJ.twoSection.IsChordal := twoSection_isChordal_of_isAlphaAcyclic hα
    obtain ⟨a, b, hab, hnc, hadj⟩ := hch pd2 (by omega : 3 < len)
    have hvab_ne : v a ≠ v b := fun h => hab (hv_inj h)
    obtain ⟨i, hia, hib⟩ :=
      (twoSection_adjacent_iff (hvH a) (hvH b) hvab_ne).mp hadj
    have hkJ : i.val ∈ J := i.property
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hkJ
    have hsa : v a ∈ H.edge (pd.edgeAt s) := by
      rw [hs]
      exact hia
    have hsb : v b ∈ H.edge (pd.edgeAt s) := by
      rw [hs]
      exact hib
    have hvaS : v a ∈ cycleVertexFinset pd := by
      rw [hS_eq]
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    have hvbS : v b ∈ cycleVertexFinset pd := by
      rw [hS_eq]
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
    have hinter := betaCycle_edge_inter_cycleVertexFinset hlen pd hbeta s
    have hpa : v a ∈ ({pd.vertex s.castSucc,
        pd.vertex (betaNext hpos s).castSucc} : Finset V) := by
      rw [← hinter]
      exact Finset.mem_inter.mpr ⟨hsa, hvaS⟩
    have hpb : v b ∈ ({pd.vertex s.castSucc,
        pd.vertex (betaNext hpos s).castSucc} : Finset V) := by
      rw [← hinter]
      exact Finset.mem_inter.mpr ⟨hsb, hvbS⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpa hpb
    have ha_cases : a = s ∨ a = betaNext hpos s := by
      rcases hpa with h | h
      · exact Or.inl (hv_inj h)
      · exact Or.inr (hv_inj h)
    have hb_cases : b = s ∨ b = betaNext hpos s := by
      rcases hpb with h | h
      · exact Or.inl (hv_inj h)
      · exact Or.inr (hv_inj h)
    exact hnc (mem_pair_consecutive hpos ha_cases hb_cases hab)





private lemma isWithoutIsolatedVertex_of_isDualSubtreeHypergraph [DecidableEq ι]
    {H : MultiHypergraph V ι} (hdual : H.IsDualSubtreeHypergraph) :
    H.IsWithoutIsolatedVertex := by
  obtain ⟨Γ, htree, hedge⟩ := hdual
  unfold IsWithoutIsolatedVertex
  apply Finset.Subset.antisymm
  · exact Finset.biUnion_subset.mpr fun i _ => H.edge_subset_verts i
  · intro x hx
    have hxstar : (H.star x).Nonempty := (hedge ⟨x, hx⟩).1
    obtain ⟨i, hi⟩ := hxstar
    have hxi : x ∈ H.edge i := (Finset.mem_filter.mp hi).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩

private lemma nonempty_index_of_isDualSubtreeHypergraph [DecidableEq ι]
    {H : MultiHypergraph V ι} (hdual : H.IsDualSubtreeHypergraph) :
    Nonempty ι := by
  obtain ⟨Γ, htree, -⟩ := hdual
  have hne : Nonempty ↥H.dual.verts := htree.connected.nonempty
  obtain ⟨x⟩ := hne
  exact ⟨x.val⟩

/-- A simple hypergraph whose dual is a subtree hypergraph is `α`-acyclic (Theorem 4.12(a⇔b), without the connectedness hypothesis when the vertex set is empty) -/
theorem isAlphaAcyclic_of_isSimpleHypergraph_of_isDualSubtreeHypergraph
    [DecidableEq ι] (H : MultiHypergraph V ι)
    (hsimple : H.IsSimpleHypergraph) (hdual : H.IsDualSubtreeHypergraph) :
    H.IsAlphaAcyclic := by
  classical
  by_cases hv : H.verts.Nonempty
  · have : Nonempty ι := nonempty_index_of_isDualSubtreeHypergraph hdual
    have hiso : H.IsWithoutIsolatedVertex :=
      isWithoutIsolatedVertex_of_isDualSubtreeHypergraph hdual
    obtain ⟨hconfH, hchH⟩ :=
      (isDualSubtreeHypergraph_iff_isConformal_and_isChordal_twoSection
        (H := H) hv hiso).mp hdual
    refine ⟨hsimple, ?_⟩
    intro V' hV' hconnK hI
    let K := H.reducedInduced V' hV'
    have : Nonempty {s : Finset V // s ∈ H.maximalInducedTraces V'} := hI
    obtain ⟨s, hs⟩ := hI
    have hsne : s.Nonempty := maximalInducedTraces_nonempty hs
    have hedgeK : ∃ u, (K.edge u).Nonempty := ⟨⟨s, hs⟩, hsne⟩
    have hvK : K.verts.Nonempty := by
      obtain ⟨u, hu⟩ := hedgeK
      obtain ⟨z, hz⟩ := hu
      exact ⟨z, K.edge_subset_verts u hz⟩
    have hKiso : K.IsWithoutIsolatedVertex :=
      isWithoutIsolatedVertex_of_isConnected_of_exists_edge hconnK hedgeK
    have hconfK := reducedInduced_isConformal H V' hV' hconfH hvK hKiso
    have hchK : K.twoSection.IsChordal :=
      reducedInduced_twoSection_isChordal (H := H) (V' := V') (hV' := hV') (hch := hchH)
    have hdualK : K.IsDualSubtreeHypergraph :=
      (isDualSubtreeHypergraph_iff_isConformal_and_isChordal_twoSection
        (H := K) hvK hKiso).mpr ⟨hconfK, hchK⟩
    have hKsimple : K.IsSimpleHypergraph := reducedInduced_isSimpleHypergraph H V' hV'
    have hKne : ∀ u, (K.edge u).Nonempty := fun u =>
      maximalInducedTraces_nonempty u.property
    exact exists_isArticulationSet_of_isDualSubtreeHypergraph
      (H := K) hKsimple hconnK hvK hKne hdualK
  · have hverts : H.verts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hv
    exact isAlphaAcyclic_of_verts_empty hsimple hverts

private lemma isSimpleHypergraph_partialHypergraph [DecidableEq ι]
    {H : MultiHypergraph V ι} (hsimple : H.IsSimpleHypergraph) (J : Finset ι) :
    (H.partialHypergraph J).IsSimpleHypergraph := by
  intro i j hij
  apply Subtype.ext
  exact hsimple i.val j.val hij

/-- Theorem 4.13 (§4.5.1, p. 73), properties (a)⇔(c): `β`-acyclicity is
equivalent to every partial hypergraph (equivalently every subhypergraph in
Bretto's contained-edge sense, §1.1) being `α`-acyclic. The quantification is
over all edge subfamilies `J`, matching the book's "all its subhypergraphs";
the earlier maximal contained-edge reading on each `V'` is false, as shown by
`cH` in `Bretto/Chapter4/Examples.lean` (audit F10). -/
@[bretto "B4.13-thm-ac" (page := 73) (status := proved) (fidelity := corrected)
  (note := "book-faithful all-subhypergraph (all partial hypergraphs) reading; maximal contained-edge reading F10 refuted by cH counterexample in Examples")]
theorem isBetaAcyclic_iff_forall_subhypergraph_isAlphaAcyclic
    {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V] [DecidableEq ι]
    (H : MultiHypergraph V ι) (hsimple : H.IsSimpleHypergraph) :
    H.IsBetaAcyclic ↔ ∀ J : Finset ι, (H.partialHypergraph J).IsAlphaAcyclic := by
  constructor
  · intro hβ J
    classical
    let HJ := H.partialHypergraph J
    have hsimpleJ : HJ.IsSimpleHypergraph :=
      isSimpleHypergraph_partialHypergraph hsimple J
    by_cases hvJ : HJ.verts.Nonempty
    · obtain ⟨x, hx⟩ := hvJ
      have hJne : Nonempty ↥J := by
        have hx' : x ∈ J.biUnion H.edge := hx
        obtain ⟨j, hjJ, -⟩ := Finset.mem_biUnion.mp hx'
        exact ⟨⟨j, hjJ⟩⟩
      have htotH : H.IsTotallyBalanced :=
        (isBetaAcyclic_iff_isTotallyBalanced H hsimple).mp hβ
      have htotJ : HJ.IsTotallyBalanced := IsTotallyBalanced.partialHypergraph htotH J
      have hdualTot : HJ.dual.IsTotallyBalanced :=
        (isTotallyBalanced_iff_isTotallyBalanced_dual HJ).mp htotJ
      have hdualSub : HJ.IsDualSubtreeHypergraph := by
        have hvD : HJ.dual.verts.Nonempty := by
          obtain ⟨j⟩ := hJne
          exact ⟨j, Finset.mem_univ _⟩
        have hneD : ∀ x : ↥HJ.verts, (HJ.dual.edge x).Nonempty := by
          intro x
          have hx' : x.val ∈ J.biUnion H.edge := x.property
          obtain ⟨j, hjJ, hxj⟩ := Finset.mem_biUnion.mp hx'
          refine ⟨⟨j, hjJ⟩, ?_⟩
          show (⟨j, hjJ⟩ : ↥J) ∈ HJ.star x.val
          simp only [MultiHypergraph.star, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hxj
        exact IsTotallyBalanced.isSubtreeHypergraph hdualTot hvD hneD
      exact isAlphaAcyclic_of_isSimpleHypergraph_of_isDualSubtreeHypergraph
        HJ hsimpleJ hdualSub
    · have hvertsJ : HJ.verts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hvJ
      exact isAlphaAcyclic_of_verts_empty hsimpleJ hvertsJ
  · intro hall
    unfold IsBetaAcyclic
    intro x len pd hbeta
    exact not_isAlphaAcyclic_partial_of_betaCycle pd hbeta
      (hall (Finset.univ.image pd.edgeAt))

/-- Proposition 4.6 (§4.3, p. 67): all subhypergraphs of a totally balanced
hypergraph (contained-edge subhypergraphs `H.subhypergraph V'` with nonempty
`V'`, and partial hypergraphs with nonempty vertex set) are subtree
hypergraphs. -/
@[bretto "B4.6-prop" (page := 67) (status := proved) (fidelity := strengthenedHyp)
  (note := "totally balanced form; explicit nonempty-vertex and nonempty-edge standing hypotheses")]
theorem IsTotallyBalanced.forall_subhypergraph_isSubtreeHypergraph
    {H : MultiHypergraph V ι} [DecidableEq ι] (hbal : H.IsTotallyBalanced)
    (hne : ∀ i, (H.edge i).Nonempty) :
    (∀ (V' : Finset V) (hV' : V' ⊆ H.verts), V'.Nonempty →
        (H.subhypergraph V' hV').IsSubtreeHypergraph) ∧
      (∀ J : Finset ι, (H.partialHypergraph J).verts.Nonempty →
        (H.partialHypergraph J).IsSubtreeHypergraph) := by
  constructor
  · intro V' hV' hv'
    have htot : (H.subhypergraph V' hV').IsTotallyBalanced :=
      hbal.subhypergraph V' hV'
    have hne' : ∀ j : {i // i ∈ H.subhypergraphIndices V'},
        ((H.subhypergraph V' hV').edge j).Nonempty := fun j => hne j.val
    exact htot.isSubtreeHypergraph hv' hne'
  · intro J hvJ
    have htot : (H.partialHypergraph J).IsTotallyBalanced :=
      hbal.partialHypergraph J
    have hne' : ∀ j : ↥J, ((H.partialHypergraph J).edge j).Nonempty :=
      fun j => hne j.val
    exact htot.isSubtreeHypergraph hvJ hne'

/-- Proposition 4.7 (§4.3, p. 67): `H` is totally balanced if and only if all
its partial hypergraphs (the book's edge-subfamily subhypergraphs) with
nonempty vertex set are dual subtree hypergraphs. For the forward direction,
total balancedness passes to partials and to duals, then Theorem 4.8 gives
subtree duals. For the converse, each partial is simple (when `H` is simple)
and dual subtree, hence `α`-acyclic; Theorem 4.13(a)⇔(c) gives total
balancedness. -/
@[bretto "B4.7-prop" (page := 67) (status := proved) (fidelity := strengthenedHyp)
  (note := "iff for all partial hypergraphs with nonempty verts; simple standing hypothesis for the converse; cf. ERRATA E1")]
theorem isTotallyBalanced_iff_forall_partial_isDualSubtreeHypergraph
    {H : MultiHypergraph V ι} [DecidableEq ι] (hsimple : H.IsSimpleHypergraph) :
    H.IsTotallyBalanced ↔
      ∀ J : Finset ι, (H.partialHypergraph J).verts.Nonempty →
        (H.partialHypergraph J).IsDualSubtreeHypergraph := by
  classical
  constructor
  · intro hbal J hvJ
    let HJ := H.partialHypergraph J
    have htotJ : HJ.IsTotallyBalanced := hbal.partialHypergraph J
    have hdualTot : HJ.dual.IsTotallyBalanced :=
      (isTotallyBalanced_iff_isTotallyBalanced_dual HJ).mp htotJ
    have hvD : HJ.dual.verts.Nonempty := by
      obtain ⟨x, hx⟩ := hvJ
      have hx' : x ∈ J.biUnion H.edge := hx
      obtain ⟨j, hjJ, -⟩ := Finset.mem_biUnion.mp hx'
      exact ⟨⟨j, hjJ⟩, Finset.mem_univ _⟩
    have hneD : ∀ x : ↥HJ.verts, (HJ.dual.edge x).Nonempty := by
      intro x
      have hx' : x.val ∈ J.biUnion H.edge := x.property
      obtain ⟨j, hjJ, hxj⟩ := Finset.mem_biUnion.mp hx'
      refine ⟨⟨j, hjJ⟩, ?_⟩
      show (⟨j, hjJ⟩ : ↥J) ∈ HJ.star x.val
      simp only [MultiHypergraph.star, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hxj
    exact IsTotallyBalanced.isSubtreeHypergraph hdualTot hvD hneD
  · intro hall
    have hallAlpha : ∀ J : Finset ι, (H.partialHypergraph J).IsAlphaAcyclic := by
      intro J
      let HJ := H.partialHypergraph J
      have hsimpleJ : HJ.IsSimpleHypergraph :=
        isSimpleHypergraph_partialHypergraph hsimple J
      by_cases hvJ : HJ.verts.Nonempty
      · exact isAlphaAcyclic_of_isSimpleHypergraph_of_isDualSubtreeHypergraph
          HJ hsimpleJ (hall J hvJ)
      · rw [Finset.not_nonempty_iff_eq_empty] at hvJ
        exact isAlphaAcyclic_of_verts_empty hsimpleJ hvJ
    have hβ : H.IsBetaAcyclic :=
      (isBetaAcyclic_iff_forall_subhypergraph_isAlphaAcyclic H hsimple).mpr
        hallAlpha
    intro x len pd hlen
    have hnot : ¬ pd.IsBetaCycle := hβ pd
    exact (cycleHasTriple_iff_tripleVerts pd).mpr
      ((not_isBetaCycle_iff_tripleVerts hlen pd).mp hnot)

end MultiHypergraph

end Bretto
