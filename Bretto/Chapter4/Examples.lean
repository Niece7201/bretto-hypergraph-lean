import Bretto.Chapter4.Basic
import Bretto.Chapter2.Examples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000

/-!
# Chapter 4 examples (§§4.1–4.3)

Tests: interval enumerations for Fig. 1.4 and the path example, total
unimodularity of Fig. 1.4 (by bounded `decide`), non-unimodularity of Fano
(a `3 × 3` subdeterminant `−2`), discrepancies, the Fano odd cycle
witnessing non-balancedness, and §§4.4–4.6 guards (normality of the trivial
hypergraph, articulation/Graham reduction for the single edge, the Fano
`β`-cycle, one-node tree/hypertree decompositions, planarity of the trivial
hypergraph).
-/

namespace Bretto.Examples

open MultiHypergraph

/-! ## §4.1: interval enumerations -/

/-- The ordering `3, 2, 0, 1, 4` of the Fig. 1.4 vertices, making all three
hyperedges intervals. -/
def figEnum : Fin 5 ≃ ↥figHypergraph.verts where
  toFun i := ⟨![3, 2, 0, 1, 4] i, Finset.mem_univ _⟩
  invFun x := ![2, 3, 1, 0, 4] x.val
  left_inv := by
    intro i
    fin_cases i <;> rfl
  right_inv := by
    intro x
    fin_cases x <;> rfl

example : figHypergraph.IsIntervalHypergraph := by
  refine ⟨figEnum, ?_⟩
  intro i
  fin_cases i
  · exact ⟨⟨1, by decide⟩, ⟨3, by decide⟩, by decide,
      fun k => by fin_cases k <;> decide⟩
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide,
      fun k => by fin_cases k <;> decide⟩
  · exact ⟨⟨2, by decide⟩, ⟨4, by decide⟩, by decide,
      fun k => by fin_cases k <;> decide⟩

/-- The identity ordering of the path example. -/
def idEnum3 : Fin 3 ≃ ↥(Finset.univ : Finset (Fin 3)) where
  toFun i := ⟨i, Finset.mem_univ i⟩
  invFun x := x.val
  left_inv := fun _ => rfl
  right_inv := fun _x => Subtype.ext rfl

example : pathExample.IsIntervalHypergraph := by
  refine ⟨idEnum3, ?_⟩
  intro i
  fin_cases i
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide,
      fun k => by fin_cases k <;> decide⟩
  · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide,
      fun k => by fin_cases k <;> decide⟩
  · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide,
      fun k => by fin_cases k <;> decide⟩

-- Fano is not an interval hypergraph (it is not Helly, by §2.2; cf. Thm 4.3).

example : ¬fanoHypergraph.IsIntervalHypergraph := by
  intro h
  have hnot : ¬fanoHypergraph.IsHelly := by
    unfold MultiHypergraph.IsHelly MultiHypergraph.IsIntersectingFamily
      MultiHypergraph.commonIntersection
    decide
  exact hnot (IsIntervalHypergraph.isHelly h ⟨0, Finset.mem_univ 0⟩)

/-! ## §4.2: unimodularity and discrepancy -/

set_option maxHeartbeats 0 in
example : figHypergraph.IsUnimodularHypergraph := by
  refine ⟨figEnum, Equiv.refl _, ?_⟩
  intro k r c hr hc
  have hk3 : k ≤ 3 := by
    have h := Fintype.card_le_of_injective c hc
    simp only [Fintype.card_fin] at h
    exact h
  have hall : ∀ (r : Fin k → Fin figHypergraph.verts.card)
      (c : Fin k → Fin (Fintype.card (Fin 3))), Function.Injective r →
      Function.Injective c →
      ((figHypergraph.incidenceMatrixInt figEnum (Equiv.refl _)).submatrix r c).det = 0 ∨
      ((figHypergraph.incidenceMatrixInt figEnum (Equiv.refl _)).submatrix r c).det = 1 ∨
      ((figHypergraph.incidenceMatrixInt figEnum (Equiv.refl _)).submatrix r c).det = -1 := by
    interval_cases k <;> decide
  exact hall r c hr hc

example : ¬fanoHypergraph.IsUnimodularHypergraph := by
  classical
  intro hTU
  obtain ⟨ev, ei, hTU⟩ := hTU
  have hr : Function.Injective
      (fun i => ev.symm ⟨![0, 1, 2] i, Finset.mem_univ _⟩) := by
    intro a b hab
    apply Fin.ext
    have h2 := congrArg (fun z => (ev z).val) hab
    simp only [Equiv.apply_symm_apply] at h2
    fin_cases a <;> fin_cases b <;> simp_all
  have hc : Function.Injective (fun j => ei.symm (![0, 2, 3] j)) := by
    intro a b hab
    apply Fin.ext
    have h2 := congrArg ei hab
    simp only [Equiv.apply_symm_apply] at h2
    fin_cases a <;> fin_cases b <;> simp_all
  have hdet := hTU 3 _ _ hr hc
  have hval : ∀ t, (ev (ev.symm ⟨![0, 1, 2] t, Finset.mem_univ _⟩)).val =
      ![0, 1, 2] t :=
    fun t => by rw [Equiv.apply_symm_apply]
  have hdet2 : ((fanoHypergraph.incidenceMatrixInt ev ei).submatrix
      (fun i => ev.symm ⟨![0, 1, 2] i, Finset.mem_univ _⟩)
      (fun j => ei.symm (![0, 2, 3] j))).det = -2 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, incidenceMatrixInt,
      Equiv.apply_symm_apply]
    simp [fanoHypergraph, fanoEdge]
  rw [hdet2] at hdet
  norm_num at hdet

example : singleEdge2.discrepancy = 0 := by decide

example : figHypergraph.discrepancy = 1 := by decide

example : fanoHypergraph.discrepancy = 3 := by decide

/-! ## §4.3: Fano is not balanced -/

/-- The odd cycle `0, e₀, 1, e₃, 4, e₁, 0` in the Fano hypergraph. -/
def fanoCycle : fanoHypergraph.PathData 0 0 3 where
  vertex := ![0, 1, 4, 0]
  edgeAt := ![0, 3, 1]
  vertex_zero := rfl
  vertex_last := rfl
  mem_edge := by
    intro k
    fin_cases k <;> decide
  vertex_distinct := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp_all
  edge_injective := by
    intro p q h
    fin_cases p <;> fin_cases q <;> revert h <;> decide

example : ¬fanoHypergraph.IsBalanced := by
  intro hbal
  obtain ⟨t, ht⟩ := hbal fanoCycle ⟨1, rfl⟩ (by norm_num)
  fin_cases t <;> revert ht <;> decide

/-! ## §4.4: the trivial hypergraph is normal -/

example : trivialHypergraph.IsNormalHypergraph := by
  intro J
  have hJ : J = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i
    exact Fin.elim0 i
  subst hJ
  unfold MultiHypergraph.HasHyperedgeColoringProperty
  apply le_antisymm
  · exact chromaticIndex_min _
      ⟨fun i => (Finset.notMem_empty _ i.property).elim,
        fun i => (Finset.notMem_empty _ i.property).elim⟩
  · simp [MultiHypergraph.maxStarCard, MultiHypergraph.partialHypergraph]

/-! ## §4.5: articulation, Graham reduction, cycles, decompositions -/

example : singleEdge2.IsArticulationSet {0, 1} := by
  exact ⟨by decide, ⟨0, 0, by decide⟩, Or.inl (by decide)⟩

example : GrahamReducible singleEdge2 := by
  refine GrahamReducible.deleteVertex (x := 0) (by decide) (by decide) ?_
  refine GrahamReducible.deleteVertex (x := 1) (by decide) (by decide) ?_
  refine GrahamReducible.done ?_
  intro i
  fin_cases i
  decide

example : singleEdge2.IsBetaAcyclic := by
  intro x len pd hpd
  have hle := Fintype.card_le_of_injective pd.edgeAt pd.edge_injective
  simp only [Fintype.card_fin] at hle
  obtain ⟨h3, -⟩ := hpd
  omega

example : singleEdge2.IsGammaAcyclic := by
  intro x len pd hpd
  have hle := Fintype.card_le_of_injective pd.edgeAt pd.edge_injective
  simp only [Fintype.card_fin] at hle
  obtain ⟨h3, -⟩ := hpd
  omega

example : singleEdge2.IsChordal := by
  intro x len pd hlen
  have hle := Fintype.card_le_of_injective pd.edgeAt pd.edge_injective
  simp only [Fintype.card_fin] at hle
  omega

example : singleEdge2.IsArboreal := by
  constructor
  · intro J _
    have hall : ∀ J' : Finset (Fin 1), J' = ∅ ∨ J' = {0} := by decide
    have hJcases : J = ∅ ∨ J = {0} := hall J
    refine ⟨0, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    intro j
    rcases hJcases with rfl | rfl
    · exact absurd j.property (Finset.notMem_empty _)
    · have hj : j.val = 0 := Finset.mem_singleton.mp j.property
      rw [hj]
      decide
  · intro x len pd hlen
    have hle := Fintype.card_le_of_injective pd.edgeAt pd.edge_injective
    simp only [Fintype.card_fin] at hle
    omega

/-- The Fano cycle `0, e₀, 1, e₃, 4, e₁, 0` is a `β`-cycle: each of its
vertices lies in exactly its two incident cycle edges (Fig. 4.8 pattern). -/
theorem fanoCycle_isBetaCycle : fanoCycle.IsBetaCycle := by
  refine ⟨by norm_num, ?_⟩
  intro i j hmem
  fin_cases i <;> fin_cases j <;> revert hmem <;> decide

example : ¬fanoHypergraph.IsBetaAcyclic :=
  fun h => h fanoCycle fanoCycle_isBetaCycle

example : ¬fanoHypergraph.IsGammaAcyclic :=
  fun h => h fanoCycle fanoCycle_isBetaCycle.isGammaCycle

/-- The one-node tree-decomposition of the single edge: the unique bag is
the whole vertex set. -/
def singleEdgeTreeDecomp : TreeDecomposition singleEdge2 where
  node := Fin 1
  tree := SimpleGraph.pathGraph 1
  isTree := SimpleGraph.isTree_pathGraph.mpr (by norm_num)
  root := 0
  bag := fun _ => {0, 1}
  covers := fun i => ⟨0, by fin_cases i; exact Finset.Subset.rfl⟩
  connected := by
    intro x hx
    refine ⟨0, hx, ?_⟩
    intro u v _ _
    have huv : u = v := Subsingleton.elim u v
    subst huv
    exact ⟨SimpleGraph.Walk.nil, by
      intro w hw
      simp only [SimpleGraph.Walk.support_nil] at hw
      obtain rfl := List.mem_singleton.mp hw
      exact hx⟩

example : singleEdge2.treewidth ≤ 1 := by
  have h := treewidth_le singleEdgeTreeDecomp
  have hwidth : singleEdgeTreeDecomp.width = 1 := by decide
  omega

/-- The one-node hypertree-decomposition of the single edge, with
`C = {e₀}` and `B = e₀` (the shape in Proposition 4.11). -/
def singleEdgeHypertreeDecomp : HypertreeDecomposition singleEdge2 where
  decomp := singleEdgeTreeDecomp
  cover := fun _ => {0}
  bag_subset := fun _t _x hx =>
    Finset.mem_biUnion.mpr ⟨0, Finset.mem_singleton_self 0, hx⟩
  subtree_subset := by
    intro t x hx
    have hx2 := (Finset.mem_inter.mp hx).2
    simp only [TreeDecomposition.subtreeBagUnion, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx2
    obtain ⟨s, -, hxs⟩ := hx2
    exact hxs

example : singleEdge2.hypertreeWidth ≤ 1 := by
  have h := hypertreeWidth_le singleEdgeHypertreeDecomp
  have hwidth : singleEdgeHypertreeDecomp.width = 1 := by decide
  omega

/-! ## §4.6: the trivial hypergraph is planar -/

example : trivialHypergraph.IsPlanarHypergraph := by
  refine ⟨fun _ => 0, fun q => Fin.elim0 q.1, ?_, ?_⟩
  · intro a b _
    cases a with
    | inl x =>
        cases b with
        | inl y => exact congrArg Sum.inl (Subsingleton.elim x y)
        | inr y => exact Fin.elim0 y
    | inr x => exact Fin.elim0 x
  · intro q
    exact Fin.elim0 q.1

/-! ## §4.3: the 4-cycle, balanced but not totally balanced nor subtree -/

/-- The 4-cycle graph `C₄` as a hypergraph: edges `{0,1}, {1,2}, {2,3}, {3,0}`.
It is balanced (no odd cycles) but not totally balanced, and not a subtree
hypergraph — the counterexample to Theorem 4.8 for plain balanced
hypergraphs (`docs/ERRATA.md` E1). -/
def cycle4Graph : MultiHypergraph (Fin 4) (Fin 4) where
  verts := Finset.univ
  edge := ![{0, 1}, {1, 2}, {2, 3}, {3, 0}]
  edge_subset_verts := fun _i => Finset.subset_univ _

theorem cycle4Graph_isGraph : cycle4Graph.IsGraph := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide
  · intro i
    unfold MultiHypergraph.IsLoop
    fin_cases i <;> decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide

theorem cycle4Graph_isTriangleFree : cycle4Graph.IsTriangleFree := by
  unfold MultiHypergraph.IsTriangleFree
  decide

/-- The 4-cycle `0, e₀, 1, e₁, 2, e₂, 3, e₃, 0` in `C₄`. -/
def cycle4Cycle : cycle4Graph.PathData 0 0 4 where
  vertex := ![0, 1, 2, 3, 0]
  edgeAt := ![0, 1, 2, 3]
  vertex_zero := rfl
  vertex_last := rfl
  mem_edge := by
    intro k
    fin_cases k <;> decide
  vertex_distinct := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp_all
  edge_injective := by
    intro p q h
    fin_cases p <;> fin_cases q <;> simp_all

theorem cycle4Graph_isBalanced : cycle4Graph.IsBalanced := by
  intro x len pd hodd hlen
  exfalso
  have hmem : ∀ k : Fin len, pd.vertex k.castSucc ∈ cycle4Graph.verts := by
    intro k
    exact cycle4Graph.edge_subset_verts _ (pd.mem_edge k).1
  have hinj : Function.Injective
      (fun k : Fin len => (⟨pd.vertex k.castSucc, hmem k⟩ :
        ↥cycle4Graph.verts)) := by
    intro a b hab
    have hval : pd.vertex a.castSucc = pd.vertex b.castSucc :=
      congrArg Subtype.val hab
    rcases pd.vertex_distinct a.castSucc b.castSucc hval with h | h | h
    · have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc] at hv
      exact Fin.ext hv
    · have hv := congrArg Fin.val h.2
      simp only [Fin.val_castSucc, Fin.val_last] at hv
      have hb := b.isLt
      omega
    · have hv := congrArg Fin.val h.1
      simp only [Fin.val_castSucc, Fin.val_last] at hv
      have ha := a.isLt
      omega
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  have hvcard : cycle4Graph.verts.card = 4 := by decide
  rw [hvcard] at hle
  obtain ⟨m, hm⟩ := hodd
  have hlen3 : len = 3 := by omega
  subst hlen3
  have pair_eq : ∀ {a b : Fin 4} {i : Fin 4}, a ∈ cycle4Graph.edge i →
      b ∈ cycle4Graph.edge i → a ≠ b → cycle4Graph.edge i = {a, b} := by
    intro a b i ha hb hab
    have hsub : ({a, b} : Finset (Fin 4)) ⊆ cycle4Graph.edge i := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb
    have hcard : (cycle4Graph.edge i).card ≤ ({a, b} : Finset (Fin 4)).card := by
      rw [cycle4Graph_isGraph.card_eq_two i, Finset.card_pair hab]
    exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
  have hne : ∀ {p q : Fin 4}, p ≠ Fin.last 3 → q ≠ Fin.last 3 → p ≠ q →
      pd.vertex p ≠ pd.vertex q := by
    intro p q hp3 hq3 hpq hpv
    rcases pd.vertex_distinct p q hpv with h | h | h
    · exact hpq h
    · exact hq3 h.2
    · exact hp3 h.1
  have hvlast : pd.vertex (Fin.last 3) = pd.vertex 0 := by
    rw [pd.vertex_last, pd.vertex_zero]
  have he0 : cycle4Graph.edge (pd.edgeAt 0) =
      {pd.vertex 0, pd.vertex 1} :=
    pair_eq (pd.mem_edge ⟨0, by decide⟩).1 (pd.mem_edge ⟨0, by decide⟩).2
      (hne (p := (0 : Fin 4)) (q := (1 : Fin 4)) (by decide) (by decide)
        (by decide))
  have he1 : cycle4Graph.edge (pd.edgeAt 1) =
      {pd.vertex 1, pd.vertex 2} :=
    pair_eq (pd.mem_edge ⟨1, by decide⟩).1 (pd.mem_edge ⟨1, by decide⟩).2
      (hne (p := (1 : Fin 4)) (q := (2 : Fin 4)) (by decide) (by decide)
        (by decide))
  have hv0mem : pd.vertex 0 ∈ cycle4Graph.edge (pd.edgeAt 2) := by
    rw [← hvlast]
    exact (pd.mem_edge ⟨2, by decide⟩).2
  have he2 : cycle4Graph.edge (pd.edgeAt 2) =
      {pd.vertex 2, pd.vertex 0} :=
    pair_eq (pd.mem_edge ⟨2, by decide⟩).1 hv0mem
      (hne (p := (2 : Fin 4)) (q := (0 : Fin 4)) (by decide) (by decide)
        (by decide))
  refine cycle4Graph_isTriangleFree _ (cycle4Graph.edge_subset_verts _
    (pd.mem_edge ⟨0, by decide⟩).1) _ (cycle4Graph.edge_subset_verts _
    (pd.mem_edge ⟨0, by decide⟩).2) _ (cycle4Graph.edge_subset_verts _
    (pd.mem_edge ⟨2, by decide⟩).1)
    (hne (p := (0 : Fin 4)) (q := (1 : Fin 4)) (by decide) (by decide)
      (by decide))
    (hne (p := (0 : Fin 4)) (q := (2 : Fin 4)) (by decide) (by decide)
      (by decide))
    (hne (p := (1 : Fin 4)) (q := (2 : Fin 4)) (by decide) (by decide)
      (by decide)) ?_
  exact ⟨⟨pd.edgeAt 0, he0⟩, ⟨pd.edgeAt 2, he2.trans (Finset.pair_comm _ _)⟩,
    ⟨pd.edgeAt 1, he1⟩⟩

theorem cycle4Graph_not_isTotallyBalanced :
    ¬cycle4Graph.IsTotallyBalanced := by
  intro htot
  obtain ⟨t, ht⟩ := htot cycle4Cycle (by norm_num)
  fin_cases t <;> revert ht <;> decide

theorem cycle4Graph_not_isSubtreeHypergraph :
    ¬cycle4Graph.IsSubtreeHypergraph := by
  rintro ⟨Γ, hΓ, hΓedge⟩
  have key : ∀ {a b : Fin 4} {i : Fin 4}, cycle4Graph.edge i = {a, b} →
      a ≠ b → Γ.Adj ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩ := by
    intro a b i hi hab
    obtain ⟨-, hwalk⟩ := hΓedge i
    obtain ⟨p, hp⟩ := hwalk ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩
      (by rw [hi]; exact Finset.mem_insert_self a {b})
      (by rw [hi]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have walk_adj : ∀ {u v : ↥cycle4Graph.verts} (q : Γ.Walk u v),
        (∀ w ∈ q.support, w.val ∈ ({a, b} : Finset (Fin 4))) →
        u.val = a → v.val = b → Γ.Adj u v := by
      intro u v q
      induction q with
      | nil =>
          intro _ hu hv
          exact absurd (hu.symm.trans hv) hab
      | cons hadj q ih =>
          rename_i u w v
          intro hsupp hu hv
          have hw : w.val ∈ ({a, b} : Finset (Fin 4)) := by
            apply hsupp
            simp [SimpleGraph.Walk.support_cons]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw
          · have hwu : w = u := Subtype.ext (hw.trans hu.symm)
            subst hwu
            refine ih (fun z hz => hsupp z ?_) hw hv
            simp [SimpleGraph.Walk.support_cons, hz]
          · have hwv : w = v := Subtype.ext (hw.trans hv.symm)
            subst hwv
            exact hadj
    exact walk_adj p (fun w hw => hi ▸ hp w hw) rfl rfl
  have h01 : Γ.Adj ⟨0, Finset.mem_univ 0⟩ ⟨1, Finset.mem_univ 1⟩ :=
    key (i := 0) (by decide) (by decide)
  have h12 : Γ.Adj ⟨1, Finset.mem_univ 1⟩ ⟨2, Finset.mem_univ 2⟩ :=
    key (i := 1) (by decide) (by decide)
  have h23 : Γ.Adj ⟨2, Finset.mem_univ 2⟩ ⟨3, Finset.mem_univ 3⟩ :=
    key (i := 2) (by decide) (by decide)
  have h30 : Γ.Adj ⟨3, Finset.mem_univ 3⟩ ⟨0, Finset.mem_univ 0⟩ :=
    key (i := 3) (by decide) (by decide)
  set cyc : Γ.Walk ⟨0, Finset.mem_univ 0⟩ ⟨0, Finset.mem_univ 0⟩ :=
    SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12
      (SimpleGraph.Walk.cons h23 (SimpleGraph.Walk.cons h30
        SimpleGraph.Walk.nil))) with hcyc
  have hcyc_isCycle : cyc.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, by simp [hcyc], ?_⟩
    · refine ⟨?_⟩
      simp only [hcyc, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
      decide
    · simp only [hcyc, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil]
      decide
  exact hΓ.isAcyclic cyc hcyc_isCycle

/-! ## Audit counterexamples (improvement_plan §2.2)

Degenerate hypergraphs showing that the hypotheses added in
`Bretto/Chapter4/Statements.lean` by the §2.2 audit are necessary. -/

/-- Edgeless on one vertex: balanced (vacuously) but not conformal, since
the unique maximal 2-section clique `{x}` is not a hyperedge. This is why
Proposition 4.5's conformal part needs `IsWithoutIsolatedVertex`. -/
def edgelessOneVertex : MultiHypergraph (Fin 1) (Fin 0) where
  verts := Finset.univ
  edge := Fin.elim0
  edge_subset_verts := by
    intro i
    exact Fin.elim0 i

example : edgelessOneVertex.IsBalanced := by
  intro x len pd _ _
  exact Fin.elim0 (pd.edgeAt ⟨0, by omega⟩)

example : ¬ edgelessOneVertex.IsConformal := by
  intro hconf
  have hmax : edgelessOneVertex.IsMaximalTwoSectionClique Finset.univ := by
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · intro x _ y _ hxy
      exact absurd (Subsingleton.elim x y) hxy
    · intro C' _ _
      exact Finset.subset_univ _
  obtain ⟨i, -⟩ := hconf _ hmax
  exact Fin.elim0 i

/-- Edges `{0,1,3}` and `{0,1,2}`: simple and β-acyclic (two edges allow no
cycle of length ≥ 3), but the *induced* subhypergraph on `{0,1,2}` has edges
`{0,1} ⊆ {0,1,2}`, hence is not simple and not α-acyclic. This refutes the
induced reading of Theorem 4.13(c); the statement uses Bretto's
subhypergraph (contained edges) instead. -/
def betaInducedCounterexample : MultiHypergraph (Fin 4) (Fin 2) where
  verts := Finset.univ
  edge := ![{0, 1, 3}, {0, 1, 2}]
  edge_subset_verts := by
    intro i
    exact Finset.subset_univ _

example : betaInducedCounterexample.IsSimpleHypergraph := by
  unfold MultiHypergraph.IsSimpleHypergraph
  decide

example : betaInducedCounterexample.IsBetaAcyclic := by
  intro x len pd hbeta
  have hcard := Fintype.card_le_of_injective pd.edgeAt pd.edge_injective
  simp at hcard
  have h3 : 3 ≤ len := hbeta.1
  omega

example : ¬ (∀ (V' : Finset (Fin 4)) (hV' : V' ⊆ betaInducedCounterexample.verts),
    (betaInducedCounterexample.induced V' hV').IsAlphaAcyclic) := by
  intro hall
  have hα := hall {0, 1, 2} (Finset.subset_univ _)
  have hsub : (betaInducedCounterexample.induced {0, 1, 2}
        (Finset.subset_univ _)).edge ⟨0, by decide⟩ ⊆
      (betaInducedCounterexample.induced {0, 1, 2}
        (Finset.subset_univ _)).edge ⟨1, by decide⟩ := by
    decide
  have heq := hα.1 ⟨0, by decide⟩ ⟨1, by decide⟩ hsub
  have h01 : (0 : Fin 2) = 1 := congrArg Subtype.val heq
  exact absurd h01 (by decide)

/-- A single empty edge: not a subtree hypergraph and not conformal, but
Helly, with chordal line graph, and co-arboreal. This is why Theorem 2.2
and the co-arboreal characterization need the nonempty-edge hypothesis. -/
def emptyEdgeHypergraph : MultiHypergraph (Fin 1) (Fin 1) where
  verts := Finset.univ
  edge := fun _ => ∅
  edge_subset_verts := by
    intro i
    simp

example : ¬ emptyEdgeHypergraph.IsSubtreeHypergraph := by
  intro hsubtree
  obtain ⟨_, -, h⟩ := hsubtree
  exact Finset.not_nonempty_empty (h 0).1

example : emptyEdgeHypergraph.IsHelly := by
  intro J hJ
  by_cases h0J : (0 : Fin 1) ∈ J
  · exfalso
    have := hJ 0 h0J 0 h0J
    simp [emptyEdgeHypergraph] at this
  · have hJ0 : J = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have : x = 0 := Subsingleton.elim x 0
      subst this
      exact h0J hx
    subst hJ0
    exact ⟨0, by simp [MultiHypergraph.commonIntersection, emptyEdgeHypergraph]⟩

example : (emptyEdgeHypergraph.lineGraph).IsChordal := by
  intro x len pd _
  have hidx := (pd.edgeAt ⟨0, by omega⟩).property
  simp [emptyEdgeHypergraph, MultiHypergraph.lineGraph] at hidx

example : emptyEdgeHypergraph.IsCoArboreal := by
  constructor
  · intro J hJ
    by_cases hJ0 : J.Nonempty
    · exfalso
      obtain ⟨i, hi⟩ := hJ0
      have hcontra := hJ i hi i hi
      simp [MultiHypergraph.dual, MultiHypergraph.star,
        emptyEdgeHypergraph] at hcontra
    · rw [Finset.not_nonempty_iff_eq_empty] at hJ0
      subst hJ0
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro j
      exact absurd j.property (Finset.notMem_empty _)
  · intro x len pd hlen
    have hcard := Fintype.card_le_of_injective pd.edgeAt pd.edge_injective
    simp [emptyEdgeHypergraph] at hcard
    omega

example : ¬ emptyEdgeHypergraph.IsConformal := by
  intro hconf
  have hmax : emptyEdgeHypergraph.IsMaximalTwoSectionClique Finset.univ := by
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · intro x _ y _ hxy
      exact absurd (Subsingleton.elim x y) hxy
    · intro C' _ _
      exact Finset.subset_univ _
  obtain ⟨i, hi⟩ := hconf _ hmax
  simp [emptyEdgeHypergraph] at hi

/-- No vertices, no edges: α-acyclic and normal hold vacuously, but the
dual is not a subtree hypergraph, there is no singleton-bag hypertree
decomposition, and Helly fails. This is why Theorem 4.12(a⇔b),
Proposition 4.11 and Proposition 4.9 need `verts.Nonempty`. -/
def emptyVertsNoEdges : MultiHypergraph (Fin 1) (Fin 0) where
  verts := ∅
  edge := Fin.elim0
  edge_subset_verts := by
    intro i
    exact Fin.elim0 i

example : emptyVertsNoEdges.IsAlphaAcyclic := by
  refine ⟨fun i => Fin.elim0 i, ?_⟩
  intro V' _ _ hidx
  have hI : emptyVertsNoEdges.inducedIndices V' = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i _
    exact Fin.elim0 i
  have hT : emptyVertsNoEdges.inducedTraceSet V' = ∅ := by
    simp [inducedTraceSet, hI]
  obtain ⟨⟨s, hs⟩⟩ := hidx
  have hs' : s ∈ (∅ : Finset (Finset (Fin 1))) := by
    simp [maximalInducedTraces, hT] at hs
  exact False.elim (Finset.notMem_empty s hs')

example : ¬ (emptyVertsNoEdges.dual).IsSubtreeHypergraph := by
  rintro ⟨Γ, hΓ, -⟩
  obtain ⟨⟨x, -⟩⟩ := hΓ.connected.nonempty
  exact Fin.elim0 x

example : ¬ ∃ d : HypertreeDecomposition emptyVertsNoEdges,
    ∀ t, ∃ e : Fin 0, d.cover t = {e} ∧
      d.decomp.bag t = emptyVertsNoEdges.edge e := by
  rintro ⟨d, hd⟩
  obtain ⟨e, -⟩ := hd d.decomp.root
  exact Fin.elim0 e

example : emptyVertsNoEdges.IsNormalHypergraph := by
  intro J
  have hJ : J = ∅ :=
    Finset.eq_empty_of_forall_notMem (fun x hx => Fin.elim0 x)
  subst hJ
  unfold MultiHypergraph.HasHyperedgeColoringProperty
  apply le_antisymm
  · apply le_trans (MultiHypergraph.chromaticIndex_min _ (k := 0) ?_)
      (Nat.zero_le _)
    refine ⟨fun i => Fin.elim0 i.val, ?_⟩
    intro i
    exact Fin.elim0 i.val
  · unfold MultiHypergraph.maxStarCard
    simp [MultiHypergraph.partialHypergraph]

example : ¬ emptyVertsNoEdges.IsHelly := by
  intro hhelly
  obtain ⟨x, hx⟩ := hhelly ∅ (by intro i hi; simp at hi)
  exact Finset.notMem_empty x (Finset.mem_filter.mp hx).1

/-- A single triple edge: `χ = 2` but `ω ≤ 1`, hence not perfect. This is
why Theorem 4.9 (Perfect Graph Theorem) needs the `IsGraph` hypothesis:
its complement is the complete graph `K₃`. -/
def tripleEdgeHypergraph : MultiHypergraph (Fin 3) (Fin 1) where
  verts := Finset.univ
  edge := fun _ => Finset.univ
  edge_subset_verts := by
    intro i
    exact Finset.subset_univ _

theorem tripleEdgeHypergraph_chromaticNumber :
    tripleEdgeHypergraph.chromaticNumber = 2 := by
  have hle : tripleEdgeHypergraph.chromaticNumber ≤ 2 := by
    apply tripleEdgeHypergraph.chromaticNumber_min (k := 2)
    refine ⟨fun x => if x = 2 then 1 else 0, ?_⟩
    intro i _
    exact ⟨0, by simp [tripleEdgeHypergraph], 2, by simp [tripleEdgeHypergraph],
      by decide⟩
  have hne0 : tripleEdgeHypergraph.chromaticNumber ≠ 0 := by
    intro h0
    have hspec := tripleEdgeHypergraph.chromaticNumber_spec
      ⟨0, Finset.mem_univ 0⟩
    rw [h0] at hspec
    obtain ⟨c, -⟩ := hspec
    exact Fin.elim0 (c 0)
  have hne1 : tripleEdgeHypergraph.chromaticNumber ≠ 1 := by
    intro h1
    have hspec := tripleEdgeHypergraph.chromaticNumber_spec
      ⟨0, Finset.mem_univ 0⟩
    rw [h1] at hspec
    obtain ⟨c, hc⟩ := hspec
    obtain ⟨x, -, y, -, hxy⟩ := hc 0 (by decide)
    exact hxy (Subsingleton.elim _ _)
  omega

theorem tripleEdgeHypergraph_cliqueNumber_le_one :
    tripleEdgeHypergraph.cliqueNumber ≤ 1 := by
  classical
  unfold MultiHypergraph.cliqueNumber
  apply Finset.sup_le
  intro C hC
  by_contra hgt
  push Not at hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨-, hcpair⟩ := (Finset.mem_filter.mp hC).2
  obtain ⟨i, hi⟩ := hcpair x hx y hy hxy
  have hcard : (tripleEdgeHypergraph.edge i).card =
      ({x, y} : Finset (Fin 3)).card := by rw [hi]
  simp [tripleEdgeHypergraph, Finset.card_pair hxy] at hcard


example : ¬ tripleEdgeHypergraph.IsPerfectGraph := by
  intro hperf
  have h := hperf Finset.univ (Finset.subset_univ _)
  -- The induced subhypergraph on all vertices: χ = 2, ω ≤ 1.
  have hχle : (tripleEdgeHypergraph.induced Finset.univ
      (Finset.subset_univ _)).chromaticNumber ≤ 2 := by
    apply chromaticNumber_min
    exact ⟨fun x => if x = 2 then 1 else 0, by decide⟩
  have hχne : (tripleEdgeHypergraph.induced Finset.univ
      (Finset.subset_univ _)).chromaticNumber ≠ 0 ∧
      (tripleEdgeHypergraph.induced Finset.univ
        (Finset.subset_univ _)).chromaticNumber ≠ 1 := by
    constructor
    · intro h0
      have hspec := chromaticNumber_spec
        (tripleEdgeHypergraph.induced Finset.univ (Finset.subset_univ _))
        ⟨0, Finset.mem_univ 0⟩
      rw [h0] at hspec
      obtain ⟨c, -⟩ := hspec
      exact Fin.elim0 (c 0)
    · intro h1
      have hspec := chromaticNumber_spec
        (tripleEdgeHypergraph.induced Finset.univ (Finset.subset_univ _))
        ⟨0, Finset.mem_univ 0⟩
      rw [h1] at hspec
      obtain ⟨c, hc⟩ := hspec
      obtain ⟨x, -, y, -, hxy⟩ := hc ⟨0, by decide⟩ (by decide)
      exact hxy (Subsingleton.elim _ _)
  have hχ : (tripleEdgeHypergraph.induced Finset.univ
      (Finset.subset_univ _)).chromaticNumber = 2 := by omega
  have hωle : (tripleEdgeHypergraph.induced Finset.univ
      (Finset.subset_univ _)).cliqueNumber ≤ 1 := by
    classical
    unfold MultiHypergraph.cliqueNumber
    apply Finset.sup_le
    intro C hC
    by_contra hgt
    push Not at hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨-, hcpair⟩ := (Finset.mem_filter.mp hC).2
    obtain ⟨i, hi⟩ := hcpair x hx y hy hxy
    have hcard3 : ((tripleEdgeHypergraph.induced Finset.univ
        (Finset.subset_univ _)).edge i).card = 3 := by
      simp [MultiHypergraph.induced, MultiHypergraph.trace, tripleEdgeHypergraph]
    rw [hi, Finset.card_pair hxy] at hcard3
    omega
  omega

/-! ## Independent-audit counterexamples and regression examples (F1–F6, F11, F12)

The counterexamples below show the extra hypotheses in
`Bretto/Chapter4/Statements.lean` are necessary, and pin the corrected
definitions (`IsChordal` with `a ≠ b`, Sterboul length `≥ 3`). -/

/-- An edgeless hypergraph (no edge indices at all) is perfect: on a
nonempty induced subhypergraph `χ = ω = 1`, and `0 = 0` on the empty one.
Regression helper for F4 (the line graph there is edgeless). -/
theorem isPerfectGraph_of_forall_index_false {W κ : Type*} [Fintype κ] [DecidableEq W]
    (Γ : MultiHypergraph W κ)
    (hempty : ∀ _i : κ, False) : Γ.IsPerfectGraph := by
  classical
  intro V' hV'
  have hempty' : ∀ i : ↥(Γ.inducedIndices V'), False := fun i => hempty i.val
  by_cases hne : V'.Nonempty
  · have hχle : (Γ.induced V' hV').chromaticNumber ≤ 1 := by
      apply chromaticNumber_min
      exact ⟨fun _ => 0, fun i _ => (hempty' i).elim⟩
    have hχne : (Γ.induced V' hV').chromaticNumber ≠ 0 := by
      intro h0
      obtain ⟨x, hx⟩ := hne
      have hspec := chromaticNumber_spec (Γ.induced V' hV') ⟨x, hx⟩
      rw [h0] at hspec
      obtain ⟨c, -⟩ := hspec
      exact Fin.elim0 (c x)
    have hωle : (Γ.induced V' hV').cliqueNumber ≤ 1 := by
      unfold MultiHypergraph.cliqueNumber
      apply Finset.sup_le
      intro C hC
      by_contra hgt
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        Finset.one_lt_card.mp (Nat.lt_of_not_ge hgt)
      obtain ⟨i, -⟩ := (Finset.mem_filter.mp hC).2.2 x hx y hy hxy
      exact hempty' i
    have hωge : 1 ≤ (Γ.induced V' hV').cliqueNumber := by
      obtain ⟨x, hx⟩ := hne
      unfold MultiHypergraph.cliqueNumber
      calc (1 : ℕ) = ({x} : Finset W).card := by simp
        _ ≤ (Γ.induced V' hV').cliqueNumber := by
            apply Finset.le_sup (f := Finset.card)
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx),
                ⟨Finset.singleton_subset_iff.mpr hx, fun a ha b hb hab => by
                  rw [Finset.mem_singleton] at ha hb
                  exact absurd (ha.trans hb.symm) hab⟩⟩
    omega
  · have hV'0 : V' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hχ : (Γ.induced V' hV').chromaticNumber = 0 :=
      chromaticNumber_eq_zero_of_verts_empty _ hV'0
    have hω : (Γ.induced V' hV').cliqueNumber = 0 := by
      unfold MultiHypergraph.cliqueNumber
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro C hC
      have hCsub : C ⊆ V' := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
      rw [hV'0] at hCsub
      simp [Finset.subset_empty.mp hCsub]
    rw [hχ, hω]

/-- A complete graph is perfect: on every induced subhypergraph
`χ = ω = |V'|` (and `0 = 0` when `V'` is empty). Regression helper for
F11 (the complement of the triple edge is `K₃`). -/
theorem isPerfectGraph_of_isCompleteGraph {W κ : Type*} [Fintype κ] [DecidableEq W]
    {Γ : MultiHypergraph W κ} (hΓ : Γ.IsCompleteGraph) : Γ.IsPerfectGraph := by
  classical
  have hcomp : ∀ (V' : Finset W) (hV' : V' ⊆ Γ.verts),
      (Γ.induced V' hV').IsCompleteGraph := by
    intro V' hV' x hx y hy hxy
    obtain ⟨i, hi⟩ := hΓ x (hV' hx) y (hV' hy) hxy
    have hmem : i ∈ Γ.inducedIndices V' := by
      have htrace : Γ.trace V' i = {x, y} := by
        rw [MultiHypergraph.trace, hi]
        exact Finset.inter_eq_left.mpr
          (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      simp [MultiHypergraph.inducedIndices, htrace, hxy]
    refine ⟨⟨i, hmem⟩, ?_⟩
    show Γ.trace V' i = {x, y}
    rw [MultiHypergraph.trace, hi]
    exact Finset.inter_eq_left.mpr
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
  intro V' hV'
  by_cases hne : V'.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have hωle : (Γ.induced V' hV').cliqueNumber ≤ V'.card := by
      unfold MultiHypergraph.cliqueNumber
      apply Finset.sup_le
      intro C hC
      exact Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1)
    have hωge : V'.card ≤ (Γ.induced V' hV').cliqueNumber := by
      unfold MultiHypergraph.cliqueNumber
      apply Finset.le_sup (f := Finset.card)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.Subset.rfl),
          ⟨Finset.Subset.rfl, hcomp V' hV'⟩⟩
    have hχle : (Γ.induced V' hV').chromaticNumber ≤ V'.card := by
      apply chromaticNumber_min
      have hcardpos : 0 < V'.card := Finset.card_pos.mpr ⟨x0, hx0⟩
      refine ⟨fun x => if hx : x ∈ V' then Finset.equivFin V' ⟨x, hx⟩
        else ⟨0, hcardpos⟩, ?_⟩
      intro i hi
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hi
      have hxV : x ∈ V' := (Γ.induced V' hV').edge_subset_verts i hx
      have hyV : y ∈ V' := (Γ.induced V' hV').edge_subset_verts i hy
      refine ⟨x, hx, y, hy, ?_⟩
      dsimp only
      rw [dite_eq_left hxV, dite_eq_left hyV]
      intro hceq
      exact hxy (by
        have h2 := (Finset.equivFin V').injective hceq
        exact congrArg Subtype.val h2)
    have hχge : V'.card ≤ (Γ.induced V' hV').chromaticNumber := by
      obtain ⟨c, hc⟩ := chromaticNumber_spec (Γ.induced V' hV') ⟨x0, hx0⟩
      have hinj : Set.InjOn c V' := by
        intro x hx y hy hcxy
        by_contra hxy
        obtain ⟨i, hi⟩ := hcomp V' hV' x hx y hy hxy
        obtain ⟨a, ha, b, hb, hab⟩ := hc i (by rw [hi, Finset.card_pair hxy]; omega)
        rw [hi] at ha hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · exact hab hcxy
        · exact hab hcxy.symm
        · exact hab rfl
      calc V'.card ≤ (Finset.univ : Finset (Fin (Γ.induced V' hV').chromaticNumber)).card :=
            Finset.card_le_card_of_injOn c (fun x _ => Finset.mem_univ _) hinj
        _ = (Γ.induced V' hV').chromaticNumber := by
            rw [Finset.card_univ, Fintype.card_fin]
    omega
  · have hV'0 : V' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hχ : (Γ.induced V' hV').chromaticNumber = 0 :=
      chromaticNumber_eq_zero_of_verts_empty _ hV'0
    have hω : (Γ.induced V' hV').cliqueNumber = 0 := by
      unfold MultiHypergraph.cliqueNumber
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro C hC
      have hCsub : C ⊆ V' := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
      rw [hV'0] at hCsub
      simp [Finset.subset_empty.mp hCsub]
    rw [hχ, hω]

/-- The single empty edge is totally balanced (vacuously: no cycles of
length `≥ 3` exist) but not a subtree hypergraph. This is why Theorem 4.8
needs the nonempty-edge hypothesis (audit F3). -/
example : emptyEdgeHypergraph.IsTotallyBalanced := by
  intro x len pd hlen
  exfalso
  have hcard := Fintype.card_le_of_injective pd.edgeAt pd.edge_injective
  simp at hcard
  omega

/-- Regression pin for F1: with the corrected `IsChordal` (`a ≠ b`), the
4-cycle is not chordal (its only nonconsecutive pairs are the diagonals,
which are not edges). Under the old vacuous predicate it was chordal. -/
example : ¬ cycle4Graph.IsChordal := by
  intro hch
  obtain ⟨a, b, hab, hne, hadj⟩ := hch cycle4Cycle (by norm_num)
  fin_cases a <;> fin_cases b <;>
    simp [MultiHypergraph.PathData.NonconsecutiveVertices, MultiHypergraph.Adjacent,
      cycle4Cycle, cycle4Graph] at hab hne hadj
  all_goals
    obtain ⟨i, hi1, hi2⟩ := hadj
    fin_cases i <;> simp at hi1 hi2

/-- A single loop edge `{0}` on `{0, 1}`: balanced, but not conformal —
the maximal clique `{1}` at the isolated vertex `1` is not a hyperedge.
Standing-compliant witness (nonempty vertices, nonempty index type, no
empty hyperedge) that Proposition 4.5's conformal part needs the
no-isolated-vertex hypothesis (audit F12). -/
def loopPlusIsolated : MultiHypergraph (Fin 2) (Fin 1) where
  verts := Finset.univ
  edge := ![{0}]
  edge_subset_verts := fun _ => Finset.subset_univ _

example : loopPlusIsolated.IsBalanced := by
  intro x len pd _ hlen
  exfalso
  have hcard := Fintype.card_le_of_injective pd.edgeAt pd.edge_injective
  simp at hcard
  omega

example : ¬ loopPlusIsolated.IsWithoutIsolatedVertex := by
  intro h
  have h1 : (1 : Fin 2) ∈ loopPlusIsolated.edgeUnion := by
    rw [h]
    exact Finset.mem_univ _
  simp [loopPlusIsolated, MultiHypergraph.edgeUnion] at h1

example : ¬ loopPlusIsolated.IsConformal := by
  intro hconf
  have hmax : loopPlusIsolated.IsMaximalTwoSectionClique {1} := by
    refine ⟨⟨Finset.singleton_subset_iff.mpr (Finset.mem_univ _), ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    · intro C' hC' hsub x hx
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨i, hi1, -⟩ := hC'.2 1 (hsub (Finset.mem_singleton_self 1)) x hx
        (fun h => hne h.symm)
      fin_cases i
      simp [loopPlusIsolated] at hi1
  obtain ⟨i, hi⟩ := hconf _ hmax
  have h1 : (1 : Fin 2) ∈ loopPlusIsolated.edge i := by
    rw [hi]
    exact Finset.mem_singleton_self _
  fin_cases i
  simp [loopPlusIsolated] at h1

/-- Edges `∅, {0, 1}` on `{0, 1}`: Helly, with perfect (edgeless) line
graph, but not normal — the partial hypergraph on `{∅}` has `q = 1 ≠ 0 = Δ`.
This is why Proposition 4.9 needs the nonempty-edge hypothesis (audit F4);
its vertex set is nonempty, so `verts.Nonempty` alone does not suffice. -/
def emptyEdgePairHypergraph : MultiHypergraph (Fin 2) (Fin 2) where
  verts := Finset.univ
  edge := ![∅, {0, 1}]
  edge_subset_verts := fun _ => Finset.subset_univ _

example : ¬ ∀ i, (emptyEdgePairHypergraph.edge i).Nonempty := by
  intro h
  obtain ⟨x, hx⟩ := h 0
  simp [emptyEdgePairHypergraph] at hx

example : ¬ emptyEdgePairHypergraph.IsNormalHypergraph := by
  intro hnorm
  have hq := hnorm {0}
  have hΔ : (emptyEdgePairHypergraph.partialHypergraph {0}).maxStarCard = 0 := by
    unfold MultiHypergraph.maxStarCard
    simp [MultiHypergraph.partialHypergraph, emptyEdgePairHypergraph]
  have hq1 : (emptyEdgePairHypergraph.partialHypergraph {0}).chromaticIndex = 1 := by
    apply le_antisymm
    · apply chromaticIndex_min
      refine ⟨fun _ => 0, ?_⟩
      intro i j hij _
      exact absurd (Subtype.ext (by
        rw [Finset.mem_singleton.mp i.property,
          Finset.mem_singleton.mp j.property])) hij
    · by_contra hlt
      have h0 : (emptyEdgePairHypergraph.partialHypergraph {0}).chromaticIndex = 0 := by
        omega
      have hspec := chromaticIndex_spec (emptyEdgePairHypergraph.partialHypergraph {0})
      rw [h0] at hspec
      obtain ⟨c, -⟩ := hspec
      exact Fin.elim0 (c ⟨0, Finset.mem_singleton_self 0⟩)
  unfold MultiHypergraph.HasHyperedgeColoringProperty at hq
  rw [hq1, hΔ] at hq
  exact absurd hq (by decide)

example : emptyEdgePairHypergraph.IsHelly := by
  intro J hJ
  by_cases h0 : (0 : Fin 2) ∈ J
  · exfalso
    obtain ⟨x, hx⟩ := hJ 0 h0 0 h0
    have hx0 := (Finset.mem_inter.mp hx).1
    simp [emptyEdgePairHypergraph] at hx0
  · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro j
    have hj1 : j.val = 1 := by
      rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j.val with h | h
      · exact absurd (h ▸ j.property) h0
      · exact h
    rw [hj1]
    simp [emptyEdgePairHypergraph]

example : emptyEdgePairHypergraph.lineGraph.IsPerfectGraph := by
  apply isPerfectGraph_of_forall_index_false
  intro p
  have hp := p.property
  simp only [Finset.mem_filter, Finset.mem_powerset] at hp
  obtain ⟨-, -, i, j, hij, -, hinter⟩ := hp
  fin_cases i <;> fin_cases j <;> simp_all [emptyEdgePairHypergraph]

/-- The single edge `{0, 1}` on `{0, 1, 2}`: co-arboreal (its dual has a
single vertex, is Helly, and has no cycles of length `≥ 2` at all), with
all edges nonempty, but not conformal — the maximal clique `{2}` at the
isolated vertex is not a hyperedge. This is why the co-arboreal
characterization needs the no-isolated-vertex hypothesis (audit F5). -/
def coArborealCounterexample : MultiHypergraph (Fin 3) (Fin 1) where
  verts := Finset.univ
  edge := ![{0, 1}]
  edge_subset_verts := fun _ => Finset.subset_univ _

example : ∀ i, (coArborealCounterexample.edge i).Nonempty := by
  intro i
  fin_cases i
  exact ⟨0, by simp [coArborealCounterexample]⟩

example : ¬ coArborealCounterexample.IsWithoutIsolatedVertex := by
  intro h
  have h2 : (2 : Fin 3) ∈ coArborealCounterexample.edgeUnion := by
    rw [h]
    exact Finset.mem_univ _
  simp [coArborealCounterexample, MultiHypergraph.edgeUnion] at h2

example : coArborealCounterexample.IsCoArboreal := by
  constructor
  · intro J hJ
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro j
    have hj2 : j.val.val ≠ 2 := by
      intro hj2
      obtain ⟨x, hx⟩ := hJ j.val j.property j.val j.property
      have hx0 := (Finset.mem_inter.mp hx).1
      have hx0' : x = 0 := Subsingleton.elim x 0
      subst hx0'
      simp [MultiHypergraph.dual, MultiHypergraph.star,
        coArborealCounterexample, hj2] at hx0
    have hj01 : j.val.val = 0 ∨ j.val.val = 1 :=
      (by decide : ∀ x : Fin 3, x ≠ 2 → x = 0 ∨ x = 1) j.val.val hj2
    rcases hj01 with h | h <;>
      simp [MultiHypergraph.dual, MultiHypergraph.star,
        coArborealCounterexample, h]
  · intro x len pd hlen
    exfalso
    have h01 := pd.vertex_distinct ⟨0, by omega⟩ ⟨1, by omega⟩
      (Subsingleton.elim _ _)
    rcases h01 with h | h | h
    · have hv := congrArg Fin.val h
      simp at hv
    · have hv := congrArg Fin.val h.2
      simp only [Fin.val_last] at hv
      omega
    · have hv := congrArg Fin.val h.1
      simp only [Fin.val_last] at hv
      omega

example : ¬ coArborealCounterexample.IsConformal := by
  intro hconf
  have hmax : coArborealCounterexample.IsMaximalTwoSectionClique {2} := by
    refine ⟨⟨Finset.singleton_subset_iff.mpr (Finset.mem_univ _), ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    · intro C' hC' hsub x hx
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨i, hi2, -⟩ := hC'.2 2 (hsub (Finset.mem_singleton_self 2)) x hx
        (fun h => hne h.symm)
      fin_cases i
      simp [coArborealCounterexample] at hi2
  obtain ⟨i, hi⟩ := hconf _ hmax
  have h2 : (2 : Fin 3) ∈ coArborealCounterexample.edge i := by
    rw [hi]
    exact Finset.mem_singleton_self _
  fin_cases i
  simp [coArborealCounterexample] at h2

/-- A connected hypergraph on a nonempty vertex set has exactly one
connected component. -/
theorem components_card_eq_one_of_isConnected {W κ : Type*} [Fintype κ] [DecidableEq W]
    {Γ : MultiHypergraph W κ} (hconn : Γ.IsConnected) (hv : Γ.verts.Nonempty) :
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

/-- The number of connected components is at most the number of vertices. -/
theorem components_card_le_verts_card {W κ : Type*} [Fintype κ] [DecidableEq W] (Γ : MultiHypergraph W κ) :
    Γ.components.card ≤ Γ.verts.card := by
  unfold MultiHypergraph.components
  exact @Finset.card_image_le _ _ _ _ (Classical.decEq _)

/-- A hypergraph on a nonempty vertex set has at least one component. -/
theorem one_le_components_card {W κ : Type*} [Fintype κ] [DecidableEq W] {Γ : MultiHypergraph W κ}
    (hv : Γ.verts.Nonempty) : 1 ≤ Γ.components.card := by
  obtain ⟨x, hx⟩ := hv
  unfold MultiHypergraph.components
  apply Finset.card_pos.mpr
  exact ⟨Quotient.mk _ x,
    (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨x, hx, rfl⟩⟩

/-- The triangle graph `K₃` as a hypergraph: edges `{0,1}, {1,2}, {0,2}`.
It satisfies the standing assumptions of Theorem 4.12 and the book's
printed condition (d) (no cycles of length `> 3`), but is not
`α`-acyclic. This refutes Theorem 4.12(d) as printed (audit F2,
`docs/ERRATA.md` E10). -/
def triangle3 : MultiHypergraph (Fin 3) (Fin 3) where
  verts := Finset.univ
  edge := ![{0, 1}, {1, 2}, {0, 2}]
  edge_subset_verts := fun _ => Finset.subset_univ _

theorem triangle3_isSimpleHypergraph : triangle3.IsSimpleHypergraph := by
  unfold MultiHypergraph.IsSimpleHypergraph
  decide

theorem triangle3_pair_edge : ∀ x y : Fin 3, x ≠ y →
    ∃ i, triangle3.edge i = {x, y} := by
  decide

theorem triangle3_isConnected : triangle3.IsConnected := by
  intro x _ y _
  by_cases hxy : x = y
  · subst hxy
    exact ⟨0, WalkIn.zero _⟩
  · obtain ⟨i, hi⟩ := triangle3_pair_edge x y hxy
    refine ⟨1, WalkIn.succ ⟨i, ?_, ?_⟩ (WalkIn.zero _)⟩
    · rw [hi]
      exact Finset.mem_insert_self _ _
    · rw [hi]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- The 3-cycle `0, e₀, 1, e₁, 2, e₂, 0` in `K₃`. -/
def triangle3Cycle : triangle3.PathData 0 0 3 where
  vertex := ![0, 1, 2, 0]
  edgeAt := ![0, 1, 2]
  vertex_zero := rfl
  vertex_last := rfl
  mem_edge := by
    intro k
    fin_cases k <;> decide
  vertex_distinct := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp_all
  edge_injective := by
    intro p q h
    fin_cases p <;> fin_cases q <;> simp_all

example : triangle3.IsChordalHypergraph := by
  refine ⟨triangle3_isSimpleHypergraph, ?_⟩
  intro x len pd hlen
  exfalso
  have hle := Fintype.card_le_of_injective pd.edgeAt pd.edge_injective
  simp at hle
  omega

example : ¬ triangle3.IsChordalHypergraphGeThree := by
  intro h
  obtain ⟨a, b, hab, hne, -⟩ := h.2 triangle3Cycle (by norm_num)
  fin_cases a <;> fin_cases b <;>
    simp [MultiHypergraph.PathData.NonconsecutiveVertices] at hab hne

theorem triangle3_not_isAlphaAcyclic : ¬ triangle3.IsAlphaAcyclic := by
  intro hα
  have hmax : triangle3.maximalInducedTraces Finset.univ =
      ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))) := by
    decide
  set K := triangle3.reducedInduced Finset.univ (Finset.subset_univ _)
  have hclique : ∀ x ∈ K.verts, ∀ y ∈ K.verts, x ≠ y →
      ∃ u, x ∈ K.edge u ∧ y ∈ K.edge u := by
    intro x _ y _ hxy
    have hpair_mem : ({x, y} : Finset (Fin 3)) ∈
        triangle3.maximalInducedTraces Finset.univ := by
      rw [hmax]
      have hpair : ∀ x y : Fin 3, x ≠ y →
          ({x, y} : Finset (Fin 3)) ∈
            ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))) := by
        decide
      exact hpair x y hxy
    refine ⟨⟨{x, y}, hpair_mem⟩, ?_, ?_⟩
    · show x ∈ ({x, y} : Finset (Fin 3)); simp
    · show y ∈ ({x, y} : Finset (Fin 3)); simp
  have hconn : K.IsConnected := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      exact ⟨0, WalkIn.zero x⟩
    · obtain ⟨u, hxu, hyu⟩ := hclique x hx y hy hxy
      exact ⟨1, WalkIn.succ ⟨u, hxu, hyu⟩ (WalkIn.zero y)⟩
  have hv : K.verts.Nonempty := ⟨0, by simp [K, reducedInduced, triangle3]⟩
  have hproper : ∀ u, K.edge u ≠ K.verts := by
    intro u heq
    have hu : u.val ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))) :=
      hmax ▸ u.property
    have hcard2 : (u.val).card = 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h <;> rw [h] <;> decide
    have hc := congrArg Finset.card heq
    simp [K, reducedInduced, triangle3, hcard2] at hc
  have hI : Nonempty ↥(triangle3.maximalInducedTraces Finset.univ) :=
    ⟨⟨{0, 1}, by rw [hmax]; decide⟩⟩
  obtain ⟨A, hA⟩ :=
    hα.2 Finset.univ (Finset.subset_univ _) hconn hI
  exact not_isArticulationSet_of_completeTwoSection hconn hv hclique hproper A hA

/-- In particular, `K₃` satisfies the standing assumptions of Theorem 4.12
(simple, connected, no isolated vertex, nonempty edges) plus the book's
printed chordality condition (d), but is not `α`-acyclic — so (a)⇔(d) as
printed is false (audit F2). -/
example : triangle3.IsSimpleHypergraph ∧ triangle3.IsConnected ∧
    triangle3.IsWithoutIsolatedVertex ∧ (∀ i, (triangle3.edge i).Nonempty) ∧
    triangle3.IsChordalHypergraph ∧ ¬ triangle3.IsAlphaAcyclic := by
  refine ⟨triangle3_isSimpleHypergraph, triangle3_isConnected, ?_, ?_, ?_,
    triangle3_not_isAlphaAcyclic⟩
  · unfold MultiHypergraph.IsWithoutIsolatedVertex
    simp [triangle3, MultiHypergraph.edgeUnion]
    decide
  · intro i
    fin_cases i <;> simp [triangle3]
  · refine ⟨triangle3_isSimpleHypergraph, ?_⟩
    intro x len pd hlen
    exfalso
    have hle := Fintype.card_le_of_injective pd.edgeAt pd.edge_injective
    simp at hle
    omega

/-- The complement of the triple edge is `K₃`, hence perfect (audit F11:
the complement-perfect half of the Theorem 4.9 counterexample). -/
example : tripleEdgeHypergraph.complementGraph.IsPerfectGraph := by
  apply isPerfectGraph_of_isCompleteGraph
  intro x _ y _ hxy
  have hpair : ({x, y} : Finset ↥tripleEdgeHypergraph.verts).card = 2 :=
    Finset.card_pair hxy
  refine ⟨⟨{x, y}, hpair, ?_⟩, rfl⟩
  intro i hi
  have hcard1 : (tripleEdgeHypergraph.edge i).card = 3 := by
    fin_cases i
    simp [tripleEdgeHypergraph]
  have hcard2 :
      (({x, y} : Finset ↥tripleEdgeHypergraph.verts).image Subtype.val).card = 2 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hpair]
  rw [hi, hcard2] at hcard1
  exact absurd hcard1 (by decide)

/-! ## §4.5.1: Counterexample refuting `IsChordalHypergraphGeThree` (E10 audit) -/

/-- Five-vertex, three-edge hypergraph `{0,1,2}, {0,1,3}, {0,2,4}`:
simple, connected, without isolated vertices, all edges nonempty, and
`α`-acyclic (Graham-reducible), yet it contains a 3-cycle
`0–(e₁)–1–(e₀)–2–(e₂)–0`, so `IsChordalHypergraphGeThree` is false. -/
def alphaAcyclic3Cycle : MultiHypergraph (Fin 5) (Fin 3) where
  verts := Finset.univ
  edge
    | 0 => {0, 1, 2}
    | 1 => {0, 1, 3}
    | 2 => {0, 2, 4}
  edge_subset_verts := fun _ => Finset.subset_univ _

example : alphaAcyclic3Cycle.IsSimpleHypergraph := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd hij (by decide)

example : alphaAcyclic3Cycle.IsWithoutIsolatedVertex := by
  unfold MultiHypergraph.IsWithoutIsolatedVertex
  simp [alphaAcyclic3Cycle, MultiHypergraph.edgeUnion]
  decide

example : ∀ i, (alphaAcyclic3Cycle.edge i).Nonempty := by
  intro i
  fin_cases i <;> simp [alphaAcyclic3Cycle]

theorem alphaAcyclic3Cycle_isConnected : alphaAcyclic3Cycle.IsConnected := by
  have h0 : ∀ x ∈ alphaAcyclic3Cycle.verts,
      ∃ n, alphaAcyclic3Cycle.WalkIn n x (0 : Fin 5) := by
    intro x _
    have hv : ∀ x : Fin 5, x = 0 ∨
        (∃ i, x ∈ alphaAcyclic3Cycle.edge i ∧ (0 : Fin 5) ∈ alphaAcyclic3Cycle.edge i) := by
      decide
    rcases hv x with rfl | ⟨i, hxi, h0i⟩
    · exact ⟨0, WalkIn.zero 0⟩
    · exact ⟨1, WalkIn.succ ⟨i, hxi, h0i⟩ (WalkIn.zero 0)⟩
  intro x hx y hy
  obtain ⟨n, hn⟩ := h0 x hx
  obtain ⟨m, hm⟩ := h0 y hy
  exact ⟨n + m, hn.append hm.symm⟩

theorem alphaAcyclic3Cycle_isAlphaAcyclic : alphaAcyclic3Cycle.IsAlphaAcyclic := by
  classical
  have hsimple : alphaAcyclic3Cycle.IsSimpleHypergraph := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (by decide)
  have hnoiso : alphaAcyclic3Cycle.IsWithoutIsolatedVertex := by
    unfold MultiHypergraph.IsWithoutIsolatedVertex
    simp [alphaAcyclic3Cycle, MultiHypergraph.edgeUnion]
    decide
  have hne : ∀ i, (alphaAcyclic3Cycle.edge i).Nonempty := by
    intro i
    fin_cases i <;> simp [alphaAcyclic3Cycle]
  apply (isAlphaAcyclic_iff_grahamReducible alphaAcyclic3Cycle hsimple
    alphaAcyclic3Cycle_isConnected hnoiso hne).mpr
  -- delete leaf vertex 4
  apply GrahamReducible.deleteVertex (H := alphaAcyclic3Cycle) (x := (4 : Fin 5))
  · decide
  · decide
  -- delete leaf vertex 3
  apply GrahamReducible.deleteVertex (x := (3 : Fin 5))
  · decide
  · decide
  -- delete edge 1 contained in edge 0
  apply GrahamReducible.deleteEdge (i := (1 : Fin 3))
  · exact ⟨0, by decide, by decide⟩
  -- delete edge 2 contained in edge 0
  apply GrahamReducible.deleteEdge (i := (2 : Fin 3))
  · exact ⟨0, by decide, by decide⟩
  -- now all three remaining vertices have degree ≤ 1
  apply GrahamReducible.deleteVertex (x := (0 : Fin 5))
  · decide
  · decide
  apply GrahamReducible.deleteVertex (x := (1 : Fin 5))
  · decide
  · decide
  apply GrahamReducible.deleteVertex (x := (2 : Fin 5))
  · decide
  · decide
  apply GrahamReducible.done
  intro i
  fin_cases i <;> decide

example : ¬ alphaAcyclic3Cycle.IsChordalHypergraphGeThree := by
  rintro ⟨_, hch⟩
  let pd : alphaAcyclic3Cycle.PathData (0 : Fin 5) 0 3 :=
    { vertex := ![0, 1, 2, 0]
      edgeAt := ![1, 0, 2]
      vertex_zero := by decide
      vertex_last := by decide
      mem_edge := by decide
      vertex_distinct := by decide
      edge_injective := by decide }
  obtain ⟨a, b, hab, hnc, _⟩ := hch pd (le_refl 3)
  fin_cases a <;> fin_cases b <;>
    simp [MultiHypergraph.PathData.NonconsecutiveVertices] at hab hnc

/-! ## §4.5.1: Counterexample to the articulation definition of α-acyclicity -/

/-- Nine-vertex, six-edge simple hypergraph on the three core vertices `0,1,2`,
with two hyperedges on each core pair `{0,1}`, `{1,2}`, `{0,2}` carrying
private leaves `3,4`, `5,6`, `7,8`. Its canonical reduced induced
subhypergraph on `{0,1,2}` deduplicates the three doubled pairs and gives the
triangle `K₃`, which has no articulation set; hence `H` is **not**
`IsAlphaAcyclic` under the book-faithful reduced-induced definition. It is
also not conformal (the triangle `{0,1,2}` is a maximal 2-section clique not
contained in an edge), not dual-subtree, and not Graham-reducible (the three
doubled pairs reduce to a chordless `K₃`). This counterexample originally
motivated replacing the indexed `H.induced` in `IsAlphaAcyclic` by the
canonical reduced induced subhypergraph `H.reducedInduced`. -/
def alphaAcyclicNonconformal : MultiHypergraph (Fin 9) (Fin 6) where
  verts := Finset.univ
  edge := ![{0, 1, 3}, {0, 1, 4}, {1, 2, 5}, {1, 2, 6}, {2, 0, 7}, {2, 0, 8}]
  edge_subset_verts := fun _ => Finset.subset_univ _

theorem alphaAcyclicNonconformal_isSimpleHypergraph :
    alphaAcyclicNonconformal.IsSimpleHypergraph := by
  unfold MultiHypergraph.IsSimpleHypergraph
  decide

theorem alphaAcyclicNonconformal_isWithoutIsolatedVertex :
    alphaAcyclicNonconformal.IsWithoutIsolatedVertex := by
  unfold MultiHypergraph.IsWithoutIsolatedVertex
  simp [alphaAcyclicNonconformal, MultiHypergraph.edgeUnion]
  decide

theorem alphaAcyclicNonconformal_edge_nonempty :
    ∀ i, (alphaAcyclicNonconformal.edge i).Nonempty := by
  intro i
  fin_cases i <;> simp [alphaAcyclicNonconformal]

theorem alphaAcyclicNonconformal_verts_nonempty :
    alphaAcyclicNonconformal.verts.Nonempty :=
  ⟨0, by simp [alphaAcyclicNonconformal]⟩

private theorem alphaNonconf_walkIn_zero (x : Fin 9) :
    ∃ n, alphaAcyclicNonconformal.WalkIn n x 0 := by
  fin_cases x
  · exact ⟨0, WalkIn.zero 0⟩
  · exact ⟨1, WalkIn.succ ⟨0, by decide⟩ (WalkIn.zero 0)⟩
  · exact ⟨1, WalkIn.succ ⟨4, by decide⟩ (WalkIn.zero 0)⟩
  · exact ⟨1, WalkIn.succ ⟨0, by decide⟩ (WalkIn.zero 0)⟩
  · exact ⟨1, WalkIn.succ ⟨1, by decide⟩ (WalkIn.zero 0)⟩
  · refine ⟨2, WalkIn.succ (y := 1) ?_ (WalkIn.succ (y := 0) ?_ (WalkIn.zero 0))⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
  · refine ⟨2, WalkIn.succ (y := 1) ?_ (WalkIn.succ (y := 0) ?_ (WalkIn.zero 0))⟩
    · exact ⟨3, by decide⟩
    · exact ⟨0, by decide⟩
  · exact ⟨1, WalkIn.succ ⟨4, by decide⟩ (WalkIn.zero 0)⟩
  · exact ⟨1, WalkIn.succ ⟨5, by decide⟩ (WalkIn.zero 0)⟩

theorem alphaAcyclicNonconformal_isConnected :
    alphaAcyclicNonconformal.IsConnected := by
  intro x _ y _
  obtain ⟨n, hn⟩ := alphaNonconf_walkIn_zero x
  obtain ⟨m, hm⟩ := alphaNonconf_walkIn_zero y
  exact ⟨n + m, hn.append hm.symm⟩

/-- An open triangle in the 2-section: three distinct vertices pairwise inside
some hyperedge, with no hyperedge containing all three (a non-conformal
triangle). This property is preserved by both Graham reduction rules. -/
private def HasOpenTriangle {W : Type*} {κ : Type*} [Fintype κ] [DecidableEq W]
    (H : MultiHypergraph W κ) : Prop :=
  ∃ a b c : W, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    a ∈ H.verts ∧ b ∈ H.verts ∧ c ∈ H.verts ∧
    (∃ i, a ∈ H.edge i ∧ b ∈ H.edge i) ∧
    (∃ j, b ∈ H.edge j ∧ c ∈ H.edge j) ∧
    (∃ k, c ∈ H.edge k ∧ a ∈ H.edge k) ∧
    ∀ i, ¬ (a ∈ H.edge i ∧ b ∈ H.edge i ∧ c ∈ H.edge i)

private lemma hasOpenTriangle_grahamDeleteVertex {W : Type*} {κ : Type*}
    [Fintype κ] [DecidableEq W] [DecidableEq κ] {H : MultiHypergraph W κ}
    {x : W} (hx : x ∈ H.verts) (hdeg : (H.star x).card ≤ 1)
    (hP : HasOpenTriangle H) : HasOpenTriangle (H.grahamDeleteVertex x) := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc, habE, hbcE, hcaE, hno⟩ := hP
  have hne_core : ∀ {u v w : W}, u ≠ v → u ≠ w → v ≠ w →
      (∃ i, u ∈ H.edge i ∧ v ∈ H.edge i) →
      (∃ j, w ∈ H.edge j ∧ u ∈ H.edge j) →
      (∀ i, ¬ (u ∈ H.edge i ∧ v ∈ H.edge i ∧ w ∈ H.edge i)) →
      u ≠ x := by
    intro u v w huv huw hvw huvE hwuE hno' hux
    subst hux
    obtain ⟨i, hui, hvi⟩ := huvE
    obtain ⟨j, hwj, huj⟩ := hwuE
    have hij : i ≠ j := by
      intro hij
      subst hij
      exact hno' i ⟨hui, hvi, hwj⟩
    have hiS : i ∈ H.star u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩
    have hjS : j ∈ H.star u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj⟩
    have h2 : 2 ≤ (H.star u).card := by
      have hsub : ({i, j} : Finset κ) ⊆ H.star u := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hij] at this
    omega
  have hax : a ≠ x := hne_core hab hac hbc habE hcaE hno
  have hbx : b ≠ x := hne_core hbc (Ne.symm hab) (Ne.symm hac) hbcE habE (by
    intro i h
    exact hno i ⟨h.2.2, h.1, h.2.1⟩)
  have hcx : c ≠ x := hne_core (Ne.symm hac) (Ne.symm hbc) hab hcaE hbcE (by
    intro i h
    exact hno i ⟨h.2.1, h.2.2, h.1⟩)
  refine ⟨a, b, c, hab, hac, hbc,
    Finset.mem_erase.mpr ⟨hax, ha⟩, Finset.mem_erase.mpr ⟨hbx, hb⟩,
    Finset.mem_erase.mpr ⟨hcx, hc⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hai, hbi⟩ := habE
    exact ⟨i, Finset.mem_inter.mpr ⟨hai, Finset.mem_erase.mpr ⟨hax, ha⟩⟩,
      Finset.mem_inter.mpr ⟨hbi, Finset.mem_erase.mpr ⟨hbx, hb⟩⟩⟩
  · obtain ⟨j, hbj, hcj⟩ := hbcE
    exact ⟨j, Finset.mem_inter.mpr ⟨hbj, Finset.mem_erase.mpr ⟨hbx, hb⟩⟩,
      Finset.mem_inter.mpr ⟨hcj, Finset.mem_erase.mpr ⟨hcx, hc⟩⟩⟩
  · obtain ⟨k, hck, hak⟩ := hcaE
    exact ⟨k, Finset.mem_inter.mpr ⟨hck, Finset.mem_erase.mpr ⟨hcx, hc⟩⟩,
      Finset.mem_inter.mpr ⟨hak, Finset.mem_erase.mpr ⟨hax, ha⟩⟩⟩
  · intro i hi
    exact hno i ⟨(Finset.mem_inter.mp hi.1).1, (Finset.mem_inter.mp hi.2.1).1,
      (Finset.mem_inter.mp hi.2.2).1⟩

private lemma hasOpenTriangle_grahamDeleteEdge {W : Type*} {κ : Type*}
    [Fintype κ] [DecidableEq W] [DecidableEq κ] {H : MultiHypergraph W κ}
    {i : κ} (hsub : ∃ j, j ≠ i ∧ H.edge i ⊆ H.edge j)
    (hP : HasOpenTriangle H) : HasOpenTriangle (H.grahamDeleteEdge i) := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc, habE, hbcE, hcaE, hno⟩ := hP
  have replace : ∀ {u v : W},
      (∃ k, u ∈ H.edge k ∧ v ∈ H.edge k) →
      ∃ k, u ∈ (H.grahamDeleteEdge i).edge k ∧
        v ∈ (H.grahamDeleteEdge i).edge k := by
    intro u v hE
    obtain ⟨k, huk, hvk⟩ := hE
    by_cases hki : k = i
    · obtain ⟨j, hji, hsubE⟩ := hsub
      have huk' : u ∈ H.edge i := by rwa [hki] at huk
      have hvk' : v ∈ H.edge i := by rwa [hki] at hvk
      refine ⟨j, ?_, ?_⟩
      · change u ∈ Function.update H.edge i ∅ j
        rw [Function.update_of_ne hji]
        exact hsubE huk'
      · change v ∈ Function.update H.edge i ∅ j
        rw [Function.update_of_ne hji]
        exact hsubE hvk'
    · refine ⟨k, ?_, ?_⟩
      · change u ∈ Function.update H.edge i ∅ k
        rw [Function.update_of_ne hki]
        exact huk
      · change v ∈ Function.update H.edge i ∅ k
        rw [Function.update_of_ne hki]
        exact hvk
  refine ⟨a, b, c, hab, hac, hbc, ha, hb, hc, replace habE, replace hbcE,
    replace hcaE, ?_⟩
  intro k hk
  apply hno k
  have hsub_edge : (H.grahamDeleteEdge i).edge k ⊆ H.edge k := by
    intro z hz
    by_cases hki : k = i
    · rw [hki] at hz
      change z ∈ Function.update H.edge i ∅ i at hz
      rw [Function.update_self] at hz
      exact absurd hz (Finset.notMem_empty z)
    · change z ∈ Function.update H.edge i ∅ k at hz
      rw [Function.update_of_ne hki] at hz
      exact hz
  exact ⟨hsub_edge hk.1, hsub_edge hk.2.1, hsub_edge hk.2.2⟩

private lemma alphaAcyclicNonconformal_hasOpenTriangle :
    HasOpenTriangle alphaAcyclicNonconformal := by
  refine ⟨0, 1, 2, by decide, by decide, by decide,
    by simp [alphaAcyclicNonconformal], by simp [alphaAcyclicNonconformal],
    by simp [alphaAcyclicNonconformal], ?_, ?_, ?_, ?_⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · intro i
    fin_cases i <;> decide

private lemma not_grahamReducible_of_hasOpenTriangle {W : Type*} {κ : Type*}
    [Fintype κ] [DecidableEq W] [DecidableEq κ] {H : MultiHypergraph W κ}
    (hP : HasOpenTriangle H) (hred : GrahamReducible H) : False := by
  induction hred with
  | done hdone =>
      obtain ⟨a, b, c, -, -, -, -, -, -, habE, -, -, -⟩ := hP
      obtain ⟨i, hai, -⟩ := habE
      rw [hdone i] at hai
      exact Finset.notMem_empty _ hai
  | deleteVertex hx hdeg _ ih =>
      exact ih (hasOpenTriangle_grahamDeleteVertex hx hdeg hP)
  | deleteEdge hsub _ ih =>
      exact ih (hasOpenTriangle_grahamDeleteEdge hsub hP)

theorem alphaAcyclicNonconformal_not_grahamReducible :
    ¬ GrahamReducible alphaAcyclicNonconformal :=
  fun hred => not_grahamReducible_of_hasOpenTriangle
    alphaAcyclicNonconformal_hasOpenTriangle hred

theorem alphaAcyclicNonconformal_not_isConformal :
    ¬ alphaAcyclicNonconformal.IsConformal := by
  intro hconf
  have hmax : alphaAcyclicNonconformal.IsMaximalTwoSectionClique {0, 1, 2} := by
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨4, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact absurd rfl hxy
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨4, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact absurd rfl hxy
    · intro C' hC' hsub x hx
      by_contra hxnot
      -- any vertex outside `{0,1,2}` is not adjacent to one of `0,1,2`
      have hdist : ∃ y ∈ ({0,1,2} : Finset (Fin 9)), x ≠ y ∧
          ¬ ∃ i, x ∈ alphaAcyclicNonconformal.edge i ∧
            y ∈ alphaAcyclicNonconformal.edge i := by
        fin_cases x
        · simp at hxnot
        · simp at hxnot
        · simp at hxnot
        · exact ⟨2, by decide, by decide, by decide⟩
        · exact ⟨2, by decide, by decide, by decide⟩
        · exact ⟨0, by decide, by decide, by decide⟩
        · exact ⟨0, by decide, by decide, by decide⟩
        · exact ⟨1, by decide, by decide, by decide⟩
        · exact ⟨1, by decide, by decide, by decide⟩
      obtain ⟨y, hy, hxy, hno⟩ := hdist
      exact hno (hC'.2 x hx y (hsub hy) hxy)
  obtain ⟨i, hi⟩ := hconf _ hmax
  fin_cases i <;> simp [alphaAcyclicNonconformal] at hi <;>
    exact absurd hi (by decide)

/-! ### Earlier proof lemmas for the indexed-induced definition

The lemmas below were used to show that `alphaAcyclicNonconformal` was
`IsAlphaAcyclic` under the earlier indexed-trace definition (which skipped
its duplicated-trace induced subhypergraph). They are kept as regression
material; the repaired definition no longer makes that claim. -/

/-- A walk starting at a vertex that lies in no hyperedge is trivial. -/
private lemma eq_of_walkIn_of_not_mem_edges {W κ : Type*} [Fintype κ] [DecidableEq W]
    {Γ : MultiHypergraph W κ} :
    ∀ {n : ℕ} {x y : W}, Γ.WalkIn n x y →
      (∀ i, x ∉ Γ.edge i) → x = y := by
  intro n x y hw
  induction hw with
  | zero x => intro _; rfl
  | succ hxy _ _ =>
      intro hx
      obtain ⟨i, hxi, -⟩ := hxy
      exact absurd hxi (hx i)

/-- If two distinct vertices are not joined by any walk, the hypergraph has at
least two connected components. -/
private lemma two_le_components_card_of_not_walk {W κ : Type*} [Fintype κ]
    [DecidableEq W] {Γ : MultiHypergraph W κ} {u v : W}
    (hu : u ∈ Γ.verts) (hv : v ∈ Γ.verts)
    (hno : ∀ n, ¬ Γ.WalkIn n u v) : 2 ≤ Γ.components.card := by
  classical
  have hsub : ({Quotient.mk Γ.sameComponentSetoid u,
      Quotient.mk Γ.sameComponentSetoid v} : Finset (Quotient Γ.sameComponentSetoid)) ⊆
      Γ.components := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨u, hu, rfl⟩
    · exact (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨v, hv, rfl⟩
  have hcard := Finset.card_le_card hsub
  have hne : Quotient.mk Γ.sameComponentSetoid u ≠
      Quotient.mk Γ.sameComponentSetoid v := by
    intro heq
    obtain ⟨n, hn⟩ := Quotient.exact heq
    exact hno n hn
  rw [Finset.card_pair hne] at hcard
  exact hcard

/-- An articulation-set certificate: `A` is the intersection of two hyperedges,
and after removing `A` a vertex `u` lies in no edge while another vertex `v`
remains. In a connected hypergraph this makes `A` an articulation set. -/
private lemma isArticulationSet_of_isolated {W κ : Type*} [Fintype κ] [DecidableEq W]
    {K : MultiHypergraph W κ} {A : Finset W} {u v : W}
    (hAsub : A ⊆ K.verts) (hAinter : ∃ e1 e2, A = K.edge e1 ∩ K.edge e2)
    (hconn : K.IsConnected) (hvK : K.verts.Nonempty)
    (hu : u ∈ K.verts \ A) (hv : v ∈ K.verts \ A) (huv : u ≠ v)
    (hiso : ∀ j, u ∉ (K.induced (K.verts \ A) Finset.sdiff_subset).edge j) :
    K.IsArticulationSet A := by
  refine ⟨hAsub, hAinter, Or.inr ?_⟩
  set K' := K.induced (K.verts \ A) Finset.sdiff_subset
  have hKcomp : K.components.card = 1 :=
    components_card_eq_one_of_isConnected hconn hvK
  have hno : ∀ n, ¬ K'.WalkIn n u v := by
    intro n hw
    have huv_eq : u = v := eq_of_walkIn_of_not_mem_edges hw (fun j hj => hiso j hj)
    exact huv huv_eq
  have hK' : 2 ≤ K'.components.card :=
    two_le_components_card_of_not_walk hu hv (fun n hw => hno n hw)
  rw [hKcomp]
  exact hK'

/-- Membership in the induced index set of `alphaAcyclicNonconformal`. Since
every edge has cardinality `3`, an index survives the induced construction
exactly when its trace has at least two vertices. -/
private lemma mem_inducedIndices_alphaNonconf (V' : Finset (Fin 9)) (i : Fin 6) :
    i ∈ alphaAcyclicNonconformal.inducedIndices V' ↔
      2 ≤ (alphaAcyclicNonconformal.edge i ∩ V').card := by
  have hcard3 : (alphaAcyclicNonconformal.edge i).card = 3 := by
    fin_cases i <;> decide
  unfold MultiHypergraph.inducedIndices MultiHypergraph.trace
  constructor
  · intro h
    obtain ⟨-, -, hcase⟩ := Finset.mem_filter.mp h
    rcases hcase with h1 | h2
    · omega
    · exact h2
  · intro h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inr h2⟩
    exact Finset.card_pos.mp (by omega)

/-- Two vertices of a trace give a lower bound of `2` on its cardinality. -/
private lemma two_le_trace_card_of_pair {V' : Finset (Fin 9)} {i : Fin 6}
    {a b : Fin 9} (hab : a ≠ b)
    (ha : a ∈ alphaAcyclicNonconformal.edge i ∧ a ∈ V')
    (hb : b ∈ alphaAcyclicNonconformal.edge i ∧ b ∈ V') :
    2 ≤ (alphaAcyclicNonconformal.edge i ∩ V').card := by
  have hsubset : ({a, b} : Finset (Fin 9)) ⊆
      alphaAcyclicNonconformal.edge i ∩ V' := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨ha.1, ha.2⟩
    · exact Finset.mem_inter.mpr ⟨hb.1, hb.2⟩
  have hcard := Finset.card_le_card hsubset
  rwa [Finset.card_pair hab] at hcard

/-- In a reduced induced subhypergraph of `alphaAcyclicNonconformal`, if two
edges share the core pair `{p,q}` and differ only in the private leaves
`x` (edge `i`) and `y` (edge `j`), then `y ∈ V'`. -/
private lemma reduced_pair_forces_second_leaf {V' : Finset (Fin 9)}
    (hV' : V' ⊆ alphaAcyclicNonconformal.verts)
    (hsimple : (alphaAcyclicNonconformal.induced V' hV').IsSimpleHypergraph)
    {i j : Fin 6} {p q x y : Fin 9} (hij : i ≠ j)
    (ei : alphaAcyclicNonconformal.edge i = {p, q, x})
    (ej : alphaAcyclicNonconformal.edge j = {p, q, y})
    (hpq : p ≠ q) (hpV : p ∈ V') (hqV : q ∈ V') :
    y ∈ V' := by
  by_contra hy
  have hpi : p ∈ alphaAcyclicNonconformal.edge i := by rw [ei]; simp
  have hqi : q ∈ alphaAcyclicNonconformal.edge i := by rw [ei]; simp
  have hpj : p ∈ alphaAcyclicNonconformal.edge j := by rw [ej]; simp
  have hqj : q ∈ alphaAcyclicNonconformal.edge j := by rw [ej]; simp
  have hiI : i ∈ alphaAcyclicNonconformal.inducedIndices V' := by
    rw [mem_inducedIndices_alphaNonconf]
    exact two_le_trace_card_of_pair hpq ⟨hpi, hpV⟩ ⟨hqi, hqV⟩
  have hjI : j ∈ alphaAcyclicNonconformal.inducedIndices V' := by
    rw [mem_inducedIndices_alphaNonconf]
    exact two_le_trace_card_of_pair hpq ⟨hpj, hpV⟩ ⟨hqj, hqV⟩
  have hsub : (alphaAcyclicNonconformal.induced V' hV').edge ⟨j, hjI⟩ ⊆
      (alphaAcyclicNonconformal.induced V' hV').edge ⟨i, hiI⟩ := by
    intro z hz
    change z ∈ alphaAcyclicNonconformal.edge j ∩ V' at hz
    have hzE : z ∈ alphaAcyclicNonconformal.edge j := (Finset.mem_inter.mp hz).1
    have hzV : z ∈ V' := (Finset.mem_inter.mp hz).2
    rw [ej] at hzE
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzE
    rcases hzE with rfl | rfl | rfl
    · exact Finset.mem_inter.mpr ⟨by rw [ei]; simp, hzV⟩
    · exact Finset.mem_inter.mpr ⟨by rw [ei]; simp, hzV⟩
    · exact absurd hzV hy
  have heq := hsimple ⟨j, hjI⟩ ⟨i, hiI⟩ hsub
  have hval := congrArg
    (fun t : ↥(alphaAcyclicNonconformal.inducedIndices V') => t.val) heq
  exact hij hval.symm

private lemma core_0_1_leaves {V' : Finset (Fin 9)}
    (hV' : V' ⊆ alphaAcyclicNonconformal.verts)
    (hsimple : (alphaAcyclicNonconformal.induced V' hV').IsSimpleHypergraph)
    (h0 : (0 : Fin 9) ∈ V') (h1 : (1 : Fin 9) ∈ V') :
    (3 : Fin 9) ∈ V' ∧ (4 : Fin 9) ∈ V' := by
  constructor
  · exact reduced_pair_forces_second_leaf hV' hsimple (i := 1) (j := 0)
      (p := 0) (q := 1) (x := 4) (y := 3) (by decide) (by decide) (by decide)
      (by decide) h0 h1
  · exact reduced_pair_forces_second_leaf hV' hsimple (i := 0) (j := 1)
      (p := 0) (q := 1) (x := 3) (y := 4) (by decide) (by decide) (by decide)
      (by decide) h0 h1

private lemma core_1_2_leaves {V' : Finset (Fin 9)}
    (hV' : V' ⊆ alphaAcyclicNonconformal.verts)
    (hsimple : (alphaAcyclicNonconformal.induced V' hV').IsSimpleHypergraph)
    (h1 : (1 : Fin 9) ∈ V') (h2 : (2 : Fin 9) ∈ V') :
    (5 : Fin 9) ∈ V' ∧ (6 : Fin 9) ∈ V' := by
  constructor
  · exact reduced_pair_forces_second_leaf hV' hsimple (i := 3) (j := 2)
      (p := 1) (q := 2) (x := 6) (y := 5) (by decide) (by decide) (by decide)
      (by decide) h1 h2
  · exact reduced_pair_forces_second_leaf hV' hsimple (i := 2) (j := 3)
      (p := 1) (q := 2) (x := 5) (y := 6) (by decide) (by decide) (by decide)
      (by decide) h1 h2

private lemma core_0_2_leaves {V' : Finset (Fin 9)}
    (hV' : V' ⊆ alphaAcyclicNonconformal.verts)
    (hsimple : (alphaAcyclicNonconformal.induced V' hV').IsSimpleHypergraph)
    (h0 : (0 : Fin 9) ∈ V') (h2 : (2 : Fin 9) ∈ V') :
    (7 : Fin 9) ∈ V' ∧ (8 : Fin 9) ∈ V' := by
  constructor
  · exact reduced_pair_forces_second_leaf hV' hsimple (i := 5) (j := 4)
      (p := 0) (q := 2) (x := 8) (y := 7) (by decide) (by decide) (by decide)
      (by decide) h0 h2
  · exact reduced_pair_forces_second_leaf hV' hsimple (i := 4) (j := 5)
      (p := 0) (q := 2) (x := 7) (y := 8) (by decide) (by decide) (by decide)
      (by decide) h0 h2

/-- If an edge of the form `{c,a,l}` survives the induced construction on `V'`,
with `c ∈ V'` and `a ∉ V'`, then `l ∈ V'` and its trace is exactly `{c,l}`. -/
private lemma trace_eq_of_active_core_leaf {V' : Finset (Fin 9)} {i : Fin 6}
    {c a l : Fin 9} (hi : i ∈ alphaAcyclicNonconformal.inducedIndices V')
    (hc : c ∈ V') (ha : a ∉ V')
    (hedge : alphaAcyclicNonconformal.edge i = {c, a, l}) :
    l ∈ V' ∧ alphaAcyclicNonconformal.edge i ∩ V' = {c, l} := by
  have h2 := (mem_inducedIndices_alphaNonconf V' i).mp hi
  have hl : l ∈ V' := by
    by_contra hl
    have hsub : alphaAcyclicNonconformal.edge i ∩ V' ⊆ {c} := by
      intro z hz
      have hzE : z ∈ alphaAcyclicNonconformal.edge i := (Finset.mem_inter.mp hz).1
      have hzV : z ∈ V' := (Finset.mem_inter.mp hz).2
      rw [hedge] at hzE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzE
      simp only [Finset.mem_singleton]
      rcases hzE with rfl | rfl | rfl
      · rfl
      · exact absurd hzV ha
      · exact absurd hzV hl
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega
  constructor
  · exact hl
  · apply Finset.Subset.antisymm
    · intro z hz
      have hzE : z ∈ alphaAcyclicNonconformal.edge i := (Finset.mem_inter.mp hz).1
      have hzV : z ∈ V' := (Finset.mem_inter.mp hz).2
      rw [hedge] at hzE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzE ⊢
      rcases hzE with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hzV ha
      · exact Or.inr rfl
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨by rw [hedge]; simp, hc⟩
      · exact Finset.mem_inter.mpr ⟨by rw [hedge]; simp, hl⟩

private lemma not_mem_induced_of_subset_singleton {V' : Finset (Fin 9)} {i : Fin 6}
    {l : Fin 9} (hsub : alphaAcyclicNonconformal.edge i ∩ V' ⊆ {l}) :
    i ∉ alphaAcyclicNonconformal.inducedIndices V' := by
  intro hi
  have h2 := (mem_inducedIndices_alphaNonconf V' i).mp hi
  have hle := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hle
  omega

private lemma active_core0_cases {V' : Finset (Fin 9)}
    (h0 : (0 : Fin 9) ∈ V') (h1 : (1 : Fin 9) ∉ V') (h2 : (2 : Fin 9) ∉ V')
    {i : Fin 6} (hi : i ∈ alphaAcyclicNonconformal.inducedIndices V') :
    (i = 0 ∧ (3 : Fin 9) ∈ V' ∧
        alphaAcyclicNonconformal.edge i ∩ V' = {0, 3}) ∨
    (i = 1 ∧ (4 : Fin 9) ∈ V' ∧
        alphaAcyclicNonconformal.edge i ∩ V' = {0, 4}) ∨
    (i = 4 ∧ (7 : Fin 9) ∈ V' ∧
        alphaAcyclicNonconformal.edge i ∩ V' = {0, 7}) ∨
    (i = 5 ∧ (8 : Fin 9) ∈ V' ∧
        alphaAcyclicNonconformal.edge i ∩ V' = {0, 8}) := by
  fin_cases i
  · left
    obtain ⟨hl, heq⟩ := trace_eq_of_active_core_leaf (V' := V') (i := 0)
      (c := 0) (a := 1) (l := 3) hi h0 h1 (by decide)
    exact ⟨rfl, hl, heq⟩
  · right; left
    obtain ⟨hl, heq⟩ := trace_eq_of_active_core_leaf (V' := V') (i := 1)
      (c := 0) (a := 1) (l := 4) hi h0 h1 (by decide)
    exact ⟨rfl, hl, heq⟩
  · exfalso
    exact (not_mem_induced_of_subset_singleton (V' := V') (i := 2) (l := 5)
      (fun z hz => by
        have hzE : z ∈ alphaAcyclicNonconformal.edge 2 := (Finset.mem_inter.mp hz).1
        have hzV : z ∈ V' := (Finset.mem_inter.mp hz).2
        simp only [Finset.mem_singleton]
        fin_cases z <;> simp_all [alphaAcyclicNonconformal])) hi
  · exfalso
    exact (not_mem_induced_of_subset_singleton (V' := V') (i := 3) (l := 6)
      (fun z hz => by
        have hzE : z ∈ alphaAcyclicNonconformal.edge 3 := (Finset.mem_inter.mp hz).1
        have hzV : z ∈ V' := (Finset.mem_inter.mp hz).2
        simp only [Finset.mem_singleton]
        fin_cases z <;> simp_all [alphaAcyclicNonconformal])) hi
  · right; right; left
    obtain ⟨hl, heq⟩ := trace_eq_of_active_core_leaf (V' := V') (i := 4)
      (c := 0) (a := 2) (l := 7) hi h0 h2 (by decide)
    exact ⟨rfl, hl, heq⟩
  · right; right; right
    obtain ⟨hl, heq⟩ := trace_eq_of_active_core_leaf (V' := V') (i := 5)
      (c := 0) (a := 2) (l := 8) hi h0 h2 (by decide)
    exact ⟨rfl, hl, heq⟩

private lemma active_core1_cases {V' : Finset (Fin 9)}
    (h0 : (0 : Fin 9) ∉ V') (h1 : (1 : Fin 9) ∈ V') (h2 : (2 : Fin 9) ∉ V')
    {i : Fin 6} (hi : i ∈ alphaAcyclicNonconformal.inducedIndices V') :
    (i = 0 ∧ (3 : Fin 9) ∈ V' ∧
        alphaAcyclicNonconformal.edge i ∩ V' = {1, 3}) ∨
    (i = 1 ∧ (4 : Fin 9) ∈ V' ∧
        alphaAcyclicNonconformal.edge i ∩ V' = {1, 4}) ∨
    (i = 2 ∧ (5 : Fin 9) ∈ V' ∧
        alphaAcyclicNonconformal.edge i ∩ V' = {1, 5}) ∨
    (i = 3 ∧ (6 : Fin 9) ∈ V' ∧
        alphaAcyclicNonconformal.edge i ∩ V' = {1, 6}) := by
  fin_cases i
  · left
    obtain ⟨hl, heq⟩ := trace_eq_of_active_core_leaf (V' := V') (i := 0)
      (c := 1) (a := 0) (l := 3) hi h1 h0 (by decide)
    exact ⟨rfl, hl, by simpa using heq⟩
  · right; left
    obtain ⟨hl, heq⟩ := trace_eq_of_active_core_leaf (V' := V') (i := 1)
      (c := 1) (a := 0) (l := 4) hi h1 h0 (by decide)
    exact ⟨rfl, hl, by simpa using heq⟩
  · right; right; left
    obtain ⟨hl, heq⟩ := trace_eq_of_active_core_leaf (V' := V') (i := 2)
      (c := 1) (a := 2) (l := 5) hi h1 h2 (by decide)
    exact ⟨rfl, hl, by simpa using heq⟩
  · right; right; right
    obtain ⟨hl, heq⟩ := trace_eq_of_active_core_leaf (V' := V') (i := 3)
      (c := 1) (a := 2) (l := 6) hi h1 h2 (by decide)
    exact ⟨rfl, hl, by simpa using heq⟩
  · exfalso
    exact (not_mem_induced_of_subset_singleton (V' := V') (i := 4) (l := 7)
      (fun z hz => by
        have hzE : z ∈ alphaAcyclicNonconformal.edge 4 := (Finset.mem_inter.mp hz).1
        have hzV : z ∈ V' := (Finset.mem_inter.mp hz).2
        simp only [Finset.mem_singleton]
        fin_cases z <;> simp_all [alphaAcyclicNonconformal])) hi
  · exfalso
    exact (not_mem_induced_of_subset_singleton (V' := V') (i := 5) (l := 8)
      (fun z hz => by
        have hzE : z ∈ alphaAcyclicNonconformal.edge 5 := (Finset.mem_inter.mp hz).1
        have hzV : z ∈ V' := (Finset.mem_inter.mp hz).2
        simp only [Finset.mem_singleton]
        fin_cases z <;> simp_all [alphaAcyclicNonconformal])) hi

private lemma active_core2_cases {V' : Finset (Fin 9)}
    (h0 : (0 : Fin 9) ∉ V') (h1 : (1 : Fin 9) ∉ V') (h2 : (2 : Fin 9) ∈ V')
    {i : Fin 6} (hi : i ∈ alphaAcyclicNonconformal.inducedIndices V') :
    (i = 2 ∧ (5 : Fin 9) ∈ V' ∧
        alphaAcyclicNonconformal.edge i ∩ V' = {2, 5}) ∨
    (i = 3 ∧ (6 : Fin 9) ∈ V' ∧
        alphaAcyclicNonconformal.edge i ∩ V' = {2, 6}) ∨
    (i = 4 ∧ (7 : Fin 9) ∈ V' ∧
        alphaAcyclicNonconformal.edge i ∩ V' = {2, 7}) ∨
    (i = 5 ∧ (8 : Fin 9) ∈ V' ∧
        alphaAcyclicNonconformal.edge i ∩ V' = {2, 8}) := by
  fin_cases i
  · exfalso
    exact (not_mem_induced_of_subset_singleton (V' := V') (i := 0) (l := 3)
      (fun z hz => by
        have hzE : z ∈ alphaAcyclicNonconformal.edge 0 := (Finset.mem_inter.mp hz).1
        have hzV : z ∈ V' := (Finset.mem_inter.mp hz).2
        simp only [Finset.mem_singleton]
        fin_cases z <;> simp_all [alphaAcyclicNonconformal])) hi
  · exfalso
    exact (not_mem_induced_of_subset_singleton (V' := V') (i := 1) (l := 4)
      (fun z hz => by
        have hzE : z ∈ alphaAcyclicNonconformal.edge 1 := (Finset.mem_inter.mp hz).1
        have hzV : z ∈ V' := (Finset.mem_inter.mp hz).2
        simp only [Finset.mem_singleton]
        fin_cases z <;> simp_all [alphaAcyclicNonconformal])) hi
  · left
    obtain ⟨hl, heq⟩ := trace_eq_of_active_core_leaf (V' := V') (i := 2)
      (c := 2) (a := 1) (l := 5) hi h2 h1 (by decide)
    exact ⟨rfl, hl, by simpa using heq⟩
  · right; left
    obtain ⟨hl, heq⟩ := trace_eq_of_active_core_leaf (V' := V') (i := 3)
      (c := 2) (a := 1) (l := 6) hi h2 h1 (by decide)
    exact ⟨rfl, hl, by simpa using heq⟩
  · right; right; left
    obtain ⟨hl, heq⟩ := trace_eq_of_active_core_leaf (V' := V') (i := 4)
      (c := 2) (a := 0) (l := 7) hi h2 h0 (by decide)
    exact ⟨rfl, hl, by simpa using heq⟩
  · right; right; right
    obtain ⟨hl, heq⟩ := trace_eq_of_active_core_leaf (V' := V') (i := 5)
      (c := 2) (a := 0) (l := 8) hi h2 h0 (by decide)
    exact ⟨rfl, hl, by simpa using heq⟩

/-- If a vertex `u` belongs to a unique edge `i0` of the induced hypergraph on
`V'`, and after removing `A` its trace collapses to at most one vertex, then
`u` lies in no edge of the doubly induced hypergraph on `V' \ A`. -/
private lemma not_mem_double_induced_of_unique {V' A : Finset (Fin 9)}
    (hV' : V' ⊆ alphaAcyclicNonconformal.verts)
    {u : Fin 9} {i0 : Fin 6}
    (hi0 : i0 ∈ alphaAcyclicNonconformal.inducedIndices V')
    (hleaf : ∀ i : Fin 6, u ∈ alphaAcyclicNonconformal.edge i → i = i0)
    (hKcard : ((alphaAcyclicNonconformal.induced V' hV').edge ⟨i0, hi0⟩).card ≠ 1)
    (htrace : ((alphaAcyclicNonconformal.induced V' hV').trace (V' \ A)
        ⟨i0, hi0⟩).card ≤ 1) :
    ∀ j : ↥((alphaAcyclicNonconformal.induced V' hV').inducedIndices (V' \ A)),
      u ∉ ((alphaAcyclicNonconformal.induced V' hV').induced (V' \ A)
        Finset.sdiff_subset).edge j := by
  rintro ⟨⟨i, hiI⟩, hjI⟩ hmem
  have hmemD : u ∈ alphaAcyclicNonconformal.edge i := by
    have h1 : u ∈ (alphaAcyclicNonconformal.induced V' hV').edge ⟨i, hiI⟩ :=
      (Finset.mem_inter.mp hmem).1
    change u ∈ alphaAcyclicNonconformal.edge i ∩ V' at h1
    exact (Finset.mem_inter.mp h1).1
  have hi_eq : i = i0 := hleaf i hmemD
  have hjval : (⟨i, hiI⟩ : ↥(alphaAcyclicNonconformal.inducedIndices V')) =
      ⟨i0, hi0⟩ := Subtype.ext hi_eq
  have hjI0 : ⟨i0, hi0⟩ ∈
      (alphaAcyclicNonconformal.induced V' hV').inducedIndices (V' \ A) := by
    simpa [hjval] using hjI
  obtain ⟨-, -, hcase⟩ := Finset.mem_filter.mp hjI0
  rcases hcase with h1 | h2
  · exact hKcard h1
  · omega

private lemma articulation_core3 {V' : Finset (Fin 9)}
    (hV' : V' ⊆ alphaAcyclicNonconformal.verts)
    (hred : (alphaAcyclicNonconformal.induced V' hV').IsReducedHypergraph)
    (hconn : (alphaAcyclicNonconformal.induced V' hV').IsConnected)
    (h0 : (0 : Fin 9) ∈ V') (h1 : (1 : Fin 9) ∈ V') (h2 : (2 : Fin 9) ∈ V') :
    ∃ A, (alphaAcyclicNonconformal.induced V' hV').IsArticulationSet A := by
  set K := alphaAcyclicNonconformal.induced V' hV'
  have hsimple : K.IsSimpleHypergraph := hred
  obtain ⟨h3, h4⟩ := core_0_1_leaves hV' hsimple h0 h1
  obtain ⟨h5, h6⟩ := core_1_2_leaves hV' hsimple h1 h2
  obtain ⟨h7, h8⟩ := core_0_2_leaves hV' hsimple h0 h2
  have hVuniv : V' = Finset.univ := by
    ext x
    fin_cases x <;> simp_all
  have hvK : K.verts.Nonempty := ⟨0, by show (0 : Fin 9) ∈ V'; exact h0⟩
  have hi0 : (0 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
    rw [mem_inducedIndices_alphaNonconf]
    exact two_le_trace_card_of_pair (by decide : (0 : Fin 9) ≠ 1)
      ⟨by decide, h0⟩ ⟨by decide, h1⟩
  have hi1 : (1 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
    rw [mem_inducedIndices_alphaNonconf]
    exact two_le_trace_card_of_pair (by decide : (1 : Fin 9) ≠ 0)
      ⟨by decide, h1⟩ ⟨by decide, h0⟩
  let A : Finset (Fin 9) := {0, 1}
  have hAsub : A ⊆ K.verts := by
    intro z hz
    show z ∈ V'
    rw [hVuniv]
    exact Finset.mem_univ z
  have hAinter : ∃ e1 e2, A = K.edge e1 ∩ K.edge e2 := by
    refine ⟨⟨0, hi0⟩, ⟨1, hi1⟩, ?_⟩
    ext z
    fin_cases z <;>
      simp [A, K, MultiHypergraph.induced, MultiHypergraph.trace, hVuniv,
        alphaAcyclicNonconformal]
  have hu : (3 : Fin 9) ∈ K.verts \ A := by
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · show (3 : Fin 9) ∈ V'
      rw [hVuniv]
      exact Finset.mem_univ _
    · simp [A]
  have hv : (4 : Fin 9) ∈ K.verts \ A := by
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · show (4 : Fin 9) ∈ V'
      rw [hVuniv]
      exact Finset.mem_univ _
    · simp [A]
  have hleaf : ∀ i : Fin 6, (3 : Fin 9) ∈ alphaAcyclicNonconformal.edge i →
      i = 0 := by
    intro i
    fin_cases i <;> decide
  have hKcard : (K.edge ⟨0, hi0⟩).card ≠ 1 := by
    have hcard : (K.edge ⟨0, hi0⟩).card = 3 := by
      change (alphaAcyclicNonconformal.edge 0 ∩ V').card = 3
      rw [hVuniv]
      simp [alphaAcyclicNonconformal]
    omega
  have htrace : (K.trace (V' \ A) ⟨0, hi0⟩).card ≤ 1 := by
    have hset : K.trace (V' \ A) ⟨0, hi0⟩ = {(3 : Fin 9)} := by
      ext z
      fin_cases z <;>
        simp [K, A, MultiHypergraph.induced, MultiHypergraph.trace, hVuniv,
          alphaAcyclicNonconformal]
    rw [hset]
    simp
  have hiso := not_mem_double_induced_of_unique hV' hi0 hleaf hKcard htrace
  exact ⟨A, isArticulationSet_of_isolated hAsub hAinter hconn hvK hu hv
    (by decide) hiso⟩

private lemma articulation_core01 {V' : Finset (Fin 9)}
    (hV' : V' ⊆ alphaAcyclicNonconformal.verts)
    (hred : (alphaAcyclicNonconformal.induced V' hV').IsReducedHypergraph)
    (hconn : (alphaAcyclicNonconformal.induced V' hV').IsConnected)
    (h0 : (0 : Fin 9) ∈ V') (h1 : (1 : Fin 9) ∈ V') :
    ∃ A, (alphaAcyclicNonconformal.induced V' hV').IsArticulationSet A := by
  set K := alphaAcyclicNonconformal.induced V' hV'
  have hsimple : K.IsSimpleHypergraph := hred
  obtain ⟨h3, h4⟩ := core_0_1_leaves hV' hsimple h0 h1
  have htrace0 : alphaAcyclicNonconformal.edge 0 ∩ V' = {0, 1, 3} := by
    ext z; fin_cases z <;> simp [alphaAcyclicNonconformal, h0, h1, h3]
  have htrace1 : alphaAcyclicNonconformal.edge 1 ∩ V' = {0, 1, 4} := by
    ext z; fin_cases z <;> simp [alphaAcyclicNonconformal, h0, h1, h4]
  have hvK : K.verts.Nonempty := ⟨0, by show (0 : Fin 9) ∈ V'; exact h0⟩
  have hi0 : (0 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
    rw [mem_inducedIndices_alphaNonconf]
    exact two_le_trace_card_of_pair (by decide : (0 : Fin 9) ≠ 1)
      ⟨by decide, h0⟩ ⟨by decide, h1⟩
  have hi1 : (1 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
    rw [mem_inducedIndices_alphaNonconf]
    exact two_le_trace_card_of_pair (by decide : (1 : Fin 9) ≠ 0)
      ⟨by decide, h1⟩ ⟨by decide, h0⟩
  let A : Finset (Fin 9) := {0, 1}
  have hAsub : A ⊆ K.verts := by
    intro z hz
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
    show z ∈ V'
    rcases hz with rfl | rfl
    · exact h0
    · exact h1
  have hAinter : ∃ e1 e2, A = K.edge e1 ∩ K.edge e2 := by
    refine ⟨⟨0, hi0⟩, ⟨1, hi1⟩, ?_⟩
    ext z
    fin_cases z <;>
      simp [A, K, MultiHypergraph.induced, MultiHypergraph.trace, htrace0, htrace1]
  have hu : (3 : Fin 9) ∈ K.verts \ A := by
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · show (3 : Fin 9) ∈ V'; exact h3
    · simp [A]
  have hv : (4 : Fin 9) ∈ K.verts \ A := by
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · show (4 : Fin 9) ∈ V'; exact h4
    · simp [A]
  have hleaf : ∀ i : Fin 6, (3 : Fin 9) ∈ alphaAcyclicNonconformal.edge i →
      i = 0 := by
    intro i
    fin_cases i <;> decide
  have hKcard : (K.edge ⟨0, hi0⟩).card ≠ 1 := by
    have hcard : (K.edge ⟨0, hi0⟩).card = 3 := by
      change (alphaAcyclicNonconformal.edge 0 ∩ V').card = 3
      rw [htrace0]
      decide
    omega
  have htrace : (K.trace (V' \ A) ⟨0, hi0⟩).card ≤ 1 := by
    have hset : K.trace (V' \ A) ⟨0, hi0⟩ = {(3 : Fin 9)} := by
      ext z
      fin_cases z <;>
        simp [K, A, MultiHypergraph.induced, MultiHypergraph.trace, htrace0, h0, h1,
          h3]
    rw [hset]
    simp
  have hiso := not_mem_double_induced_of_unique hV' hi0 hleaf hKcard htrace
  exact ⟨A, isArticulationSet_of_isolated hAsub hAinter hconn hvK hu hv
    (by decide) hiso⟩

private lemma articulation_core12 {V' : Finset (Fin 9)}
    (hV' : V' ⊆ alphaAcyclicNonconformal.verts)
    (hred : (alphaAcyclicNonconformal.induced V' hV').IsReducedHypergraph)
    (hconn : (alphaAcyclicNonconformal.induced V' hV').IsConnected)
    (h1 : (1 : Fin 9) ∈ V') (h2 : (2 : Fin 9) ∈ V') :
    ∃ A, (alphaAcyclicNonconformal.induced V' hV').IsArticulationSet A := by
  set K := alphaAcyclicNonconformal.induced V' hV'
  have hsimple : K.IsSimpleHypergraph := hred
  obtain ⟨h5, h6⟩ := core_1_2_leaves hV' hsimple h1 h2
  have htrace2 : alphaAcyclicNonconformal.edge 2 ∩ V' = {1, 2, 5} := by
    ext z; fin_cases z <;> simp [alphaAcyclicNonconformal, h1, h2, h5]
  have htrace3 : alphaAcyclicNonconformal.edge 3 ∩ V' = {1, 2, 6} := by
    ext z; fin_cases z <;> simp [alphaAcyclicNonconformal, h1, h2, h6]
  have hvK : K.verts.Nonempty := ⟨1, by show (1 : Fin 9) ∈ V'; exact h1⟩
  have hi2 : (2 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
    rw [mem_inducedIndices_alphaNonconf]
    exact two_le_trace_card_of_pair (by decide : (1 : Fin 9) ≠ 2)
      ⟨by decide, h1⟩ ⟨by decide, h2⟩
  have hi3 : (3 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
    rw [mem_inducedIndices_alphaNonconf]
    exact two_le_trace_card_of_pair (by decide : (2 : Fin 9) ≠ 1)
      ⟨by decide, h2⟩ ⟨by decide, h1⟩
  let A : Finset (Fin 9) := {1, 2}
  have hAsub : A ⊆ K.verts := by
    intro z hz
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
    show z ∈ V'
    rcases hz with rfl | rfl
    · exact h1
    · exact h2
  have hAinter : ∃ e1 e2, A = K.edge e1 ∩ K.edge e2 := by
    refine ⟨⟨2, hi2⟩, ⟨3, hi3⟩, ?_⟩
    ext z
    fin_cases z <;>
      simp [A, K, MultiHypergraph.induced, MultiHypergraph.trace, htrace2, htrace3]
  have hu : (5 : Fin 9) ∈ K.verts \ A := by
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · show (5 : Fin 9) ∈ V'; exact h5
    · simp [A]
  have hv : (6 : Fin 9) ∈ K.verts \ A := by
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · show (6 : Fin 9) ∈ V'; exact h6
    · simp [A]
  have hleaf : ∀ i : Fin 6, (5 : Fin 9) ∈ alphaAcyclicNonconformal.edge i →
      i = 2 := by
    intro i
    fin_cases i <;> decide
  have hKcard : (K.edge ⟨2, hi2⟩).card ≠ 1 := by
    have hcard : (K.edge ⟨2, hi2⟩).card = 3 := by
      change (alphaAcyclicNonconformal.edge 2 ∩ V').card = 3
      rw [htrace2]
      decide
    omega
  have htrace : (K.trace (V' \ A) ⟨2, hi2⟩).card ≤ 1 := by
    have hset : K.trace (V' \ A) ⟨2, hi2⟩ = {(5 : Fin 9)} := by
      ext z
      fin_cases z <;>
        simp [K, A, MultiHypergraph.induced, MultiHypergraph.trace, htrace2,
          h1, h2, h5]
    rw [hset]
    simp
  have hiso := not_mem_double_induced_of_unique hV' hi2 hleaf hKcard htrace
  exact ⟨A, isArticulationSet_of_isolated hAsub hAinter hconn hvK hu hv
    (by decide) hiso⟩

private lemma articulation_core02 {V' : Finset (Fin 9)}
    (hV' : V' ⊆ alphaAcyclicNonconformal.verts)
    (hred : (alphaAcyclicNonconformal.induced V' hV').IsReducedHypergraph)
    (hconn : (alphaAcyclicNonconformal.induced V' hV').IsConnected)
    (h0 : (0 : Fin 9) ∈ V') (h2 : (2 : Fin 9) ∈ V') :
    ∃ A, (alphaAcyclicNonconformal.induced V' hV').IsArticulationSet A := by
  set K := alphaAcyclicNonconformal.induced V' hV'
  have hsimple : K.IsSimpleHypergraph := hred
  obtain ⟨h7, h8⟩ := core_0_2_leaves hV' hsimple h0 h2
  have htrace4 : alphaAcyclicNonconformal.edge 4 ∩ V' = {0, 2, 7} := by
    ext z; fin_cases z <;> simp [alphaAcyclicNonconformal, h0, h2, h7]
  have htrace5 : alphaAcyclicNonconformal.edge 5 ∩ V' = {0, 2, 8} := by
    ext z; fin_cases z <;> simp [alphaAcyclicNonconformal, h0, h2, h8]
  have hvK : K.verts.Nonempty := ⟨0, by show (0 : Fin 9) ∈ V'; exact h0⟩
  have hi4 : (4 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
    rw [mem_inducedIndices_alphaNonconf]
    exact two_le_trace_card_of_pair (by decide : (0 : Fin 9) ≠ 2)
      ⟨by decide, h0⟩ ⟨by decide, h2⟩
  have hi5 : (5 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
    rw [mem_inducedIndices_alphaNonconf]
    exact two_le_trace_card_of_pair (by decide : (2 : Fin 9) ≠ 0)
      ⟨by decide, h2⟩ ⟨by decide, h0⟩
  let A : Finset (Fin 9) := {0, 2}
  have hAsub : A ⊆ K.verts := by
    intro z hz
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
    show z ∈ V'
    rcases hz with rfl | rfl
    · exact h0
    · exact h2
  have hAinter : ∃ e1 e2, A = K.edge e1 ∩ K.edge e2 := by
    refine ⟨⟨4, hi4⟩, ⟨5, hi5⟩, ?_⟩
    ext z
    fin_cases z <;>
      simp [A, K, MultiHypergraph.induced, MultiHypergraph.trace, htrace4, htrace5]
  have hu : (7 : Fin 9) ∈ K.verts \ A := by
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · show (7 : Fin 9) ∈ V'; exact h7
    · simp [A]
  have hv : (8 : Fin 9) ∈ K.verts \ A := by
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · show (8 : Fin 9) ∈ V'; exact h8
    · simp [A]
  have hleaf : ∀ i : Fin 6, (7 : Fin 9) ∈ alphaAcyclicNonconformal.edge i →
      i = 4 := by
    intro i
    fin_cases i <;> decide
  have hKcard : (K.edge ⟨4, hi4⟩).card ≠ 1 := by
    have hcard : (K.edge ⟨4, hi4⟩).card = 3 := by
      change (alphaAcyclicNonconformal.edge 4 ∩ V').card = 3
      rw [htrace4]
      decide
    omega
  have htrace : (K.trace (V' \ A) ⟨4, hi4⟩).card ≤ 1 := by
    have hset : K.trace (V' \ A) ⟨4, hi4⟩ = {(7 : Fin 9)} := by
      ext z
      fin_cases z <;>
        simp [K, A, MultiHypergraph.induced, MultiHypergraph.trace, htrace4,
          h0, h2, h7]
    rw [hset]
    simp
  have hiso := not_mem_double_induced_of_unique hV' hi4 hleaf hKcard htrace
  exact ⟨A, isArticulationSet_of_isolated hAsub hAinter hconn hvK hu hv
    (by decide) hiso⟩

private lemma exists_mem_edge_of_walkIn {W κ : Type*} [Fintype κ] [DecidableEq W]
    {Γ : MultiHypergraph W κ} {n : ℕ} {x y : W}
    (h : Γ.WalkIn n x y) (hxy : x ≠ y) : ∃ j, x ∈ Γ.edge j := by
  cases n with
  | zero =>
      cases h with
      | zero => exact absurd rfl hxy
  | succ n =>
      cases h with
      | succ hxy' _ =>
          obtain ⟨j, hxj, -⟩ := hxy'
          exact ⟨j, hxj⟩

/-- Any active index adjacent to a core vertex `c` with `x ∈ edge j`, `x ∈ V'`
and `x ≠ c` has trace `{c,x}`. -/
private lemma trace_eq_core_of_member {V' : Finset (Fin 9)}
    {j : Fin 6} {x c l1 l2 l3 l4 : Fin 9} {i1 i2 i3 i4 : Fin 6}
    (hxV : x ∈ V') (hxE : x ∈ alphaAcyclicNonconformal.edge j) (hxc : x ≠ c)
    (hcases :
      (j = i1 ∧ l1 ∈ V' ∧ alphaAcyclicNonconformal.edge j ∩ V' = {c, l1}) ∨
      (j = i2 ∧ l2 ∈ V' ∧ alphaAcyclicNonconformal.edge j ∩ V' = {c, l2}) ∨
      (j = i3 ∧ l3 ∈ V' ∧ alphaAcyclicNonconformal.edge j ∩ V' = {c, l3}) ∨
      (j = i4 ∧ l4 ∈ V' ∧ alphaAcyclicNonconformal.edge j ∩ V' = {c, l4})) :
    alphaAcyclicNonconformal.edge j ∩ V' = {c, x} := by
  have hxT : x ∈ alphaAcyclicNonconformal.edge j ∩ V' :=
    Finset.mem_inter.mpr ⟨hxE, hxV⟩
  rcases hcases with ⟨rfl, -, hT⟩ | ⟨rfl, -, hT⟩ | ⟨rfl, -, hT⟩ | ⟨rfl, -, hT⟩
  all_goals
    rw [hT] at hxT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with hxc' | hxl
    · exact absurd hxc' hxc
    · rw [hxl]
      exact hT

/-- Generic completion of the "single core vertex" case: the induced
hypergraph is a star centered at `c`, and removing `c` isolates at least two
leaves (or the whole vertex set is a single edge). -/
private lemma single_core_continuation {V' : Finset (Fin 9)}
    (hV' : V' ⊆ alphaAcyclicNonconformal.verts)
    (hconn : (alphaAcyclicNonconformal.induced V' hV').IsConnected)
    {c l : Fin 9} (hc : c ∈ V') (hl : l ∈ V') (hcl : l ≠ c)
    {i0 : Fin 6} (hi0 : i0 ∈ alphaAcyclicNonconformal.inducedIndices V')
    (htrace : alphaAcyclicNonconformal.edge i0 ∩ V' = {c, l})
    (hleaf : ∀ k : Fin 6, l ∈ alphaAcyclicNonconformal.edge k → k = i0)
    (hclass : ∀ {j : Fin 6} {x : Fin 9},
      j ∈ alphaAcyclicNonconformal.inducedIndices V' → x ∈ V' →
      x ∈ alphaAcyclicNonconformal.edge j → x ≠ c →
      alphaAcyclicNonconformal.edge j ∩ V' = {c, x}) :
    ∃ A, (alphaAcyclicNonconformal.induced V' hV').IsArticulationSet A := by
  set K := alphaAcyclicNonconformal.induced V' hV'
  have hvK : K.verts.Nonempty := ⟨c, by show c ∈ V'; exact hc⟩
  have hKedge_i : K.edge ⟨i0, hi0⟩ = {c, l} := by
    change alphaAcyclicNonconformal.edge i0 ∩ V' = {c, l}
    exact htrace
  by_cases hVsub : V' ⊆ ({c, l} : Finset (Fin 9))
  · -- The whole induced hypergraph is the single edge `{c,l}`.
    have hVeq : V' = {c, l} := Finset.Subset.antisymm hVsub (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hc
      · exact hl)
    let A : Finset (Fin 9) := {c, l}
    have hAsub : A ⊆ K.verts := by
      intro z hz
      show z ∈ V'
      rw [hVeq]
      exact hz
    have hAinter : ∃ e1 e2, A = K.edge e1 ∩ K.edge e2 := by
      refine ⟨⟨i0, hi0⟩, ⟨i0, hi0⟩, ?_⟩
      rw [hKedge_i, Finset.inter_self]
    have hempty : K.verts \ A = ∅ := by
      show V' \ {c, l} = ∅
      rw [hVeq]
      simp
    exact ⟨A, hAsub, hAinter, Or.inl hempty⟩
  · -- There is another vertex `x`; connectedness gives a second active edge
    -- through `c` and a distinct leaf, so `{c}` is an articulation set.
    have hex : ∃ x ∈ V', x ∉ ({c, l} : Finset (Fin 9)) := by
      by_contra h
      apply hVsub
      intro z hz
      by_contra hz'
      exact h ⟨z, hz, hz'⟩
    obtain ⟨x, hxV, hxnot⟩ := hex
    have hxc : x ≠ c := by
      intro h
      apply hxnot
      simp [h]
    have hxl : x ≠ l := by
      intro h
      apply hxnot
      simp [h]
    obtain ⟨n, hwalk⟩ := hconn x (show x ∈ K.verts from hxV) c (show c ∈ K.verts from hc)
    obtain ⟨j, hxj⟩ := exists_mem_edge_of_walkIn hwalk hxc
    let jorig : Fin 6 := j.val
    have hjI : jorig ∈ alphaAcyclicNonconformal.inducedIndices V' := j.property
    have hxjE : x ∈ alphaAcyclicNonconformal.edge jorig := by
      have h1 : x ∈ K.edge j := hxj
      change x ∈ alphaAcyclicNonconformal.edge jorig ∩ V' at h1
      exact (Finset.mem_inter.mp h1).1
    have htrace_j := hclass hjI hxV hxjE hxc
    have hKedge_j : K.edge j = {c, x} := by
      change alphaAcyclicNonconformal.edge jorig ∩ V' = {c, x}
      exact htrace_j
    let A : Finset (Fin 9) := {c}
    have hAsub : A ⊆ K.verts := by
      intro z hz
      simp only [A, Finset.mem_singleton] at hz
      show z ∈ V'
      rw [hz]
      exact hc
    have hAinter : ∃ e1 e2, A = K.edge e1 ∩ K.edge e2 := by
      refine ⟨⟨i0, hi0⟩, j, ?_⟩
      rw [hKedge_i, hKedge_j]
      ext z
      simp only [A, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        rw [hz]
        constructor <;> simp
      · rintro ⟨h1, h2⟩
        rcases h1 with h1 | h1
        · exact h1
        · rcases h2 with h2 | h2
          · exact h2
          · exact absurd (h1.symm.trans h2) (Ne.symm hxl)
    have hu : l ∈ K.verts \ A := by
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · show l ∈ V'; exact hl
      · simp only [A, Finset.mem_singleton]
        exact hcl
    have hv : x ∈ K.verts \ A := by
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · show x ∈ V'; exact hxV
      · simp only [A, Finset.mem_singleton]
        exact hxc
    have hKcard : (K.edge ⟨i0, hi0⟩).card ≠ 1 := by
      rw [hKedge_i, Finset.card_pair (Ne.symm hcl)]
      decide
    have htr_set : K.trace (V' \ ({c} : Finset (Fin 9))) ⟨i0, hi0⟩ = {l} := by
      ext z
      change z ∈ (alphaAcyclicNonconformal.edge i0 ∩ V') ∩
        (V' \ ({c} : Finset (Fin 9))) ↔ z ∈ ({l} : Finset (Fin 9))
      rw [htrace]
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hzcl, -, hzc⟩
        rcases hzcl with hzc' | hzl
        · exact absurd hzc' hzc
        · exact hzl
      · intro hzl
        subst z
        exact ⟨Or.inr rfl, hl, hcl⟩
    have htr_le : (K.trace (V' \ ({c} : Finset (Fin 9))) ⟨i0, hi0⟩).card ≤ 1 := by
      rw [htr_set]
      simp
    have hiso := not_mem_double_induced_of_unique hV' hi0 hleaf hKcard htr_le
    exact ⟨A, isArticulationSet_of_isolated hAsub hAinter hconn hvK hu hv
      (Ne.symm hxl) hiso⟩

private lemma articulation_core0_only {V' : Finset (Fin 9)}
    (hV' : V' ⊆ alphaAcyclicNonconformal.verts)
    (hconn : (alphaAcyclicNonconformal.induced V' hV').IsConnected)
    (h0 : (0 : Fin 9) ∈ V') (h1 : (1 : Fin 9) ∉ V') (h2 : (2 : Fin 9) ∉ V')
    (hI : Nonempty ↥(alphaAcyclicNonconformal.inducedIndices V')) :
    ∃ A, (alphaAcyclicNonconformal.induced V' hV').IsArticulationSet A := by
  obtain ⟨⟨i0, hi0⟩⟩ := hI
  have hclass : ∀ {j : Fin 6} {x : Fin 9},
      j ∈ alphaAcyclicNonconformal.inducedIndices V' → x ∈ V' →
      x ∈ alphaAcyclicNonconformal.edge j → x ≠ 0 →
      alphaAcyclicNonconformal.edge j ∩ V' = {0, x} := by
    intro j x hj hjV hjE hj0
    exact trace_eq_core_of_member (c := 0) (i1 := 0) (i2 := 1) (i3 := 4) (i4 := 5)
      (l1 := 3) (l2 := 4) (l3 := 7) (l4 := 8) hjV hjE hj0
      (active_core0_cases (V' := V') h0 h1 h2 hj)
  rcases active_core0_cases (V' := V') h0 h1 h2 hi0 with
    ⟨hi_eq, h3, hT⟩ | ⟨hi_eq, h4, hT⟩ | ⟨hi_eq, h7, hT⟩ | ⟨hi_eq, h8, hT⟩
  · have htrace : alphaAcyclicNonconformal.edge 0 ∩ V' = {0, 3} := by
      rwa [hi_eq] at hT
    have hi0' : (0 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
      rwa [hi_eq] at hi0
    exact single_core_continuation hV' hconn h0 h3 (by decide) hi0' htrace
      (by intro k; fin_cases k <;> decide)
      (by intro j x hj hjV hjE hj0; exact hclass hj hjV hjE hj0)
  · have htrace : alphaAcyclicNonconformal.edge 1 ∩ V' = {0, 4} := by
      rwa [hi_eq] at hT
    have hi0' : (1 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
      rwa [hi_eq] at hi0
    exact single_core_continuation hV' hconn h0 h4 (by decide) hi0' htrace
      (by intro k; fin_cases k <;> decide)
      (by intro j x hj hjV hjE hj0; exact hclass hj hjV hjE hj0)
  · have htrace : alphaAcyclicNonconformal.edge 4 ∩ V' = {0, 7} := by
      rwa [hi_eq] at hT
    have hi0' : (4 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
      rwa [hi_eq] at hi0
    exact single_core_continuation hV' hconn h0 h7 (by decide) hi0' htrace
      (by intro k; fin_cases k <;> decide)
      (by intro j x hj hjV hjE hj0; exact hclass hj hjV hjE hj0)
  · have htrace : alphaAcyclicNonconformal.edge 5 ∩ V' = {0, 8} := by
      rwa [hi_eq] at hT
    have hi0' : (5 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
      rwa [hi_eq] at hi0
    exact single_core_continuation hV' hconn h0 h8 (by decide) hi0' htrace
      (by intro k; fin_cases k <;> decide)
      (by intro j x hj hjV hjE hj0; exact hclass hj hjV hjE hj0)

private lemma articulation_core1_only {V' : Finset (Fin 9)}
    (hV' : V' ⊆ alphaAcyclicNonconformal.verts)
    (hconn : (alphaAcyclicNonconformal.induced V' hV').IsConnected)
    (h0 : (0 : Fin 9) ∉ V') (h1 : (1 : Fin 9) ∈ V') (h2 : (2 : Fin 9) ∉ V')
    (hI : Nonempty ↥(alphaAcyclicNonconformal.inducedIndices V')) :
    ∃ A, (alphaAcyclicNonconformal.induced V' hV').IsArticulationSet A := by
  obtain ⟨⟨i0, hi0⟩⟩ := hI
  have hclass : ∀ {j : Fin 6} {x : Fin 9},
      j ∈ alphaAcyclicNonconformal.inducedIndices V' → x ∈ V' →
      x ∈ alphaAcyclicNonconformal.edge j → x ≠ 1 →
      alphaAcyclicNonconformal.edge j ∩ V' = {1, x} := by
    intro j x hj hjV hjE hj1
    exact trace_eq_core_of_member (c := 1) (i1 := 0) (i2 := 1) (i3 := 2) (i4 := 3)
      (l1 := 3) (l2 := 4) (l3 := 5) (l4 := 6) hjV hjE hj1
      (active_core1_cases (V' := V') h0 h1 h2 hj)
  rcases active_core1_cases (V' := V') h0 h1 h2 hi0 with
    ⟨hi_eq, h3, hT⟩ | ⟨hi_eq, h4, hT⟩ | ⟨hi_eq, h5, hT⟩ | ⟨hi_eq, h6, hT⟩
  · have htrace : alphaAcyclicNonconformal.edge 0 ∩ V' = {1, 3} := by
      rw [hi_eq] at hT; exact hT
    have hi0' : (0 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
      rwa [hi_eq] at hi0
    exact single_core_continuation hV' hconn h1 h3 (by decide) hi0' htrace
      (by intro k; fin_cases k <;> decide)
      (by intro j x hj hjV hjE hj1; exact hclass hj hjV hjE hj1)
  · have htrace : alphaAcyclicNonconformal.edge 1 ∩ V' = {1, 4} := by
      rw [hi_eq] at hT; exact hT
    have hi0' : (1 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
      rwa [hi_eq] at hi0
    exact single_core_continuation hV' hconn h1 h4 (by decide) hi0' htrace
      (by intro k; fin_cases k <;> decide)
      (by intro j x hj hjV hjE hj1; exact hclass hj hjV hjE hj1)
  · have htrace : alphaAcyclicNonconformal.edge 2 ∩ V' = {1, 5} := by
      rw [hi_eq] at hT; exact hT
    have hi0' : (2 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
      rwa [hi_eq] at hi0
    exact single_core_continuation hV' hconn h1 h5 (by decide) hi0' htrace
      (by intro k; fin_cases k <;> decide)
      (by intro j x hj hjV hjE hj1; exact hclass hj hjV hjE hj1)
  · have htrace : alphaAcyclicNonconformal.edge 3 ∩ V' = {1, 6} := by
      rw [hi_eq] at hT; exact hT
    have hi0' : (3 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
      rwa [hi_eq] at hi0
    exact single_core_continuation hV' hconn h1 h6 (by decide) hi0' htrace
      (by intro k; fin_cases k <;> decide)
      (by intro j x hj hjV hjE hj1; exact hclass hj hjV hjE hj1)

private lemma articulation_core2_only {V' : Finset (Fin 9)}
    (hV' : V' ⊆ alphaAcyclicNonconformal.verts)
    (hconn : (alphaAcyclicNonconformal.induced V' hV').IsConnected)
    (h0 : (0 : Fin 9) ∉ V') (h1 : (1 : Fin 9) ∉ V') (h2 : (2 : Fin 9) ∈ V')
    (hI : Nonempty ↥(alphaAcyclicNonconformal.inducedIndices V')) :
    ∃ A, (alphaAcyclicNonconformal.induced V' hV').IsArticulationSet A := by
  obtain ⟨⟨i0, hi0⟩⟩ := hI
  have hclass : ∀ {j : Fin 6} {x : Fin 9},
      j ∈ alphaAcyclicNonconformal.inducedIndices V' → x ∈ V' →
      x ∈ alphaAcyclicNonconformal.edge j → x ≠ 2 →
      alphaAcyclicNonconformal.edge j ∩ V' = {2, x} := by
    intro j x hj hjV hjE hj2
    exact trace_eq_core_of_member (c := 2) (i1 := 2) (i2 := 3) (i3 := 4) (i4 := 5)
      (l1 := 5) (l2 := 6) (l3 := 7) (l4 := 8) hjV hjE hj2
      (active_core2_cases (V' := V') h0 h1 h2 hj)
  rcases active_core2_cases (V' := V') h0 h1 h2 hi0 with
    ⟨hi_eq, h5, hT⟩ | ⟨hi_eq, h6, hT⟩ | ⟨hi_eq, h7, hT⟩ | ⟨hi_eq, h8, hT⟩
  · have htrace : alphaAcyclicNonconformal.edge 2 ∩ V' = {2, 5} := by
      rw [hi_eq] at hT; exact hT
    have hi0' : (2 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
      rwa [hi_eq] at hi0
    exact single_core_continuation hV' hconn h2 h5 (by decide) hi0' htrace
      (by intro k; fin_cases k <;> decide)
      (by intro j x hj hjV hjE hj2; exact hclass hj hjV hjE hj2)
  · have htrace : alphaAcyclicNonconformal.edge 3 ∩ V' = {2, 6} := by
      rw [hi_eq] at hT; exact hT
    have hi0' : (3 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
      rwa [hi_eq] at hi0
    exact single_core_continuation hV' hconn h2 h6 (by decide) hi0' htrace
      (by intro k; fin_cases k <;> decide)
      (by intro j x hj hjV hjE hj2; exact hclass hj hjV hjE hj2)
  · have htrace : alphaAcyclicNonconformal.edge 4 ∩ V' = {2, 7} := by
      rw [hi_eq] at hT; exact hT
    have hi0' : (4 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
      rwa [hi_eq] at hi0
    exact single_core_continuation hV' hconn h2 h7 (by decide) hi0' htrace
      (by intro k; fin_cases k <;> decide)
      (by intro j x hj hjV hjE hj2; exact hclass hj hjV hjE hj2)
  · have htrace : alphaAcyclicNonconformal.edge 5 ∩ V' = {2, 8} := by
      rw [hi_eq] at hT; exact hT
    have hi0' : (5 : Fin 6) ∈ alphaAcyclicNonconformal.inducedIndices V' := by
      rwa [hi_eq] at hi0
    exact single_core_continuation hV' hconn h2 h8 (by decide) hi0' htrace
      (by intro k; fin_cases k <;> decide)
      (by intro j x hj hjV hjE hj2; exact hclass hj hjV hjE hj2)

private lemma no_active_core_none {V' : Finset (Fin 9)}
    (h0 : (0 : Fin 9) ∉ V') (h1 : (1 : Fin 9) ∉ V') (h2 : (2 : Fin 9) ∉ V')
    (i : Fin 6) : i ∉ alphaAcyclicNonconformal.inducedIndices V' := by
  fin_cases i
  · exact not_mem_induced_of_subset_singleton (V' := V') (i := 0) (l := 3) (fun z hz => by
      have hzE : z ∈ alphaAcyclicNonconformal.edge 0 := (Finset.mem_inter.mp hz).1
      have hzV : z ∈ V' := (Finset.mem_inter.mp hz).2
      simp only [Finset.mem_singleton]
      fin_cases z <;> simp_all [alphaAcyclicNonconformal])
  · exact not_mem_induced_of_subset_singleton (V' := V') (i := 1) (l := 4) (fun z hz => by
      have hzE : z ∈ alphaAcyclicNonconformal.edge 1 := (Finset.mem_inter.mp hz).1
      have hzV : z ∈ V' := (Finset.mem_inter.mp hz).2
      simp only [Finset.mem_singleton]
      fin_cases z <;> simp_all [alphaAcyclicNonconformal])
  · exact not_mem_induced_of_subset_singleton (V' := V') (i := 2) (l := 5) (fun z hz => by
      have hzE : z ∈ alphaAcyclicNonconformal.edge 2 := (Finset.mem_inter.mp hz).1
      have hzV : z ∈ V' := (Finset.mem_inter.mp hz).2
      simp only [Finset.mem_singleton]
      fin_cases z <;> simp_all [alphaAcyclicNonconformal])
  · exact not_mem_induced_of_subset_singleton (V' := V') (i := 3) (l := 6) (fun z hz => by
      have hzE : z ∈ alphaAcyclicNonconformal.edge 3 := (Finset.mem_inter.mp hz).1
      have hzV : z ∈ V' := (Finset.mem_inter.mp hz).2
      simp only [Finset.mem_singleton]
      fin_cases z <;> simp_all [alphaAcyclicNonconformal])
  · exact not_mem_induced_of_subset_singleton (V' := V') (i := 4) (l := 7) (fun z hz => by
      have hzE : z ∈ alphaAcyclicNonconformal.edge 4 := (Finset.mem_inter.mp hz).1
      have hzV : z ∈ V' := (Finset.mem_inter.mp hz).2
      simp only [Finset.mem_singleton]
      fin_cases z <;> simp_all [alphaAcyclicNonconformal])
  · exact not_mem_induced_of_subset_singleton (V' := V') (i := 5) (l := 8) (fun z hz => by
      have hzE : z ∈ alphaAcyclicNonconformal.edge 5 := (Finset.mem_inter.mp hz).1
      have hzV : z ∈ V' := (Finset.mem_inter.mp hz).2
      simp only [Finset.mem_singleton]
      fin_cases z <;> simp_all [alphaAcyclicNonconformal])

/-- Under the book-faithful canonical reduced induced definition,
`alphaAcyclicNonconformal` is **not** α-acyclic: on `V' = {0,1,2}` the
distinct maximal traces are the three pair edges `{0,1}, {1,2}, {0,2}` of
`K₃`, and `K₃` has no articulation set. -/
theorem alphaAcyclicNonconformal_not_isAlphaAcyclic :
    ¬ alphaAcyclicNonconformal.IsAlphaAcyclic := by
  intro hα
  have hmax : alphaAcyclicNonconformal.maximalInducedTraces {0, 1, 2} =
      ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 9))) := by
    decide
  have hV'sub : ({0, 1, 2} : Finset (Fin 9)) ⊆ alphaAcyclicNonconformal.verts := by
    intro x _
    exact Finset.mem_univ x
  set K := alphaAcyclicNonconformal.reducedInduced {0, 1, 2} hV'sub
  have hclique : ∀ x ∈ K.verts, ∀ y ∈ K.verts, x ≠ y →
      ∃ u, x ∈ K.edge u ∧ y ∈ K.edge u := by
    intro x hx y hy hxy
    have hpair_mem : ({x, y} : Finset (Fin 9)) ∈
        alphaAcyclicNonconformal.maximalInducedTraces {0, 1, 2} := by
      rw [hmax]
      change x ∈ ({0, 1, 2} : Finset (Fin 9)) at hx
      change y ∈ ({0, 1, 2} : Finset (Fin 9)) at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | decide
    refine ⟨⟨{x, y}, hpair_mem⟩, ?_, ?_⟩
    · show x ∈ ({x, y} : Finset (Fin 9)); simp
    · show y ∈ ({x, y} : Finset (Fin 9)); simp
  have hproper : ∀ u, K.edge u ≠ K.verts := by
    intro u heq
    have hu : u.val ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 9))) :=
      hmax ▸ u.property
    have hcard2 : (u.val).card = 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h <;> rw [h] <;> decide
    have hc := congrArg Finset.card heq
    simp [K, reducedInduced, hcard2] at hc
  have hconn : K.IsConnected := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      exact ⟨0, WalkIn.zero x⟩
    · obtain ⟨u, hxu, hyu⟩ := hclique x hx y hy hxy
      exact ⟨1, WalkIn.succ ⟨u, hxu, hyu⟩ (WalkIn.zero y)⟩
  have hvK : K.verts.Nonempty := ⟨0, by simp [K, reducedInduced]⟩
  have hI : Nonempty ↥(alphaAcyclicNonconformal.maximalInducedTraces {0, 1, 2}) :=
    ⟨⟨{0, 1}, by rw [hmax]; decide⟩⟩
  obtain ⟨A, hA⟩ := hα.2 {0, 1, 2} hV'sub hconn hI
  exact not_isArticulationSet_of_completeTwoSection hconn hvK hclique hproper A hA

theorem alphaAcyclicNonconformal_not_isDualSubtreeHypergraph :
    ¬ alphaAcyclicNonconformal.IsDualSubtreeHypergraph := by
  intro h
  have hdualhelly : (alphaAcyclicNonconformal.dual).IsHelly :=
    IsSubtreeHypergraph.isHelly h
      ⟨0, by simp [MultiHypergraph.dual]⟩
  have : Nonempty (Fin 6) := ⟨0⟩
  exact alphaAcyclicNonconformal_not_isConformal
    ((isConformal_iff_isHelly_dual
      alphaAcyclicNonconformal_isWithoutIsolatedVertex).mpr hdualhelly)

/-- The counterexample satisfies all standing hypotheses of Theorem 4.12 and
is not α-acyclic (its canonical reduced induced subhypergraph on `{0,1,2}` is
`K₃`, with no articulation set); it is also not conformal, not dual-subtree,
and not Graham-reducible. -/
theorem alphaAcyclicNonconformal_counterexample :
    alphaAcyclicNonconformal.IsSimpleHypergraph ∧
    alphaAcyclicNonconformal.IsConnected ∧
    alphaAcyclicNonconformal.IsWithoutIsolatedVertex ∧
    (∀ i, (alphaAcyclicNonconformal.edge i).Nonempty) ∧
    alphaAcyclicNonconformal.verts.Nonempty ∧
    ¬ alphaAcyclicNonconformal.IsAlphaAcyclic ∧
    ¬ alphaAcyclicNonconformal.IsConformal ∧
    ¬ alphaAcyclicNonconformal.IsDualSubtreeHypergraph ∧
    ¬ (alphaAcyclicNonconformal.IsConformal ∧
        alphaAcyclicNonconformal.twoSection.IsChordal) ∧
    ¬ GrahamReducible alphaAcyclicNonconformal :=
  ⟨alphaAcyclicNonconformal_isSimpleHypergraph,
   alphaAcyclicNonconformal_isConnected,
   alphaAcyclicNonconformal_isWithoutIsolatedVertex,
   alphaAcyclicNonconformal_edge_nonempty,
   alphaAcyclicNonconformal_verts_nonempty,
   alphaAcyclicNonconformal_not_isAlphaAcyclic,
   alphaAcyclicNonconformal_not_isConformal,
   alphaAcyclicNonconformal_not_isDualSubtreeHypergraph,
   fun h => alphaAcyclicNonconformal_not_isConformal h.1,
   alphaAcyclicNonconformal_not_grahamReducible⟩


/-! ### Counterexample to the maximal contained-edge reading of Theorem 4.13(a⇔c) -/

/-- The six-vertex hypergraph with edges `e₀={0,1,3}`, `e₁={1,2,4}`,
`e₂={2,0,5}` and `f={0,1,2}`. It carries the `β`-cycle
`0-e₀-1-e₁-2-e₂-0`, but every maximal contained-edge subhypergraph
`cH.subhypergraph V'` is `α`-acyclic: containing all three `eᵢ` forces
`V' = univ`, hence also the central edge `f`, which breaks the obstruction. -/
def cH : MultiHypergraph (Fin 6) (Fin 4) where
  verts := Finset.univ
  edge := ![{0, 1, 3}, {1, 2, 4}, {2, 0, 5}, {0, 1, 2}]
  edge_subset_verts := by
    intro i
    exact Finset.subset_univ _

def cHBetaCycle : cH.PathData 0 0 3 where
  vertex := ![0, 1, 2, 0]
  edgeAt := ![0, 1, 2]
  vertex_zero := rfl
  vertex_last := rfl
  mem_edge := by
    intro k
    fin_cases k <;> decide
  vertex_distinct := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp_all
  edge_injective := by
    intro p q h
    fin_cases p <;> fin_cases q <;> revert h <;> decide

/-- The explicit `β`-cycle `0-e₀-1-e₁-2-e₂-0` of `cH`. -/
theorem cHBetaCycle_isBetaCycle : cHBetaCycle.IsBetaCycle := by
  unfold PathData.IsBetaCycle
  constructor
  · decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide

/-- `cH` is not `β`-acyclic, witnessed by `cHBetaCycle`. -/
theorem cH_not_isBetaAcyclic : ¬ cH.IsBetaAcyclic := by
  intro h
  exact h cHBetaCycle cHBetaCycle_isBetaCycle

/-- `cH` is simple (its four triples are an antichain). -/
theorem cH_isSimpleHypergraph : cH.IsSimpleHypergraph := by
  unfold MultiHypergraph.IsSimpleHypergraph
  decide

/-- Removing isolated vertices (taking vertices to be the edge union) does
not affect `α`-acyclicity. -/
private def edgeUnionCore {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq V] (H : MultiHypergraph V ι) :
    MultiHypergraph V ι where
  verts := H.edgeUnion
  edge := H.edge
  edge_subset_verts := fun i _x hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩

private lemma isAlphaAcyclic_of_core {V : Type*} {ι : Type*} [Fintype ι]
    [DecidableEq V] [DecidableEq ι] {H : MultiHypergraph V ι}
    (hcore : (edgeUnionCore H).IsAlphaAcyclic) : H.IsAlphaAcyclic := by
  classical
  constructor
  · exact hcore.1
  · intro V' hV' hconn hI
    have hedge_sub_union : ∀ u : {s : Finset V // s ∈ H.maximalInducedTraces V'},
        (H.reducedInduced V' hV').edge u ⊆ H.edgeUnion := by
      intro u z hz
      have hu : (H.reducedInduced V' hV').edge u ∈ H.inducedTraceSet V' :=
        reducedInduced_edge_mem_inducedTraceSet H V' hV' u
      obtain ⟨j, -, hj⟩ := mem_inducedTraceSet_iff.mp hu
      have hzT : z ∈ H.trace V' j := by
        rw [hj]
        exact hz
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, (Finset.mem_inter.mp hzT).1⟩
    have hV'core : V' ⊆ (edgeUnionCore H).verts := by
      intro z hzV
      by_contra hzU
      have hno : ∀ i, z ∉ (H.reducedInduced V' hV').edge i :=
        fun i hz => hzU (hedge_sub_union i hz)
      obtain ⟨u0⟩ := hI
      have hu0ne : ((H.reducedInduced V' hV').edge u0).Nonempty :=
        maximalInducedTraces_nonempty u0.property
      obtain ⟨y, hy⟩ := hu0ne
      have hyV : y ∈ (H.reducedInduced V' hV').verts :=
        (H.reducedInduced V' hV').edge_subset_verts u0 hy
      obtain ⟨n, hw⟩ := hconn z hzV y hyV
      cases hw with
      | zero =>
          exact hno u0 (by simpa using hy)
      | succ hstep _ =>
          obtain ⟨i, hzi, -⟩ := hstep
          exact hno i hzi
    exact hcore.2 V' hV'core hconn hI


private lemma cH_inter_subset_f :
    ∀ i j : Fin 4, i ≠ j → cH.edge i ∩ cH.edge j ⊆ cH.edge 3 := by
  decide

private lemma starGraph_walk_of_root_mem {α : Type*} (r : α) {S : Finset α}
    {i j : α} (hr : r ∈ S) (hi : i ∈ S) (hj : j ∈ S) :
    ∃ p : (SimpleGraph.starGraph r).Walk i j, ∀ k ∈ p.support, k ∈ S := by
  by_cases hir : i = r
  · rw [hir]
    by_cases hjr : j = r
    · rw [hjr]
      refine ⟨SimpleGraph.Walk.nil, ?_⟩
      intro k hk
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hk
      subst hk
      exact hr
    · refine ⟨SimpleGraph.Walk.cons ?_ SimpleGraph.Walk.nil, ?_⟩
      · exact SimpleGraph.starGraph_center_adj (r := r) (v := j) (Ne.symm hjr)
      · intro k hk
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hk
        simp only [List.mem_cons, List.not_mem_nil,
          or_false] at hk
        rcases hk with rfl | rfl
        · exact hr
        · exact hj
  · by_cases hjr : j = r
    · rw [hjr]
      refine ⟨SimpleGraph.Walk.cons ?_ SimpleGraph.Walk.nil, ?_⟩
      · exact SimpleGraph.starGraph_center_adj' (r := r) (v := i) (Ne.symm hir)
      · intro k hk
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hk
        simp only [List.mem_cons, List.not_mem_nil,
          or_false] at hk
        rcases hk with rfl | rfl
        · exact hi
        · exact hr
    · let p2 : (SimpleGraph.starGraph r).Walk r j :=
        SimpleGraph.Walk.cons
          (SimpleGraph.starGraph_center_adj (r := r) (v := j) (Ne.symm hjr))
          SimpleGraph.Walk.nil
      let p1 : (SimpleGraph.starGraph r).Walk i j :=
        SimpleGraph.Walk.cons
          (SimpleGraph.starGraph_center_adj' (r := r) (v := i) (Ne.symm hir)) p2
      refine ⟨p1, ?_⟩
      intro k hk
      change k ∈ p1.support at hk
      dsimp only [p1] at hk
      rw [SimpleGraph.Walk.support_cons] at hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hk2
      · exact hi
      dsimp only [p2] at hk2
      rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hk2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk2
      rcases hk2 with rfl | rfl
      · exact hr
      · exact hj

private lemma Fin4_three_distinct_ne_three {a b c : Fin 4}
    (ha : a ≠ 3) (hb : b ≠ 3) (hc : c ≠ 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({0, 1, 2} : Finset (Fin 4)) = {a, b, c} := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> decide

/-- Every maximal contained-edge subhypergraph `cH.subhypergraph V'` is
`α`-acyclic (under the canonical reduced-induced definition). The edge family
is a subfamily of the four triples; when all three of `e₀,e₁,e₂` are contained
then `V' = univ` and the central edge `f` is contained too, and every nonempty
such family has a star join tree (rooted at `f` when present, otherwise on at
most two of `e₀,e₁,e₂`). -/
theorem cH_subhypergraph_isAlphaAcyclic (V' : Finset (Fin 6))
    (hV' : V' ⊆ cH.verts) :
    (cH.subhypergraph V' hV').IsAlphaAcyclic := by
  classical
  let H' := cH.subhypergraph V' hV'
  let F := cH.subhypergraphIndices V'
  have hsimpleH' : H'.IsSimpleHypergraph := by
    intro i j hij
    apply Subtype.ext
    exact cH_isSimpleHypergraph i.val j.val hij
  by_cases hF : F.Nonempty
  · have memF : ∀ i : Fin 4, i ∈ F ↔ cH.edge i ⊆ V' := by
      intro i
      simp [F, MultiHypergraph.subhypergraphIndices]
    have closure : (0 : Fin 4) ∈ F → (1 : Fin 4) ∈ F → (2 : Fin 4) ∈ F →
        (3 : Fin 4) ∈ F := by
      intro h0 h1 h2
      rw [memF]
      intro z hz
      fin_cases z <;> simp [cH] at hz ⊢
      · exact (memF 0).mp h0 (by decide)
      · exact (memF 0).mp h0 (by decide)
      · exact (memF 1).mp h1 (by decide)
    have hFtype : Nonempty ↥F := by
      obtain ⟨x, hx⟩ := hF
      exact ⟨⟨x, hx⟩⟩
    let r : ↥F := if h3 : (3 : Fin 4) ∈ F then ⟨3, h3⟩ else Classical.choice hFtype
    have hcoreDual : (edgeUnionCore H').IsDualSubtreeHypergraph := by
      rw [isDualSubtreeHypergraph_iff_hasJoinTree]
      refine ⟨SimpleGraph.starGraph r, SimpleGraph.isTree_starGraph r, ?_⟩
      intro x
      constructor
      · have hxU : x.val ∈ H'.edgeUnion := x.property
        obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hxU
        refine ⟨i, ?_⟩
        show i ∈ (edgeUnionCore H').star x.val
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
      · intro i hi j hj
        by_cases hrS : r ∈ (edgeUnionCore H').star x.val
        · exact starGraph_walk_of_root_mem r hrS hi hj
        · have hxi : x.val ∈ H'.edge i := (Finset.mem_filter.mp hi).2
          have hxj : x.val ∈ H'.edge j := (Finset.mem_filter.mp hj).2
          have hri : r ≠ i := by
            intro h
            apply hrS
            subst h
            exact hi
          have hrj : r ≠ j := by
            intro h
            apply hrS
            subst h
            exact hj
          have hij : i = j := by
            by_contra hne
            have hneval : i.val ≠ j.val := fun h => hne (Subtype.ext h)
            by_cases h3 : (3 : Fin 4) ∈ F
            · have hrval : r.val = 3 := by simp [r, h3]
              have hxinter : x.val ∈ cH.edge i.val ∩ cH.edge j.val :=
                Finset.mem_inter.mpr ⟨hxi, hxj⟩
              have hxf : x.val ∈ cH.edge 3 :=
                cH_inter_subset_f i.val j.val hneval hxinter
              have hxr : x.val ∈ H'.edge r := by
                show x.val ∈ cH.edge r.val
                rwa [hrval]
              apply hrS
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hxr⟩
            · have hr3 : r.val ≠ 3 := fun h => h3 (h ▸ r.property)
              have hi3 : i.val ≠ 3 := fun h => h3 (h ▸ i.property)
              have hj3 : j.val ≠ 3 := fun h => h3 (h ▸ j.property)
              have hri_val : r.val ≠ i.val := fun h => hri (Subtype.ext h)
              have hrj_val : r.val ≠ j.val := fun h => hrj (Subtype.ext h)
              have hset := Fin4_three_distinct_ne_three hr3 hi3 hj3
                hri_val hrj_val hneval
              have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ F := by
                rw [hset]
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact r.property
                · exact i.property
                · exact j.property
              exact h3 (closure (hsub (by decide)) (hsub (by decide)) (hsub (by decide)))
          subst hij
          refine ⟨SimpleGraph.Walk.nil, ?_⟩
          intro k hk
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hk
          subst hk
          exact hi
    have hsimpleCore : (edgeUnionCore H').IsSimpleHypergraph := hsimpleH'
    have hcoreAlpha : (edgeUnionCore H').IsAlphaAcyclic :=
      isAlphaAcyclic_of_isSimpleHypergraph_of_isDualSubtreeHypergraph
        (edgeUnionCore H') hsimpleCore hcoreDual
    exact isAlphaAcyclic_of_core hcoreAlpha
  · have hFempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    refine ⟨?_, ?_⟩
    · intro i j hij
      exact (Finset.notMem_empty i.val (hFempty ▸ i.property)).elim
    · intro V'' hV'' hconn hI
      obtain ⟨s, hs⟩ := hI
      have hsT := maximalInducedTraces_subset_inducedTraceSet hs
      obtain ⟨i, -, -⟩ := mem_inducedTraceSet_iff.mp hsT
      exact (Finset.notMem_empty i.val (hFempty ▸ i.property)).elim

theorem cH_forall_subhypergraph_isAlphaAcyclic :
    ∀ (V' : Finset (Fin 6)) (hV' : V' ⊆ cH.verts),
      (cH.subhypergraph V' hV').IsAlphaAcyclic := by
  intro V' hV'
  exact cH_subhypergraph_isAlphaAcyclic V' hV'

/-- The old maximal contained-edge reading of Theorem 4.13(c) is false:
`cH` is not `β`-acyclic, yet every maximal contained-edge subhypergraph
`cH.subhypergraph V'` is `α`-acyclic. -/
theorem cH_not_maximal_subhypergraph_iff :
    ¬ (cH.IsBetaAcyclic ↔ ∀ (V' : Finset (Fin 6)) (hV' : V' ⊆ cH.verts),
      (cH.subhypergraph V' hV').IsAlphaAcyclic) := by
  intro h
  exact cH_not_isBetaAcyclic (h.mpr cH_forall_subhypergraph_isAlphaAcyclic)

end Bretto.Examples
