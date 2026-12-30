import Bretto.Chapter5.Basic
import Bretto.Chapter4.Examples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000

/-!
# Chapter 5 examples (§§5.1–5.2)

Guards: touching families `W_b` for Fig. 1.4, the reduced hypergraph of the
single edge and of the path example (with the whole vertex set selected),
the touching cover by `B = univ`, the Chapter 5 morphism of Proposition 5.2
for Fig. 1.4, an isolated hyperedge, and infinite eccentricity in the
two-isolated-vertices hypergraph.
-/

namespace Bretto.Examples

open MultiHypergraph

/-! ## §5.2.1: touching families and the reduced hypergraph -/

example : figHypergraph.touchingEdges 0 = {0, 1, 2} := by decide

example : figHypergraph.touchingEdges 1 = {0, 1} := by decide

example : (singleEdge2.reductionHypergraph Finset.univ).edge
    ⟨0, Finset.mem_univ 0⟩ = Finset.univ := by decide

-- For the path example every touching family is everything, so every
-- hyperedge of the indexed reduction is the whole vertex set (the book's
-- set-valued `RE` would have a single edge; see `docs/GAPS.md` §22).

example : ∀ b : ↥(Finset.univ : Finset (Fin 3)),
    (pathExample.reductionHypergraph Finset.univ).edge b = Finset.univ := by
  decide

example : figHypergraph.IsTouchingCover Finset.univ := by
  intro i
  refine ⟨i, Finset.mem_univ i, ?_⟩
  have hne : ∀ j, (figHypergraph.edge j).Nonempty := by decide
  exact figHypergraph.mem_touchingEdges_self (hne i)

example : ∃ f : Fin 5 → ↥(Finset.univ : Finset (Fin 3)),
    figHypergraph.IsContainedMorphism
      (figHypergraph.reductionHypergraph Finset.univ) f :=
  exists_isContainedMorphism_reductionHypergraph ⟨0, Finset.mem_univ 0⟩
    (by decide)

/-! ## E15 counterexample: the 2-edge path

The corrected Lemma 5.1(ii) needs a component with **at least 2** hyperedges,
not more than 2 as printed. This path has exactly two edges, is simple and
connected, and its Algorithm 6 reduction with touching cover `{0}` has one
edge (`|E| = 2 > |RE| = 1`). -/

/-- The two-edge path `{0,1}`, `{1,2}` on three vertices. -/
def pathTwoEdge : MultiHypergraph (Fin 3) (Fin 2) where
  verts := Finset.univ
  edge := fun i => if i = 0 then {0, 1} else {1, 2}
  edge_subset_verts := by
    intro i
    fin_cases i <;> decide

theorem pathTwoEdge_isSimple : pathTwoEdge.IsSimpleHypergraph := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have h0 : (0 : Fin 3) ∈ pathTwoEdge.edge 0 := by decide
    have h0' : (0 : Fin 3) ∈ pathTwoEdge.edge 1 := hij h0
    exact absurd h0' (by decide)
  · exfalso
    have h2 : (2 : Fin 3) ∈ pathTwoEdge.edge 1 := by decide
    have h2' : (2 : Fin 3) ∈ pathTwoEdge.edge 0 := hij h2
    exact absurd h2' (by decide)
  · rfl

theorem pathTwoEdge_noEmpty : ∀ i, (pathTwoEdge.edge i).Nonempty := by
  intro i
  fin_cases i
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

theorem pathTwoEdge_size : pathTwoEdge.size = 2 := rfl

theorem pathTwoEdge_isTouchingCover_zero :
    pathTwoEdge.IsTouchingCover ({0} : Finset (Fin 2)) := by
  intro i
  fin_cases i
  · refine ⟨0, by decide, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact ⟨1, by decide⟩
  · refine ⟨0, by decide, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact ⟨1, by decide⟩

theorem pathTwoEdge_reduction_support_card :
    (pathTwoEdge.reductionHypergraph ({0} : Finset (Fin 2))).support.card = 1 := by
  classical
  have hle : (pathTwoEdge.reductionHypergraph ({0} : Finset (Fin 2))).support.card ≤
      Fintype.card ↥({0} : Finset (Fin 2)) := by
    unfold MultiHypergraph.support
    exact (Finset.card_image_le
      (s := (Finset.univ : Finset ↥({0} : Finset (Fin 2))))
      (f := (pathTwoEdge.reductionHypergraph ({0} : Finset (Fin 2))).edge)).trans_eq
      Finset.card_univ
  have hcardB : Fintype.card ↥({0} : Finset (Fin 2)) = 1 := by
    rw [Fintype.card_coe]
    decide
  have hpos : 0 < (pathTwoEdge.reductionHypergraph ({0} : Finset (Fin 2))).support.card := by
    apply Finset.card_pos.mpr
    refine ⟨(pathTwoEdge.reductionHypergraph ({0} : Finset (Fin 2))).edge
      ⟨0, by decide⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩
  omega

theorem pathTwoEdge_isConnected : pathTwoEdge.IsConnected := by
  have h01 : pathTwoEdge.WalkIn 1 (0 : Fin 3) 1 :=
    WalkIn.succ ⟨0, by decide, by decide⟩ (WalkIn.zero 1)
  have h12 : pathTwoEdge.WalkIn 1 (1 : Fin 3) 2 :=
    WalkIn.succ ⟨1, by decide, by decide⟩ (WalkIn.zero 2)
  intro x _ y _
  fin_cases x <;> fin_cases y
  · exact ⟨0, WalkIn.zero _⟩
  · exact ⟨1, h01⟩
  · exact ⟨2, h01.append h12⟩
  · exact ⟨1, h01.symm⟩
  · exact ⟨0, WalkIn.zero _⟩
  · exact ⟨1, h12⟩
  · exact ⟨2, (h01.append h12).symm⟩
  · exact ⟨1, h12.symm⟩
  · exact ⟨0, WalkIn.zero _⟩

/-- E15 minimal counterexample: a simple connected 2-edge hypergraph with
`|E| = 2 > |RE| = 1` (its component has exactly two hyperedges, refuting the
printed `more than 2` condition). -/
theorem pathTwoEdge_E15_counterexample :
    pathTwoEdge.IsSimpleHypergraph ∧ pathTwoEdge.IsConnected ∧
      (∀ i, (pathTwoEdge.edge i).Nonempty) ∧
      pathTwoEdge.size = 2 ∧
      pathTwoEdge.IsTouchingCover ({0} : Finset (Fin 2)) ∧
      (pathTwoEdge.reductionHypergraph ({0} : Finset (Fin 2))).support.card = 1 ∧
      2 > (pathTwoEdge.reductionHypergraph ({0} : Finset (Fin 2))).support.card := by
  refine ⟨pathTwoEdge_isSimple, pathTwoEdge_isConnected, pathTwoEdge_noEmpty,
    pathTwoEdge_size, pathTwoEdge_isTouchingCover_zero,
    pathTwoEdge_reduction_support_card, ?_⟩
  rw [pathTwoEdge_reduction_support_card]
  decide

/-! ## E21 counterexample: the printed RAO morphism map can fail

Hypergraph on `Fin 5` with edges `{0,1},{0,2},{0,3},{0,4},{1,2},{3,4}`
and touching cover `B = {4, 5}`. The touching neighbourhoods are
`W₄ = {0,1,4}` and `W₅ = {2,3,5}`, disjoint, so `RH` has two vertices with
loops `{4}`, `{5}`. The RAO-min map `h(v) = min {b∈B : v ∈ V(W_b)}`
is `[4,4,4,5,5]` and maps edge `{0,3}` to `{4,5}`, which is contained in
neither `{4}` nor `{5}`: the printed proof's `h` is not a morphism. The
constant map to `4` (or `5`) is a morphism, so Proposition 5.2 itself holds. -/

def raoCounterH : MultiHypergraph (Fin 5) (Fin 6) where
  verts := Finset.univ
  edge := ![
    ({0, 1} : Finset (Fin 5)), {0, 2}, {0, 3}, {0, 4}, {1, 2}, {3, 4}]
  edge_subset_verts := by
    intro i
    fin_cases i <;> decide

def raoCounterB : Finset (Fin 6) := {4, 5}

theorem raoCounterB_isTouchingCover : raoCounterH.IsTouchingCover raoCounterB := by
  unfold MultiHypergraph.IsTouchingCover
  decide

def raoCounterMapValues : Fin 5 → Fin 6 := ![4, 4, 4, 5, 5]

def raoCounterMap : Fin 5 → ↥raoCounterB :=
  fun v => ⟨raoCounterMapValues v, by fin_cases v <;> decide⟩

theorem raoCounterMap_not_morphism :
    ¬ raoCounterH.IsContainedMorphism
      (raoCounterH.reductionHypergraph raoCounterB) raoCounterMap := by
  intro hm
  obtain ⟨c, hc⟩ := hm 2
  have hcardimg : ((raoCounterH.edge 2).image raoCounterMap).card = 2 := by
    decide
  have hedge_card : ∀ c : ↥raoCounterB,
      ((raoCounterH.reductionHypergraph raoCounterB).edge c).card ≤ 1 := by
    intro c
    have hcval : c = ⟨4, by decide⟩ ∨ c = ⟨5, by decide⟩ := by
      rcases c with ⟨v, hv⟩
      simp [raoCounterB] at hv
      rcases hv with rfl | rfl
      · left; rfl
      · right; rfl
    rcases hcval with rfl | rfl <;> decide
  have hle := Finset.card_le_card hc
  rw [hcardimg] at hle
  have hc1 := hedge_card c
  omega

/-- Proposition 5.2 nevertheless holds here via the constant morphism. -/
theorem raoCounter_exists_morphism :
    ∃ f : Fin 5 → ↥raoCounterB,
      raoCounterH.IsContainedMorphism
        (raoCounterH.reductionHypergraph raoCounterB) f :=
  exists_isContainedMorphism_reductionHypergraph_of_isTouchingCover
    (H := raoCounterH) (B := raoCounterB) raoCounterB_isTouchingCover

/-! ## §5.1: isolated hyperedges; §5.2.2: eccentricity -/

example : singleEdge2.IsIsolatedHyperedge 0 := by
  intro j hj
  fin_cases j
  exact absurd rfl hj

example : twoIsolated.eccentricity 0 = ⊤ := by
  classical
  have key : ∀ (n : ℕ) (x y : Fin 2), twoIsolated.WalkIn n x y → x = y := by
    intro n x y hn
    induction hn with
    | zero => rfl
    | succ hxy _ _ =>
        obtain ⟨i, -⟩ := hxy
        exact Fin.elim0 i
  have hnex : ¬∃ n, twoIsolated.WalkIn n 0 1 := by
    rintro ⟨n, hn⟩
    exact (by decide : (0 : Fin 2) ≠ 1) (key n 0 1 hn)
  exact eccentricity_eq_top_of_not_reachable (by decide) hnex

end Bretto.Examples
