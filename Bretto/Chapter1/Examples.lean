import Bretto.Core
import Bretto.Chapter1.Algebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000

/-!
# Chapter 1 executable examples (§§1.1–1.3)

Examples are taken from Bretto §§1.1–1.3 (printed pp. 1–20), with small synthetic
examples for empty/trivial hypergraphs, repeated edges, and the loop-degree
convention. Definitions live in `Bretto/Core.lean` (§§1.1–1.2) and
`Bretto/Chapter1/Algebra.lean` (§1.3).
-/

namespace Bretto.Examples

open MultiHypergraph

/-- The empty hypergraph on no vertices and with no edge indices. -/
def emptyHypergraph : MultiHypergraph (Fin 0) (Fin 0) where
  verts := ∅
  edge := Fin.elim0
  edge_subset_verts := by
    intro i
    exact Fin.elim0 i

/-- A trivial hypergraph: one vertex and no edge indices. -/
def trivialHypergraph : MultiHypergraph (Fin 1) (Fin 0) where
  verts := Finset.univ
  edge := Fin.elim0
  edge_subset_verts := by
    intro i
    exact Fin.elim0 i

/-- Two indices carrying the same edge: size 2 but support size 1. -/
def repeatedEdgeHypergraph : MultiHypergraph (Fin 2) (Fin 2) where
  verts := {0, 1}
  edge := fun _ => {0, 1}
  edge_subset_verts := by
    intro i
    exact Finset.Subset.refl _

/-- One loop `{0}`. -/
def loopHypergraph : MultiHypergraph (Fin 1) (Fin 1) where
  verts := {0}
  edge := fun _ => {0}
  edge_subset_verts := by
    intro i
    exact Finset.Subset.refl _

/-- Two copies of the loop `{0}`, used to lock down the repeated-loop
convention: each loop index contributes 2. -/
def repeatedLoopHypergraph : MultiHypergraph (Fin 1) (Fin 2) where
  verts := {0}
  edge := fun _ => {0}
  edge_subset_verts := by
    intro i
    exact Finset.Subset.refl _

/-- The seven Fano lines, encoded exactly as in Bretto §1.2, p. 3:
`013, 045, 026, 124, 346, 235, 156`. -/
def fanoEdge : Fin 7 → Finset (Fin 7)
  | 0 => {0, 1, 3}
  | 1 => {0, 4, 5}
  | 2 => {0, 2, 6}
  | 3 => {1, 2, 4}
  | 4 => {3, 4, 6}
  | 5 => {2, 3, 5}
  | 6 => {1, 5, 6}

/-- The Fano hypergraph on vertices `0, …, 6`. -/
def fanoHypergraph : MultiHypergraph (Fin 7) (Fin 7) where
  verts := Finset.univ
  edge := fanoEdge
  edge_subset_verts := by
    intro i
    exact Finset.subset_univ _

-- Empty and trivial hypergraphs.

#guard emptyHypergraph.order = 0
#guard emptyHypergraph.size = 0
#guard trivialHypergraph.order = 1
#guard trivialHypergraph.size = 0

example : emptyHypergraph.IsEmptyHypergraph := ⟨rfl, inferInstance⟩
example : trivialHypergraph.IsTrivialHypergraph := ⟨by decide, inferInstance⟩
example : ¬trivialHypergraph.IsEmptyHypergraph := by
  intro h
  exact (by decide : trivialHypergraph.verts ≠ ∅) h.1
example : emptyHypergraph.rank = none := by decide
example : emptyHypergraph.coRank = none := by decide
example : ¬emptyHypergraph.IsKUniform 0 := by
  unfold MultiHypergraph.IsKUniform
  decide

-- Repeated edges retain multiplicity in `size` but not in `support`.

#guard repeatedEdgeHypergraph.size = 2
#guard repeatedEdgeHypergraph.support.card = 1
#guard repeatedEdgeHypergraph.edgeMultiset.card = 2
example : ¬repeatedEdgeHypergraph.HasNoRepeatedHyperedge := by
  unfold MultiHypergraph.HasNoRepeatedHyperedge
  decide

-- Bretto's loop exception, including the documented repeated-loop convention.

#guard loopHypergraph.degree 0 = 2
#guard repeatedLoopHypergraph.degree 0 = 4

-- `Δ(H) = r(H*)` (p. 7) fails for a loop under the §1.1 degree:
-- `Δ = 2` but the dual rank is the star cardinality `1` (`docs/ERRATA.md` E4).

#guard loopHypergraph.maxDegree = 2
#guard loopHypergraph.dual.rank = some 1
example : loopHypergraph.IsKRegular 2 := by
  unfold MultiHypergraph.IsKRegular
  decide

-- Fano plane facts stated in Bretto §1.2, p. 3.

#guard fanoHypergraph.order = 7
#guard fanoHypergraph.size = 7
#guard fanoHypergraph.rank = some 3
#guard fanoHypergraph.coRank = some 3

example : fanoHypergraph.IsKUniform 3 := by
  unfold MultiHypergraph.IsKUniform
  decide
example : fanoHypergraph.HasNoRepeatedHyperedge := by
  unfold MultiHypergraph.HasNoRepeatedHyperedge
  decide
example : fanoHypergraph.IsSimpleHypergraph := by
  unfold MultiHypergraph.IsSimpleHypergraph
  decide
example : fanoHypergraph.IsLinear := by
  unfold MultiHypergraph.IsLinear MultiHypergraph.IsSimpleHypergraph
  decide
example : fanoHypergraph.IsLinearSpace := by
  unfold MultiHypergraph.IsLinearSpace
  constructor
  · intro i
    fin_cases i <;> decide
  · intro x y _ _ hne
    rw [Fintype.existsUnique_iff_card_one]
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hne | decide
example : fanoHypergraph.IsKRegular 3 := by
  unfold MultiHypergraph.IsKRegular
  decide
example : fanoHypergraph.SatisfiesStandingAssumptions := by
  unfold MultiHypergraph.SatisfiesStandingAssumptions MultiHypergraph.HasNonemptyVertices
    MultiHypergraph.HasNonemptyEdgeFamily MultiHypergraph.HasNoEmptyHyperedge
  refine ⟨⟨0, Finset.mem_univ 0⟩, ⟨0⟩, ?_⟩
  intro i
  fin_cases i <;> decide

-- §1.2 stretch items: Steiner systems, dual, hereditary closure, complete
-- hypergraphs, walks/paths, distance, components, diameter.

/-- One edge `{0, 1}` on two vertices. -/
def singleEdge2 : MultiHypergraph (Fin 2) (Fin 1) where
  verts := {0, 1}
  edge := fun _ => {0, 1}
  edge_subset_verts := by
    intro i
    exact Finset.Subset.refl _

/-- Two vertices and no edges. -/
def twoIsolated : MultiHypergraph (Fin 2) (Fin 0) where
  verts := Finset.univ
  edge := Fin.elim0
  edge_subset_verts := by
    intro i
    exact Fin.elim0 i

/-- The complete hypergraph on two vertices: all nonempty subsets as edges. -/
def completeOnTwo : MultiHypergraph (Fin 2) {s : Finset (Fin 2) // s.Nonempty} where
  verts := Finset.univ
  edge := fun s => s.val
  edge_subset_verts := fun _s => Finset.subset_univ _

-- The Fano plane is the Steiner triple system S(2; 3; 7) (Bretto §1.2, p. 3).

example : fanoHypergraph.IsSteinerSystem 2 3 7 (by norm_num) (by norm_num)
    (by norm_num) := by
  refine ⟨by decide, by unfold MultiHypergraph.IsKUniform; decide, ?_⟩
  intro T _hTsub hT
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

-- Complete hypergraphs (Bretto §1.2, p. 6).

example : completeOnTwo.IsComplete := by
  unfold MultiHypergraph.IsComplete
  decide

#guard (completeUniform (V := Fin 3) 2).order = 3
#guard (completeUniform (V := Fin 3) 2).size = 3
#guard (completeUniform (V := Fin 3) 2).rank = some 2

example : (completeUniform (V := Fin 3) 2).IsKUniform 2 := by
  unfold MultiHypergraph.IsKUniform
  decide

-- Hereditary closure (Bretto §1.2, p. 6).

#guard singleEdge2.hereditaryClosure.order = 2
#guard singleEdge2.hereditaryClosure.size = 3

example : singleEdge2.hereditaryClosure.IsHereditary := by
  unfold MultiHypergraph.IsHereditary
  decide

example : ¬singleEdge2.IsHereditary := by
  unfold MultiHypergraph.IsHereditary
  decide

-- Dual hypergraph (Bretto §1.2, pp. 6–7): the Fano dual is again 3-uniform
-- and 3-regular.

#guard fanoHypergraph.dual.order = 7
#guard fanoHypergraph.dual.size = 7
#guard fanoHypergraph.dual.rank = some 3
#guard fanoHypergraph.dual.coRank = some 3

example : fanoHypergraph.dual.IsKRegular 3 := by
  unfold MultiHypergraph.IsKRegular
  decide

-- Walks, connectivity, distance, components, diameter (Bretto §1.2, pp. 4–5).

example : singleEdge2.IsConnected := by
  intro x _ y _
  fin_cases x <;> fin_cases y <;>
    first
      | exact ⟨0, WalkIn.zero _⟩
      | exact ⟨1, WalkIn.succ ⟨0, by decide, by decide⟩ (WalkIn.zero _)⟩

theorem singleEdge_dist_zero_one : singleEdge2.dist 0 1 = 1 := by
  have hwalk : singleEdge2.WalkIn 1 0 1 :=
    WalkIn.succ ⟨0, by decide, by decide⟩ (WalkIn.zero _)
  have key : ∀ (n : ℕ) (x y : Fin 2), singleEdge2.WalkIn n x y → x ≠ y → 1 ≤ n := by
    intro n x y hn hxy
    induction hn with
    | zero => exact absurd rfl hxy
    | succ => omega
  have hmin : ∀ n, singleEdge2.WalkIn n 0 1 → 1 ≤ n :=
    fun n hn => key n 0 1 hn (by decide)
  classical
  have hex : ∃ n, singleEdge2.WalkIn n 0 1 := ⟨1, hwalk⟩
  have hfind : Nat.find hex = 1 :=
    le_antisymm (Nat.find_min' hex hwalk) (hmin _ (Nat.find_spec hex))
  have hdist : singleEdge2.dist 0 1 = (Nat.find hex : ℕ∞) := by
    unfold MultiHypergraph.dist
    rw [dite_eq_left hex]
  rw [hdist, hfind]
  rfl

example : singleEdge2.dist 1 0 = 1 := by
  rw [MultiHypergraph.dist_comm]
  exact singleEdge_dist_zero_one

example : twoIsolated.dist 0 1 = ⊤ := by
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
  unfold MultiHypergraph.dist
  rw [dite_eq_right hnex]

example : singleEdge2.diameter = 1 := by
  have hd10 : singleEdge2.dist 1 0 = 1 := by
    rw [MultiHypergraph.dist_comm]
    exact singleEdge_dist_zero_one
  apply le_antisymm
  · unfold MultiHypergraph.diameter
    apply Finset.sup_le
    intro x _
    apply Finset.sup_le
    intro y _
    fin_cases x <;> fin_cases y <;>
      first
        | exact le_trans (dist_le_of_walk (WalkIn.zero _)) (by simp)
        | exact le_of_eq singleEdge_dist_zero_one
        | exact le_of_eq hd10
  · have h01 : singleEdge2.dist 0 1 ≤ singleEdge2.diameter := by
      unfold MultiHypergraph.diameter
      exact le_trans
        (Finset.le_sup (f := fun y => singleEdge2.dist 0 y)
          (show (1 : Fin 2) ∈ singleEdge2.verts by decide))
        (Finset.le_sup (f := fun x => singleEdge2.verts.sup fun y => singleEdge2.dist x y)
          (show (0 : Fin 2) ∈ singleEdge2.verts by decide))
    rwa [singleEdge_dist_zero_one] at h01

example : twoIsolated.components.card = 2 := by
  have key : ∀ (n : ℕ) (x y : Fin 2), twoIsolated.WalkIn n x y → x = y := by
    intro n x y hn
    induction hn with
    | zero => rfl
    | succ hxy _ _ =>
        obtain ⟨i, -⟩ := hxy
        exact Fin.elim0 i
  have hsc : ∀ x y : Fin 2, twoIsolated.SameComponent x y ↔ x = y := by
    intro x y
    constructor
    · rintro ⟨n, hn⟩
      exact key n x y hn
    · intro h
      rw [h]
      exact ⟨0, WalkIn.zero _⟩
  unfold MultiHypergraph.components
  rw [@Finset.card_image_of_injOn _ _ (Classical.decEq _) (s := twoIsolated.verts)
    (f := Quotient.mk twoIsolated.sameComponentSetoid) (by
      intro a _ b _ hab
      exact (hsc a b).mp (Quotient.eq.mp hab))]
  decide

-- Bretto paths and cycles in the strict sense of §1.2, p. 4.

/-- The length-1 path from `0` to `1` in the single-edge hypergraph. -/
def singleEdgePath : singleEdge2.PathData 0 1 1 where
  vertex := fun k => if k = 0 then 0 else 1
  edgeAt := fun _ => 0
  vertex_zero := rfl
  vertex_last := by decide
  mem_edge := by
    intro k
    fin_cases k; decide
  vertex_distinct := by
    intro a b _
    fin_cases a <;> fin_cases b <;> decide
  edge_injective := by
    intro a b _
    exact Subsingleton.elim a b

example : singleEdge2.HasPathOfLength 0 1 1 := ⟨singleEdgePath⟩

/-- The length-1 cycle at the loop vertex. -/
def loopCycle : loopHypergraph.PathData 0 0 1 where
  vertex := fun _ => 0
  edgeAt := fun _ => 0
  vertex_zero := rfl
  vertex_last := rfl
  mem_edge := by
    intro k
    fin_cases k; decide
  vertex_distinct := by
    intro a b _
    fin_cases a <;> fin_cases b <;> decide
  edge_injective := by
    intro a b _
    exact Subsingleton.elim a b

example : loopHypergraph.HasPathOfLength 0 0 1 := ⟨loopCycle⟩

example : MultiHypergraph.IsCyclePath loopCycle := le_refl 1

/-! ## §1.3 algebraic examples (formerly `Chapter1/Algebraic.lean`) -/

/-! ## §1.3.1: the hypergraph of Fig. 1.4 -/

/-- Edges of the Fig. 1.4 hypergraph: `e₁ = {x₁,x₂,x₃}`, `e₂ = {x₃,x₄}`,
`e₃ = {x₁,x₂,x₅}` (incidence matrix on p. 8). -/
def figEdge : Fin 3 → Finset (Fin 5)
  | 0 => {0, 1, 2}
  | 1 => {2, 3}
  | 2 => {0, 1, 4}

/-- The hypergraph of Fig. 1.4 (left). -/
def figHypergraph : MultiHypergraph (Fin 5) (Fin 3) where
  verts := Finset.univ
  edge := figEdge
  edge_subset_verts := by
    intro i
    exact Finset.subset_univ _

-- Incidence matrix (p. 8), with the evident enumerations.

example : figHypergraph.incidenceMatrix (Equiv.refl _) (fun _a => Finset.mem_univ _)
    (Equiv.refl _) =
    ![![1, 0, 1], ![1, 0, 1], ![1, 1, 0], ![0, 1, 0], ![0, 0, 1]] := by
  ext a b
  fin_cases a <;> fin_cases b <;> decide

-- Adjacency matrix (p. 8).

example : figHypergraph.adjacencyMatrix (Equiv.refl _) =
    ![![0, 2, 1, 0, 1], ![2, 0, 1, 0, 1], ![1, 1, 0, 1, 0], ![0, 0, 1, 0, 0],
      ![1, 1, 0, 0, 0]] := by
  ext a b
  fin_cases a <;> fin_cases b <;> decide

-- Weighted degrees D(x) (p. 8).

#guard figHypergraph.adjDegree 0 = 4
#guard figHypergraph.adjDegree 3 = 1

-- Fig. 1.4 caption: H has no repeated hyperedge, but its dual has one (p. 8).

example : ¬figHypergraph.dual.HasNoRepeatedHyperedge := by
  unfold MultiHypergraph.HasNoRepeatedHyperedge
  decide

-- Entropy of the hypergraph with no vertices is 0 (empty sum).

example :
    (show MultiHypergraph (Fin 0) (Fin 0) from
      { verts := ∅, edge := Fin.elim0,
        edge_subset_verts := fun i => Fin.elim0 i }).hypergraphEntropy
        (Equiv.refl _) = 0 := by
  simp [hypergraphEntropy]

/-! ## §1.3.2: similarity computations for the touching maps -/

-- s(e₁, e₂) = 2/3 for the touching maps on the Fig. 1.4 hypergraph:
-- f(e₁) = {e₁, e₂, e₃}, f(e₂) = {e₁, e₂} as edge sets.

example : edgeSimilarity
    (fun i => (figHypergraph.touchingEdges i).image figHypergraph.edge)
    (fun i => (figHypergraph.touchingEdges i).image figHypergraph.edge) 0 1 =
    2 / 3 := by
  have h1 : ((figHypergraph.touchingEdges 1).image figHypergraph.edge).card = 2 := by
    decide
  have h2 : ((figHypergraph.touchingEdges 0).image figHypergraph.edge ∪
      (figHypergraph.touchingEdges 1).image figHypergraph.edge).card = 3 := by
    decide
  have h3 : (figHypergraph.touchingEdges 0).image figHypergraph.edge ∩
      (figHypergraph.touchingEdges 1).image figHypergraph.edge =
      (figHypergraph.touchingEdges 1).image figHypergraph.edge := by
    decide
  unfold edgeSimilarity
  rw [h3, h1, h2]
  norm_num

-- The same computation inside the similarity matrix (internal touching maps).

example : figHypergraph.similarityMatrix figHypergraph.touchingEdges 0 1 = 2 / 3 := by
  have h1 : (figHypergraph.touchingEdges 0 ∩ figHypergraph.touchingEdges 1).card = 2 := by
    decide
  have h2 : (figHypergraph.touchingEdges 0 ∪ figHypergraph.touchingEdges 1).card = 3 := by
    decide
  unfold similarityMatrix edgeSimilarity
  rw [h1, h2]
  norm_num

-- Proposition 1.1(a) instance: the touching similarities of Fig. 1.4 with
-- itself are not all zero.

example : ¬∀ i j, edgeSimilarity
    (fun i => (figHypergraph.touchingEdges i).image figHypergraph.edge)
    (fun i => (figHypergraph.touchingEdges i).image figHypergraph.edge) i j = 0 := by
  rw [similarity_touching_eq_zero_iff figHypergraph figHypergraph (by decide) (by decide)]
  intro hd
  exact (Finset.disjoint_left.mp hd)
    (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩)
    (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩)

/-! ## §1.3.3: morphisms, isomorphisms, automorphisms -/

-- The swap of the two vertices is an edge morphism of the single-edge
-- hypergraph.

example : IsEdgeMorphism singleEdge2 singleEdge2 (Equiv.swap (0 : Fin 2) 1) := by
  intro i
  fin_cases i
  exact ⟨0, by decide⟩

/-- Cyclic shift `x ↦ x + 1` on the Fano vertices. -/
def fanoShift : Equiv.Perm (Fin 7) where
  toFun := fun i => i + 1
  invFun := fun i => i - 1
  left_inv := by
    intro i
    fin_cases i <;> decide
  right_inv := by
    intro i
    fin_cases i <;> decide

/-- The edge permutation induced by the cyclic shift on Fano lines:
`0↦3, 1↦6, 2↦0, 3↦5, 4↦1, 5↦4, 6↦2`. -/
def fanoLinePerm : Equiv.Perm (Fin 7) where
  toFun := fun i => ![3, 6, 0, 5, 1, 4, 2] i
  invFun := fun i => ![2, 4, 6, 0, 5, 3, 1] i
  left_inv := by
    intro i
    fin_cases i <;> decide
  right_inv := by
    intro i
    fin_cases i <;> decide

/-- The cyclic shift is a Fano automorphism. -/
def fanoShiftIso : HypergraphIso fanoHypergraph fanoHypergraph where
  vertEquiv := fanoShift
  edgeEquiv := fanoLinePerm
  image_edge := by
    intro i
    fin_cases i <;> decide

-- Hence the Fano hypergraph is isomorphic to itself nontrivially, and the
-- shift pair lies in Aut(Fano).

example : (fanoShift, fanoLinePerm) ∈ fanoHypergraph.autSubgroup := by
  show ∀ i, fanoHypergraph.edge (fanoLinePerm i) =
    (fanoHypergraph.edge i).image fanoShift
  intro i
  fin_cases i <;> decide

-- The single-edge hypergraph is vertex-transitive (via the swap) and
-- edge-transitive, hence symmetric.

theorem singleEdge2_isVertexTransitive : singleEdge2.IsVertexTransitive := by
  have hswap : (Equiv.swap (0 : Fin 2) 1, 1) ∈ singleEdge2.autSubgroup := by
    show ∀ i, singleEdge2.edge ((1 : Equiv.Perm (Fin 1)) i) =
      (singleEdge2.edge i).image (Equiv.swap (0 : Fin 2) 1)
    intro i
    fin_cases i
    decide
  intro x _ y _
  fin_cases x <;> fin_cases y
  · exact ⟨1, one_mem _, by simp⟩
  · exact ⟨_, hswap, by decide⟩
  · exact ⟨_, hswap, by decide⟩
  · exact ⟨1, one_mem _, by simp⟩

theorem singleEdge2_isEdgeTransitive : singleEdge2.IsEdgeTransitive := by
  intro i j
  exact ⟨1, one_mem _, Subsingleton.elim _ _⟩

example : singleEdge2.IsSymmetricHypergraph :=
  ⟨singleEdge2_isVertexTransitive, singleEdge2_isEdgeTransitive⟩

-- Proposition 1.4 instance: the Fano hypergraph is isomorphic to its dual
-- trivially through the identity isomorphism on the left.

example : Isomorphic fanoHypergraph.dual fanoHypergraph.dual := by
  apply (isomorphic_dual_iff (H := fanoHypergraph) (H' := fanoHypergraph)
    (by unfold MultiHypergraph.IsWithoutIsolatedVertex; decide)
    (by unfold MultiHypergraph.IsWithoutIsolatedVertex; decide)
    (by decide) (by decide)
    (fun x => Finset.mem_univ x) (fun x => Finset.mem_univ x)).mp
  exact ⟨HypergraphIso.refl _⟩

/-! ## §1.4: generalised hypergraphs -/

/-- Bretto's §1.4 example (p. 20): `e₁ = {x₁,x₂}`, `e₂ = {x₂,x₃,e₁}`,
`e₃ = {x₁,e₁,e₂}`. -/
def bookGen : GenHypergraph (Fin 3) (Fin 3) where
  verts := Finset.univ
  edge := ![{Sum.inl 0, Sum.inl 1}, {Sum.inl 1, Sum.inl 2, Sum.inr 0},
    {Sum.inl 0, Sum.inr 0, Sum.inr 1}]
  inl_subset_verts := by
    intro _i x _
    exact Finset.mem_univ x
  self_not_mem := by
    intro i
    fin_cases i <;> decide

-- Its incidence matrix (p. 21).

example : incidenceGenMatrix bookGen (Equiv.refl _) (Equiv.refl _) =
    ![![1, 1, 0, 0, 0, 0], ![0, 1, 1, 1, 0, 0], ![1, 0, 0, 1, 1, 0]] := by
  ext i c
  fin_cases i <;> fin_cases c <;> decide

/-! ## §1.3.2.1–1.3.2.2: counterexamples for the corrected forms -/

/-- Strict positive-definiteness fails for duplicate `f` values (the
reason Theorem 1.1 is formalised in positive-semidefinite form): with
`f ≡ {0}`, the similarity matrix is all-ones and `c = (1, -1)` is a nonzero
vector with zero quadratic form. -/
example : ∃ (f : Fin 2 → Finset (Fin 2)) (c : Fin 2 → ℝ), c ≠ 0 ∧
    ∑ i, ∑ j, c i * edgeSimilarity f f i j * c j = 0 := by
  refine ⟨fun _ => {0}, ![1, -1], ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · simp [edgeSimilarity, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]

/-- The `1 − Jaccard` "metric" at an empty value: with `f ≡ ∅`, Lean's
division convention gives similarity `0` at `(0,0)`, hence metric value `1`
at the diagonal — so Proposition 1.3 needs the nonempty-value hypothesis
made explicit in `similarityMetric_isMetric`. -/
example : similarityMetric (fun _ : Fin 1 => (∅ : Finset (Fin 1)))
    (fun _ => ∅) 0 0 = 1 := by
  simp [similarityMetric, edgeSimilarity]

/-- Zero total weighted degree: the normalized Laplacian of the trivial
hypergraph is the zero matrix (scalar `0⁻¹ = 0`), so its eigenvalue sum is
`0 ≠ 1` — the positive-total-degree hypothesis in
`normalizedLaplacian_eigenvalues_bounds` is load-bearing. -/
example : trivialHypergraph.normalizedLaplacian (Equiv.refl _) = 0 := by
  ext a b
  simp [normalizedLaplacian, laplacianMatrix, adjacencyMatrix, adjDegree, adjEntry]

end Bretto.Examples
