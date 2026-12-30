import Bretto.Chapter7.Basic
import Bretto.Chapter6.Examples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000

/-!
# Chapter 7 examples (§7.1)

Guards: the Fano hypergraph is molecular (§7.1.1); the minimal forbidden
sets of a small family (§7.1.2); a two-variable CSP and its solution
(§7.1.4); a two-pixel image neighborhood hypergraph (§7.1.6).
-/

namespace Bretto.Examples

open MultiHypergraph

/-! ## §7.1.1: molecular hypergraphs -/

example : fanoHypergraph.IsMolecularHypergraph := by
  unfold IsMolecularHypergraph
  decide

/-! ## §7.1.2: minimal forbidden sets -/

example : (minimalForbiddenHypergraph (V := Fin 3)
    {{0, 1}, {0, 1, 2}, {2}}).size = 2 := by
  decide

example : IsMinimalForbiddenSet (V := Fin 3) {{0, 1}, {0, 1, 2}, {2}} {0, 1} := by
  unfold IsMinimalForbiddenSet
  decide

example : ¬ IsMinimalForbiddenSet (V := Fin 3) {{0, 1}, {0, 1, 2}, {2}} {0, 1, 2} := by
  unfold IsMinimalForbiddenSet
  decide

/-! ## §7.1.4: constraint satisfaction -/

/-- The CSP with variables `0, 1 ∈ Fin 2`, Boolean domain, one constraint
`f 0 ≠ f 1` with scope `{0, 1}`. -/
def neCSP : ConstraintSatisfactionProblem (Fin 2) Bool (Fin 1) where
  vars := Finset.univ
  domain := Finset.univ
  scope := fun _ => {0, 1}
  scope_subset := fun _ => Finset.subset_univ _
  satisfies := fun _ f => f 0 ≠ f 1

example : (cspHypergraph neCSP).edge 0 = {0, 1} := by decide

example : neCSP.IsSolution (fun x => x = 0) := by
  intro i
  fin_cases i
  show (fun x : Fin 2 => decide (x = 0)) 0 ≠ (fun x : Fin 2 => decide (x = 0)) 1
  decide

/-! ## §7.1.6: image neighborhood hypergraph -/

example : imageNeighborhood (Pt := Fin 2) (C := Fin 2) id
    (fun a b => if a = b then 0 else 1) (fun a b => if a = b then 0 else 1)
    2 2 0 = {1} := by
  decide

example : (imageHypergraph (Pt := Fin 2) (C := Fin 2) id
    (fun a b => if a = b then 0 else 1) (fun a b => if a = b then 0 else 1)
    2 2).edge 0 = {0, 1} := by
  decide

end Bretto.Examples
