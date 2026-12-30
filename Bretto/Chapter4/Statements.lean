import Bretto.Chapter4.Basic

import Bretto.Meta.Tag
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chapter 4: deferred theorem statements (§§4.1–4.6)

Audit/record file only: no `sorry` declarations remain here. Every numbered
statement of §§4.1–4.5 is proved in `Bretto/Chapter4/Basic.lean` (see
`docs/TAGS.md` and `docs/GAPS.md` §§18–21); the remaining §4.6 face/Euler
items are listed as deferred comments because the pinned Mathlib has no
planar-embedding/face API.
-/

namespace Bretto

namespace MultiHypergraph

variable {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq V] [DecidableEq ι]

/- Theorem 4.4 is proved in `Bretto/Chapter4/Basic.lean` (via Prop. 2.8). -/

/- Proposition 4.1 (`IsIntervalHypergraph.isUnimodularHypergraph`) is proved
in `Bretto/Chapter4/Basic.lean`. -/

/- Theorem 4.5(1)⇔(3) (`isUnimodularHypergraph_iff_hereditaryDiscrepancy_le_one`)
is proved in `Bretto/Chapter4/Basic.lean`. -/

/- Theorem 4.5(1)⇔(2)
(`isUnimodularHypergraph_iff_forall_induced_hasEquitableColoring_two`) is proved in
`Bretto/Chapter4/Basic.lean`. -/

/- Theorem 4.7 (`discrepancy_le`) is proved in `Bretto/Chapter4/Basic.lean`. -/

/- Proposition 4.3 (`isBalanced_iff_induced` and `isTotallyBalanced_iff_induced`)
is proved in `Bretto/Chapter4/Basic.lean`. -/

/- Proposition 4.4 (`isBalanced_iff_isBalanced_dual` and
`isTotallyBalanced_iff_isTotallyBalanced_dual`) is proved in
`Bretto/Chapter4/Basic.lean`. -/

/- Proposition 4.5, conformal part (`IsBalanced.isConformal`) is proved
in `Bretto/Chapter4/Basic.lean`. -/

/- Theorem 4.8 (`IsTotallyBalanced.isSubtreeHypergraph`) is proved in
`Bretto/Chapter4/Basic.lean`. -/

/- Proposition 4.8 (`isBalanced_iff_chromaticNumber_induced_le_two`) is
proved in `Bretto/Chapter4/Basic.lean`. -/

/-! ## §4.4 Normal hypergraphs -/

/- Remark 4.2 (both forms, chordal and bipartite) is proved in
`Bretto/Chapter4/Basic.lean`. -/

/- Theorem 4.9 (`isPerfectGraph_iff_isPerfectGraph_complementGraph`) is
proved in `Bretto/Chapter4/Basic.lean` via Gasparian's linear-algebraic
argument. -/

/- Theorem 4.10 is proved in `Bretto/Chapter4/Basic.lean` (`B4.10-thm`). -/

/- Theorem 4.11 is proved in `Bretto/Chapter4/Basic.lean` (`B4.11-thm`). -/

/- Proposition 4.9 is proved in `Bretto/Chapter4/Basic.lean` (`B4.9-prop`). -/

/- Corollary 4.2 is proved in `Bretto/Chapter4/Basic.lean` (`B4.2-cor`). -/

/-! ## §4.5 Arboreal hypergraphs, acyclicity, and hypertree decomposition -/

/- Theorem 4.12 (§4.5.1, p. 72), properties (a)⇔(b), (a)⇔(d) and (a)⇔(e),
with `IsAlphaAcyclic` using the canonical reduced induced subhypergraphs, are
proved in `Bretto/Chapter4/Basic.lean` as
`isAlphaAcyclic_iff_isDualSubtreeHypergraph`,
`isAlphaAcyclic_iff_isConformal_and_isChordal_twoSection` and
`isAlphaAcyclic_iff_grahamReducible`. Note: the (a)⇔(d) statement in
`Basic.lean` carries the necessary `H.verts.Nonempty` hypothesis, since the
empty-vertex edgeless hypergraph is α-acyclic vacuously but is not conformal
(its unique maximal 2-section clique `∅` is not a hyperedge). -/

/- Theorem 4.13(a)⇔(b) (`isBetaAcyclic_iff_isTotallyBalanced`) is
proved in `Bretto/Chapter4/Basic.lean`. -/

/- Theorem 4.13 (§4.5.1, p. 73), properties (a)⇔(c):
`isBetaAcyclic_iff_forall_subhypergraph_isAlphaAcyclic` is proved in
`Bretto/Chapter4/Basic.lean` (`B4.13-thm-ac`) in the book-faithful
all-subhypergraph form `H.IsBetaAcyclic ↔ ∀ J, (H.partialHypergraph J).IsAlphaAcyclic`.
The earlier Lean statement quantifying only over maximal contained-edge
subhypergraphs `H.subhypergraph V'` is false: `cH` in
`Bretto/Chapter4/Examples.lean` is not `β`-acyclic, yet every maximal
contained-edge subhypergraph `cH.subhypergraph V'` is `α`-acyclic (audit F10). -/

/- Theorem 2.2 is proved in `Bretto/Chapter2/Helly.lean` (tag `B2.2-thm`). -/

/- Proposition 4.10 (`isArboreal_iff_isHelly_and_isChordal_lineGraph`) is
proved in `Bretto/Chapter4/Basic.lean`. -/

/- The co-arboreal characterization (`isCoArboreal_iff_isConformal_and_forall_cycle`)
is proved in `Bretto/Chapter4/Basic.lean`. -/

/- Proposition 4.11 (`isAlphaAcyclic_iff_exists_hypertreeDecomposition_singleton`)
is proved in `Bretto/Chapter4/Basic.lean` (`B4.11-prop`). -/

/- Corollary 4.3 (`isAlphaAcyclic_iff_hypertreeWidth_le_one`) is proved in
`Bretto/Chapter4/Basic.lean` (`B4.3-cor`). -/

/-! ## §4.6 Planar hypergraphs -/

/- Proposition 4.12 (`isPlanarHypergraph_iff_isPlanarHypergraph_dual`) is
proved in `Bretto/Chapter4/Basic.lean`. -/

end MultiHypergraph

/-!
## Deferred statements

* **Theorem 4.14** (§4.6, p. 80), properties (i) and (ii): the disk embedding
  (Definition 4.2) and the black/white-faced graph embedding
  (Definition 4.3) are not formalised — there is no planar-graph or face
  API in the pinned Mathlib. Property (iii) is taken as the definition of
  planarity (`docs/GAPS.md` §21), so only Proposition 4.12 above is stated.
* **Lemma 4.4 and Proposition 4.13** (§4.6, p. 81): the face counts `f`,
  `f'` and Euler's formula need a notion of face of an embedding that the
  curve-embedding definition does not supply. The double-counting identity
  behind the formula is Proposition 2.2 in star-cardinality form
  (`sum_star_card_eq_sum_edge_card`, proved).
* **The `θ` form of perfectness** (Remark 4.2, p. 69): the clique-partition
  number `θ(Γ)` is not defined; only the `χ = ω` form is.
* **Figures 4.4, 4.11, 4.12**: the pictured normal/planar examples are
  figure-only in the source; no drawing API is formalised.
-/


end Bretto
