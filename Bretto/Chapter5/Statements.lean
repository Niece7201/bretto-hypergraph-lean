import Bretto.Chapter5.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chapter 5: statement audit (§§5.1–5.2)

All numbered mathematical results of §§5.1–5.2 that have formalisable
content are proved in `Bretto/Chapter5/Basic.lean`; this file records the
few out-of-scope items and contains no `sorry` declarations.

* **Proposition 5.1** (`B5.1-prop`): the neighborhood form is proved for
  every selected family `B` (`reductionHypergraph_edge_eq_insert_neighborSet`)
  and for the deduplicated set-valued `RE`
  (`reductionSetHypergraph_hasNoRepeatedHyperedge`,
  `reductionSetHypergraph_edge_eq_insert_neighborSet`). Only the `O(m²)`
  complexity claim is out of scope (no cost model).
* **Proposition 5.2** (`B5.2-prop`): proved under the actual Step 2 touching
  cover; the printed `V(W_b)` proof-map counterexample is ERRATA E21. The
  star-cover special case remains as `B5.2-prop-star`.
* **Lemma 5.1** (`B5.2.1-lemma-i`, `B5.2.1-lemma-ii`): proved for the greedy
  covering of Algorithm 6 in set-valued `RE` semantics; E15 corrected to
  `≥ 2` with witness `pathTwoEdge` in `Chapter5/Examples.lean`.
* **Lemma 5.2** (`B5.2.2-lemma`): proved for the parameterised Algorithm 9
  tier cover `IsAlg9TierCover`, with forward and backward connectivity
  directions and existence via a 2-coloured spanning tree of `L(H)`.
* **Proposition 5.3** (`B5.3-prop`): iterated Algorithm 9 reductions are
  proved in corrected connectedness form (ERRATA E24): connectedness is
  equivalent to a reduction chain reaching a one-hyperedge hypergraph.
* **Proposition 5.4** (`B5.4-prop`): isomorphism invariance of the reduction.
* **Proposition 5.5** (`B5.5-prop`): pullback of induced-subhypergraph
  partitions along a contained morphism.
* **Algorithms 6–9** (§§5.2.1–5.2.2): executable algorithms are out of
  scope, as with Algorithms 1–5; the mathematical choices/properties are
  formalised as `IsTouchingCover`, `IsAlg9TierCover`, and their existence
  theorems. (E7's OCR claim is retired: the printed book has `≠ ∅`.)
-/

namespace Bretto

namespace MultiHypergraph

end MultiHypergraph

end Bretto
