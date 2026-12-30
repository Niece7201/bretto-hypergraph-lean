import Bretto.Chapter6.Basic

import Bretto.Meta.Tag
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chapter 6: statement layer (no deferred statements)

All Chapter 6 results are now proved in `Bretto/Chapter6/Basic.lean` or
refuted with decidable counterexamples (in `Bretto/Chapter6/Examples.lean`,
documented in `docs/ERRATA.md` E8/E9/E16/E18).  This file is retained as
the (empty) statement layer for import compatibility; it contains no
`sorry` declarations.

Not stated here:

* **Theorem 6.2** (§6.3, p. 104, NP-completeness of Eulerianity for
  dirhypergraphs): complexity-theoretic, out of scope as with the
  complexity claim of Proposition 5.1. Its proof also routes through the
  deferred Proposition 6.3 and Lemma 6.2.
* **Minimum-cost hyperflow and the orientation problem** (§6.1, p. 95):
  raised as open problems in the book, no formal content.
-/

namespace Bretto

universe w

namespace DirHypergraph

variable {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq V] [DecidableEq ι]

/- Lemma 6.1 (true directions `isConnected_of_lineDigraph_isConnected` and
`lineDigraph_isStronglyConnected_of_isStronglyConnected`) is proved in
`Bretto/Chapter6/Basic.lean`; both converses are false even for simple
dirhypergraphs (`vShapeDir` and `sinkTailDir` in `Examples.lean`, E18). -/

/- Proposition 6.3 (`exists_linear_lineDigraph_isomorphic`) is proved in
`Bretto/Chapter6/Basic.lean`. -/

/- Theorem 6.1 (`isEulerian_iff_posDeg_eq_negDeg`), Lemma 6.2
(`isEulerian_iff_lineDigraph_isHamiltonian`), Proposition 6.4
(`lineDigraph_isEulerian_of_linear`), Lemma 6.3
(`exists_negDeg_eq_zero_and_posDeg_eq_zero`), and Proposition 6.5
(`hasNoHypercycle_iff_lineDigraph`) are proved in
`Bretto/Chapter6/Basic.lean`. -/

/- Corollary 6.1 (`exists_hypersource_and_hypersink_of_hasNoHypercycle`)
is **false in both directions** as printed (`docs/ERRATA.md` E9): the
converse is refuted by `cycleBridgeDir` and the forward direction by
`overlappingTailDir` in `Bretto/Chapter6/Examples.lean`. No truthful
direction remains to state here. -/

/- Theorem 6.3 (`exists_isomorphic_representations`) is proved in
`Bretto/Chapter6/Basic.lean` by transporting `R` along the isomorphism
(the printed commuting-bijection choice is bypassed; `docs/GAPS.md` §23). -/

end DirHypergraph

end Bretto
