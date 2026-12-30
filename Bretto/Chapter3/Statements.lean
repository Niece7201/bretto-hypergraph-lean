import Bretto.Chapter3.Basic

import Bretto.Meta.Tag
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chapter 3: the book's results, stated (§§3.1–3.2)

Audit/record file for Chapter 3. All numbered statements of §§3.1–3.2
(including Brooks' Theorem 3.2 in connected and disconnected componentwise
forms, Theorem 3.3, the full orbit-decomposition Theorem 3.4, and Theorems
3.5–3.7, plus Lemmas 3.3–3.4) are now proved in
`Bretto/Chapter3/Basic.lean`; this file contains no `sorry` declarations.
The only remaining items are the executable Algorithms 4–5 (out of scope).
-/

namespace Bretto

universe u v

namespace MultiHypergraph

variable {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]

/-! ## §3.1 Coloring -/

/- Propositions 3.1–3.2 and Corollary 3.1 are proved in
`Bretto/Chapter3/Basic.lean`. -/

/-! ## §3.2 Particular colorings -/

/- Theorem 3.2 (generalised Brooks, with the `Δ = 1` exception E11) is
proved in `Bretto/Chapter3/Basic.lean` in connected (`B3.2-thm`) and
componentwise disconnected (`B3.2-thm-disconnected`) forms. Theorem 3.4 is
`B3.4-thm` (vertex-orbit decomposition). -/

/-! ### §3.2.1 Strong coloring -/

/- Lemma 3.1 (all parts) is proved in `Bretto/Chapter3/Basic.lean`. -/

/-! ### §3.2.2 Equitable coloring -/

/- §3.2.2 (strong ⇒ equitable) is proved in `Bretto/Chapter3/Basic.lean`. -/

/-! ### §3.2.5 Hyperedge coloring -/

/- Lemma 3.4 (both parts) is proved in `Bretto/Chapter3/Basic.lean`. -/

/-! ### §3.2.6 Bicolorable hypergraphs -/

/- Theorem 3.3 (`B3.3-thm`), `isBicolorable_of_forall_not_isSterboulCycle`,
is proved in `Bretto/Chapter3/Basic.lean` following Défossez's DFS
arborescence recolouring proof of Sterboul's conjecture. -/

/- Corollary 3.2 and Theorems 3.5–3.6 are proved in
`Bretto/Chapter3/Basic.lean`. -/

end MultiHypergraph

/- Theorem 3.1 (Brooks 1941) is proved in `Bretto/Chapter3/Basic.lean`
(tag `B3.1-thm`). -/

/-! ### §3.2.6 Theorem 3.7: graph coloring via odd cycles -/

/- Theorem 3.7 is proved in `Bretto/Chapter3/Basic.lean` (tag `B3.7-thm`). -/

/-!
## Deferred statements

* **§3.3** (Algorithms 4–5, pp. 54–55): executable algorithms, out of scope
  like Algorithm 1 (§1.2.1, p. 4).
-/

end Bretto
