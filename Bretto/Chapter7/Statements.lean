import Bretto.Chapter7.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chapter 7: deferred material (§7.1)

Statement-level audit for Chapter 7. Unlike Chapters 3–4 and 6, no
`sorry` statements are recorded here: the formalisable constructions of
§7.1 are defined in `Bretto/Chapter7/Basic.lean`, and everything else is
prose modelling, an unspecified property, or an executable algorithm
(see the deferred list below and `docs/GAPS.md` §24). This file exists
so the chapter has the same three-file layout as Chapters 3–6.
-/

namespace Bretto

namespace MultiHypergraph

/-!
## Deferred material

* **§7.1.3 templates / parallel data structures** (pp. 112–113): the
  hypergraph model (data = vertices, templates = hyperedges) is a
  modelling remark; conflict-free access is not formalised (no access
  model is defined in the book).
* **§7.1.5 database schemes** (pp. 113–114): attributes = vertices,
  relations = hyperedges — the same scope construction as the CSP
  hypergraph of §7.1.4 (`cspHypergraph`), with relations in place of
  scopes. No separate definition is introduced. (The acyclicity classes
  alluded to are Chapter 4's, §4.5.)
* **§7.1.7 hypergraph partitioning** (p. 115): parts of the vertex set
  whose partial subhypergraphs "verify the properties `P`", with `P`
  unspecified in the book; no predicate can be stated faithfully.
* **Algorithm 10** (§7.1.6, p. 115): the adaptive-neighborhood
  construction; executable algorithm, out of scope (no stub decl).
  The resulting hypergraph (for constant `α`) is `imageHypergraph`.
* **Image segmentation, noise cancellation, compression** (§7.1.6,
  p. 114): named applications with no definitions in the book; out of
  scope.
-/

end MultiHypergraph

end Bretto
