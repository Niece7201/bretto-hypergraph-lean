import Bretto.Chapter6.Basic

import Bretto.Meta.Tag
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chapter 7: applications (§7.1)

The formalisable constructions of Chapter 7: molecular hypergraphs
(§7.1.1), forbidden-set hypergraphs for channel assignment (§7.1.2), the
constraint-satisfaction hypergraph (§7.1.4), and the image neighborhood
hypergraph (§7.1.6). The remaining sections are modelling remarks
(§§7.1.3, 7.1.5 — the templates and database-scheme hypergraphs are the
same scope construction as §7.1.4) or unspecified (the partition
property `P` of §7.1.7); Algorithm 10 is out of scope (no stub decl), as are
Algorithms 1–9. Conventions are in `docs/GAPS.md` §24.
-/

namespace Bretto

section MolecularForbidden

variable {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq V]

namespace MultiHypergraph

/-- A molecular hypergraph (§7.1.1, p. 112): every hyperedge has at
least two vertices — size `2` for a simple covalent bond, size above `2`
for a polycentric bond. The book's "hyperedges with `deg(x) = 2`" is read
as `|e| = 2` (`docs/GAPS.md` §24). -/
@[bretto "B7.1.1-def" (page := 112) (status := defined) (fidelity := convention)
  (note := "deg(x)=2 read as |e|=2, GAPS 24")]
def IsMolecularHypergraph (H : MultiHypergraph V ι) : Prop :=
  ∀ i, 2 ≤ (H.edge i).card

/-- A minimal forbidden set (§7.1.2, p. 112): a forbidden set with no
proper forbidden subset. -/
def IsMinimalForbiddenSet (F : Finset (Finset V)) (s : Finset V) : Prop :=
  s ∈ F ∧ ∀ t ∈ F, t ⊆ s → t = s

/-- The forbidden-set hypergraph (§7.1.2, p. 112): vertices are cells and
the hyperedges are the members of `F` (for `F` the minimal forbidden
sets, a channel assignment with no monochromatic hyperedge is a coloring
of this hypergraph in the sense of §3.1). -/
def forbiddenHypergraph [Fintype V] (F : Finset (Finset V)) :
    MultiHypergraph V ↥F where
  verts := Finset.univ
  edge := fun s => s.val
  edge_subset_verts := fun _s => Finset.subset_univ _

/-- The minimal-forbidden-set hypergraph (§7.1.2, p. 112): only the
minimal members of `F` are hyperedges. -/
@[bretto "B7.1.2-def" (page := 112) (status := defined) (fidelity := faithful)]
def minimalForbiddenHypergraph [Fintype V] (F : Finset (Finset V)) :
    MultiHypergraph V
      ↥(F.filter fun s => s ∈ F ∧ ∀ t ∈ F, t ⊆ s → t = s) where
  verts := Finset.univ
  edge := fun s => s.val
  edge_subset_verts := fun _s => Finset.subset_univ _

end MultiHypergraph

end MolecularForbidden

/-- A constraint satisfaction problem (§7.1.4, p. 113): variables `V`,
domain values `α`, constraint indices `ι` with scopes and satisfaction
relations. Scopes are finsets; the book's ordered lists are forgotten
(`docs/GAPS.md` §24). -/
structure ConstraintSatisfactionProblem (V α ι : Type*) [Fintype ι] where
  vars : Finset V
  domain : Finset α
  scope : ι → Finset V
  scope_subset : ∀ i, scope i ⊆ vars
  satisfies : ι → (V → α) → Prop

/-- The hypergraph associated to a CSP (§7.1.4, p. 113): vertices are the
variables and the hyperedges are the constraint scopes. -/
@[bretto "B7.1.4-def" (page := 113) (status := defined) (fidelity := convention)
  (note := "scopes as finsets; order forgotten, GAPS 24")]
def cspHypergraph {V α ι : Type*} [Fintype ι]
    (P : ConstraintSatisfactionProblem V α ι) : MultiHypergraph V ι where
  verts := P.vars
  edge := P.scope
  edge_subset_verts := P.scope_subset

/-- A solution of a CSP (§7.1.4, p. 113): an assignment satisfying every
constraint. -/
def ConstraintSatisfactionProblem.IsSolution {V α ι : Type*} [Fintype ι]
    (P : ConstraintSatisfactionProblem V α ι) (f : V → α) : Prop :=
  ∀ i, P.satisfies i f

section Image

variable {Pt C : Type*} [Fintype Pt] [DecidableEq Pt] [DecidableEq C]

/-- The attribute neighborhood `Γ_{α,β}(x)` of a pixel (§7.1.6, p. 114):
points `y ≠ x` within attribute distance `< α` and grid distance `≤ β`.
Distances are rational-valued here (the book's are real; `docs/GAPS.md`
§24). -/
def imageNeighborhood (I : Pt → C) (dC : C → C → ℚ) (dG : Pt → Pt → ℚ)
    (α β : ℚ) (x : Pt) : Finset Pt :=
  Finset.univ.filter fun y => y ≠ x ∧ dC (I x) (I y) < α ∧ dG x y ≤ β

/-- The image neighborhood hypergraph `H_{α,β}` (§7.1.6, p. 114): points
are vertices and the hyperedge at `x` is `{x} ∪ Γ_{α,β}(x)`. With
constant `α` this is the INH; with adaptive `α` (Algorithm 10) the IANH —
the construction is the same, only the choice of `α` differs. -/
@[bretto "B7.1.6-def" (page := 114) (status := defined) (fidelity := convention)
  (note := "rational distances, GAPS 24")]
def imageHypergraph (I : Pt → C) (dC : C → C → ℚ) (dG : Pt → Pt → ℚ)
    (α β : ℚ) : MultiHypergraph Pt Pt where
  verts := Finset.univ
  edge := fun x => insert x (imageNeighborhood I dC dG α β x)
  edge_subset_verts := fun _x => Finset.subset_univ _

end Image

end Bretto
