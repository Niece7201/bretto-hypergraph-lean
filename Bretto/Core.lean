import Mathlib
import Bretto.Meta.Tag

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Core definitions for Bretto's *Hypergraph Theory* (§§1.1–1.2)

The representation follows §1.1: a finite indexed family of finite subsets of an
explicit finite vertex set. Edge indices and repetitions are significant.
-/

namespace Bretto

universe u v w

/-- Decidability of unique existence over a finite type, via the cardinality
characterisation `Fintype.existsUnique_iff_card_one`. Used by the Steiner-system
and complete-hypergraph examples. -/
instance decidableExistsUniqueFintype {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] : Decidable (∃! x, p x) :=
  decidable_of_decidable_of_iff (Fintype.existsUnique_iff_card_one p).symm

/-- A finite indexed hypergraph in the sense of Bretto §1.1 (printed p. 1).

`verts` is explicit so isolated vertices are retained. The edge index type is
finite, and different indices may have equal edges. Bretto's standing
assumptions are deliberately not fields; see `SatisfiesStandingAssumptions`. -/
structure MultiHypergraph (V : Type u) (ι : Type v) [Fintype ι] where
  verts : Finset V
  edge : ι → Finset V
  edge_subset_verts : ∀ i, edge i ⊆ verts

/-- A generalised hypergraph (§1.4, p. 20): hyperedges are finite subsets of
`V ⊕ ι`, so an edge may contain vertices (`Sum.inl`) and other hyperedges
(`Sum.inr`), with a hyperedge supposed different from itself. This is a
separate representation from `MultiHypergraph`, as §1.4 requires
(`docs/GAPS.md` §14). -/
structure GenHypergraph (V : Type u) (ι : Type v) [Fintype ι] where
  verts : Finset V
  edge : ι → Finset (V ⊕ ι)
  inl_subset_verts : ∀ i x, Sum.inl x ∈ edge i → x ∈ verts
  self_not_mem : ∀ i, Sum.inr i ∉ edge i

/-- The incidence matrix of a generalised hypergraph (§1.4, p. 20): an
`|E| × (|V| + |E|)` matrix over vertex and hyperedge enumerations. -/
def incidenceGenMatrix {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]
    [DecidableEq ι] (G : GenHypergraph V ι) {n m : ℕ} (ev : Fin n ≃ V)
    (ei : Fin m ≃ ι) : Matrix (Fin m) (Fin (n + m)) ℕ :=
  fun i c => match finSumFinEquiv.symm c with
    | Sum.inl a => if Sum.inl (ev a) ∈ G.edge (ei i) then 1 else 0
    | Sum.inr b => if Sum.inr (ei b) ∈ G.edge (ei i) then 1 else 0

namespace MultiHypergraph

variable {V : Type u} {ι : Type v} [Fintype ι]

section FinsetViews

variable [DecidableEq V]

/-- The order `|V|` (Bretto §1.1, p. 1). -/
def order (H : MultiHypergraph V ι) : ℕ := H.verts.card

/-- The size `|I|`, counting edge indices rather than distinct edges
(Bretto §1.1, p. 1). -/
def size (_H : MultiHypergraph V ι) : ℕ := Fintype.card ι

/-- The set of distinct edge values. This view forgets multiplicity. -/
def support (H : MultiHypergraph V ι) : Finset (Finset V) :=
  Finset.univ.image H.edge

/-- The indexed edge family as a multiset, retaining repetitions. -/
def edgeMultiset (H : MultiHypergraph V ι) : Multiset (Finset V) :=
  Finset.univ.val.map H.edge

/-- The union of all hyperedges. -/
def edgeUnion (H : MultiHypergraph V ι) : Finset V :=
  Finset.univ.biUnion H.edge

/-- Bretto's empty hypergraph: no vertices and no edge indices
(§1.1, p. 1). -/
def IsEmptyHypergraph (H : MultiHypergraph V ι) : Prop :=
  H.verts = ∅ ∧ IsEmpty ι

/-- Bretto's trivial hypergraph: nonempty vertices and no edge indices
(§1.1, p. 1). -/
def IsTrivialHypergraph (H : MultiHypergraph V ι) : Prop :=
  H.verts ≠ ∅ ∧ IsEmpty ι

/-- Every vertex belongs to some hyperedge (Bretto §1.1, p. 2). -/
def IsWithoutIsolatedVertex (H : MultiHypergraph V ι) : Prop :=
  H.edgeUnion = H.verts

/-- A vertex is isolated when it lies in `V` but in no hyperedge
(Bretto §1.1, p. 2). -/
def IsIsolatedVertex (H : MultiHypergraph V ι) (x : V) : Prop :=
  x ∈ H.verts ∧ x ∉ H.edgeUnion

/-- A hyperedge of cardinality one is a loop (Bretto §1.1, p. 2). -/
def IsLoop (H : MultiHypergraph V ι) (i : ι) : Prop :=
  (H.edge i).card = 1

/-- Two vertices are adjacent when some hyperedge contains both. A loop thus
makes its vertex adjacent to itself (Bretto §1.1, p. 2). -/
def Adjacent (H : MultiHypergraph V ι) (x y : V) : Prop :=
  ∃ i, x ∈ H.edge i ∧ y ∈ H.edge i

/-- Two hyperedge indices are incident when their edges intersect
(Bretto §1.1, p. 2). -/
def IncidentHyperedges (H : MultiHypergraph V ι) (i j : ι) : Prop :=
  (H.edge i ∩ H.edge j).Nonempty

/-- The trace of an edge on a vertex finset. -/
def trace (H : MultiHypergraph V ι) (V' : Finset V) (i : ι) : Finset V :=
  H.edge i ∩ V'

/-- Indices retained by Bretto's induced subhypergraph construction: the trace
is nonempty and either the original edge is a loop or the trace has at least
two vertices (Bretto §1.1, p. 2). -/
def inducedIndices (H : MultiHypergraph V ι) (V' : Finset V) : Finset ι :=
  Finset.univ.filter fun i =>
    (H.trace V' i).Nonempty ∧
      ((H.edge i).card = 1 ∨ 2 ≤ (H.trace V' i).card)

/-- The induced subhypergraph `H(V')`, retaining edge multiplicity and dropping
empty traces (Bretto §1.1, p. 2; convention recorded in `docs/GAPS.md`). -/
def induced (H : MultiHypergraph V ι) (V' : Finset V)
    (_hV' : V' ⊆ H.verts) : MultiHypergraph V {i : ι // i ∈ H.inducedIndices V'} where
  verts := V'
  edge := fun i => H.trace V' i.val
  edge_subset_verts := by
    intro i
    exact Finset.inter_subset_right

/-- Indices of edges wholly contained in `V'`, used for subhypergraphs. -/
def subhypergraphIndices (H : MultiHypergraph V ι) (V' : Finset V) : Finset ι :=
  Finset.univ.filter fun i => H.edge i ⊆ V'

/-- The subhypergraph on `V'` consisting of original edges wholly contained in
`V'` (Bretto §1.1, p. 2). -/
def subhypergraph (H : MultiHypergraph V ι) (V' : Finset V)
    (_hV' : V' ⊆ H.verts) : MultiHypergraph V {i : ι // i ∈ H.subhypergraphIndices V'} where
  verts := V'
  edge := fun i => H.edge i.val
  edge_subset_verts := by
    intro i
    exact (Finset.mem_filter.mp i.property).2

/-- `H'` is a subhypergraph of `H` on the same vertex type when its vertices are
contained in `H.verts` and each of its edges occurs as an edge of `H`
(Bretto §1.1, p. 2). -/
def IsSubhypergraph {ι' : Type w} [Fintype ι']
    (H' : MultiHypergraph V ι') (H : MultiHypergraph V ι) : Prop :=
  H'.verts ⊆ H.verts ∧ ∀ j, ∃ i, H'.edge j = H.edge i

/-- The partial hypergraph generated by `J`: retain the indices in `J` and take
their edge union as the vertex set (Bretto §1.1, p. 2). -/
def partialHypergraph (H : MultiHypergraph V ι) (J : Finset ι) :
    MultiHypergraph V ↥J where
  verts := J.biUnion H.edge
  edge := fun i => H.edge i.val
  edge_subset_verts := by
    intro i x hx
    exact Finset.mem_biUnion.mpr ⟨i.val, i.property, hx⟩

omit [DecidableEq V] in
/-- Subhypergraph relation is reflexive. -/
theorem IsSubhypergraph.refl (H : MultiHypergraph V ι) : H.IsSubhypergraph H :=
  ⟨Finset.Subset.refl _, fun j => ⟨j, rfl⟩⟩

/-- Subhypergraph relation is transitive. -/
theorem IsSubhypergraph.trans {V : Type u} {ι₁ ι₂ ι₃ : Type w}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {H₁ : MultiHypergraph V ι₁} {H₂ : MultiHypergraph V ι₂}
    {H₃ : MultiHypergraph V ι₃}
    (h12 : H₁.IsSubhypergraph H₂) (h23 : H₂.IsSubhypergraph H₃) :
    H₁.IsSubhypergraph H₃ := by
  constructor
  · exact h12.1.trans h23.1
  · intro j
    obtain ⟨i, hi⟩ := h12.2 j
    obtain ⟨k, hk⟩ := h23.2 i
    exact ⟨k, hi.trans hk⟩

/-- A partial hypergraph is a subhypergraph of the original hypergraph. -/
theorem partialHypergraph_isSubhypergraph (H : MultiHypergraph V ι) (J : Finset ι) :
    (H.partialHypergraph J).IsSubhypergraph H := by
  constructor
  · intro x hx
    obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hx
    exact H.edge_subset_verts i hxi
  · intro j
    exact ⟨j.val, rfl⟩

/-- A contained-edge subhypergraph is a subhypergraph of the original
hypergraph. -/
theorem subhypergraph_isSubhypergraph (H : MultiHypergraph V ι) (V' : Finset V)
    (hV' : V' ⊆ H.verts) :
    (H.subhypergraph V' hV').IsSubhypergraph H := by
  constructor
  · exact hV'
  · intro j
    exact ⟨j.val, rfl⟩

/-- The star index set `H(x)`: all edge indices whose edge contains `x`
(Bretto §1.1, p. 2). -/
def star (H : MultiHypergraph V ι) (x : V) : Finset ι :=
  Finset.univ.filter fun i => x ∈ H.edge i

/-- Indices of loop edges equal to `{x}`. -/
def loopIndices (H : MultiHypergraph V ι) (x : V) : Finset ι :=
  Finset.univ.filter fun i => H.edge i = {x}

/-- Vertex degree with Bretto's loop exception: every loop index contributes 2
and every other incident index contributes 1. Repeated loops each contribute 2
(Bretto §1.1, p. 2; convention recorded in `docs/GAPS.md`). -/
def degree (H : MultiHypergraph V ι) (x : V) : ℕ :=
  (H.star x).card + (H.loopIndices x).card

/-- Maximal vertex degree `Δ(H)`; the empty vertex set gives 0
(Bretto §1.1, p. 2). -/
def maxDegree (H : MultiHypergraph V ι) : ℕ :=
  H.verts.sup H.degree

/-- Every vertex has degree `k` (Bretto §1.1, p. 2). -/
def IsKRegular (H : MultiHypergraph V ι) (k : ℕ) : Prop :=
  ∀ x ∈ H.verts, H.degree x = k

/-- All vertices have a common degree (Bretto §1.1, p. 2). -/
def IsRegular (H : MultiHypergraph V ι) : Prop :=
  ∃ k, H.IsKRegular k

/-- The edge map is injective, i.e. there are no repeated hyperedges
(Bretto §1.1, p. 3). -/
def HasNoRepeatedHyperedge (H : MultiHypergraph V ι) : Prop :=
  Function.Injective H.edge

/-- The finite set of edge cardinalities. -/
def edgeCardinalities (H : MultiHypergraph V ι) : Finset ℕ :=
  Finset.univ.image fun i => (H.edge i).card

/-- Maximum edge cardinality. `none` explicitly handles an empty index set
(Bretto §1.1, p. 3; convention recorded in `docs/GAPS.md`). -/
def rank (H : MultiHypergraph V ι) : Option ℕ :=
  if h : H.edgeCardinalities.Nonempty then
    some (H.edgeCardinalities.max' h)
  else
    none

/-- Minimum edge cardinality. `none` explicitly handles an empty index set
(Bretto §1.1, p. 3; convention recorded in `docs/GAPS.md`). -/
def coRank (H : MultiHypergraph V ι) : Option ℕ :=
  if h : H.edgeCardinalities.Nonempty then
    some (H.edgeCardinalities.min' h)
  else
    none

/-- Rank and co-rank are both `k`. This is false for an empty edge family rather
than vacuously inventing a maximum and minimum (Bretto §1.1, p. 3). -/
def IsKUniform (H : MultiHypergraph V ι) (k : ℕ) : Prop :=
  H.rank = some k ∧ H.coRank = some k

/-- Bretto's “simple hypergraph”: the edge family is an antichain. This is not
the common modern no-loops/no-repeats terminology (Bretto §1.2, p. 3). -/
def IsSimpleHypergraph (H : MultiHypergraph V ι) : Prop :=
  ∀ i j, H.edge i ⊆ H.edge j → i = j

omit [DecidableEq V] in
/-- Bretto simplicity implies that no hyperedge is repeated (p. 3). -/
theorem IsSimpleHypergraph.hasNoRepeatedHyperedge {H : MultiHypergraph V ι}
    (h : H.IsSimpleHypergraph) : H.HasNoRepeatedHyperedge := by
  intro i j hij
  exact h i j (by rw [hij])

/-- Linearity: Bretto-simple, with intersections of distinct edges of size at
most one (Bretto §1.2, p. 3). -/
def IsLinear (H : MultiHypergraph V ι) : Prop :=
  H.IsSimpleHypergraph ∧
    ∀ i j, i ≠ j → (H.edge i ∩ H.edge j).card ≤ 1

/-- A linear space has no empty or singleton edge, and every pair of distinct
vertices lies in exactly one edge (Bretto §1.2, p. 3). -/
def IsLinearSpace (H : MultiHypergraph V ι) : Prop :=
  (∀ i, 2 ≤ (H.edge i).card) ∧
    ∀ x y, x ∈ H.verts → y ∈ H.verts → x ≠ y →
      ∃! i, x ∈ H.edge i ∧ y ∈ H.edge i

/-- A trivial linear space has exactly one edge and that edge is the whole
vertex set (Bretto §1.2, p. 3). -/
def IsTrivialLinearSpace (H : MultiHypergraph V ι) : Prop :=
  H.IsLinearSpace ∧ ∃ i, H.edge i = H.verts ∧ ∀ j, j = i

/-- A complete hypergraph: every nonempty subset of the vertex set occurs as
exactly one indexed edge (Bretto §1.2, p. 6: `E = P(V) \ {∅}`). -/
def IsComplete (H : MultiHypergraph V ι) : Prop :=
  ∀ s : Finset V, s ⊆ H.verts → s.Nonempty → ∃! i, H.edge i = s

/-- A Steiner system `S(t;k;n)`: a `k`-uniform hypergraph of order `n` in which
every `t`-subset of `H.verts` lies in exactly one hyperedge
(Bretto §1.2, p. 3). The quantifier ranges over *vertex* `t`-subsets, not over
ambient elements of `V` outside `H.verts`. -/
def IsSteinerSystem (H : MultiHypergraph V ι) (t k n : ℕ)
    (_ht : 2 ≤ t) (_htk : t ≤ k) (_hkn : k < n) : Prop :=
  H.order = n ∧ H.IsKUniform k ∧
    ∀ T : Finset V, T ⊆ H.verts → T.card = t → ∃! i, T ⊆ H.edge i

/-- A hereditary hypergraph: no empty edge, and every nonempty subset of every
edge is again an edge (Bretto §1.2, p. 6). -/
def IsHereditary (H : MultiHypergraph V ι) : Prop :=
  (∀ i, (H.edge i).Nonempty) ∧
    ∀ i, ∀ s : Finset V, s ⊆ H.edge i → s.Nonempty → ∃ j, H.edge j = s

/-- The hereditary closure `Ĥ` (Bretto §1.2, p. 6): indices are pairs `⟨i, s⟩`
with `s` a nonempty subset of the edge `eᵢ`, so subsets arising from several
edges keep matching multiplicity, mirroring `(𝒫(V(e)))_{e∈E} \ {∅}`. -/
def hereditaryClosure (H : MultiHypergraph V ι) :
    MultiHypergraph V
      (Σ i : ι, ↥(H.verts.powerset.filter fun s => s ⊆ H.edge i ∧ s.Nonempty)) where
  verts := H.verts
  edge := fun p => p.2.val
  edge_subset_verts := by
    intro p
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp p.2.property).1

/-- The dual hypergraph `H*` (Bretto §1.2, pp. 6–7). The dual vertex type is
the original edge index type, preserving multiplicity; Bretto's identification
of `V*` with `E` is only valid without repeated edges (`docs/GAPS.md` §6).
Defined for all `H`; Bretto states it under the no-isolated-vertex assumption. -/
def dual (H : MultiHypergraph V ι) : MultiHypergraph ι ↥H.verts where
  verts := Finset.univ
  edge := fun x => H.star x.val
  edge_subset_verts := fun _x => Finset.subset_univ _

/-- The complete `k`-uniform hypergraph `K^k_n` on `V` (Bretto §1.2, p. 6):
indices are the `k`-subsets of `V`. -/
def completeUniform [Fintype V] (k : ℕ) :
    MultiHypergraph V {s : Finset V // s.card = k} where
  verts := Finset.univ
  edge := fun s => s.val
  edge_subset_verts := fun _s => Finset.subset_univ _

/-- Walks of length `n` from `x` to `y`: sequences of vertices linked by edges
of `H`, possibly repeating vertices and edges. Bretto's paths (p. 4) are the
repeat-free special case; see `PathData` below and `docs/GAPS.md` §10. -/
inductive WalkIn (H : MultiHypergraph V ι) : ℕ → V → V → Prop
  | zero (x : V) : WalkIn H 0 x x
  | succ {x y z : V} {n : ℕ}
      (hxy : ∃ i, x ∈ H.edge i ∧ y ∈ H.edge i) (h : WalkIn H n y z) :
      WalkIn H (n + 1) x z

omit [DecidableEq V] in
/-- Concatenation of walks. -/
theorem WalkIn.append {H : MultiHypergraph V ι} {x y z : V} {n m : ℕ}
    (h1 : H.WalkIn n x y) (h2 : H.WalkIn m y z) : H.WalkIn (n + m) x z := by
  induction h1 with
  | zero => simpa using h2
  | succ hxy _ ih =>
      have hsucc : ∀ a b : ℕ, a + 1 + b = (a + b) + 1 := fun a b => by omega
      rw [hsucc]
      exact WalkIn.succ hxy (ih h2)

omit [DecidableEq V] in
/-- Reversal of walks. -/
theorem WalkIn.symm {H : MultiHypergraph V ι} {x y : V} {n : ℕ}
    (h : H.WalkIn n x y) : H.WalkIn n y x := by
  induction h with
  | zero => exact WalkIn.zero _
  | succ hxy _ ih =>
      obtain ⟨i, h1, h2⟩ := hxy
      exact ih.append (WalkIn.succ ⟨i, h2, h1⟩ (WalkIn.zero _))

/-- Two vertices lie in the same connected component when a walk joins them
(Bretto §1.2, p. 5). -/
def SameComponent (H : MultiHypergraph V ι) (x y : V) : Prop :=
  ∃ n, H.WalkIn n x y

omit [DecidableEq V] in
/-- Being in the same component is an equivalence relation
(Bretto §1.2, p. 5). -/
theorem sameComponent_equivalence (H : MultiHypergraph V ι) :
    Equivalence H.SameComponent :=
  ⟨fun x => ⟨0, WalkIn.zero x⟩,
   fun h => by
     obtain ⟨n, hn⟩ := h
     exact ⟨n, hn.symm⟩,
   fun h1 h2 => by
     obtain ⟨n, hn⟩ := h1
     obtain ⟨m, hm⟩ := h2
     exact ⟨n + m, hn.append hm⟩⟩

/-- The setoid of connected components. -/
def sameComponentSetoid (H : MultiHypergraph V ι) : Setoid V :=
  ⟨H.SameComponent, H.sameComponent_equivalence⟩

/-- The connected components of `H`, as a finset of quotient classes over the
vertex finset (Bretto §1.2, p. 5). -/
noncomputable def components (H : MultiHypergraph V ι) :
    Finset (Quotient H.sameComponentSetoid) :=
  @Finset.image V (Quotient H.sameComponentSetoid) (Classical.decEq _)
    (Quotient.mk H.sameComponentSetoid) H.verts

/-- A hypergraph is connected when every pair of vertices is joined by a walk
(Bretto §1.2, p. 5). -/
def IsConnected (H : MultiHypergraph V ι) : Prop :=
  ∀ x ∈ H.verts, ∀ y ∈ H.verts, ∃ n, H.WalkIn n x y

/-- The distance `d(x,y)` as an extended natural: the minimum walk length, or
`∞` when no walk joins `x` to `y` (Bretto §1.2, p. 5). Shortest walks are
repeat-free, so this agrees with Bretto's path-based distance; see
`docs/GAPS.md` §§8, 10. -/
noncomputable def dist (H : MultiHypergraph V ι) (x y : V) : ℕ∞ :=
  @dite ℕ∞ (∃ n, H.WalkIn n x y) (Classical.propDecidable _)
    (fun h => (@Nat.find (fun n => H.WalkIn n x y)
      (fun _n => Classical.propDecidable _) h : ℕ∞))
    (fun _ => ⊤)

omit [DecidableEq V] in
/-- A walk bounds the distance. -/
theorem dist_le_of_walk {H : MultiHypergraph V ι} {x y : V} {n : ℕ}
    (h : H.WalkIn n x y) : H.dist x y ≤ (n : ℕ∞) := by
  classical
  have hex : ∃ m, H.WalkIn m x y := ⟨n, h⟩
  unfold dist
  rw [dite_eq_left hex]
  exact_mod_cast Nat.find_min' hex h

omit [DecidableEq V] in
/-- The distance from a vertex to itself is `0`. -/
theorem dist_self (H : MultiHypergraph V ι) (x : V) : H.dist x x = 0 := by
  apply le_antisymm _ (by simp)
  simpa using dist_le_of_walk (H := H) (WalkIn.zero x)

omit [DecidableEq V] in
/-- Distance is symmetric, by reversal of walks. -/
theorem dist_comm {H : MultiHypergraph V ι} {x y : V} :
    H.dist x y = H.dist y x := by
  classical
  by_cases hex : ∃ n, H.WalkIn n x y
  · have hex' : ∃ n, H.WalkIn n y x := by
      obtain ⟨n, hn⟩ := hex
      exact ⟨n, hn.symm⟩
    unfold dist
    rw [dite_eq_left hex, dite_eq_left hex']
    congr 1
    apply le_antisymm
    · exact Nat.find_min' hex (Nat.find_spec hex').symm
    · exact Nat.find_min' hex' (Nat.find_spec hex).symm
  · have hex' : ¬∃ n, H.WalkIn n y x := by
      rintro ⟨n, hn⟩
      exact hex ⟨n, hn.symm⟩
    unfold dist
    rw [dite_eq_right hex, dite_eq_right hex']

/-- The diameter: the supremum of distances over vertex pairs
(Bretto §1.2, p. 5). It is `∞` for disconnected hypergraphs with at least two
vertices in different components, and `0` when the vertex finset is empty. -/
noncomputable def diameter (H : MultiHypergraph V ι) : ℕ∞ :=
  H.verts.sup fun x => H.verts.sup fun y => H.dist x y

/-- A path in Bretto's sense (§1.2, p. 4): a vertex–hyperedge alternating
sequence of length `len` from `x` to `y` whose vertices are distinct except
that the first may equal the last, and whose hyperedges are distinct. The
degenerate length-`0` path (`x = y`) is allowed for reflexivity; genuine paths
have length at least `1`. -/
structure PathData (H : MultiHypergraph V ι) (x y : V) (len : ℕ) where
  vertex : Fin (len + 1) → V
  edgeAt : Fin len → ι
  vertex_zero : vertex 0 = x
  vertex_last : vertex (Fin.last len) = y
  mem_edge : ∀ k : Fin len,
    vertex k.castSucc ∈ H.edge (edgeAt k) ∧ vertex k.succ ∈ H.edge (edgeAt k)
  vertex_distinct : ∀ a b : Fin (len + 1), vertex a = vertex b →
    a = b ∨ (a = 0 ∧ b = Fin.last len) ∨ (a = Fin.last len ∧ b = 0)
  edge_injective : Function.Injective edgeAt

/-- There is a path of length `n` from `x` to `y` (Bretto §1.2, p. 4). -/
def HasPathOfLength (H : MultiHypergraph V ι) (x y : V) (n : ℕ) : Prop :=
  Nonempty (H.PathData x y n)

omit [DecidableEq V] in
/-- Every path is a walk of the same length (forgetting the repeat-free
conditions). -/
theorem PathData.toWalkIn {H : MultiHypergraph V ι} {x y : V} {len : ℕ}
    (pd : H.PathData x y len) : H.WalkIn len x y := by
  classical
  have hmain : ∀ j : ℕ, ∀ (hj : j ≤ len),
      H.WalkIn j x (pd.vertex ⟨j, by omega⟩) := by
    intro j
    induction j with
    | zero =>
        intro _
        have hv0 : pd.vertex ⟨0, by omega⟩ = x := by
          simpa using pd.vertex_zero
        rw [hv0]
        exact WalkIn.zero x
    | succ j ih =>
        intro hj
        have hjle : j ≤ len := by omega
        have hlt : j < len := by omega
        have hprev := ih hjle
        have hstep : H.WalkIn 1 (pd.vertex ⟨j, by omega⟩)
            (pd.vertex ⟨j + 1, by omega⟩) := by
          refine WalkIn.succ ?_ (WalkIn.zero _)
          refine ⟨pd.edgeAt ⟨j, hlt⟩, ?_, ?_⟩
          · simpa using (pd.mem_edge ⟨j, hlt⟩).1
          · simpa using (pd.mem_edge ⟨j, hlt⟩).2
        have happ := hprev.append hstep
        simpa using happ
  have h := hmain len (le_refl len)
  have hlast : pd.vertex ⟨len, by omega⟩ = y := by
    change pd.vertex (Fin.last len) = y
    exact pd.vertex_last
  simpa [hlast] using h

/-! ### From walks to paths

Any walk can be shortened to a path, and a shortest walk already is one
(Bretto §1.2, p. 4; `docs/GAPS.md` §10). -/

section WalkToPath

variable {H : MultiHypergraph V ι}

/-- A type-valued copy of `WalkIn`, so that vertex data can be extracted
classically (`WalkIn` is a proposition and cannot be eliminated into `Type`). -/
inductive EWalkIn (G : MultiHypergraph V ι) : ℕ → V → V → Type u
  | zero (x : V) : EWalkIn G 0 x x
  | succ {x y z : V} {n : ℕ} (hxy : ∃ i, x ∈ G.edge i ∧ y ∈ G.edge i)
      (h : EWalkIn G n y z) : EWalkIn G (n + 1) x z

omit [DecidableEq V] in
/-- Forgetting the witness structure of a typed walk. -/
theorem EWalkIn.toWalkIn {n : ℕ} {x y : V} : EWalkIn H n x y → WalkIn H n x y
  | .zero x => .zero x
  | .succ hxy h => .succ hxy h.toWalkIn

omit [DecidableEq V] in
/-- Classically, every walk has a type-valued copy. -/
theorem WalkIn.exists_ewalk {n : ℕ} {x y : V} (h : WalkIn H n x y) :
    Nonempty (EWalkIn H n x y) := by
  classical
  induction h with
  | zero => exact ⟨.zero _⟩
  | succ hxy _ ih => exact ⟨.succ hxy ih.some⟩

/-- Concatenation of typed walks (length written `m + n` so the recursion on the
first walk computes definitionally). -/
def EWalkIn.append {n m : ℕ} {x y z : V} :
    EWalkIn H n x y → EWalkIn H m y z → EWalkIn H (m + n) x z
  | .zero _, h2 => h2
  | .succ hxy h1, h2 => .succ hxy (h1.append h2)

/-- The vertex list of a typed walk (length `n + 1`). -/
def EWalkIn.vertices : {n : ℕ} → {x y : V} → EWalkIn H n x y → List V
  | _, _, _, .zero x => [x]
  | _, x, _, .succ _ h => x :: h.vertices

omit [DecidableEq V] in
theorem EWalkIn.vertices_length {n : ℕ} {x y : V} (h : EWalkIn H n x y) :
    h.vertices.length = n + 1 := by
  induction h with
  | zero => rfl
  | succ _ _ ih => simpa [EWalkIn.vertices] using ih

/-- The vertex at position `k` of a typed walk, as an `Option`. -/
def EWalkIn.vertexOpt {n : ℕ} {x y : V} (h : EWalkIn H n x y) (k : ℕ) : Option V :=
  h.vertices[k]?

omit [DecidableEq V] in
@[simp] theorem EWalkIn.vertexOpt_zero {n : ℕ} {x y : V} (h : EWalkIn H n x y) :
    h.vertexOpt 0 = some x := by
  cases h <;> rfl

omit [DecidableEq V] in
theorem EWalkIn.vertexOpt_last {n : ℕ} {x y : V} (h : EWalkIn H n x y) :
    h.vertexOpt n = some y := by
  induction h with
  | zero => rfl
  | succ _ _ ih => simpa [EWalkIn.vertexOpt, EWalkIn.vertices] using ih

omit [DecidableEq V] in
theorem EWalkIn.vertexOpt_eq_some_of_le {n : ℕ} {x y : V} (h : EWalkIn H n x y)
    {k : ℕ} (hk : k ≤ n) : ∃ v, h.vertexOpt k = some v := by
  have hlen : k < h.vertices.length := by
    rw [h.vertices_length]
    omega
  exact ⟨_, List.getElem?_eq_getElem hlen⟩

omit [DecidableEq V] in
/-- Consecutive vertices of a walk share a hyperedge. -/
theorem EWalkIn.exists_edge_of_vertexOpt_succ {n : ℕ} {x y : V} (h : EWalkIn H n x y)
    {k : ℕ} (hk : k < n) :
    ∃ i : ι, ∃ v w : V, h.vertexOpt k = some v ∧ h.vertexOpt (k + 1) = some w ∧
      v ∈ H.edge i ∧ w ∈ H.edge i := by
  induction h generalizing k with
  | zero => omega
  | succ hxy h' ih =>
      obtain ⟨i, hxe, hye⟩ := hxy
      cases k with
      | zero =>
          refine ⟨i, _, _, rfl, ?_, hxe, hye⟩
          simpa [EWalkIn.vertexOpt, EWalkIn.vertices] using EWalkIn.vertexOpt_zero h'
      | succ j =>
          simpa [EWalkIn.vertexOpt, EWalkIn.vertices] using ih (k := j) (by omega)

/-- Splitting a typed walk at position `k`: prefix of length `k`, suffix of
length `rest`, both passing through the same vertex. -/
structure EWalkIn.Split {n : ℕ} {x y : V} (h : EWalkIn H n x y) (k : ℕ) where
  rest : ℕ
  sum_eq : k + rest = n
  v : V
  left : EWalkIn H k x v
  right : EWalkIn H rest v y
  vertex_eq : h.vertexOpt k = some v

def EWalkIn.split : {n : ℕ} → {x y : V} → (h : EWalkIn H n x y) →
    (k : ℕ) → k ≤ n → h.Split k
  | _, _, _, .zero x, 0, _ => ⟨0, rfl, x, .zero x, .zero x, rfl⟩
  | _, _, _, .zero _, _ + 1, hk => absurd hk (by omega)
  | _, _, _, .succ hxy h', 0, _ => ⟨_, by omega, _, .zero _, .succ hxy h', rfl⟩
  | _, _, _, .succ hxy h', j + 1, hk =>
      let s := h'.split j (by omega)
      have hsum : j + s.rest = _ := s.sum_eq
      ⟨s.rest, by omega, s.v, .succ hxy s.left, s.right,
        by simpa [EWalkIn.vertexOpt, EWalkIn.vertices] using s.vertex_eq⟩

omit [DecidableEq V] in
/-- A walk of minimal length is automatically a path: no vertex and no
hyperedge repeats. -/
theorem pathData_of_minimal_walk {m : ℕ} {x y : V} (hm : H.WalkIn m x y)
    (hmin : ∀ m' < m, ¬ H.WalkIn m' x y) : Nonempty (H.PathData x y m) := by
  classical
  obtain ⟨hw⟩ := hm.exists_ewalk
  have hvert : ∀ a b : ℕ, a < b → b ≤ m → hw.vertexOpt a = hw.vertexOpt b → False := by
    intro a b hab hbm heq
    obtain ⟨ra, hsa, va, hwa, hwya, hva⟩ := hw.split (k := a) (by omega)
    obtain ⟨rb, hsb, vb, _, hwyb, hvb⟩ := hw.split (k := b) hbm
    have hvab : va = vb := by
      rw [hva, hvb] at heq
      exact Option.some.inj heq
    subst hvab
    exact hmin _ (by omega) (hwa.append hwyb).toWalkIn
  let e : Fin m → ι := fun k =>
    Classical.choose (hw.exists_edge_of_vertexOpt_succ k.isLt)
  have he : ∀ k : Fin m, ∃ v w : V,
      hw.vertexOpt k.val = some v ∧ hw.vertexOpt (k.val + 1) = some w ∧
      v ∈ H.edge (e k) ∧ w ∈ H.edge (e k) := fun k =>
    Classical.choose_spec (hw.exists_edge_of_vertexOpt_succ k.isLt)
  have hedge : ∀ k₁ k₂ : Fin m, k₁.val < k₂.val → e k₁ = e k₂ → False := by
    intro k₁ k₂ hlt heq
    obtain ⟨r₁, _, v₁, hwa, _, hv₁⟩ := hw.split (k := k₁.val) (by omega)
    obtain ⟨r₂, hs₂, w₂, _, hwyb, hw₂⟩ := hw.split (k := k₂.val + 1) (by omega)
    obtain ⟨v₁', _, hv₁', _, hv₁e, _⟩ := he k₁
    obtain ⟨_, w₂', _, hw₂', _, hw₂e⟩ := he k₂
    have e₁ : v₁ = v₁' := by rw [hv₁] at hv₁'; exact Option.some.inj hv₁'
    have e₂ : w₂ = w₂' := by rw [hw₂] at hw₂'; exact Option.some.inj hw₂'
    rw [← e₁] at hv₁e
    rw [← e₂] at hw₂e
    have hw₂_mem : w₂ ∈ H.edge (e k₁) := by
      rw [heq]
      exact hw₂e
    have hstep : EWalkIn H 1 v₁ w₂ :=
      .succ ⟨e k₁, hv₁e, hw₂_mem⟩ (.zero _)
    exact hmin _ (by omega) (EWalkIn.append hwa (EWalkIn.append hstep hwyb)).toWalkIn
  refine ⟨{ vertex := fun k => (hw.vertexOpt k.val).getD x
            edgeAt := e
            vertex_zero := by simp
            vertex_last := by simp [Fin.last, EWalkIn.vertexOpt_last]
            mem_edge := ?_
            vertex_distinct := ?_
            edge_injective := ?_ }⟩
  · intro k
    obtain ⟨v, w, hv, hw', hve, hwe⟩ := he k
    constructor
    · simpa [Fin.val_castSucc, hv] using hve
    · simpa [Fin.val_succ, hw'] using hwe
  · intro a b hab
    by_cases h : a = b
    · exact Or.inl h
    · exfalso
      have hval : a.val ≠ b.val := fun he => h (Fin.ext he)
      obtain ⟨va, hva⟩ := hw.vertexOpt_eq_some_of_le (k := a.val) (by omega)
      obtain ⟨vb, hvb⟩ := hw.vertexOpt_eq_some_of_le (k := b.val) (by omega)
      have hvab : va = vb := by
        have h := hab
        simp only [hva, hvb, Option.getD_some] at h
        exact h
      have heq : hw.vertexOpt a.val = hw.vertexOpt b.val := by
        rw [hva, hvb, hvab]
      rcases Nat.lt_or_gt_of_ne hval with hlt | hlt
      · exact hvert _ _ hlt (by omega) heq
      · exact hvert _ _ hlt (by omega) heq.symm
  · intro a b hab
    have hval : a.val = b.val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hedge a b hlt hab
      · exact hedge b a hlt hab.symm
    exact Fin.ext hval

omit [DecidableEq V] in
/-- Every walk shortens to a path of no greater length (Bretto §1.2, p. 4). -/
@[bretto "B1.2-walk-path" (page := 4) (status := proved) (fidelity := convention)
  (note := "walk → path extraction with length ≤ n; GAPS §10")]
theorem exists_pathData_of_walkIn {x y : V} {n : ℕ}
    (h : H.WalkIn n x y) : ∃ len ≤ n, Nonempty (H.PathData x y len) := by
  classical
  have hex : ∃ m, H.WalkIn m x y := ⟨n, h⟩
  exact ⟨_, Nat.find_min' hex h,
    pathData_of_minimal_walk (Nat.find_spec hex) fun _ hlt => Nat.find_min hex hlt⟩

omit [DecidableEq V] in
/-- A shortest walk is already a path of the same length (Bretto §1.2, p. 4). -/
@[bretto "B1.2-walk-path-min" (page := 4) (status := proved) (fidelity := convention)
  (note := "shortest walk gives an equal-length PathData; GAPS §10")]
theorem exists_pathData_of_walkIn_min {x y : V} {n : ℕ}
    (h : H.WalkIn n x y) (hmin : ∀ m < n, ¬ H.WalkIn m x y) :
    Nonempty (H.PathData x y n) := by
  classical
  have hex : ∃ m, H.WalkIn m x y := ⟨n, h⟩
  have hfind : Nat.find hex = n := by
    apply le_antisymm
    · exact Nat.find_min' hex h
    · by_contra hle
      exact hmin _ (by omega) (Nat.find_spec hex)
  rw [← hfind]
  exact pathData_of_minimal_walk (Nat.find_spec hex) fun _ hlt => Nat.find_min hex hlt

omit [DecidableEq V] in
/-- The `WalkIn ↔ PathData` bridge: a path exists between two vertices exactly
when a walk does (Bretto §1.2, p. 4). -/
@[bretto "B1.2-walk-path-iff" (page := 4) (status := proved) (fidelity := convention)
  (note := "completes the WalkIn ↔ PathData bridge with PathData.toWalkIn; GAPS §10")]
theorem exists_pathData_iff_exists_walkIn {x y : V} :
    (∃ len, Nonempty (H.PathData x y len)) ↔ ∃ n, H.WalkIn n x y := by
  constructor
  · rintro ⟨_, ⟨pd⟩⟩
    exact ⟨_, pd.toWalkIn⟩
  · rintro ⟨_, h⟩
    obtain ⟨len, _, hpd⟩ := exists_pathData_of_walkIn h
    exact ⟨len, hpd⟩

end WalkToPath

/-- A path is a cycle when it starts and ends at the same vertex with positive
length (Bretto §1.2, p. 4). -/
def IsCyclePath {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (_pd : H.PathData x x len) : Prop :=
  1 ≤ len

/-- The first standing assumption from the grey box on p. 1. -/
def HasNonemptyVertices (H : MultiHypergraph V ι) : Prop :=
  H.verts.Nonempty

/-- The second standing assumption from the grey box on p. 1. -/
def HasNonemptyEdgeFamily (_H : MultiHypergraph V ι) : Prop :=
  Nonempty ι

/-- The third standing assumption from the grey box on p. 1. -/
def HasNoEmptyHyperedge (H : MultiHypergraph V ι) : Prop :=
  ∀ i, (H.edge i).Nonempty

/-- The three standing assumptions are kept separate from the structure so that
empty and trivial hypergraphs remain representable (Bretto §1.1, p. 1). -/
def SatisfiesStandingAssumptions (H : MultiHypergraph V ι) : Prop :=
  H.HasNonemptyVertices ∧ H.HasNonemptyEdgeFamily ∧ H.HasNoEmptyHyperedge

end FinsetViews

end MultiHypergraph

end Bretto
