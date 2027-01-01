import Bretto.Chapter5.Basic

import Bretto.Meta.Tag
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chapter 6: dirhypergraphs (§§6.1–6.4)

Definitions for directed hypergraphs: the representation (§6.1), stars,
degrees, uniformity, directed paths and connectivity, the derived
constructions of §6.2 (line digraph, incidence digraph, dual, 2-section),
hyperarcs contraction and Eulerian/Hamiltonian notions (§6.3), and the
isomorphism and algebraic-representation notions (§6.4). Proved here:
Proposition 6.1 (degree sums for 2k-uniform dirhypergraphs) and
Proposition 6.2 in corrected form (see `docs/ERRATA.md` E8). Deferred
statements live in `Bretto/Chapter6/Statements.lean`; conventions and the
audit are in `docs/GAPS.md` §23.

Representation decision (`docs/GAPS.md` §23, `docs/DESIGN.md`): a separate
structure `DirHypergraph`, analogous to `MultiHypergraph` but with indexed
tail and head families over the *same* index type. This is Bretto's own
point on p. 95: the limb stores the hyperarc number `i`, so the index `i`
is part of the data, and two hyperarcs with equal limb vertex sets stay
distinct. Standing assumptions (nonempty disjoint limbs; simple without
isolated vertex) are predicates, never structure fields, as elsewhere in
the project.
-/

namespace Bretto

universe u v w

/-- A directed hypergraph (§6.1, pp. 95–96): a finite vertex finset with an
indexed family of hyperarcs, each hyperarc `i` having a tail `tail i` and a
head `head i`. The index `i` is stored in the limb (p. 95), so tail/head
families sharing the index type `ι` — unlike a pair of independent
undirected hypergraphs — retain which limbs belong together. -/
@[bretto "B6.1-def" (page := 95) (status := defined) (fidelity := faithful)
  (note := "index i stored in the limb, p.95")]
structure DirHypergraph (V : Type u) (ι : Type v) [Fintype ι] where
  verts : Finset V
  tail : ι → Finset V
  head : ι → Finset V
  tail_subset_verts : ∀ i, tail i ⊆ verts
  head_subset_verts : ∀ i, head i ⊆ verts

namespace DirHypergraph

variable {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V] [DecidableEq ι]

/-- The order `|V|` (§6.1, p. 95). -/
def order (H : DirHypergraph V ι) : ℕ := H.verts.card

/-- The size `|I|`, counting hyperarc indices (§6.1, p. 95). -/
def size (_H : DirHypergraph V ι) : ℕ := Fintype.card ι

/-- The vertex set of the hyperarc `i`: `eᵢ = eᵢ⁺ ∪ eᵢ⁻` (§6.1, p. 96). -/
def hyperarc (H : DirHypergraph V ι) (i : ι) : Finset V :=
  H.tail i ∪ H.head i

/-- The underlying hypergraph `(V; E)` of `H` (§6.1, p. 96). -/
def underlying (H : DirHypergraph V ι) : MultiHypergraph V ι where
  verts := H.verts
  edge := H.hyperarc
  edge_subset_verts := fun i =>
    Finset.union_subset (H.tail_subset_verts i) (H.head_subset_verts i)

/-- The union of all tails `V(E⁺)` (§6.1, p. 96). -/
def tailUnion (H : DirHypergraph V ι) : Finset V :=
  Finset.univ.biUnion H.tail

/-- The union of all heads `V(E⁻)` (§6.1, p. 96). -/
def headUnion (H : DirHypergraph V ι) : Finset V :=
  Finset.univ.biUnion H.head

/-- The union of all hyperarc vertex sets (§6.1, p. 96). -/
def edgeUnion (H : DirHypergraph V ι) : Finset V :=
  Finset.univ.biUnion H.hyperarc

/-- A vertex is isolated when it lies in no tail and no head (§6.1, p. 96). -/
def IsIsolatedVertex (H : DirHypergraph V ι) (x : V) : Prop :=
  x ∈ H.verts ∧ x ∉ H.edgeUnion

/-- Every vertex lies in some hyperarc (§6.1, p. 96). -/
def IsWithoutIsolatedVertex (H : DirHypergraph V ι) : Prop :=
  H.edgeUnion = H.verts

/-- The grey-box standing assumption of §6.1 (p. 96): every tail and every
head is nonempty. Kept as a predicate (Proposition 6.3's construction and
the §6.3 contraction create empty limbs, so it cannot be a field). -/
def HasNonemptyLimbs (H : DirHypergraph V ι) : Prop :=
  (∀ i, (H.tail i).Nonempty) ∧ ∀ i, (H.head i).Nonempty

/-- The grey-box standing assumption of §6.1 (p. 96): tail and head of each
hyperarc are disjoint. Kept as a predicate for the same reason as
`HasNonemptyLimbs`. -/
def HasDisjointLimbs (H : DirHypergraph V ι) : Prop :=
  ∀ i, Disjoint (H.tail i) (H.head i)

/-- Bretto's standing assumptions for Chapter 6 (§6.1, p. 96): nonempty
limbs, disjoint within each hyperarc (`docs/GAPS.md` §23). -/
def SatisfiesStandingAssumptions (H : DirHypergraph V ι) : Prop :=
  H.HasNonemptyLimbs ∧ H.HasDisjointLimbs

/-- A simple dirhypergraph (§6.1, p. 96): (i) the underlying hyperarc sets
form an antichain over indices; (ii) distinct hyperarcs do not share both a
tail-vertex pattern and a head-vertex pattern — if `e⁺ ∩ a⁺ ≠ ∅` then
`e⁻ ∩ a⁻ = ∅`, and if `e⁺ ∩ a⁻ ≠ ∅` then `e⁻ ∩ a⁺ = ∅` (the third printed
bullet is the contrapositive re-statement of the second over all pairs).
As printed the quantification allows `e = a`, under which no dirhypergraph
with both limbs nonempty is simple; the distinct-index reading is the
convention recorded in `docs/GAPS.md` §23. -/
@[bretto "B6.1-def-simple" (page := 96) (status := defined) (fidelity := convention)
  (note := "distinct-index reading; e=a case unsatisfiable as printed, GAPS 23")]
def IsSimple (H : DirHypergraph V ι) : Prop :=
  (∀ i j, H.hyperarc i ⊆ H.hyperarc j → i = j) ∧
  ∀ i j, i ≠ j →
    ((H.tail i ∩ H.tail j).Nonempty → Disjoint (H.head i) (H.head j)) ∧
    ((H.tail i ∩ H.head j).Nonempty → Disjoint (H.head i) (H.tail j)) ∧
    ((H.head i ∩ H.head j).Nonempty → Disjoint (H.tail i) (H.tail j)) ∧
    ((H.head i ∩ H.tail j).Nonempty → Disjoint (H.tail i) (H.head j))

section Degrees

/-- The tail star `H⁺(x)` (§6.1, p. 96): indices whose tail contains `x`.
Bretto's positive star `H→⁺(x)` (p. 97) is the same index set. -/
def tailStar (H : DirHypergraph V ι) (x : V) : Finset ι :=
  Finset.univ.filter fun i => x ∈ H.tail i

/-- The head star `H⁻(x)` (§6.1, p. 96): indices whose head contains `x`.
Bretto's negative star `H→⁻(x)` (p. 97) is the same index set. -/
def headStar (H : DirHypergraph V ι) (x : V) : Finset ι :=
  Finset.univ.filter fun i => x ∈ H.head i

/-- The star `H→(x)` (§6.1, p. 97): hyperarcs whose vertex set contains `x`. -/
def star (H : DirHypergraph V ι) (x : V) : Finset ι :=
  Finset.univ.filter fun i => x ∈ H.hyperarc i

/-- The star is the union of the tail and head stars (§6.1, p. 97). -/
theorem star_eq (H : DirHypergraph V ι) (x : V) :
    H.star x = H.tailStar x ∪ H.headStar x := by
  ext i
  simp [star, tailStar, headStar, hyperarc]

/-- The limb star `H(x)` (§6.1, p. 97): tail limbs and head limbs containing
`x`, tagged by side so a hyperarc contributing both limbs counts twice. -/
def limbStar (H : DirHypergraph V ι) (x : V) : Finset (ι ⊕ ι) :=
  (H.tailStar x).image Sum.inl ∪ (H.headStar x).image Sum.inr

/-- The positive degree `d⁺(x)` (§6.1, p. 97): the cardinality of the
positive (tail) star. -/
def posDeg (H : DirHypergraph V ι) (x : V) : ℕ := (H.tailStar x).card

/-- The negative degree `d⁻(x)` (§6.1, p. 97): the cardinality of the
negative (head) star. -/
def negDeg (H : DirHypergraph V ι) (x : V) : ℕ := (H.headStar x).card

/-- The degree `d(x) = d⁺(x) + d⁻(x)` (§6.1, p. 97). Unlike §1.1 there is
no loop exception: an index with `x` in both limbs contributes 2, one per
limb (the standing disjointness assumption excludes this anyway). -/
def degree (H : DirHypergraph V ι) (x : V) : ℕ :=
  H.posDeg x + H.negDeg x

/-- The limb degrees `d(e⁺) = |e⁺|` and `d(e⁻) = |e⁻|` (§6.2, p. 98). -/
def limbCard (H : DirHypergraph V ι) (i : ι) : ℕ × ℕ :=
  ((H.tail i).card, (H.head i).card)

/-- The hyperarc degree `d(e) = |e⁺| + |e⁻|` (§6.2, p. 98); it equals
`|eᵢ|` when tail and head are disjoint. -/
def hyperarcDegree (H : DirHypergraph V ι) (i : ι) : ℕ :=
  (H.tail i).card + (H.head i).card

omit [DecidableEq ι] in
/-- `d(e) = |eᵢ|` under the disjoint-limbs standing assumption (§6.2, p. 98). -/
theorem hyperarcDegree_eq_card {H : DirHypergraph V ι}
    (hdisj : H.HasDisjointLimbs) (i : ι) :
    H.hyperarcDegree i = (H.hyperarc i).card := by
  rw [hyperarcDegree, hyperarc, Finset.card_union_of_disjoint (hdisj i)]

end Degrees

/-- `H` is `2k`-uniform (§6.1, p. 97): every tail and every head has
cardinality `k`. (Bretto requires `k ≥ 1` for the existence form; the
predicate here does not impose it.) -/
def IsTwoKUniform (H : DirHypergraph V ι) (k : ℕ) : Prop :=
  ∀ i, (H.tail i).card = k ∧ (H.head i).card = k

/-- A linear dirhypergraph (§6.2, p. 100): distinct hyperarcs share at most
one vertex, counting both limbs. -/
def IsLinear (H : DirHypergraph V ι) : Prop :=
  ∀ i j, i ≠ j → ((H.hyperarc i) ∩ (H.hyperarc j)).card ≤ 1

/-- A digraph (§6.2, p. 100): every hyperarc has singleton tail and head;
such hyperarcs are arcs. -/
def IsDigraph (H : DirHypergraph V ι) : Prop :=
  ∀ i, (H.tail i).card = 1 ∧ (H.head i).card = 1

/-- A digraph without symmetric arcs (§6.2, p. 100 convention): no two
distinct arcs are reverses of each other. -/
def HasNoSymmetricArc (H : DirHypergraph V ι) : Prop :=
  ∀ i j, i ≠ j → ¬ (H.tail i = H.head j ∧ H.head i = H.tail j)

/-- A pending vertex (§6.2, p. 100): a vertex of degree `1`. -/
def IsPendingVertex (H : DirHypergraph V ι) (x : V) : Prop :=
  H.degree x = 1

/-! ## Directed walks and paths (§6.1, p. 97) -/

/-- Directed walks of length `n` from `x` to `y`: sequences of hyperarcs
`e₁, …, eₙ` with `x ∈ e₁⁺`, each internal vertex in `e_{i-1}⁻ ∩ eᵢ⁺`, and
`y ∈ eₙ⁻` (§6.1, p. 97). The length-`0` walk (`x = y`) is the reflexivity
case, as with `WalkIn` (`docs/GAPS.md` §23). -/
inductive DirWalkIn (H : DirHypergraph V ι) : ℕ → V → V → Prop
  | zero (x : V) : DirWalkIn H 0 x x
  | succ {x y z : V} {n : ℕ}
      (hxy : ∃ i, x ∈ H.tail i ∧ y ∈ H.head i) (h : DirWalkIn H n y z) :
      DirWalkIn H (n + 1) x z

omit [DecidableEq V] [DecidableEq ι] in
/-- Concatenation of directed walks. -/
theorem DirWalkIn.append {H : DirHypergraph V ι} {x y z : V} {n m : ℕ}
    (h1 : H.DirWalkIn n x y) (h2 : H.DirWalkIn m y z) :
    H.DirWalkIn (n + m) x z := by
  induction h1 with
  | zero => simpa using h2
  | succ hxy _ ih =>
      have hsucc : ∀ a b : ℕ, a + 1 + b = (a + b) + 1 := fun a b => by omega
      rw [hsucc]
      exact DirWalkIn.succ hxy (ih h2)

/-- A directed path (hyperpath) in Bretto's sense (§6.1, p. 97): the
alternating vertex/hyperarc sequence `(x = v₁, e₁, v₂, …, eₜ, v_{t+1} = y)`
with `x ∈ e₁⁺`, `y ∈ eₜ⁻`, and `vᵢ ∈ e_{i-1}⁻ ∩ eᵢ⁺` internally. Unlike
`PathData` (§1.2), no distinctness is built in; the book's adjectives are
separate predicates below. The degenerate length-`0` case is allowed for
reflexivity (`docs/GAPS.md` §23). -/
structure DirPathData (H : DirHypergraph V ι) (x y : V) (len : ℕ) where
  vertex : Fin (len + 1) → V
  arcAt : Fin len → ι
  vertex_zero : vertex 0 = x
  vertex_last : vertex (Fin.last len) = y
  mem_tail : ∀ k : Fin len, vertex k.castSucc ∈ H.tail (arcAt k)
  mem_head : ∀ k : Fin len, vertex k.succ ∈ H.head (arcAt k)

/-- A directed path of length `n` from `x` to `y` (§6.1, p. 97). -/
def HasDirectedPathOfLength (H : DirHypergraph V ι) (x y : V) (n : ℕ) : Prop :=
  Nonempty (H.DirPathData x y n)

/-- A directed path is simple when all hyperarcs are distinct (§6.1, p. 97). -/
def DirPathData.IsSimplePath {H : DirHypergraph V ι} {x y : V} {len : ℕ}
    (pd : H.DirPathData x y len) : Prop :=
  Function.Injective pd.arcAt

/-- A directed path is semi-elementary when all vertices are distinct
(§6.1, p. 97). For a hypercycle (`x = y`, positive length) this is
impossible, as printed. -/
def DirPathData.IsSemiElementary {H : DirHypergraph V ι} {x y : V} {len : ℕ}
    (pd : H.DirPathData x y len) : Prop :=
  Function.Injective pd.vertex

/-- A directed path is elementary (§6.1, p. 97): verbatim, for `1 ≤ i ≤ t`,
`vᵢ ∉ ⋃_{l<i} e_l⁺`, and for `2 ≤ i ≤ t`, `vᵢ ∉ ⋃_{l<i-1} e_l⁻`. The final
vertex `v_{t+1}` is unconstrained, as printed (`docs/GAPS.md` §23). -/
def DirPathData.IsElementary {H : DirHypergraph V ι} {x y : V} {len : ℕ}
    (pd : H.DirPathData x y len) : Prop :=
  (∀ k : Fin len, pd.vertex k.castSucc ∉
    (Finset.univ.filter (· < k)).biUnion fun l => H.tail (pd.arcAt l)) ∧
  ∀ k : Fin len, 1 ≤ k.val → pd.vertex k.castSucc ∉
    (Finset.univ.filter (fun l : Fin len => l.val + 1 < k.val)).biUnion
      fun l => H.head (pd.arcAt l)

/-- An elementary hypercycle (hypercircuit): a simple, elementary directed
path with `x = y` (§6.1, p. 97). -/
def DirPathData.IsElementaryHypercycle {H : DirHypergraph V ι} {x : V} {len : ℕ}
    (pd : H.DirPathData x x len) : Prop :=
  pd.IsSimplePath ∧ pd.IsElementary

/-- `H` has a hypercycle: a positive-length directed walk from a vertex to
itself (§6.1, p. 97; x = y case). -/
def HasHypercycle (H : DirHypergraph V ι) : Prop :=
  ∃ x n, 1 ≤ n ∧ H.DirWalkIn n x x

/-- `H` is without hypercycle (§6.3, Prop. 6.5). -/
def HasNoHypercycle (H : DirHypergraph V ι) : Prop :=
  ¬ H.HasHypercycle

/-! ## Connectivity and symmetry (§6.1, p. 98) -/

/-- `H` is connected when its underlying hypergraph is (§6.1, p. 98). -/
def IsConnected (H : DirHypergraph V ι) : Prop :=
  H.underlying.IsConnected

/-- `H` is strongly connected when every pair of vertices is joined by a
directed hyperpath of positive length (§6.1, p. 98). Positive length is
the book's hyperpath convention (`t ≥ 1` hyperarcs), and is what Lemma
6.1 needs (`docs/GAPS.md` §23). -/
def IsStronglyConnected (H : DirHypergraph V ι) : Prop :=
  ∀ x ∈ H.verts, ∀ y ∈ H.verts, ∃ n, 1 ≤ n ∧ H.DirWalkIn n x y

/-- `H` is symmetric when every hyperarc has its reverse present (§6.1,
p. 98). Bretto notes a symmetric dirhypergraph is not simple: the reverse
pair has equal underlying vertex sets at distinct indices, violating the
antichain bullet. -/
def IsSymmetric (H : DirHypergraph V ι) : Prop :=
  ∀ i, ∃ j, H.tail j = H.head i ∧ H.head j = H.tail i

/-! ## Induced, sub-, and partial dirhypergraphs (§6.1, p. 96) -/

section Substructures

/-- Indices retained by the induced subdirhypergraph on `W`: both limb
traces nonempty (§6.1, p. 96: induced subdirhypergraph "where empty tail
and empty head are not allowed"). -/
def inducedDirIndices (H : DirHypergraph V ι) (W : Finset V) : Finset ι :=
  Finset.univ.filter fun i =>
    (H.tail i ∩ W).Nonempty ∧ (H.head i ∩ W).Nonempty

/-- The induced subdirhypergraph `H(W)` (§6.1, p. 96), defined as in the
undirected case (§1.1) with both limb traces retained. -/
def inducedDir (H : DirHypergraph V ι) (W : Finset V)
    (_hW : W ⊆ H.verts) : DirHypergraph V ↥(H.inducedDirIndices W) where
  verts := W
  tail := fun i => H.tail i.val ∩ W
  head := fun i => H.head i.val ∩ W
  tail_subset_verts := fun _i => Finset.inter_subset_right
  head_subset_verts := fun _i => Finset.inter_subset_right

/-- Indices of hyperarcs wholly contained in `W`, for subdirhypergraphs. -/
def subDirIndices (H : DirHypergraph V ι) (W : Finset V) : Finset ι :=
  Finset.univ.filter fun i => H.hyperarc i ⊆ W

/-- The subdirhypergraph on `W` (§6.1, p. 96), as in the undirected case:
hyperarcs wholly contained in `W`, unchanged. -/
def subDir (H : DirHypergraph V ι) (W : Finset V)
    (_hW : W ⊆ H.verts) : DirHypergraph V ↥(H.subDirIndices W) where
  verts := W
  tail := fun i => H.tail i.val
  head := fun i => H.head i.val
  tail_subset_verts := by
    intro i
    have hsub : H.hyperarc i.val ⊆ W := (Finset.mem_filter.mp i.property).2
    exact Finset.subset_union_left.trans hsub
  head_subset_verts := by
    intro i x hx
    have hsub := (Finset.mem_filter.mp i.property).2
    exact hsub (Finset.mem_union_right _ hx)

end Substructures

/-- The partial dirhypergraph generated by `J` (§6.1, p. 96), as in the
undirected case: retain the indices in `J` and take their hyperarc union
as the vertex set. -/
def partialDir (H : DirHypergraph V ι) (J : Finset ι) :
    DirHypergraph V ↥J where
  verts := J.biUnion H.hyperarc
  tail := fun i => H.tail i.val
  head := fun i => H.head i.val
  tail_subset_verts := by
    intro i x hx
    exact Finset.mem_biUnion.mpr
      ⟨i.val, i.property, Finset.mem_union_left _ hx⟩
  head_subset_verts := by
    intro i x hx
    exact Finset.mem_biUnion.mpr
      ⟨i.val, i.property, Finset.mem_union_right _ hx⟩

/-! ## Derived constructions (§6.2) -/

/-- The line digraph `L(H)` (§6.2, p. 98): vertices are the hyperarc
indices, with an arc `(i, j)` iff `eᵢ⁻ ∩ eⱼ⁺ ≠ ∅`. Arc indices are pairs,
retained as a subtype (cf. `lineGraph`). -/
def lineDigraph (H : DirHypergraph V ι) :
    DirHypergraph ι
      ↥(Finset.univ.filter fun p : ι × ι =>
        (H.head p.1 ∩ H.tail p.2).Nonempty) where
  verts := Finset.univ
  tail := fun p => {p.1.1}
  head := fun p => {p.1.2}
  tail_subset_verts := fun _p => Finset.subset_univ _
  head_subset_verts := fun _p => Finset.subset_univ _

/-- The incidence digraph `Γ(H)` (§6.2, p. 98): vertices `V ⊕ ι`, with arcs
`x → i` for `x ∈ eᵢ⁺` and `i → y` for `y ∈ eᵢ⁻`. Arc indices are the two
incidence families (cf. `incidenceGraph`). -/
def incidenceDigraph (H : DirHypergraph V ι) :
    DirHypergraph (V ⊕ ι)
      ((Σ i : ι, ↥(H.tail i)) ⊕ (Σ i : ι, ↥(H.head i))) where
  verts := (H.verts.image Sum.inl) ∪ (Finset.univ.image Sum.inr)
  tail := Sum.elim (fun q => {Sum.inl q.2.val}) (fun q => {Sum.inr q.1})
  head := Sum.elim (fun q => {Sum.inr q.1}) (fun q => {Sum.inl q.2.val})
  tail_subset_verts := by
    intro q v hv
    cases q with
    | inl q =>
        simp only [Sum.elim_inl, Finset.mem_singleton] at hv
        rw [hv]
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨q.2.val, H.tail_subset_verts q.1 q.2.property, rfl⟩)
    | inr q =>
        simp only [Sum.elim_inr, Finset.mem_singleton] at hv
        rw [hv]
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨q.1, Finset.mem_univ q.1, rfl⟩)
  head_subset_verts := by
    intro q v hv
    cases q with
    | inl q =>
        simp only [Sum.elim_inl, Finset.mem_singleton] at hv
        rw [hv]
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨q.1, Finset.mem_univ q.1, rfl⟩)
    | inr q =>
        simp only [Sum.elim_inr, Finset.mem_singleton] at hv
        rw [hv]
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨q.2.val, H.head_subset_verts q.1 q.2.property, rfl⟩)

/-- The dual dirhypergraph `H*` (§6.2, p. 98): vertices are the hyperarc
indices of `H`, hyperarcs indexed by `↥H.verts`, the hyperarc at `x` having
tail the positive star and head the negative star. Defined for all `H`;
Bretto states it without isolated vertex (`docs/GAPS.md` §23). -/
def dualDir (H : DirHypergraph V ι) : DirHypergraph ι ↥H.verts where
  verts := Finset.univ
  tail := fun x => Finset.univ.filter fun i => x.val ∈ H.tail i
  head := fun x => Finset.univ.filter fun i => x.val ∈ H.head i
  tail_subset_verts := fun _x => Finset.subset_univ _
  head_subset_verts := fun _x => Finset.subset_univ _

/-- The reversed dirhypergraph: tails and heads exchanged. Used in the
corrected Proposition 6.2 (E8). -/
def reverseDir (H : DirHypergraph V ι) : DirHypergraph V ι where
  verts := H.verts
  tail := H.head
  head := H.tail
  tail_subset_verts := H.head_subset_verts
  head_subset_verts := H.tail_subset_verts

/-- The 2-section `[H]₂` (§6.2, p. 98): the digraph on `V` with arc
`(x, y)` iff some hyperarc has `x` in its tail and `y` in its head. Arc
indices are the pairs, retained as a subtype. -/
def twoSection (H : DirHypergraph V ι) :
    DirHypergraph V
      ↥((H.verts ×ˢ H.verts).filter fun p : V × V =>
        ∃ i, p.1 ∈ H.tail i ∧ p.2 ∈ H.head i) where
  verts := H.verts
  tail := fun p => {p.1.1}
  head := fun p => {p.1.2}
  tail_subset_verts := by
    intro p
    exact Finset.singleton_subset_iff.mpr
      (Finset.mem_product.mp (Finset.mem_filter.mp p.property).1).1
  head_subset_verts := by
    intro p
    exact Finset.singleton_subset_iff.mpr
      (Finset.mem_product.mp (Finset.mem_filter.mp p.property).1).2

/-! ## Proposition 6.1: degree sums (§6.2, p. 99) -/

section DegreeSums

omit [DecidableEq ι] in
/-- Double counting for tails: `∑_{x∈V} d⁺(x) = ∑_{e∈E} |e⁺|` (§6.2,
Prop. 6.1(ii), p. 99), by the incidence count of `sum_star_card_eq_sum_edge_card`. -/
theorem sum_posDeg_eq_sum_tailCard (H : DirHypergraph V ι) :
    (∑ x ∈ H.verts, H.posDeg x) = ∑ i, (H.tail i).card := by
  have h1 : ∀ x : V, (H.tailStar x).card =
      ∑ i, if x ∈ H.tail i then 1 else 0 := fun x => Finset.card_filter _ _
  simp_rw [posDeg, h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · intro hx
    exact hx.2
  · intro hx
    exact ⟨H.tail_subset_verts i hx, hx⟩

omit [DecidableEq ι] in
/-- Double counting for heads: `∑_{x∈V} d⁻(x) = ∑_{e∈E} |e⁻|` (§6.2,
Prop. 6.1(iii), p. 99). -/
theorem sum_negDeg_eq_sum_headCard (H : DirHypergraph V ι) :
    (∑ x ∈ H.verts, H.negDeg x) = ∑ i, (H.head i).card := by
  have h1 : ∀ x : V, (H.headStar x).card =
      ∑ i, if x ∈ H.head i then 1 else 0 := fun x => Finset.card_filter _ _
  simp_rw [negDeg, h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · intro hx
    exact hx.2
  · intro hx
    exact ⟨H.head_subset_verts i hx, hx⟩

omit [DecidableEq ι] in
/-- Proposition 6.1 (§6.2, p. 99): for a `2k`-uniform dirhypergraph with
`|E| = m`, `∑ d(x) = ∑ d(e) = 2km`, `∑ d⁺(x) = ∑ d(e⁺) = km`, and
`∑ d⁻(x) = ∑ d(e⁻) = km` (last equalities are the two counting lemmas). -/
@[bretto "B6.1-prop" (page := 99) (status := proved) (fidelity := faithful)]
theorem twoKUniform_degree_sums {H : DirHypergraph V ι} {k : ℕ}
    (hk : H.IsTwoKUniform k) :
    (∑ x ∈ H.verts, H.degree x) = 2 * k * H.size ∧
    (∑ x ∈ H.verts, H.posDeg x) = k * H.size ∧
    (∑ x ∈ H.verts, H.negDeg x) = k * H.size := by
  have htail : (∑ i, (H.tail i).card) = k * H.size := by
    rw [Finset.sum_congr rfl (fun i _ => (hk i).1)]
    simp [size, Finset.sum_const, Finset.card_univ, mul_comm]
  have hhead : (∑ i, (H.head i).card) = k * H.size := by
    rw [Finset.sum_congr rfl (fun i _ => (hk i).2)]
    simp [size, Finset.sum_const, Finset.card_univ, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · have hdeg : ∀ x ∈ H.verts, H.degree x = H.posDeg x + H.negDeg x :=
      fun x _ => rfl
    rw [Finset.sum_congr rfl hdeg, Finset.sum_add_distrib,
      H.sum_posDeg_eq_sum_tailCard, H.sum_negDeg_eq_sum_headCard, htail, hhead]
    ring
  · rw [H.sum_posDeg_eq_sum_tailCard, htail]
  · rw [H.sum_negDeg_eq_sum_headCard, hhead]

end DegreeSums

/-! ## Walk translation to the line digraph (infrastructure for Lemma 6.1,
Proposition 6.5) -/

omit [DecidableEq ι] in
/-- A positive directed walk in `H` projects to a directed walk in `L(H)`
from its first hyperarc to its last (§6.2). -/
theorem DirWalkIn.toLineDigraph {H : DirHypergraph V ι}
    {n : ℕ} {x y : V} (h : H.DirWalkIn (n + 1) x y) :
    ∃ i j, x ∈ H.tail i ∧ y ∈ H.head j ∧
      (H.lineDigraph).DirWalkIn n i j := by
  have key : ∀ (n : ℕ) (x y : V), H.DirWalkIn (n + 1) x y →
      ∃ i j, x ∈ H.tail i ∧ y ∈ H.head j ∧
        (H.lineDigraph).DirWalkIn n i j := by
    intro n
    induction n with
    | zero =>
        intro x y h
        cases h with
        | succ hxy h0 =>
            cases h0 with
            | zero =>
                obtain ⟨k, hx, hy⟩ := hxy
                exact ⟨k, k, hx, hy, DirWalkIn.zero k⟩
    | succ n ih =>
        intro x y h
        cases h with
        | succ hxy hrest =>
            obtain ⟨k, hx, hy⟩ := hxy
            obtain ⟨i, j, hi, hj, hwalk⟩ := ih _ _ hrest
            refine ⟨k, j, hx, hj, DirWalkIn.succ ⟨⟨(k, i), ?_⟩, ?_, ?_⟩ hwalk⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨_, Finset.mem_inter.mpr ⟨hy, hi⟩⟩⟩
            · exact Finset.mem_singleton_self _
            · exact Finset.mem_singleton_self _
  exact key n x y h

omit [DecidableEq ι] in
/-- A directed walk in `L(H)` lifts to a directed walk in `H`, from any
vertex of the first tail to a vertex of the last head, provided heads are
nonempty (for the length-`0` base case). -/
theorem DirWalkIn.ofLineDigraph
    {H : DirHypergraph V ι} (hne : ∀ i, (H.head i).Nonempty)
    {n : ℕ} {i j : ι} (h : (H.lineDigraph).DirWalkIn n i j) :
    ∀ x ∈ H.tail i, ∃ y ∈ H.head j, H.DirWalkIn (n + 1) x y := by
  induction h with
  | zero =>
      rename_i v
      intro x hx
      obtain ⟨y, hy⟩ := hne v
      exact ⟨y, hy, DirWalkIn.succ ⟨v, hx, hy⟩ (DirWalkIn.zero y)⟩
  | succ harc _ ih =>
      intro x hx
      obtain ⟨a, ha1, ha2⟩ := harc
      have ha_mem : (H.head a.1.1 ∩ H.tail a.1.2).Nonempty :=
        (Finset.mem_filter.mp a.property).2
      obtain ⟨w, hw⟩ := ha_mem
      obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
      have e1 := Finset.mem_singleton.mp ha1
      have e2 := Finset.mem_singleton.mp ha2
      subst e1; subst e2
      obtain ⟨y, hy, hwalk⟩ := ih w hw2
      exact ⟨y, hy, DirWalkIn.succ ⟨a.1.1, hx, hw1⟩ hwalk⟩

/-! ## Isomorphism (§6.4.1, p. 107) -/

/-- An isomorphism of dirhypergraphs (§6.4.1, pp. 107–108): bijections on
vertices and hyperarc indices intertwining tails and heads. The book's
`g` is induced by `π`; here `edgeEquiv` is `π`. -/
@[bretto "B6.4.1-iso" (page := 107) (status := defined) (fidelity := faithful)]
structure DirIso {V' : Type*} [DecidableEq V'] {ι' : Type*} [Fintype ι']
    (H : DirHypergraph V ι) (H' : DirHypergraph V' ι') where
  vertEquiv : V ≃ V'
  edgeEquiv : ι ≃ ι'
  image_tail : ∀ i, H'.tail (edgeEquiv i) = (H.tail i).image vertEquiv
  image_head : ∀ i, H'.head (edgeEquiv i) = (H.head i).image vertEquiv

/-- `H ≅ H'` (§6.4.1, p. 107). -/
def IsomorphicDir {V' : Type*} [DecidableEq V'] {ι' : Type*} [Fintype ι']
    (H : DirHypergraph V ι) (H' : DirHypergraph V' ι') : Prop :=
  Nonempty (DirIso H H')

/-- The identity isomorphism. -/
def DirIso.refl (H : DirHypergraph V ι) : DirIso H H where
  vertEquiv := Equiv.refl _
  edgeEquiv := Equiv.refl _
  image_tail := fun _i => by simp
  image_head := fun _i => by simp

/-- Isomorphisms are symmetric. -/
def DirIso.symm {V' : Type*} [DecidableEq V'] {ι' : Type*} [Fintype ι']
    {H : DirHypergraph V ι} {H' : DirHypergraph V' ι'}
    (e : DirIso H H') : DirIso H' H where
  vertEquiv := e.vertEquiv.symm
  edgeEquiv := e.edgeEquiv.symm
  image_tail := by
    intro j
    have h := e.image_tail (e.edgeEquiv.symm j)
    rw [Equiv.apply_symm_apply] at h
    rw [h, Finset.image_image]
    have hcomp : (⇑e.vertEquiv.symm ∘ ⇑e.vertEquiv) = id :=
      funext fun x => Equiv.symm_apply_apply _ _
    rw [hcomp, Finset.image_id]
  image_head := by
    intro j
    have h := e.image_head (e.edgeEquiv.symm j)
    rw [Equiv.apply_symm_apply] at h
    rw [h, Finset.image_image]
    have hcomp : (⇑e.vertEquiv.symm ∘ ⇑e.vertEquiv) = id :=
      funext fun x => Equiv.symm_apply_apply _ _
    rw [hcomp, Finset.image_id]

/-- Isomorphisms compose. -/
def DirIso.trans {V' : Type*} [DecidableEq V'] {ι' : Type*} [Fintype ι']
    {V'' : Type*} [DecidableEq V''] {ι'' : Type*} [Fintype ι'']
    {H : DirHypergraph V ι} {H' : DirHypergraph V' ι'}
    {H'' : DirHypergraph V'' ι''}
    (e₁ : DirIso H H') (e₂ : DirIso H' H'') : DirIso H H'' where
  vertEquiv := e₁.vertEquiv.trans e₂.vertEquiv
  edgeEquiv := e₁.edgeEquiv.trans e₂.edgeEquiv
  image_tail := by
    intro i
    simp only [Equiv.trans_apply, Equiv.coe_trans]
    rw [e₂.image_tail, e₁.image_tail, Finset.image_image]
  image_head := by
    intro i
    simp only [Equiv.trans_apply, Equiv.coe_trans]
    rw [e₂.image_head, e₁.image_head, Finset.image_image]

/-! ## Proposition 6.2, corrected (§6.2, pp. 99–100) -/

/-- Proposition 6.2, corrected form (§6.2, pp. 99–100): `L(H) ≅ [H*]₂`
with the dual reversed — i.e. `L(H) ≅ [(H*)^rev]₂`. As printed (with `H*`
as defined on p. 98) the proposition is false: the printed proof swaps
the positive and negative stars (`docs/ERRATA.md` E8). -/
@[bretto "B6.2-prop" (page := 99) (status := proved) (fidelity := corrected)
  (note := "printed form false; dual must be reversed, ERRATA E8")]
theorem lineDigraph_isomorphic_twoSection_dualDir_reverse (H : DirHypergraph V ι) :
    IsomorphicDir H.lineDigraph (H.dualDir.reverseDir.twoSection) := by
  classical
  have key : ∀ p : ι × ι,
      (H.head p.1 ∩ H.tail p.2).Nonempty ↔
      p ∈ ((H.dualDir.reverseDir.verts ×ˢ H.dualDir.reverseDir.verts).filter
        fun q : ι × ι => ∃ x : ↥H.verts,
          q.1 ∈ H.dualDir.reverseDir.tail x ∧
            q.2 ∈ H.dualDir.reverseDir.head x) := by
    intro p
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      refine Finset.mem_filter.mpr ⟨?_, ⟨⟨x, H.head_subset_verts p.1 hx1⟩, ?_, ?_⟩⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩
    · intro hp
      obtain ⟨-, x, h1, h2⟩ := Finset.mem_filter.mp hp
      refine ⟨x.val, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact (Finset.mem_filter.mp h1).2
      · exact (Finset.mem_filter.mp h2).2
  show Nonempty (DirIso (H.lineDigraph) (H.dualDir.reverseDir.twoSection))
  refine ⟨{
    vertEquiv := Equiv.refl _
    edgeEquiv := {
      toFun := fun p => ⟨p.1, (key p.1).mp (Finset.mem_filter.mp p.property).2⟩
      invFun := fun p => ⟨p.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (key p.1).mpr p.property⟩⟩
      left_inv := fun p => Subtype.ext rfl
      right_inv := fun p => Subtype.ext rfl }
    image_tail := ?_
    image_head := ?_ }⟩
  · intro p
    simp [lineDigraph, twoSection, Equiv.coe_fn_mk]
  · intro p
    simp [lineDigraph, twoSection, Equiv.coe_fn_mk]

/-! ## Hypersources and hypersinks (§6.3, p. 105) -/

/-- A hypersource (§6.3, p. 105): a hyperarc whose tail vertices have
negative degree `0` and which absorbs every hyperarc meeting its tail. -/
def IsHypersource (H : DirHypergraph V ι) (i : ι) : Prop :=
  (∀ x ∈ H.tail i, H.negDeg x = 0) ∧
    ∀ j, (H.tail j ∩ H.tail i).Nonempty → H.tail j = H.tail i

/-- A hypersink (§6.3, p. 105): a hyperarc whose head vertices have
positive degree `0` and which absorbs every hyperarc meeting its head. -/
def IsHypersink (H : DirHypergraph V ι) (i : ι) : Prop :=
  (∀ x ∈ H.head i, H.posDeg x = 0) ∧
    ∀ j, (H.head j ∩ H.head i).Nonempty → H.head j = H.head i

/-! ## Contractions (§6.3, pp. 102–103) -/

/-- Contraction of two hyperarcs `H/(e, e')` (§6.3, pp. 102–103), by our
convention (`docs/GAPS.md` §23): the hyperarc `i` is replaced by the union
limbs of `i` and `j`, and `j` becomes empty-limbed. The book defines this
only through the contraction of the corresponding arc in `[H*]₂` and warns
the result may have intersecting limbs. -/
def contractPair (H : DirHypergraph V ι)
    (i j : ι) : DirHypergraph V ι where
  verts := H.verts
  tail := fun k => if k = j then ∅ else if k = i then H.tail i ∪ H.tail j
    else H.tail k
  head := fun k => if k = j then ∅ else if k = i then H.head i ∪ H.head j
    else H.head k
  tail_subset_verts := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      simp
    · by_cases hki : k = i
      · subst hki
        rw [ite_eq_right hkj, ite_eq_left rfl]
        exact Finset.union_subset (H.tail_subset_verts k) (H.tail_subset_verts j)
      · rw [ite_eq_right hkj, ite_eq_right hki]
        exact H.tail_subset_verts k
  head_subset_verts := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      simp
    · by_cases hki : k = i
      · subst hki
        rw [ite_eq_right hkj, ite_eq_left rfl]
        exact Finset.union_subset (H.head_subset_verts k) (H.head_subset_verts j)
      · rw [ite_eq_right hkj, ite_eq_right hki]
        exact H.head_subset_verts k

/-- Contraction of an arc `Γ/a` of a digraph (§6.3, p. 102): the arc `a`
is removed and its head vertex `y` is identified with its tail vertex
`x` (all incidences `y ↦ x`). Vertices live on the same type; `y` leaves
the vertex finset. -/
def contractArc (Γ : DirHypergraph V ι) (a : ι) {x y : V}
    (hx : x ∈ Γ.verts) (hy : y ∈ Γ.verts) (hxy : x ≠ y) :
    DirHypergraph V ι where
  verts := Γ.verts \ {y}
  tail := fun k => if k = a then ∅ else
    (Γ.tail k).image (fun v => if v = y then x else v)
  head := fun k => if k = a then ∅ else
    (Γ.head k).image (fun v => if v = y then x else v)
  tail_subset_verts := by
    intro k v hv
    by_cases hk : k = a
    · simp [hk] at hv
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (by simpa [hk] using hv)
      by_cases hwy : w = y
      · subst hwy
        simp only [ite_true]
        exact Finset.mem_sdiff.mpr ⟨hx, by simp [hxy]⟩
      · simp only [ite_eq_right hwy]
        exact Finset.mem_sdiff.mpr
          ⟨Γ.tail_subset_verts k hw, by simpa using hwy⟩
  head_subset_verts := by
    intro k v hv
    by_cases hk : k = a
    · simp [hk] at hv
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (by simpa [hk] using hv)
      by_cases hwy : w = y
      · subst hwy
        simp only [ite_true]
        exact Finset.mem_sdiff.mpr ⟨hx, by simp [hxy]⟩
      · simp only [ite_eq_right hwy]
        exact Finset.mem_sdiff.mpr
          ⟨Γ.head_subset_verts k hw, by simpa using hwy⟩

/-! ## Eulerian and Hamiltonian (§6.3, pp. 101–104) -/

/-- An Euler hypercycle (§6.3, p. 101): a directed cycle using each
hyperarc exactly once. `H` is Eulerian when it has one. -/
def IsEulerian (H : DirHypergraph V ι) : Prop :=
  ∃ x len, ∃ pd : H.DirPathData x x len,
    Function.Injective pd.arcAt ∧ Function.Surjective pd.arcAt

/-- Hamiltonian (§6.3, p. 102): a directed cycle of length `≥ 1` through all
vertices exactly once (vertices distinct except first = last, and covering
the vertex finset). The `1 ≤ len` guard rules out the degenerate length-0
walk on a 1-vertex arc-less digraph (which broke Lemma 6.2 on
`singleArcDir`). -/
def IsHamiltonian (Γ : DirHypergraph V ι) : Prop :=
  ∃ x len, 1 ≤ len ∧ ∃ pd : Γ.DirPathData x x len,
    (∀ a b : Fin (len + 1), pd.vertex a = pd.vertex b →
      a = b ∨ (a = 0 ∧ b = Fin.last len) ∨ (a = Fin.last len ∧ b = 0)) ∧
    ∀ y ∈ Γ.verts, ∃ k, pd.vertex k = y

/-! ## Algebraic representations (§6.4.2–6.4.3, pp. 108–109) -/

/-- An algebraic representation of `H` over a field `k` (§6.4.2, p. 108):
for each hyperarc a pair of `k`-vector spaces (bundled as `ModuleCat`
objects, same universe as `k`) with distinguished finite linearly
independent sets `basisTail`/`basisHead` of the cardinalities of the
limbs, and a `k`-linear map for each hyperarc. The book's "possibly
partial" maps (Remark 6.2) are formalised as genuine linear maps and its
indexing of the distinguished sets by limb elements is recorded only by
cardinality (`docs/GAPS.md` §23). -/
@[bretto "B6.4.2-rep" (page := 108) (status := defined) (fidelity := convention)
  (note := "partial maps read as linear maps; basis sets by cardinality")]
structure AlgebraicRepresentation {k : Type w} [Field k]
    (H : DirHypergraph V ι) (Vp Vm : ι → ModuleCat.{w} k) where
  basisTail : ∀ i, Finset (Vp i)
  basisHead : ∀ i, Finset (Vm i)
  basisTail_card : ∀ i, (basisTail i).card = (H.tail i).card
  basisHead_card : ∀ i, (basisHead i).card = (H.head i).card
  basisTail_independent : ∀ i,
    LinearIndependent k (fun x : ↥(basisTail i) => (x : Vp i))
  basisHead_independent : ∀ i,
    LinearIndependent k (fun x : ↥(basisHead i) => (x : Vm i))
  map : ∀ i, (Vp i) →ₗ[k] (Vm i)

/-- An isomorphism of algebraic representations (§6.4.3, pp. 108–109): an
index bijection `π` and bijective linear maps `αᵢ, βᵢ` carrying the
distinguished sets to each other and commuting with the representation
maps (diagram 6.1). -/
@[bretto "B6.4.3-rep-iso" (page := 108) (status := defined) (fidelity := faithful)]
structure AlgebraicRepresentationIso {k : Type w} [Field k]
    {V' : Type*} {ι' : Type*} [Fintype ι']
    {H : DirHypergraph V ι} {H' : DirHypergraph V' ι'}
    {Vp Vm : ι → ModuleCat.{w} k} {V'p V'm : ι' → ModuleCat.{w} k}
    (R : AlgebraicRepresentation H Vp Vm)
    (R' : AlgebraicRepresentation H' V'p V'm) where
  π : ι ≃ ι'
  α : ∀ i, (Vp i) ≃ₗ[k] (V'p (π i))
  β : ∀ i, (Vm i) ≃ₗ[k] (V'm (π i))
  α_maps : ∀ i y, y ∈ R'.basisTail (π i) ↔ ∃ x ∈ R.basisTail i, α i x = y
  β_maps : ∀ i y, y ∈ R'.basisHead (π i) ↔ ∃ x ∈ R.basisHead i, β i x = y
  commutes : ∀ i, (β i).toLinearMap.comp (R.map i) =
    (R'.map (π i)).comp (α i).toLinearMap


omit [DecidableEq V] [DecidableEq ι] in
/-- Commutativity of an algebraic representation isomorphism evaluated at a
vector. -/
lemma AlgebraicRepresentationIso.comm_apply {k : Type w} [Field k]
    {V' : Type*} {ι' : Type*} [Fintype ι']
    {H : DirHypergraph V ι} {H' : DirHypergraph V' ι'}
    {Vp Vm : ι → ModuleCat.{w} k} {V'p V'm : ι' → ModuleCat.{w} k}
    {R : AlgebraicRepresentation H Vp Vm}
    {R' : AlgebraicRepresentation H' V'p V'm}
    (iso : AlgebraicRepresentationIso R R') (i : ι) (x : Vp i) :
    (iso.β i) (R.map i x) = R'.map (iso.π i) ((iso.α i) x) := by
  have h := congrArg (fun f => f x) (iso.commutes i)
  simpa [LinearMap.comp_apply] using h

omit [DecidableEq V] [DecidableEq ι] in
/-- Isomorphic algebraic representations have the same injectivity of the
representation maps (a genuine invariant, contrary to the printed proof's
"without loss of generality"). -/
theorem AlgebraicRepresentationIso.map_injective_iff {k : Type w} [Field k]
    {V' : Type*} {ι' : Type*} [Fintype ι']
    {H : DirHypergraph V ι} {H' : DirHypergraph V' ι'}
    {Vp Vm : ι → ModuleCat.{w} k} {V'p V'm : ι' → ModuleCat.{w} k}
    {R : AlgebraicRepresentation H Vp Vm}
    {R' : AlgebraicRepresentation H' V'p V'm}
    (iso : AlgebraicRepresentationIso R R') (i : ι) :
    Function.Injective (R.map i) ↔ Function.Injective (R'.map (iso.π i)) := by
  constructor
  · intro hR y₁ y₂ hy
    obtain ⟨x₁, rfl⟩ := (iso.α i).surjective y₁
    obtain ⟨x₂, rfl⟩ := (iso.α i).surjective y₂
    have h := hy
    rw [← iso.comm_apply i x₁, ← iso.comm_apply i x₂] at h
    have h' := (iso.β i).injective h
    have := hR h'
    rw [this]
  · intro hR' x₁ x₂ hx
    have h : R'.map (iso.π i) ((iso.α i) x₁) =
        R'.map (iso.π i) ((iso.α i) x₂) := by
      rw [← iso.comm_apply i x₁, ← iso.comm_apply i x₂, hx]
    have h' := hR' h
    exact (iso.α i).injective h'

omit [DecidableEq V] [DecidableEq ι] in
/-- Isomorphic algebraic representations have the same surjectivity of the
representation maps. -/
theorem AlgebraicRepresentationIso.map_surjective_iff {k : Type w} [Field k]
    {V' : Type*} {ι' : Type*} [Fintype ι']
    {H : DirHypergraph V ι} {H' : DirHypergraph V' ι'}
    {Vp Vm : ι → ModuleCat.{w} k} {V'p V'm : ι' → ModuleCat.{w} k}
    {R : AlgebraicRepresentation H Vp Vm}
    {R' : AlgebraicRepresentation H' V'p V'm}
    (iso : AlgebraicRepresentationIso R R') (i : ι) :
    Function.Surjective (R.map i) ↔ Function.Surjective (R'.map (iso.π i)) := by
  constructor
  · intro hR z
    obtain ⟨y, hy⟩ := hR ((iso.β i).symm z)
    refine ⟨(iso.α i) y, ?_⟩
    rw [← iso.comm_apply i y, hy]
    simp
  · intro hR' z
    obtain ⟨y, hy⟩ := hR' ((iso.β i) z)
    obtain ⟨x, rfl⟩ := (iso.α i).surjective y
    refine ⟨x, ?_⟩
    have h1 : (iso.β i) (R.map i x) = R'.map (iso.π i) ((iso.α i) x) :=
      iso.comm_apply i x
    have h2 : (iso.β i) (R.map i x) = (iso.β i) z := h1.trans hy
    exact (iso.β i).injective h2

omit [DecidableEq V] [DecidableEq ι] in
theorem AlgebraicRepresentationIso.map_bijective_iff {k : Type w} [Field k]
    {V' : Type*} {ι' : Type*} [Fintype ι']
    {H : DirHypergraph V ι} {H' : DirHypergraph V' ι'}
    {Vp Vm : ι → ModuleCat.{w} k} {V'p V'm : ι' → ModuleCat.{w} k}
    {R : AlgebraicRepresentation H Vp Vm}
    {R' : AlgebraicRepresentation H' V'p V'm}
    (iso : AlgebraicRepresentationIso R R') (i : ι) :
    Function.Bijective (R.map i) ↔ Function.Bijective (R'.map (iso.π i)) := by
  rw [Function.Bijective, Function.Bijective,
    iso.map_injective_iff i, iso.map_surjective_iff i]

/-- Transport a linear equivalence along an equality of index types. -/
private def castLinEquiv {k : Type w} [Field k] {M : ι → ModuleCat.{w} k}
    {a b : ι} (h : a = b) : M a ≃ₗ[k] M b := by
  subst h
  exact LinearEquiv.refl k (M a)

omit [DecidableEq V] [DecidableEq ι] in
/-- Theorem 6.3 (§6.4.3, pp. 109–110), faithful sub-representation form:
given two isomorphic `2k`-uniform dirhypergraphs `H` and `H'` equipped with
algebraic representations `R` and `R'`, there exist isomorphic algebraic
representations `W` (on the subspaces `span (R.basisTail i)`,
`span (R.basisHead i)` of `R`) and `W'` (on the subspaces
`span (R'.basisTail j)`, `span (R'.basisHead j)` of `R'`) whose
representation maps are all bijective.

This follows Bretto's actual proof (`page-119.tex`–`page-120.tex`):
`2k`-uniformity yields bijections between `basisTail i` and `basisHead i`
and between the corresponding bases of `R` and `R'`, which extend uniquely
to linear equivalences on the spanned subspaces making diagram (6.1) commute. -/
@[bretto "B6.4.3-thm-subrep" (page := 109) (status := proved) (fidelity := faithful)
  (note := "faithful sub-representation form matching Bretto's proof on the basis-spanned subspaces of R and R', with bijective representation maps")]
theorem exists_isomorphic_subrepresentations {k : Type w} [Field k]
    {V' : Type*} {ι' : Type*} [Fintype ι'] [DecidableEq V'] [DecidableEq ι']
    {H : DirHypergraph V ι} {H' : DirHypergraph V' ι'} {k0 : ℕ}
    (hH : H.IsTwoKUniform k0) (hH' : H'.IsTwoKUniform k0)
    (hiso : H.IsomorphicDir H')
    {Vp Vm : ι → ModuleCat.{w} k} {V'p V'm : ι' → ModuleCat.{w} k}
    (R : AlgebraicRepresentation H Vp Vm)
    (R' : AlgebraicRepresentation H' V'p V'm) :
    let Wp : ι → ModuleCat.{w} k := fun i =>
      ModuleCat.of k (Submodule.span k (R.basisTail i : Set (Vp i)))
    let Wm : ι → ModuleCat.{w} k := fun i =>
      ModuleCat.of k (Submodule.span k (R.basisHead i : Set (Vm i)))
    let Wp' : ι' → ModuleCat.{w} k := fun j =>
      ModuleCat.of k (Submodule.span k (R'.basisTail j : Set (V'p j)))
    let Wm' : ι' → ModuleCat.{w} k := fun j =>
      ModuleCat.of k (Submodule.span k (R'.basisHead j : Set (V'm j)))
    ∃ (W : AlgebraicRepresentation H Wp Wm)
      (W' : AlgebraicRepresentation H' Wp' Wm'),
      (∀ i, Function.Bijective (W.map i)) ∧
      (∀ j, Function.Bijective (W'.map j)) ∧
      Nonempty (AlgebraicRepresentationIso W W') := by
  classical
  obtain ⟨e⟩ := hiso
  let g := e.edgeEquiv
  let Wp : ι → ModuleCat.{w} k := fun i =>
    ModuleCat.of k (Submodule.span k (R.basisTail i : Set (Vp i)))
  let Wm : ι → ModuleCat.{w} k := fun i =>
    ModuleCat.of k (Submodule.span k (R.basisHead i : Set (Vm i)))
  let Wp' : ι' → ModuleCat.{w} k := fun j =>
    ModuleCat.of k (Submodule.span k (R'.basisTail j : Set (V'p j)))
  let Wm' : ι' → ModuleCat.{w} k := fun j =>
    ModuleCat.of k (Submodule.span k (R'.basisHead j : Set (V'm j)))
  -- Bases of the four spanned subspaces, indexed by the original basis finsets.
  let bTp : ∀ i, Module.Basis ↥(R.basisTail i) k (Wp i) := fun i =>
    (Module.Basis.span (R.basisTail_independent i)).map
      (LinearEquiv.ofEq _ _ (by ext v; simp))
  let bTm : ∀ i, Module.Basis ↥(R.basisHead i) k (Wm i) := fun i =>
    (Module.Basis.span (R.basisHead_independent i)).map
      (LinearEquiv.ofEq _ _ (by ext v; simp))
  let bTp' : ∀ j, Module.Basis ↥(R'.basisTail j) k (Wp' j) := fun j =>
    (Module.Basis.span (R'.basisTail_independent j)).map
      (LinearEquiv.ofEq _ _ (by ext v; simp))
  let bTm' : ∀ j, Module.Basis ↥(R'.basisHead j) k (Wm' j) := fun j =>
    (Module.Basis.span (R'.basisHead_independent j)).map
      (LinearEquiv.ofEq _ _ (by ext v; simp))
  -- Cardinality equalities from 2k-uniformity.
  have hcardTp : ∀ i, Fintype.card ↥(R.basisTail i) = k0 := fun i => by
    rw [Fintype.card_coe, R.basisTail_card i, (hH i).1]
  have hcardTm : ∀ i, Fintype.card ↥(R.basisHead i) = k0 := fun i => by
    rw [Fintype.card_coe, R.basisHead_card i, (hH i).2]
  have hcardTp' : ∀ j, Fintype.card ↥(R'.basisTail j) = k0 := fun j => by
    rw [Fintype.card_coe, R'.basisTail_card j, (hH' j).1]
  have hcardTm' : ∀ j, Fintype.card ↥(R'.basisHead j) = k0 := fun j => by
    rw [Fintype.card_coe, R'.basisHead_card j, (hH' j).2]
  -- Bijections between the basis index sets.
  let eTail : ∀ i, ↥(R.basisTail i) ≃ ↥(R'.basisTail (g i)) := fun i =>
    Fintype.equivOfCardEq ((hcardTp i).trans (hcardTp' (g i)).symm)
  let eHead : ∀ i, ↥(R.basisHead i) ≃ ↥(R'.basisHead (g i)) := fun i =>
    Fintype.equivOfCardEq ((hcardTm i).trans (hcardTm' (g i)).symm)
  let eMap : ∀ i, ↥(R.basisTail i) ≃ ↥(R.basisHead i) := fun i =>
    Fintype.equivOfCardEq ((hcardTp i).trans (hcardTm i).symm)
  let eMap' : ∀ j, ↥(R'.basisTail j) ≃ ↥(R'.basisHead j) := fun j =>
    (Equiv.cast (congrArg (fun x => ↥(R'.basisTail x))
      (Equiv.apply_symm_apply g j).symm)).trans
      ((eTail (g.symm j)).symm.trans
        ((eMap (g.symm j)).trans
          ((eHead (g.symm j)).trans
            (Equiv.cast (congrArg (fun x => ↥(R'.basisHead x))
              (Equiv.apply_symm_apply g j))))))
  -- Linear equivalences induced by the basis bijections.
  let α : ∀ i, Wp i ≃ₗ[k] Wp' (g i) := fun i =>
    (bTp i).equiv (bTp' (g i)) (eTail i)
  let β : ∀ i, Wm i ≃ₗ[k] Wm' (g i) := fun i =>
    (bTm i).equiv (bTm' (g i)) (eHead i)
  let mapEquiv : ∀ i, Wp i ≃ₗ[k] Wm i := fun i =>
    (bTp i).equiv (bTm i) (eMap i)
  let mapEquiv' : ∀ j, Wp' j ≃ₗ[k] Wm' j := fun j =>
    (bTp' j).equiv (bTm' j) (eMap' j)
  -- Helper: finset of basis vectors of a `Module.Basis`.
  let W : AlgebraicRepresentation H Wp Wm :=
    { basisTail := fun i => Finset.univ.image (bTp i)
      basisHead := fun i => Finset.univ.image (bTm i)
      basisTail_card := fun i => by
        rw [Finset.card_image_of_injective _ (bTp i).injective,
          Finset.card_univ, Fintype.card_coe, R.basisTail_card i]
      basisHead_card := fun i => by
        rw [Finset.card_image_of_injective _ (bTm i).injective,
          Finset.card_univ, Fintype.card_coe, R.basisHead_card i]
      basisTail_independent := fun i => by
        have hlin : LinearIndependent k (bTp i) := (bTp i).linearIndependent
        have hcomp : (fun x : ↥(Finset.univ.image (bTp i)) => (x : Wp i)) =
            (bTp i) ∘ (Equiv.ofBijective (fun a => (⟨bTp i a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ : ↥(Finset.univ.image (bTp i))))
              ⟨fun a b h => (bTp i).injective (congrArg Subtype.val h),
               fun ⟨y, hy⟩ => by
                 obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
                 exact ⟨a, rfl⟩⟩).symm := by
          funext x
          have hx := (Equiv.apply_symm_apply
            (Equiv.ofBijective (fun a => (⟨bTp i a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ : ↥(Finset.univ.image (bTp i))))
              ⟨fun a b h => (bTp i).injective (congrArg Subtype.val h),
               fun ⟨y, hy⟩ => by
                 obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
                 exact ⟨a, rfl⟩⟩) x)
          exact (congrArg Subtype.val hx).symm
        rw [hcomp]
        exact hlin.comp _ (Equiv.injective _)
      basisHead_independent := fun i => by
        have hlin : LinearIndependent k (bTm i) := (bTm i).linearIndependent
        have hcomp : (fun x : ↥(Finset.univ.image (bTm i)) => (x : Wm i)) =
            (bTm i) ∘ (Equiv.ofBijective (fun a => (⟨bTm i a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ : ↥(Finset.univ.image (bTm i))))
              ⟨fun a b h => (bTm i).injective (congrArg Subtype.val h),
               fun ⟨y, hy⟩ => by
                 obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
                 exact ⟨a, rfl⟩⟩).symm := by
          funext x
          have hx := (Equiv.apply_symm_apply
            (Equiv.ofBijective (fun a => (⟨bTm i a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ : ↥(Finset.univ.image (bTm i))))
              ⟨fun a b h => (bTm i).injective (congrArg Subtype.val h),
               fun ⟨y, hy⟩ => by
                 obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
                 exact ⟨a, rfl⟩⟩) x)
          exact (congrArg Subtype.val hx).symm
        rw [hcomp]
        exact hlin.comp _ (Equiv.injective _)
      map := fun i => (mapEquiv i).toLinearMap }
  let W' : AlgebraicRepresentation H' Wp' Wm' :=
    { basisTail := fun j => Finset.univ.image (bTp' j)
      basisHead := fun j => Finset.univ.image (bTm' j)
      basisTail_card := fun j => by
        rw [Finset.card_image_of_injective _ (bTp' j).injective,
          Finset.card_univ, Fintype.card_coe, R'.basisTail_card j]
      basisHead_card := fun j => by
        rw [Finset.card_image_of_injective _ (bTm' j).injective,
          Finset.card_univ, Fintype.card_coe, R'.basisHead_card j]
      basisTail_independent := fun j => by
        have hlin : LinearIndependent k (bTp' j) := (bTp' j).linearIndependent
        have hcomp : (fun x : ↥(Finset.univ.image (bTp' j)) => (x : Wp' j)) =
            (bTp' j) ∘ (Equiv.ofBijective (fun a => (⟨bTp' j a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ : ↥(Finset.univ.image (bTp' j))))
              ⟨fun a b h => (bTp' j).injective (congrArg Subtype.val h),
               fun ⟨y, hy⟩ => by
                 obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
                 exact ⟨a, rfl⟩⟩).symm := by
          funext x
          have hx := (Equiv.apply_symm_apply
            (Equiv.ofBijective (fun a => (⟨bTp' j a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ : ↥(Finset.univ.image (bTp' j))))
              ⟨fun a b h => (bTp' j).injective (congrArg Subtype.val h),
               fun ⟨y, hy⟩ => by
                 obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
                 exact ⟨a, rfl⟩⟩) x)
          exact (congrArg Subtype.val hx).symm
        rw [hcomp]
        exact hlin.comp _ (Equiv.injective _)
      basisHead_independent := fun j => by
        have hlin : LinearIndependent k (bTm' j) := (bTm' j).linearIndependent
        have hcomp : (fun x : ↥(Finset.univ.image (bTm' j)) => (x : Wm' j)) =
            (bTm' j) ∘ (Equiv.ofBijective (fun a => (⟨bTm' j a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ : ↥(Finset.univ.image (bTm' j))))
              ⟨fun a b h => (bTm' j).injective (congrArg Subtype.val h),
               fun ⟨y, hy⟩ => by
                 obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
                 exact ⟨a, rfl⟩⟩).symm := by
          funext x
          have hx := (Equiv.apply_symm_apply
            (Equiv.ofBijective (fun a => (⟨bTm' j a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ : ↥(Finset.univ.image (bTm' j))))
              ⟨fun a b h => (bTm' j).injective (congrArg Subtype.val h),
               fun ⟨y, hy⟩ => by
                 obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
                 exact ⟨a, rfl⟩⟩) x)
          exact (congrArg Subtype.val hx).symm
        rw [hcomp]
        exact hlin.comp _ (Equiv.injective _)
      map := fun j => (mapEquiv' j).toLinearMap }
  refine ⟨W, W', fun i => (mapEquiv i).bijective, fun j => (mapEquiv' j).bijective, ?_⟩
  refine ⟨{
    π := g
    α := α
    β := β
    α_maps := fun i y => by
      constructor
      · intro hy
        obtain ⟨a', -, rfl⟩ := Finset.mem_image.mp hy
        refine ⟨bTp i ((eTail i).symm a'),
          Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
        simp [α]
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
        simp only [α, Module.Basis.equiv_apply]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    β_maps := fun i y => by
      constructor
      · intro hy
        obtain ⟨a', -, rfl⟩ := Finset.mem_image.mp hy
        refine ⟨bTm i ((eHead i).symm a'),
          Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
        simp [β]
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
        simp only [β, Module.Basis.equiv_apply]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    commutes := fun i => by
      apply (bTp i).ext
      intro a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, W, W',
        α, β, mapEquiv, mapEquiv', Module.Basis.equiv_apply]
      have heq : eMap' (g i) (eTail i a) = eHead i (eMap i a) := by
        have aux : ∀ (i' : ι) (hi : i' = i) (hgi : g i' = g i),
            cast (congrArg (fun x => ↥(R'.basisHead x)) hgi)
              (eHead i' (eMap i' ((eTail i').symm
                (cast (congrArg (fun x => ↥(R'.basisTail x)) hgi.symm) (eTail i a))))) =
            eHead i (eMap i a) := by
          intro i' hi hgi
          subst hi
          simp
        simpa only [eMap', Equiv.trans_apply, Equiv.cast_apply] using
          aux (g.symm (g i)) (Equiv.symm_apply_apply g i) (Equiv.apply_symm_apply g (g i))
      rw [heq]
  }⟩

omit [DecidableEq V] [DecidableEq ι] in
/-- Theorem 6.3 (§6.4.3, p. 109): isomorphic `2k`-uniform dirhypergraphs
equipped with algebraic representations `R` and `R'` admit isomorphic
representations `W` and `W'` (constructed on the basis-spanned subspaces of
`R` and `R'` via `exists_isomorphic_subrepresentations`). -/
@[bretto "B6.4.3-thm" (page := 109) (status := proved) (fidelity := faithful)
  (note := "proved via exists_isomorphic_subrepresentations on the basis-spanned subspaces of R and R'")]
theorem exists_isomorphic_representations {k : Type w} [Field k]
    {V' : Type*} {ι' : Type*} [Fintype ι'] [DecidableEq V'] [DecidableEq ι']
    {H : DirHypergraph V ι} {H' : DirHypergraph V' ι'} {k0 : ℕ}
    (hH : H.IsTwoKUniform k0) (hH' : H'.IsTwoKUniform k0)
    (hiso : H.IsomorphicDir H')
    {Vp Vm : ι → ModuleCat.{w} k} {V'p V'm : ι' → ModuleCat.{w} k}
    (R : AlgebraicRepresentation H Vp Vm)
    (R' : AlgebraicRepresentation H' V'p V'm) :
    ∃ (Wp : ι → ModuleCat.{w} k) (Wm : ι → ModuleCat.{w} k)
      (Wp' : ι' → ModuleCat.{w} k) (Wm' : ι' → ModuleCat.{w} k)
      (W : AlgebraicRepresentation H Wp Wm)
      (W' : AlgebraicRepresentation H' Wp' Wm'),
      Nonempty (AlgebraicRepresentationIso W W') := by
  obtain ⟨W, W', -, -, hisoW⟩ :=
    exists_isomorphic_subrepresentations hH hH' hiso R R'
  exact ⟨_, _, _, _, W, W', hisoW⟩

/-! ## Acyclicity results (Lemma 6.3, Proposition 6.5) -/

omit [DecidableEq ι] in
/-- Lemma 6.3 (§6.3, p. 105): a finite nonempty digraph without circuit has a
vertex of negative degree `0` and a vertex of positive degree `0`. -/
@[bretto "B6.3-lemma" (page := 105) (status := proved) (fidelity := strengthenedHyp)
  (note := "verts.Nonempty added by audit")]
theorem exists_negDeg_eq_zero_and_posDeg_eq_zero (Γ : DirHypergraph V ι)
    (_hΓ : Γ.IsDigraph) (hac : Γ.HasNoHypercycle)
    (hverts : Γ.verts.Nonempty) :
    (∃ x ∈ Γ.verts, Γ.negDeg x = 0) ∧ ∃ y ∈ Γ.verts, Γ.posDeg y = 0 := by
  classical
  have : Fintype ↥Γ.verts := Finset.fintypeCoeSort Γ.verts
  obtain ⟨v0, hv0⟩ := hverts
  constructor
  · by_contra hno
    push Not at hno
    have hstep : ∀ x : ↥Γ.verts, ∃ y : ↥Γ.verts, ∃ i, y.val ∈ Γ.tail i ∧ x.val ∈ Γ.head i := by
      intro x
      have hpos : 0 < (Γ.headStar x.val).card := Nat.pos_of_ne_zero (hno x.val x.property)
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      have hx_in : x.val ∈ Γ.head i := (Finset.mem_filter.mp hi).2
      have htail_ne : (Γ.tail i).Nonempty := by
        have h1 : (Γ.tail i).card = 1 := (_hΓ i).1
        exact Finset.card_pos.mp (by omega)
      obtain ⟨y, hy⟩ := htail_ne
      exact ⟨⟨y, Γ.tail_subset_verts i hy⟩, i, hy, hx_in⟩
    choose prev hprev using hstep
    let seq : ℕ → ↥Γ.verts := fun n => prev^[n] ⟨v0, hv0⟩
    have hwalk : ∀ a k : ℕ, Γ.DirWalkIn k (seq (a + k)).val (seq a).val := by
      intro a k
      induction k with
      | zero => exact DirWalkIn.zero _
      | succ k ih =>
          have hstep' : ∃ i, (seq (a + (k + 1))).val ∈ Γ.tail i ∧ (seq (a + k)).val ∈ Γ.head i := by
            have := hprev (seq (a + k))
            have heq : seq (a + (k + 1)) = prev (seq (a + k)) := by
              dsimp only [seq]
              rw [← Nat.add_assoc, Function.iterate_succ_apply']
            rw [heq]; exact this
          exact DirWalkIn.succ hstep' ih
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · apply hac
      refine ⟨(seq a).val, b - a, by omega, ?_⟩
      have hba : a + (b - a) = b := by omega
      have hw := hwalk a (b - a)
      rw [hba, ← heq] at hw
      exact hw
    · apply hac
      refine ⟨(seq b).val, a - b, by omega, ?_⟩
      have hab' : b + (a - b) = a := by omega
      have hw := hwalk b (a - b)
      rw [hab', heq] at hw
      exact hw
  · by_contra hno
    push Not at hno
    have hstep : ∀ x : ↥Γ.verts, ∃ y : ↥Γ.verts, ∃ i, x.val ∈ Γ.tail i ∧ y.val ∈ Γ.head i := by
      intro x
      have hpos : 0 < (Γ.tailStar x.val).card := Nat.pos_of_ne_zero (hno x.val x.property)
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      have hx_in : x.val ∈ Γ.tail i := (Finset.mem_filter.mp hi).2
      have hhead_ne : (Γ.head i).Nonempty := by
        have h1 : (Γ.head i).card = 1 := (_hΓ i).2
        exact Finset.card_pos.mp (by omega)
      obtain ⟨y, hy⟩ := hhead_ne
      exact ⟨⟨y, Γ.head_subset_verts i hy⟩, i, hx_in, hy⟩
    choose nxt hnxt using hstep
    let seq : ℕ → ↥Γ.verts := fun n => nxt^[n] ⟨v0, hv0⟩
    have hwalk : ∀ a k : ℕ, Γ.DirWalkIn k (seq a).val (seq (a + k)).val := by
      intro a k
      induction k generalizing a with
      | zero => exact DirWalkIn.zero _
      | succ k ih =>
          have hstep' : ∃ i, (seq a).val ∈ Γ.tail i ∧ (seq (a + 1)).val ∈ Γ.head i := by
            have := hnxt (seq a)
            have heq : seq (a + 1) = nxt (seq a) := by
              simp [seq, Function.iterate_succ_apply']
            rw [heq]; exact this
          have hrest := ih (a + 1)
          have hidx : a + 1 + k = a + (k + 1) := by omega
          rw [hidx] at hrest
          exact DirWalkIn.succ hstep' hrest
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · apply hac
      refine ⟨(seq a).val, b - a, by omega, ?_⟩
      have hba : a + (b - a) = b := by omega
      have hw := hwalk a (b - a)
      rw [hba, ← heq] at hw
      exact hw
    · apply hac
      refine ⟨(seq b).val, a - b, by omega, ?_⟩
      have hab' : b + (a - b) = a := by omega
      have hw := hwalk b (a - b)
      rw [hab', heq] at hw
      exact hw

omit [DecidableEq ι] in
/-- Helper: close a positive-length directed walk in `L(H)` whose last arc
meets the first arc into a positive-length closed walk in `H`. -/
private lemma lift_lineDigraph_walk {H : DirHypergraph V ι} :
    ∀ {n : ℕ} {i j : ι}, H.lineDigraph.DirWalkIn n i j →
      ∀ (x : V), x ∈ H.tail i →
        ∀ (z : V), z ∈ H.head j → H.DirWalkIn (n + 1) x z := by
  intro n i j hw
  induction hw with
  | zero =>
      rename_i a
      intro x hx z hz
      exact DirWalkIn.succ ⟨a, hx, hz⟩ (DirWalkIn.zero z)
  | succ harc _ ih =>
      intro x hx z hz
      obtain ⟨e, h1, h2⟩ := harc
      have he1 := Finset.mem_singleton.mp h1
      have he2 := Finset.mem_singleton.mp h2
      have hinter : (H.head e.val.1 ∩ H.tail e.val.2).Nonempty :=
        (Finset.mem_filter.mp e.property).2
      obtain ⟨m, hm⟩ := hinter
      have ⟨hm1, hm2⟩ := Finset.mem_inter.mp hm
      subst he1; subst he2
      exact DirWalkIn.succ ⟨e.val.1, hx, hm1⟩ (ih m hm2 z hz)

omit [DecidableEq ι] in
/-- Helper: project a directed walk `x → y` of length `n + 1` in `H` to a
directed walk `i → j` of length `n` in `L(H)` starting at `i` with `x ∈ tail i`
and ending at `j` with `y ∈ head j`. -/
private lemma proj_walk_to_line {H : DirHypergraph V ι} :
    ∀ {n : ℕ} {x y : V}, H.DirWalkIn (n + 1) x y →
      ∃ i j, x ∈ H.tail i ∧ y ∈ H.head j ∧ H.lineDigraph.DirWalkIn n i j :=
  fun hw => DirWalkIn.toLineDigraph hw

omit [DecidableEq ι] in
/-- Proposition 6.5 (§6.3, pp. 105–106): `H` is without hypercycle iff
`L(H)` is without circuit. -/
@[bretto "B6.5-prop" (page := 105) (status := proved) (fidelity := faithful)]
theorem hasNoHypercycle_iff_lineDigraph (H : DirHypergraph V ι) :
    H.HasNoHypercycle ↔ H.lineDigraph.HasNoHypercycle := by
  constructor
  · intro hac ⟨i, n, hn, hw⟩
    cases n with
    | zero => omega
    | succ m =>
        cases hw with
        | succ harc hrest =>
            obtain ⟨e, h1, h2⟩ := harc
            have he1 := Finset.mem_singleton.mp h1
            have he2 := Finset.mem_singleton.mp h2
            have hinter : (H.head e.val.1 ∩ H.tail e.val.2).Nonempty :=
              (Finset.mem_filter.mp e.property).2
            obtain ⟨w, hw⟩ := hinter
            have ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
            subst he1; subst he2
            exact hac ⟨w, m + 1, by omega, lift_lineDigraph_walk hrest w hw2 w hw1⟩
  · intro hac ⟨x, n, hn, hw⟩
    cases n with
    | zero => omega
    | succ m =>
        obtain ⟨i, j, hx, hx', hline⟩ := proj_walk_to_line hw
        have harc : ∃ e, j ∈ H.lineDigraph.tail e ∧ i ∈ H.lineDigraph.head e :=
          ⟨⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨x, Finset.mem_inter.mpr ⟨hx', hx⟩⟩⟩⟩,
            Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩
        exact hac ⟨i, m + 1, by omega,
          DirWalkIn.append hline (DirWalkIn.succ harc (DirWalkIn.zero i))⟩

/-- Proposition 6.3 (§6.2, pp. 100–101): every nontrivial simple digraph
without symmetric arcs is the line digraph of a linear dirhypergraph
(namely its reversed dual `Γ.dualDir.reverseDir`). -/
@[bretto "B6.3-prop" (page := 100) (status := proved) (fidelity := strengthenedHyp)
  (note := "∀v∈verts added for the vertex bijection")]
theorem exists_linear_lineDigraph_isomorphic (Γ : DirHypergraph V ι)
    (hΓ : Γ.IsDigraph) (hsimple : Γ.IsSimple) (_hnosym : Γ.HasNoSymmetricArc)
    (_hnontriv : ¬ Γ.underlying.IsTrivialHypergraph)
    (hverts : ∀ v, v ∈ Γ.verts) :
    ∃ H : DirHypergraph ι ↥Γ.verts,
      H.IsLinear ∧ IsomorphicDir H.lineDigraph Γ := by
  classical
  let H : DirHypergraph ι ↥Γ.verts := Γ.dualDir.reverseDir
  have ht_eq : ∀ i, ∃ t, Γ.tail i = {t} := fun i => Finset.card_eq_one.mp (hΓ i).1
  have hh_eq : ∀ i, ∃ h, Γ.head i = {h} := fun i => Finset.card_eq_one.mp (hΓ i).2
  choose t ht using ht_eq
  choose h hh using hh_eq
  have hmem_t : ∀ i, t i ∈ Γ.verts := fun i =>
    Γ.tail_subset_verts i (by rw [ht i]; exact Finset.mem_singleton_self _)
  have hmem_h : ∀ i, h i ∈ Γ.verts := fun i =>
    Γ.head_subset_verts i (by rw [hh i]; exact Finset.mem_singleton_self _)
  have hpair_inj : ∀ i j : ι, t i = t j → h i = h j → i = j := by
    intro i j hti hhj
    apply hsimple.1 i j
    intro x hx
    simp only [hyperarc, Finset.mem_union] at hx ⊢
    rw [ht i, hh i] at hx
    rw [ht j, hh j]
    simp only [Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inl hti
    · exact Or.inr hhj
  have hlin : H.IsLinear := by
    intro v w hvw
    by_contra hgt
    have hlt : 1 < (H.hyperarc v ∩ H.hyperarc w).card := by omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hlt
    have hmem_u : ∀ k, k ∈ H.hyperarc v ∩ H.hyperarc w →
        v.val ∈ Γ.underlying.edge k ∧ w.val ∈ Γ.underlying.edge k := by
      intro k hk
      obtain ⟨hkv, hkw⟩ := Finset.mem_inter.mp hk
      simp only [H, reverseDir, dualDir, hyperarc, underlying,
        Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hkv hkw ⊢
      exact ⟨hkv.symm, hkw.symm⟩
    have ⟨hiv, hiw⟩ := hmem_u i hi
    have ⟨hjv, hjw⟩ := hmem_u j hj
    have hvw_val : v.val ≠ w.val := fun heq => hvw (Subtype.ext heq)
    have hcard_u : ∀ k, (Γ.underlying.edge k).card ≤ 2 := by
      intro k
      calc (Γ.tail k ∪ Γ.head k).card ≤ (Γ.tail k).card + (Γ.head k).card :=
            Finset.card_union_le _ _
        _ = 1 + 1 := by rw [(hΓ k).1, (hΓ k).2]
        _ = 2 := rfl
    have hpair_eq : ∀ k, v.val ∈ Γ.underlying.edge k → w.val ∈ Γ.underlying.edge k →
        Γ.underlying.edge k = {v.val, w.val} := by
      intro k hkv hkw
      have hsub : ({v.val, w.val} : Finset V) ⊆ Γ.underlying.edge k := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hkv
        · exact (Finset.mem_singleton.mp hx) ▸ hkw
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair hvw_val]; exact hcard_u k)).symm
    have heq_ij : Γ.underlying.edge i = Γ.underlying.edge j :=
      (hpair_eq i hiv hiw).trans (hpair_eq j hjv hjw).symm
    exact hij (hsimple.1 i j (le_of_eq heq_ij))
  let S := Finset.univ.filter fun p : ↥Γ.verts × ↥Γ.verts =>
    (H.head p.1 ∩ H.tail p.2).Nonempty
  let toArc : ι → ↥S := fun i =>
    ⟨(⟨t i, hmem_t i⟩, ⟨h i, hmem_h i⟩), by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ?_⟩
      simp [H, reverseDir, dualDir, ht, hh]⟩
  have htoArc_inj : Function.Injective toArc := by
    intro i j hij
    have h1 := congrArg (fun p : ↥S => p.val.1.val) hij
    have h2 := congrArg (fun p : ↥S => p.val.2.val) hij
    exact hpair_inj i j h1 h2
  have htoArc_surj : Function.Surjective toArc := by
    intro p
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp p.property).2
    have ⟨hi1, hi2⟩ := Finset.mem_inter.mp hi
    have hti : t i = p.val.1.val := by
      simp only [H, reverseDir, dualDir, Finset.mem_filter,
        Finset.mem_univ, true_and, ht, Finset.mem_singleton] at hi1
      exact hi1.symm
    have hhi : h i = p.val.2.val := by
      simp only [H, reverseDir, dualDir, Finset.mem_filter,
        Finset.mem_univ, true_and, hh, Finset.mem_singleton] at hi2
      exact hi2.symm
    exact ⟨i, Subtype.ext (Prod.ext (Subtype.ext hti) (Subtype.ext hhi))⟩
  let vertEquiv : ↥Γ.verts ≃ V :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, hverts v⟩
      left_inv := fun v => Subtype.ext rfl
      right_inv := fun _ => rfl }
  let edgeEquiv : ↥S ≃ ι := (Equiv.ofBijective toArc ⟨htoArc_inj, htoArc_surj⟩).symm
  refine ⟨H, hlin, ⟨{
    vertEquiv := vertEquiv
    edgeEquiv := edgeEquiv
    image_tail := fun p => by
      have hp : toArc (edgeEquiv p) = p :=
        (Equiv.ofBijective toArc ⟨htoArc_inj, htoArc_surj⟩).apply_symm_apply p
      have h1 : t (edgeEquiv p) = p.val.1.val :=
        congrArg (fun q : ↥S => q.val.1.val) hp
      change Γ.tail (edgeEquiv p) = ({p.val.1} : Finset ↥Γ.verts).image Subtype.val
      simp [ht, h1]
    image_head := fun p => by
      have hp : toArc (edgeEquiv p) = p :=
        (Equiv.ofBijective toArc ⟨htoArc_inj, htoArc_surj⟩).apply_symm_apply p
      have h2 : h (edgeEquiv p) = p.val.2.val :=
        congrArg (fun q : ↥S => q.val.2.val) hp
      change Γ.head (edgeEquiv p) = ({p.val.2} : Finset ↥Γ.verts).image Subtype.val
      simp [hh, h2] }⟩⟩

/-- Lemma 6.1(a), true `(⇐)` direction (§6.2, p. 98): if `L(H)` is connected
and `H` has no isolated vertices and nonempty limbs, then `H` is connected.
(The converse is **false** even for simple dirhypergraphs — see `vShapeDir` in
`Bretto/Chapter6/Examples.lean` and `docs/ERRATA.md` E18.) -/
@[bretto "B6.1-lemma-conn" (page := 98) (status := proved) (fidelity := corrected)
  (note := "only (<=) direction holds; (=>) refuted by vShapeDir (ERRATA E18)")]
theorem isConnected_of_lineDigraph_isConnected (H : DirHypergraph V ι)
    (hnoiso : H.IsWithoutIsolatedVertex)
    (hconn : H.lineDigraph.IsConnected) :
    H.IsConnected := by
  intro x hx y hy
  have hx' : ∃ i, x ∈ H.underlying.edge i := by
    have : x ∈ H.edgeUnion := hnoiso ▸ hx
    simpa [edgeUnion, underlying] using this
  have hy' : ∃ j, y ∈ H.underlying.edge j := by
    have : y ∈ H.edgeUnion := hnoiso ▸ hy
    simpa [edgeUnion, underlying] using this
  obtain ⟨i, hi⟩ := hx'
  obtain ⟨j, hj⟩ := hy'
  obtain ⟨n, hw⟩ := hconn i (Finset.mem_univ i) j (Finset.mem_univ j)
  have hlift : ∀ {m : ℕ} {a b : ι}, H.lineDigraph.underlying.WalkIn m a b →
      ∀ (u : V), u ∈ H.underlying.edge a →
      ∀ (v : V), v ∈ H.underlying.edge b →
      ∃ k, H.underlying.WalkIn k u v := by
    intro m a b hw'
    induction hw' with
    | zero =>
        rename_i a
        intro u hu v hv
        exact ⟨1, MultiHypergraph.WalkIn.succ ⟨a, hu, hv⟩ (MultiHypergraph.WalkIn.zero v)⟩
    | succ hadj _ ih =>
        intro u hu v hv
        obtain ⟨e, he1, he2⟩ := hadj
        have hinter : (H.head e.val.1 ∩ H.tail e.val.2).Nonempty :=
          (Finset.mem_filter.mp e.property).2
        obtain ⟨w, hw_mem⟩ := hinter
        have ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw_mem
        simp only [underlying, hyperarc, lineDigraph, Finset.mem_union,
          Finset.mem_singleton] at he1 he2
        rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
        · exact ih u hu v hv
        · obtain ⟨k, hk⟩ := ih w (Finset.mem_union_left _ hw2) v hv
          exact ⟨k + 1, MultiHypergraph.WalkIn.succ ⟨e.val.1, hu, Finset.mem_union_right _ hw1⟩ hk⟩
        · obtain ⟨k, hk⟩ := ih w (Finset.mem_union_right _ hw1) v hv
          exact ⟨k + 1, MultiHypergraph.WalkIn.succ ⟨e.val.2, hu, Finset.mem_union_left _ hw2⟩ hk⟩
        · exact ih u hu v hv
  exact hlift hw x hi y hj

omit [DecidableEq ι] in
/-- Lemma 6.1(b), true `(⇒)` direction (§6.2, p. 98): if `H` is strongly
connected with nonempty limbs, then `L(H)` is strongly connected.
(The converse is **false** even for simple dirhypergraphs with nonempty disjoint
limbs and no isolated vertices — see `sinkTailDir` in
`Bretto/Chapter6/Examples.lean` and `docs/ERRATA.md` E18.) -/
@[bretto "B6.1-lemma-strong" (page := 98) (status := proved) (fidelity := corrected)
  (note := "only (=>) direction holds; (<=) refuted by sinkTailDir (ERRATA E18)")]
theorem lineDigraph_isStronglyConnected_of_isStronglyConnected
    (H : DirHypergraph V ι) (hne : H.HasNonemptyLimbs)
    (hsc : H.IsStronglyConnected) :
    H.lineDigraph.IsStronglyConnected := by
  intro i _ j _
  obtain ⟨y, hy⟩ := hne.2 i
  obtain ⟨x, hx⟩ := hne.1 j
  obtain ⟨n, hn, hw⟩ := hsc y (H.head_subset_verts i hy) x (H.tail_subset_verts j hx)
  cases n with
  | zero => omega
  | succ m =>
      obtain ⟨a, b, ha, hb, hline⟩ := DirWalkIn.toLineDigraph hw
      have harc1 : ∃ e, i ∈ H.lineDigraph.tail e ∧ a ∈ H.lineDigraph.head e :=
        ⟨⟨(i, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨y, Finset.mem_inter.mpr ⟨hy, ha⟩⟩⟩⟩,
          Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩
      have harc2 : ∃ e, b ∈ H.lineDigraph.tail e ∧ j ∈ H.lineDigraph.head e :=
        ⟨⟨(b, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨x, Finset.mem_inter.mpr ⟨hb, hx⟩⟩⟩⟩,
          Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩
      refine ⟨m + 2, by omega,
        DirWalkIn.succ harc1 (DirWalkIn.append hline (DirWalkIn.succ harc2 (DirWalkIn.zero j)))⟩

/-! ## Eulerian digraphs, line digraphs, and Hamiltonian cycles (§6.3) -/

/-- The finset of arcs used by a directed path. -/
private def DirPathData.usedArcs {H : DirHypergraph V ι} {x y : V} {len : ℕ}
    (pd : H.DirPathData x y len) : Finset ι :=
  Finset.univ.image pd.arcAt

omit [DecidableEq V] in
private lemma DirPathData.card_usedArcs_of_injective {H : DirHypergraph V ι}
    {x y : V} {len : ℕ} (pd : H.DirPathData x y len) (hinj : Function.Injective pd.arcAt) :
    pd.usedArcs.card = len := by
  simp [DirPathData.usedArcs, Finset.card_image_of_injective _ hinj]

omit [DecidableEq ι] in
/-- The tail/head degree balance of a simple directed path `x → … → y`:
for any vertex `v`,
`out_used(v) + [v = y] = in_used(v) + [v = x]`. -/
private lemma DirPathData.used_balance {H : DirHypergraph V ι} {x y : V} {len : ℕ}
    (pd : H.DirPathData x y len) (hdig : H.IsDigraph) (v : V) :
    (Finset.univ.filter fun k : Fin len => v ∈ H.tail (pd.arcAt k)).card +
        (if v = y then 1 else 0) =
      (Finset.univ.filter fun k : Fin len => v ∈ H.head (pd.arcAt k)).card +
        (if v = x then 1 else 0) := by
  have htail : ∀ k : Fin len, v ∈ H.tail (pd.arcAt k) ↔ pd.vertex k.castSucc = v := by
    intro k
    have hc := (hdig (pd.arcAt k)).1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
    have hmem : pd.vertex k.castSucc = w := by
      have := pd.mem_tail k; rw [hw, Finset.mem_singleton] at this; exact this
    rw [hw, Finset.mem_singleton, hmem, eq_comm]
  have hhead : ∀ k : Fin len, v ∈ H.head (pd.arcAt k) ↔ pd.vertex k.succ = v := by
    intro k
    have hc := (hdig (pd.arcAt k)).2
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
    have hmem : pd.vertex k.succ = w := by
      have := pd.mem_head k; rw [hw, Finset.mem_singleton] at this; exact this
    rw [hw, Finset.mem_singleton, hmem, eq_comm]
  simp_rw [htail, hhead]
  have hL : (Finset.univ.filter fun k : Fin len => pd.vertex k.castSucc = v).card +
      (if v = y then 1 else 0) =
      (Finset.univ.filter fun j : Fin (len + 1) => pd.vertex j = v).card := by
    have hsum := Fin.sum_univ_castSucc (fun j : Fin (len + 1) => if pd.vertex j = v then (1 : ℕ) else 0)
    have h1 : (∑ k : Fin len, if pd.vertex k.castSucc = v then (1 : ℕ) else 0) =
        (Finset.univ.filter fun k : Fin len => pd.vertex k.castSucc = v).card :=
      (Finset.card_filter _ _).symm
    have h2 : (∑ j : Fin (len + 1), if pd.vertex j = v then (1 : ℕ) else 0) =
        (Finset.univ.filter fun j : Fin (len + 1) => pd.vertex j = v).card :=
      (Finset.card_filter _ _).symm
    rw [h1, h2, pd.vertex_last] at hsum
    by_cases hvy : v = y
    · subst hvy; simp at hsum ⊢; omega
    · have hyv : y ≠ v := Ne.symm hvy
      simp [hvy, hyv] at hsum ⊢; exact hsum.symm
  have hR : (Finset.univ.filter fun k : Fin len => pd.vertex k.succ = v).card +
      (if v = x then 1 else 0) =
      (Finset.univ.filter fun j : Fin (len + 1) => pd.vertex j = v).card := by
    have hsum := Fin.sum_univ_succ (fun j : Fin (len + 1) => if pd.vertex j = v then (1 : ℕ) else 0)
    have h1 : (∑ k : Fin len, if pd.vertex k.succ = v then (1 : ℕ) else 0) =
        (Finset.univ.filter fun k : Fin len => pd.vertex k.succ = v).card :=
      (Finset.card_filter _ _).symm
    have h2 : (∑ j : Fin (len + 1), if pd.vertex j = v then (1 : ℕ) else 0) =
        (Finset.univ.filter fun j : Fin (len + 1) => pd.vertex j = v).card :=
      (Finset.card_filter _ _).symm
    rw [h1, h2, pd.vertex_zero] at hsum
    by_cases hvx : v = x
    · subst hvx; simp at hsum ⊢; omega
    · have hxv : x ≠ v := Ne.symm hvx
      simp [hvx, hxv] at hsum ⊢; exact hsum.symm
  omega

omit [DecidableEq V] in
/-- Convert the count of indices `k` with `v ∈ tail (pd.arcAt k)` to the
filtered cardinality of `pd.usedArcs` when `pd.arcAt` is injective. -/
private lemma DirPathData.usedArcs_filter_card {H : DirHypergraph V ι} {x y : V} {len : ℕ}
    (pd : H.DirPathData x y len) (hinj : Function.Injective pd.arcAt) (P : ι → Prop)
    [DecidablePred P] :
    (pd.usedArcs.filter P).card = (Finset.univ.filter fun k : Fin len => P (pd.arcAt k)).card := by
  unfold DirPathData.usedArcs
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]

/-- Concatenate two directed paths. -/
private def DirPathData.append {H : DirHypergraph V ι} {x y z : V} {n m : ℕ}
    (p : H.DirPathData x y n) (q : H.DirPathData y z m) : H.DirPathData x z (n + m) where
  vertex k :=
    if h : k.val ≤ n then p.vertex ⟨k.val, by omega⟩
    else q.vertex ⟨k.val - n, by have := k.isLt; omega⟩
  arcAt k :=
    if h : k.val < n then p.arcAt ⟨k.val, h⟩
    else q.arcAt ⟨k.val - n, by have := k.isLt; omega⟩
  vertex_zero := by simp [p.vertex_zero]
  vertex_last := by
    by_cases hm : m = 0
    · subst hm
      simp only [Fin.val_last, add_zero, le_refl, ↓reduceDIte]
      have h1 : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; rfl
      rw [h1]
      exact p.vertex_last.trans (q.vertex_zero.symm.trans
        ((congrArg q.vertex (rfl : (0 : Fin 1) = Fin.last 0)).trans q.vertex_last))
    · simp only [Fin.val_last, show ¬(n + m ≤ n) by omega, ↓reduceDIte]
      have h1 : (⟨n + m - n, by omega⟩ : Fin (m + 1)) = Fin.last m := by
        apply Fin.ext; dsimp; omega
      rw [h1, q.vertex_last]
  mem_tail k := by
    have hk := k.isLt
    by_cases h : k.val < n
    · simp only [Fin.val_castSucc, h, le_of_lt h, ↓reduceDIte]
      exact p.mem_tail ⟨k.val, h⟩
    · simp only [Fin.val_castSucc, h, ↓reduceDIte]
      by_cases heq : k.val = n
      · simp only [heq, le_refl, ↓reduceDIte]
        have hp : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; rfl
        have hq : (⟨n - n, by omega⟩ : Fin m).castSucc = 0 := by
          apply Fin.ext; dsimp; omega
        have hveq : p.vertex ⟨n, by omega⟩ = q.vertex (⟨n - n, by omega⟩ : Fin m).castSucc := by
          rw [hp, p.vertex_last, hq, q.vertex_zero]
        rw [hveq]
        exact q.mem_tail ⟨n - n, by omega⟩
      · simp only [show ¬(k.val ≤ n) by omega, ↓reduceDIte]
        exact q.mem_tail ⟨k.val - n, by omega⟩
  mem_head k := by
    have hk := k.isLt
    by_cases h : k.val < n
    · simp only [Fin.val_succ, h, show k.val + 1 ≤ n by omega, ↓reduceDIte]
      exact p.mem_head ⟨k.val, h⟩
    · simp only [Fin.val_succ, h, show ¬(k.val + 1 ≤ n) by omega, ↓reduceDIte]
      have : (⟨k.val + 1 - n, by omega⟩ : Fin (m + 1)) = (⟨k.val - n, by omega⟩ : Fin m).succ := by
        ext; dsimp; omega
      rw [this]
      exact q.mem_head ⟨k.val - n, by omega⟩

/-- Rotate a closed directed path `x → … → x` of length `len ≥ 1` so it starts
and ends at `pd.vertex k0`. -/
private def DirPathData.rotate {H : DirHypergraph V ι} {x : V} {len : ℕ}
    (hlen : 1 ≤ len) (pd : H.DirPathData x x len) (k0 : Fin len) :
    H.DirPathData (pd.vertex k0.castSucc) (pd.vertex k0.castSucc) len where
  vertex j := pd.vertex ⟨(k0.val + j.val) % len, by have := Nat.mod_lt (k0.val + j.val) (by omega : 0 < len); omega⟩
  arcAt j := pd.arcAt ⟨(k0.val + j.val) % len, Nat.mod_lt _ (by omega)⟩
  vertex_zero := by
    exact congrArg pd.vertex (Fin.ext (by dsimp; exact Nat.mod_eq_of_lt k0.isLt))
  vertex_last := by
    exact congrArg pd.vertex (Fin.ext (by dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt k0.isLt]))
  mem_tail j := by
    exact pd.mem_tail ⟨(k0.val + j.val) % len, Nat.mod_lt _ (by omega)⟩
  mem_head j := by
    have hm := pd.mem_head ⟨(k0.val + j.val) % len, Nat.mod_lt _ (by omega)⟩
    have hlt_mod : (k0.val + j.val) % len < len := Nat.mod_lt _ (by omega)
    have hsucc : pd.vertex (⟨(k0.val + j.val) % len, hlt_mod⟩ : Fin len).succ =
        pd.vertex ⟨(k0.val + (j.val + 1)) % len, by have := Nat.mod_lt (k0.val + (j.val + 1)) (by omega : 0 < len); omega⟩ := by
      by_cases hwrap : (k0.val + j.val) % len + 1 = len
      · have h1 : (⟨(k0.val + j.val) % len, hlt_mod⟩ : Fin len).succ =
            Fin.last len := by ext; exact hwrap
        have h2 : (⟨(k0.val + (j.val + 1)) % len, by have := Nat.mod_lt (k0.val + (j.val + 1)) (by omega : 0 < len); omega⟩ : Fin (len + 1)) = 0 := by
          ext; dsimp
          have : k0.val + (j.val + 1) = (k0.val + j.val) + 1 := by omega
          rw [this, Nat.add_mod]
          by_cases h1' : len = 1
          · subst h1'; simp
          · rw [Nat.mod_eq_of_lt (by omega : 1 < len), hwrap, Nat.mod_self]
        rw [h1, h2, pd.vertex_last, pd.vertex_zero]
      · have hlt : (k0.val + j.val) % len + 1 < len := by omega
        exact congrArg pd.vertex (Fin.ext (by
          dsimp
          have heq : (k0.val + (j.val + 1)) % len = ((k0.val + j.val) % len + 1 % len) % len := by
            rw [show k0.val + (j.val + 1) = (k0.val + j.val) + 1 by omega, Nat.add_mod]
          rw [heq]
          by_cases h1' : len = 1
          · omega
          · rw [Nat.mod_eq_of_lt (by omega : 1 < len), Nat.mod_eq_of_lt hlt]))
    change pd.vertex ⟨(k0.val + (j.val + 1)) % len, _⟩ ∈ H.head _
    rwa [← hsucc]

omit [DecidableEq V] [DecidableEq ι] in
private lemma DirPathData.rotate_injective {H : DirHypergraph V ι} {x : V} {len : ℕ}
    (hlen : 1 ≤ len) (pd : H.DirPathData x x len) (k0 : Fin len)
    (hinj : Function.Injective pd.arcAt) :
    Function.Injective (pd.rotate hlen k0).arcAt := by
  intro a b hab
  have h1 := hinj hab
  have hmod : (k0.val + a.val) % len = (k0.val + b.val) % len := congrArg Fin.val h1
  have hlen_pos : 0 < len := by omega
  have ha := a.isLt
  have hb := b.isLt
  have hk := k0.isLt
  ext
  by_cases ha' : k0.val + a.val < len <;> by_cases hb' : k0.val + b.val < len
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod; omega
  · rw [Nat.mod_eq_of_lt ha',
      show k0.val + b.val = (k0.val + b.val - len) + len by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · rw [Nat.mod_eq_of_lt hb',
      show k0.val + a.val = (k0.val + a.val - len) + len by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · rw [show k0.val + a.val = (k0.val + a.val - len) + len by omega,
      show k0.val + b.val = (k0.val + b.val - len) + len by omega,
      Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega

omit [DecidableEq V] in
private lemma DirPathData.rotate_usedArcs {H : DirHypergraph V ι} {x : V} {len : ℕ}
    (hlen : 1 ≤ len) (pd : H.DirPathData x x len) (k0 : Fin len) :
    (pd.rotate hlen k0).usedArcs = pd.usedArcs := by
  ext e
  simp only [DirPathData.usedArcs, Finset.mem_image, Finset.mem_univ, true_and,
    DirPathData.rotate]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨_, hj⟩
  · rintro ⟨j, hj⟩
    let j' : Fin len := ⟨(j.val + len - k0.val) % len, Nat.mod_lt _ (by omega)⟩
    refine ⟨j', ?_⟩
    have : (⟨(k0.val + j'.val) % len, Nat.mod_lt _ (by omega)⟩ : Fin len) = j := by
      ext; dsimp [j']
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show k0.val + (j.val + len - k0.val) = j.val + len by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rw [this, hj]

/-- In a balanced subset `S` of arcs of a digraph, any vertex with an outgoing
arc in `S` lies on a simple closed directed walk of positive length using only
arcs in `S`. -/
private lemma exists_simple_closed_walk_in_set (Γ : DirHypergraph V ι)
    (hdig : Γ.IsDigraph) (S : Finset ι)
    (hbal : ∀ v, (S.filter fun e => v ∈ Γ.tail e).card = (S.filter fun e => v ∈ Γ.head e).card)
    {u : V} (hout : ∃ e ∈ S, u ∈ Γ.tail e) :
    ∃ (len : ℕ), 1 ≤ len ∧ ∃ pd : Γ.DirPathData u u len,
      Function.Injective pd.arcAt ∧ pd.usedArcs ⊆ S := by
  -- Consider all simple walks starting at `u` of length ≥ 1 using only arcs in `S`.
  let P : ℕ → Prop := fun len =>
    1 ≤ len ∧ ∃ (v : V) (pd : Γ.DirPathData u v len),
      Function.Injective pd.arcAt ∧ pd.usedArcs ⊆ S
  have hex : ∃ len, P len := by
    obtain ⟨e, heS, hu⟩ := hout
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hdig e).2
    have hw_mem : w ∈ Γ.head e := by rw [hw]; exact Finset.mem_singleton_self w
    refine ⟨1, le_refl 1, w,
      { vertex := fun k => if k.val = 0 then u else w
        arcAt := fun _ => e
        vertex_zero := by simp
        vertex_last := by simp
        mem_tail := fun k => by simp [hu]
        mem_head := fun k => by simp [hw_mem] },
      fun a b _ => Subsingleton.elim a b,
      by intro a ha; simp [DirPathData.usedArcs] at ha; rwa [ha]⟩
  have hbdd : ∀ len, P len → len ≤ S.card := by
    rintro len ⟨_, _, pd, hinj, hsub⟩
    calc len = pd.usedArcs.card := (pd.card_usedArcs_of_injective hinj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  classical
  have hm_mem : ∃ n, P n ∧ ∀ n', P n' → n' ≤ n := by
    let T := (Finset.range (S.card + 1)).filter P
    have hTne : T.Nonempty := by
      obtain ⟨n, hn⟩ := hex
      exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbdd n hn; omega), hn⟩⟩
    refine ⟨T.max' hTne, (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2, ?_⟩
    intro n' hn'
    exact Finset.le_max' T n'
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbdd n' hn'; omega), hn'⟩)
  obtain ⟨len, ⟨hlen, v, pd, hinj, hsub⟩, hmax⟩ := hm_mem
  have hv_eq : v = u := by
    by_contra hne
    -- Balance on `S \ usedArcs` shows `v` has an unused outgoing arc, contradicting maximality.
    have hubal := pd.used_balance hdig v
    simp only [ite_true, ite_eq_right hne, add_zero] at hubal
    have hout_eq : (S.filter fun e => v ∈ Γ.tail e).card =
        (pd.usedArcs.filter fun e => v ∈ Γ.tail e).card +
        ((S \ pd.usedArcs).filter fun e => v ∈ Γ.tail e).card := by
      have hdisj : Disjoint pd.usedArcs (S \ pd.usedArcs) := disjoint_sdiff_self_right
      rw [← Finset.union_sdiff_of_subset hsub, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      simp only [Finset.union_sdiff_of_subset hsub]
    have hin_eq : (S.filter fun e => v ∈ Γ.head e).card =
        (pd.usedArcs.filter fun e => v ∈ Γ.head e).card +
        ((S \ pd.usedArcs).filter fun e => v ∈ Γ.head e).card := by
      have hdisj : Disjoint pd.usedArcs (S \ pd.usedArcs) := disjoint_sdiff_self_right
      rw [← Finset.union_sdiff_of_subset hsub, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      simp only [Finset.union_sdiff_of_subset hsub]
    have hu_out := pd.usedArcs_filter_card hinj (fun e => v ∈ Γ.tail e)
    have hu_in := pd.usedArcs_filter_card hinj (fun e => v ∈ Γ.head e)
    have hrem_pos : 0 < ((S \ pd.usedArcs).filter fun e => v ∈ Γ.tail e).card := by
      have hb := hbal v
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hrem_pos
    obtain ⟨he_sdiff, hv_tail⟩ := Finset.mem_filter.mp he
    obtain ⟨heS, he_not_used⟩ := Finset.mem_sdiff.mp he_sdiff
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hdig e).2
    have hw_head : w ∈ Γ.head e := by rw [hw]; exact Finset.mem_singleton_self w
    let step : Γ.DirPathData v w 1 :=
      { vertex := fun k => if k.val = 0 then v else w
        arcAt := fun _ => e
        vertex_zero := by simp
        vertex_last := by simp
        mem_tail := fun k => by simp [hv_tail]
        mem_head := fun k => by simp [hw_head] }
    let pd' := pd.append step
    have hinj' : Function.Injective pd'.arcAt := by
      intro a b hab
      by_cases ha : a.val < len <;> by_cases hb : b.val < len
      · simp only [pd', DirPathData.append, ha, hb, ↓reduceDIte] at hab
        have hval : a.val = b.val := congrArg (Fin.val (n := len)) (hinj hab)
        exact Fin.ext hval
      · simp only [pd', DirPathData.append, ha, hb, ↓reduceDIte, step] at hab
        exact absurd (Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩) he_not_used
      · simp only [pd', DirPathData.append, ha, hb, ↓reduceDIte, step] at hab
        exact absurd (Finset.mem_image.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩) he_not_used
      · have ha' := a.isLt; have hb' := b.isLt; exact Fin.ext (by omega)
    have hsub' : pd'.usedArcs ⊆ S := by
      intro a ha
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
      dsimp only [pd', DirPathData.append, step]
      split_ifs with h
      · exact hsub (Finset.mem_image.mpr ⟨⟨k.val, h⟩, Finset.mem_univ _, rfl⟩)
      · exact heS
    have hle := hmax (len + 1) ⟨by omega, w, pd', hinj', hsub'⟩
    omega
  subst hv_eq
  exact ⟨len, hlen, pd, hinj, hsub⟩

/-- Theorem 6.1 (§6.3, p. 101): a connected digraph with nonempty vertex
set is Eulerian iff every vertex has positive degree equal to negative
degree. The `verts.Nonempty` hypothesis makes the book's standing
convention (p. 1: hypergraphs have nonempty vertex set) explicit. -/
@[bretto "B6.1-thm" (page := 101) (status := proved) (fidelity := strengthenedHyp)
  (note := "verts.Nonempty added (standing assumption); Hierholzer splicing proof via maximal simple closed walk")]
theorem isEulerian_iff_posDeg_eq_negDeg (Γ : DirHypergraph V ι)
    (hΓ : Γ.IsDigraph) (hconn : Γ.IsConnected) (hne : Γ.verts.Nonempty) :
    Γ.IsEulerian ↔ ∀ x ∈ Γ.verts, Γ.posDeg x = Γ.negDeg x := by
  constructor
  · rintro ⟨x, len, pd, hinj, hsurj⟩ y _
    have hused : pd.usedArcs = Finset.univ := by
      ext e; simp [DirPathData.usedArcs, hsurj e]
    have hbal := pd.used_balance hΓ y
    have h1 := pd.usedArcs_filter_card hinj (fun e => y ∈ Γ.tail e)
    have h2 := pd.usedArcs_filter_card hinj (fun e => y ∈ Γ.head e)
    rw [hused] at h1 h2
    simp only [posDeg, negDeg, tailStar, headStar]
    omega
  · intro hbal
    by_cases hι : IsEmpty ι
    · obtain ⟨x, _⟩ := hne
      exact ⟨x, 0,
        { vertex := fun _ => x
          arcAt := fun k => Fin.elim0 k
          vertex_zero := rfl
          vertex_last := rfl
          mem_tail := fun k => Fin.elim0 k
          mem_head := fun k => Fin.elim0 k },
        fun a => Fin.elim0 a,
        fun e => isEmptyElim e⟩
    · have hι_ne : Nonempty ι := not_isEmpty_iff.mp hι
      -- Consider all simple closed directed walks in Γ.
      let Q : ℕ → Prop := fun len =>
        ∃ (x : V) (pd : Γ.DirPathData x x len), Function.Injective pd.arcAt
      have hQ_ex : ∃ len, Q len := by
        obtain ⟨x, _⟩ := hne
        exact ⟨0, x,
          { vertex := fun _ => x
            arcAt := fun k => Fin.elim0 k
            vertex_zero := rfl
            vertex_last := rfl
            mem_tail := fun k => Fin.elim0 k
            mem_head := fun k => Fin.elim0 k },
          fun a => Fin.elim0 a⟩
      have hQ_bdd : ∀ len, Q len → len ≤ Fintype.card ι := by
        rintro len ⟨_, pd, hinj⟩
        calc len = pd.usedArcs.card := (pd.card_usedArcs_of_injective hinj).symm
          _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card ι := Finset.card_univ
      classical
      have hm_mem : ∃ len, Q len ∧ ∀ len', Q len' → len' ≤ len := by
        let T := (Finset.range (Fintype.card ι + 1)).filter Q
        have hTne : T.Nonempty := by
          obtain ⟨n, hn⟩ := hQ_ex
          exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hQ_bdd n hn; omega), hn⟩⟩
        refine ⟨T.max' hTne, (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2, ?_⟩
        intro n' hn'
        exact Finset.le_max' T n'
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hQ_bdd n' hn'; omega), hn'⟩)
      obtain ⟨len, ⟨x, pd, hinj⟩, hmax⟩ := hm_mem
      have hsurj : Function.Surjective pd.arcAt := by
        by_contra hnsurj
        simp only [Function.Surjective, not_forall, not_exists] at hnsurj
        obtain ⟨e0, he0⟩ := hnsurj
        let S : Finset ι := Finset.univ \ pd.usedArcs
        have he0S : e0 ∈ S := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          intro hmem
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
          exact he0 k hk
        have hSbal : ∀ v, (S.filter fun e => v ∈ Γ.tail e).card =
            (S.filter fun e => v ∈ Γ.head e).card := by
          intro v
          by_cases hv : v ∈ Γ.verts
          · have hbv := hbal v hv
            have hp := pd.used_balance hΓ v
            have hu1 := pd.usedArcs_filter_card hinj (fun e => v ∈ Γ.tail e)
            have hu2 := pd.usedArcs_filter_card hinj (fun e => v ∈ Γ.head e)
            have hdisj : Disjoint pd.usedArcs S := disjoint_sdiff_self_right
            have hunion : pd.usedArcs ∪ S = Finset.univ :=
              Finset.union_sdiff_of_subset (Finset.subset_univ _)
            have hout_eq : Γ.posDeg v =
                (pd.usedArcs.filter fun e => v ∈ Γ.tail e).card +
                (S.filter fun e => v ∈ Γ.tail e).card := by
              rw [posDeg, tailStar, ← hunion, Finset.filter_union,
                Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
            have hin_eq : Γ.negDeg v =
                (pd.usedArcs.filter fun e => v ∈ Γ.head e).card +
                (S.filter fun e => v ∈ Γ.head e).card := by
              rw [negDeg, headStar, ← hunion, Finset.filter_union,
                Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
            omega
          · have hno1 : ∀ e, v ∉ Γ.tail e := fun e h => hv (Γ.tail_subset_verts e h)
            have hno2 : ∀ e, v ∉ Γ.head e := fun e h => hv (Γ.head_subset_verts e h)
            simp [hno1, hno2]
        -- Case 1: len = 0, pick a vertex in e0 and find a cycle in S = univ.
        by_cases hlen0 : len = 0
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [(hΓ e0).1]; exact Nat.zero_lt_one)
          obtain ⟨m, hm, pd', hinj', _⟩ :=
            exists_simple_closed_walk_in_set Γ hΓ S hSbal ⟨e0, he0S, hu⟩
          have := hmax m ⟨u, pd', hinj'⟩
          omega
        -- Case 2: len ≥ 1, use connectedness to find a vertex on pd incident to some arc in S.
        · have hlen_pos : 1 ≤ len := by omega
          have htouch : ∃ (k : Fin len) (e : ι), e ∈ S ∧
              (pd.vertex k.castSucc ∈ Γ.tail e ∨ pd.vertex k.castSucc ∈ Γ.head e) := by
            obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by rw [(hΓ e0).1]; exact Nat.zero_lt_one)
            have hxu0 : ∃ n, Γ.underlying.WalkIn n x u0 :=
              hconn x (by rw [← pd.vertex_zero]; exact Γ.tail_subset_verts (pd.arcAt ⟨0, hlen_pos⟩) (pd.mem_tail ⟨0, hlen_pos⟩))
                u0 (Γ.tail_subset_verts e0 hu0)
            obtain ⟨n, hw⟩ := hxu0
            -- Walk from x (on pd) to u0 (in e0 ∈ S), stop at the first arc in S.
            have hwalk_find : ∀ {m : ℕ} {a b : V}, Γ.underlying.WalkIn m a b →
                (∃ k : Fin len, pd.vertex k.castSucc = a) →
                (∃ e ∈ S, b ∈ Γ.tail e ∨ b ∈ Γ.head e) →
                ∃ (k : Fin len) (e : ι), e ∈ S ∧
                  (pd.vertex k.castSucc ∈ Γ.tail e ∨ pd.vertex k.castSucc ∈ Γ.head e) := by
              intro m a b hw'
              induction hw' with
              | zero =>
                  rintro ⟨k, rfl⟩ ⟨e, heS, he_mem⟩
                  exact ⟨k, e, heS, he_mem⟩
              | @succ m' c' a' b' hadj _ ih =>
                  rintro ⟨k, rfl⟩ hb_in
                  obtain ⟨e, he1, he2⟩ := hadj
                  by_cases heS : e ∈ S
                  · refine ⟨k, e, heS, ?_⟩
                    simpa [underlying, hyperarc, Finset.mem_union] using he1
                  · have he_used : e ∈ pd.usedArcs := by
                      by_contra hnot
                      exact heS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
                    obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp he_used
                    have hc_on : ∃ k2 : Fin len, pd.vertex k2.castSucc = c' := by
                      simp only [underlying, hyperarc, Finset.mem_union] at he2
                      rcases he2 with hct | hch
                      · have hc_eq : c' = pd.vertex k'.castSucc := by
                          rw [← hk'] at hct
                          obtain ⟨w, hw'⟩ := Finset.card_eq_one.mp (hΓ (pd.arcAt k')).1
                          have h1 : c' = w := by rw [hw', Finset.mem_singleton] at hct; exact hct
                          have h2 : pd.vertex k'.castSucc = w := by
                            have := pd.mem_tail k'; rw [hw', Finset.mem_singleton] at this; exact this
                          exact h1.trans h2.symm
                        exact ⟨k', hc_eq.symm⟩
                      · have hc_eq : c' = pd.vertex k'.succ := by
                          rw [← hk'] at hch
                          obtain ⟨w, hw'⟩ := Finset.card_eq_one.mp (hΓ (pd.arcAt k')).2
                          have h1 : c' = w := by rw [hw', Finset.mem_singleton] at hch; exact hch
                          have h2 : pd.vertex k'.succ = w := by
                            have := pd.mem_head k'; rw [hw', Finset.mem_singleton] at this; exact this
                          exact h1.trans h2.symm
                        by_cases hlast : k'.val + 1 = len
                        · refine ⟨⟨0, hlen_pos⟩, ?_⟩
                          calc pd.vertex (⟨0, hlen_pos⟩ : Fin len).castSucc
                              = pd.vertex 0 := rfl
                            _ = x := pd.vertex_zero
                            _ = pd.vertex (Fin.last len) := pd.vertex_last.symm
                            _ = pd.vertex k'.succ := by rw [show k'.succ = Fin.last len by ext; exact hlast]
                            _ = c' := hc_eq.symm
                        · exact ⟨⟨k'.val + 1, by omega⟩, by simpa [Fin.castSucc, Fin.succ] using hc_eq.symm⟩
                    exact ih hc_on hb_in
            exact hwalk_find hw ⟨⟨0, hlen_pos⟩, pd.vertex_zero⟩ ⟨e0, he0S, Or.inl hu0⟩
          obtain ⟨k0, e, heS, he_mem⟩ := htouch
          let u := pd.vertex k0.castSucc
          have hu_out : ∃ e' ∈ S, u ∈ Γ.tail e' := by
            rcases he_mem with ht | hh
            · exact ⟨e, heS, ht⟩
            · have hpos : 0 < (S.filter fun e' => u ∈ Γ.head e').card :=
                Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hh⟩⟩
              rw [← hSbal u] at hpos
              obtain ⟨e', he'⟩ := Finset.card_pos.mp hpos
              exact ⟨e', (Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2⟩
          obtain ⟨m, hm, pd', hinj', hsub'⟩ :=
            exists_simple_closed_walk_in_set Γ hΓ S hSbal hu_out
          let pd_rot := pd.rotate hlen_pos k0
          have hrot_inj := pd.rotate_injective hlen_pos k0 hinj
          have hrot_used := pd.rotate_usedArcs hlen_pos k0
          let pd_splice := pd_rot.append pd'
          have hsplice_inj : Function.Injective pd_splice.arcAt := by
            intro a b hab
            by_cases ha : a.val < len <;> by_cases hb : b.val < len
            · simp only [pd_splice, DirPathData.append, ha, hb, ↓reduceDIte] at hab
              have hval : a.val = b.val := by
                have := congrArg Fin.val (hrot_inj hab); exact this
              exact Fin.ext hval
            · simp only [pd_splice, DirPathData.append, ha, hb, ↓reduceDIte] at hab
              have h1 : pd_rot.arcAt ⟨a.val, ha⟩ ∈ pd.usedArcs := by
                rw [← hrot_used]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
              have h2 : pd'.arcAt ⟨b.val - len, by omega⟩ ∈ S :=
                hsub' (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
              rw [hab] at h1
              exact absurd h1 (Finset.mem_sdiff.mp h2).2
            · simp only [pd_splice, DirPathData.append, ha, hb, ↓reduceDIte] at hab
              have h1 : pd'.arcAt ⟨a.val - len, by omega⟩ ∈ S :=
                hsub' (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
              have h2 : pd_rot.arcAt ⟨b.val, hb⟩ ∈ pd.usedArcs := by
                rw [← hrot_used]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
              rw [← hab] at h2
              exact absurd h2 (Finset.mem_sdiff.mp h1).2
            · simp only [pd_splice, DirPathData.append, ha, hb, ↓reduceDIte] at hab
              have := hinj' hab
              have := congrArg Fin.val this; dsimp at this; ext; omega
          have := hmax (len + m) ⟨u, pd_splice, hsplice_inj⟩
          omega
      exact ⟨x, len, pd, hinj, hsurj⟩

/-- Proposition 6.4 (§6.3, p. 104): for a linear dirhypergraph whose line
digraph is connected, if every hyperarc balances
`∑_{x∈e⁺} d⁻(x) = ∑_{x∈e⁻} d⁺(x)`, then `L(H)` is Eulerian.
Connectedness of `L(H)` is required (see `docs/ERRATA.md` E16), and
`Nonempty ι` makes the standing nonempty-edge convention explicit. -/
@[bretto "B6.4-prop" (page := 104) (status := proved) (fidelity := corrected)
  (note := "connectedness of L(H) added (ERRATA E16); Nonempty ι added (standing assumption); corollary of Thm 6.1")]
theorem lineDigraph_isEulerian_of_linear (H : DirHypergraph V ι)
    (hι : Nonempty ι) (hlin : H.IsLinear) (hconn : H.lineDigraph.IsConnected)
    (hbal : ∀ e, (∑ x ∈ H.tail e, H.negDeg x) = ∑ x ∈ H.head e, H.posDeg x) :
    H.lineDigraph.IsEulerian := by
    have hι_ne : Nonempty ι := hι
    have hdig : H.lineDigraph.IsDigraph := fun _ =>
      ⟨Finset.card_singleton _, Finset.card_singleton _⟩
    have hne : H.lineDigraph.verts.Nonempty := by
      obtain ⟨i⟩ := hι_ne; exact ⟨i, Finset.mem_univ i⟩
    rw [isEulerian_iff_posDeg_eq_negDeg H.lineDigraph hdig hconn hne]
    intro e _
    -- Expand ∑ x ∈ H.head e, H.posDeg x as ∑ j, |H.head e ∩ H.tail j|.
    have hsum_pos : (∑ x ∈ H.head e, H.posDeg x) =
        ∑ j : ι, (H.head e ∩ H.tail j).card := by
      have : ∀ x, H.posDeg x = ∑ j : ι, if x ∈ H.tail j then 1 else 0 := by
        intro x; rw [posDeg, tailStar, Finset.card_filter]
      simp_rw [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.card_filter]
      exact congrArg Finset.card (by ext x; simp [Finset.mem_inter])
    have hsum_neg : (∑ x ∈ H.tail e, H.negDeg x) =
        ∑ j : ι, (H.head j ∩ H.tail e).card := by
      have : ∀ x, H.negDeg x = ∑ j : ι, if x ∈ H.head j then 1 else 0 := by
        intro x; rw [negDeg, headStar, Finset.card_filter]
      simp_rw [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.card_filter]
      exact congrArg Finset.card (by ext x; simp [Finset.mem_inter, and_comm])
    -- Split off j = e, where both sums have |H.head e ∩ H.tail e|.
    have hpos_split : (∑ j : ι, (H.head e ∩ H.tail j).card) =
        (H.head e ∩ H.tail e).card +
        ((Finset.univ.erase e).filter fun j => (H.head e ∩ H.tail j).Nonempty).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
      congr 1
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne' : e ≠ j := (Finset.ne_of_mem_erase hj).symm
      by_cases hne_inter : (H.head e ∩ H.tail j).Nonempty
      · simp only [hne_inter, ↓reduceIte]
        have hle : (H.head e ∩ H.tail j).card ≤ 1 := by
          calc (H.head e ∩ H.tail j).card
              ≤ (H.hyperarc e ∩ H.hyperarc j).card := by
                refine Finset.card_le_card fun x hx => ?_
                obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
                exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h1, Finset.mem_union_left _ h2⟩
            _ ≤ 1 := hlin e j hne'
        have hge : 1 ≤ (H.head e ∩ H.tail j).card := Finset.card_pos.mpr hne_inter
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hne_inter]
    have hneg_split : (∑ j : ι, (H.head j ∩ H.tail e).card) =
        (H.head e ∩ H.tail e).card +
        ((Finset.univ.erase e).filter fun j => (H.head j ∩ H.tail e).Nonempty).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
      congr 1
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne' : j ≠ e := Finset.ne_of_mem_erase hj
      by_cases hne_inter : (H.head j ∩ H.tail e).Nonempty
      · simp only [hne_inter, ↓reduceIte]
        have hle : (H.head j ∩ H.tail e).card ≤ 1 := by
          calc (H.head j ∩ H.tail e).card
              ≤ (H.hyperarc j ∩ H.hyperarc e).card := by
                refine Finset.card_le_card fun x hx => ?_
                obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
                exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h1, Finset.mem_union_left _ h2⟩
            _ ≤ 1 := hlin j e hne'
        have hge : 1 ≤ (H.head j ∩ H.tail e).card := Finset.card_pos.mpr hne_inter
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hne_inter]
    have hlin_eq : ((Finset.univ.erase e).filter fun j => (H.head e ∩ H.tail j).Nonempty).card =
        ((Finset.univ.erase e).filter fun j => (H.head j ∩ H.tail e).Nonempty).card := by
      have := hbal e; omega
    -- Relate L(H).posDeg e and L(H).negDeg e to the same filtered sets (plus the self-loop).
    have hLpos : H.lineDigraph.posDeg e =
        (Finset.univ.filter fun j : ι => (H.head e ∩ H.tail j).Nonempty).card := by
      refine Finset.card_bij (fun p _ => p.val.2) ?_ ?_ ?_
      · intro p hp
        have h1 : p.val.1 = e := (by simpa [tailStar, lineDigraph] using hp : e = p.val.1).symm
        have h2 := (Finset.mem_filter.mp p.property).2
        rw [h1] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro p1 hp1 p2 hp2 hval
        have h1 : p1.val.1 = e := (by simpa [tailStar, lineDigraph] using hp1 : e = p1.val.1).symm
        have h2 : p2.val.1 = e := (by simpa [tailStar, lineDigraph] using hp2 : e = p2.val.1).symm
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) hval)
      · intro j hj
        have h2 := (Finset.mem_filter.mp hj).2
        exact ⟨⟨(e, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩,
          by simp [tailStar, lineDigraph], rfl⟩
    have hLneg : H.lineDigraph.negDeg e =
        (Finset.univ.filter fun j : ι => (H.head j ∩ H.tail e).Nonempty).card := by
      refine Finset.card_bij (fun p _ => p.val.1) ?_ ?_ ?_
      · intro p hp
        have h1 : p.val.2 = e := (by simpa [headStar, lineDigraph] using hp : e = p.val.2).symm
        have h2 := (Finset.mem_filter.mp p.property).2
        rw [h1] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro p1 hp1 p2 hp2 hval
        have h1 : p1.val.2 = e := (by simpa [headStar, lineDigraph] using hp1 : e = p1.val.2).symm
        have h2 : p2.val.2 = e := (by simpa [headStar, lineDigraph] using hp2 : e = p2.val.2).symm
        exact Subtype.ext (Prod.ext hval (h1.trans h2.symm))
      · intro j hj
        have h2 := (Finset.mem_filter.mp hj).2
        exact ⟨⟨(j, e), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩,
          by simp [headStar, lineDigraph], rfl⟩
    rw [hLpos, hLneg]
    have hs1 : (Finset.univ.filter fun j : ι => (H.head e ∩ H.tail j).Nonempty).card =
        (if (H.head e ∩ H.tail e).Nonempty then 1 else 0) +
        ((Finset.univ.erase e).filter fun j => (H.head e ∩ H.tail j).Nonempty).card := by
      rw [Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ e), ← Finset.card_filter]
    have hs2 : (Finset.univ.filter fun j : ι => (H.head j ∩ H.tail e).Nonempty).card =
        (if (H.head e ∩ H.tail e).Nonempty then 1 else 0) +
        ((Finset.univ.erase e).filter fun j => (H.head j ∩ H.tail e).Nonempty).card := by
      rw [Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ e), ← Finset.card_filter]
    omega

omit [DecidableEq ι] in
/-- Lemma 6.2 (§6.3, p. 103): a dirhypergraph with at least one hyperarc is
Eulerian iff its line digraph `L(H)` is Hamiltonian. -/
@[bretto "B6.2-lemma" (page := 103) (status := proved) (fidelity := strengthenedHyp)
  (note := "IsHamiltonian requires 1 <= len; Nonempty ι added (standing assumption)")]
theorem isEulerian_iff_lineDigraph_isHamiltonian (H : DirHypergraph V ι)
    (_hne : H.HasNonemptyLimbs) (hι : Nonempty ι) :
    H.IsEulerian ↔ H.lineDigraph.IsHamiltonian := by
  constructor
  · rintro ⟨x, len, pd, hinj, hsurj⟩
    have hlen : 1 ≤ len := by
      obtain ⟨i0⟩ := hι
      obtain ⟨k, _⟩ := hsurj i0
      have := k.isLt; omega
    let vtx : Fin (len + 1) → ι := fun k => pd.arcAt ⟨k.val % len, Nat.mod_lt _ (by omega)⟩
    have hvtx_inter : ∀ k : Fin len, (H.head (vtx k.castSucc) ∩ H.tail (vtx k.succ)).Nonempty := by
      intro k
      refine ⟨pd.vertex k.succ, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · have h0 : k.val % len = k.val := Nat.mod_eq_of_lt k.isLt
        simpa [vtx, h0] using pd.mem_head k
      · by_cases hlast : k.val + 1 = len
        · have hmod : (k.val + 1) % len = 0 := by rw [hlast, Nat.mod_self]
          have hveq : pd.vertex k.succ = pd.vertex (⟨0, hlen⟩ : Fin len).castSucc := by
            have hk : k.succ = Fin.last len := by ext; exact hlast
            calc pd.vertex k.succ = pd.vertex (Fin.last len) := by rw [hk]
              _ = x := pd.vertex_last
              _ = pd.vertex 0 := pd.vertex_zero.symm
              _ = pd.vertex (⟨0, hlen⟩ : Fin len).castSucc := rfl
          simpa [vtx, hmod, hveq] using pd.mem_tail ⟨0, hlen⟩
        · have hlt' : k.val + 1 < len := by omega
          have hmod : (k.val + 1) % len = k.val + 1 := Nat.mod_eq_of_lt hlt'
          have hveq : pd.vertex k.succ = pd.vertex (⟨k.val + 1, hlt'⟩ : Fin len).castSucc := by
            congr 1
          have hidx : (⟨k.succ.val % len, Nat.mod_lt _ (by omega)⟩ : Fin len) = ⟨k.val + 1, hlt'⟩ :=
            Fin.ext hmod
          dsimp only [vtx]
          rw [hidx, hveq]
          exact pd.mem_tail ⟨k.val + 1, hlt'⟩
    let lpd : H.lineDigraph.DirPathData (vtx 0) (vtx 0) len :=
      { vertex := vtx
        arcAt := fun k => ⟨(vtx k.castSucc, vtx k.succ),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvtx_inter k⟩⟩
        vertex_zero := rfl
        vertex_last := by
          simp only [vtx, Fin.val_last, Nat.mod_self, Fin.val_zero, Nat.zero_mod]
        mem_tail := fun _ => Finset.mem_singleton_self _
        mem_head := fun _ => Finset.mem_singleton_self _ }
    refine ⟨vtx 0, len, hlen, lpd, ?_, ?_⟩
    · intro a b hab
      have hmod : a.val % len = b.val % len := congrArg Fin.val (hinj hab)
      have ha := a.isLt; have hb := b.isLt
      by_cases ha' : a.val < len <;> by_cases hb' : b.val < len
      · left; ext; rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod; exact hmod
      · right; left
        have hb_eq : b.val = len := by omega
        rw [Nat.mod_eq_of_lt ha', hb_eq, Nat.mod_self] at hmod
        exact ⟨by ext; exact hmod, by ext; exact hb_eq⟩
      · right; right
        have ha_eq : a.val = len := by omega
        rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb'] at hmod
        exact ⟨by ext; exact ha_eq, by ext; exact hmod.symm⟩
      · left; ext; omega
    · intro i _
      obtain ⟨k, hk⟩ := hsurj i
      exact ⟨k.castSucc, by simp [lpd, vtx, Nat.mod_eq_of_lt k.isLt, hk]⟩
  · rintro ⟨i0, len, hlen, lpd, hdist, hcov⟩
    have hw : ∀ k : Fin len, ∃ v, v ∈ H.head (lpd.vertex k.castSucc) ∧
        v ∈ H.tail (lpd.vertex k.succ) := by
      intro k
      have h1 : lpd.vertex k.castSucc = (lpd.arcAt k).val.1 := by
        simpa [lineDigraph] using lpd.mem_tail k
      have h2 : lpd.vertex k.succ = (lpd.arcAt k).val.2 := by
        simpa [lineDigraph] using lpd.mem_head k
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp (lpd.arcAt k).property).2
      rw [← h1, ← h2] at hv
      exact ⟨v, Finset.mem_inter.mp hv⟩
    choose w hw_head hw_tail using hw
    -- Vertex k is w((k + len - 1) % len), which lies in head(arcAt(k-1)) ∩ tail(arcAt(k)).
    let vtx : Fin (len + 1) → V := fun k => w ⟨(k.val + len - 1) % len, Nat.mod_lt _ (by omega)⟩
    let pd : H.DirPathData (vtx 0) (vtx 0) len :=
      { vertex := vtx
        arcAt := fun k => lpd.vertex k.castSucc
        vertex_zero := rfl
        vertex_last := by
          dsimp only [vtx]
          congr 1; ext; dsimp
          rw [show len + len - 1 = (len - 1) + len by omega, Nat.add_mod_right,
            show 0 + len - 1 = len - 1 by omega]
        mem_tail := fun k => by
          have ht := hw_tail ⟨(k.val + len - 1) % len, Nat.mod_lt _ (by omega)⟩
          have hveq : lpd.vertex (⟨(k.val + len - 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len).succ =
              lpd.vertex k.castSucc := by
            by_cases hk0 : k.val = 0
            · have hm : (k.val + len - 1) % len = len - 1 := by
                rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)]
              have h1 : (⟨(k.val + len - 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len).succ =
                  Fin.last len := by ext; simp [hm]; omega
              have h2 : k.castSucc = 0 := by ext; exact hk0
              rw [h1, h2, lpd.vertex_last, lpd.vertex_zero]
            · have hm : (k.val + len - 1) % len = k.val - 1 := by
                rw [show k.val + len - 1 = (k.val - 1) + len by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              congr 1; ext; dsimp; omega
          rwa [hveq] at ht
        mem_head := fun k => by
          have hh := hw_head k
          have hidx : (⟨((k.succ).val + len - 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len) = k := by
            ext; dsimp
            rw [show k.val + 1 + len - 1 = k.val + len by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt k.isLt]
          dsimp only [vtx]
          rwa [hidx] }
    refine ⟨vtx 0, len, pd, ?_, ?_⟩
    · intro a b hab
      rcases hdist a.castSucc b.castSucc hab with h | ⟨_, hlast⟩ | ⟨hlast, _⟩
      · simp only [Fin.ext_iff, Fin.val_castSucc] at h ⊢; exact h
      · exfalso; have := congrArg Fin.val hlast; simp at this; omega
      · exfalso; have := congrArg Fin.val hlast; simp at this; omega
    · intro i
      obtain ⟨k, hk⟩ := hcov i (Finset.mem_univ i)
      by_cases hlast : k.val = len
      · refine ⟨⟨0, hlen⟩, ?_⟩
        have hk_eq : k = Fin.last len := by ext; exact hlast
        rw [hk_eq, lpd.vertex_last, ← lpd.vertex_zero] at hk
        exact hk
      · exact ⟨⟨k.val, by omega⟩, hk⟩

end DirHypergraph

end Bretto
