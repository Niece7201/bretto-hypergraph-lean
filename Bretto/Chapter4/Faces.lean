import Bretto.Chapter4.Basic
import Bretto.Meta.Tag

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chapter 4, §4.6: combinatorial embeddings, faces and Euler's formula

A combinatorial embedding (hypermap) of a hypergraph: cyclic orders of the
incidences at every vertex and at every hyperedge. Faces are the orbits of the
face permutation `rotE * rotV`; this is the dart/rotation-system model behind
Bretto's proof of Proposition 4.13, where the faces of `H` are the faces of the
incidence graph embedding (Lemma 4.4).

The topological statement `HasIncidencePlanarEmbedding` of `Basic.lean` defines
planarity through continuous curves in the plane (Theorem 4.14(iii)). This file
is the combinatorial counterpart: `IsSphereEmbedding` records the Euler
condition of a cellular embedding of the incidence graph on the sphere, and
Proposition 4.13 (with the E14 connectedness correction) is proved from it.
Extracting a rotation system from a planar curve drawing is not formalised.
-/

namespace Bretto

universe u v

namespace MultiHypergraph

variable {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]

/-- The incidence (half-edge) set of a hypergraph: one dart per
vertex-hyperedge incidence. -/
abbrev Incidence (H : MultiHypergraph V ι) := Σ i : ι, ↥(H.edge i)

omit [DecidableEq V] in
/-- The incidence set is the sum of the hyperedge sizes. -/
theorem card_incidence (H : MultiHypergraph V ι) :
    Fintype.card H.Incidence = ∑ i, (H.edge i).card := by
  simp [Incidence]

/-- A combinatorial embedding (hypermap) of a hypergraph: cyclic orders of
the incidences at every vertex and at every hyperedge. This is the hypermap
`(σ, α, τ)` of the incidence graph, with the edge-involution collapsed. -/
structure Hypermap (H : MultiHypergraph V ι) where
  rotV : Equiv.Perm H.Incidence
  rotE : Equiv.Perm H.Incidence
  rotV_fiber : ∀ d, (rotV d).2.1 = d.2.1
  rotE_fiber : ∀ d, (rotE d).1 = d.1
  rotV_isCycle : ∀ v, rotV.IsCycleOn {d : H.Incidence | d.2.1 = v}
  rotE_isCycle : ∀ i, rotE.IsCycleOn {d : H.Incidence | d.1 = i}

/-- Number of orbits (cycles, including fixed points) of a permutation. -/
noncomputable def orbitCount {α : Type*} [Fintype α] (p : Equiv.Perm α) : ℕ := by
  classical
  exact Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p))

/-- An orbit count is positive as soon as the underlying type is nonempty. -/
theorem orbitCount_pos {α : Type*} [Fintype α] (p : Equiv.Perm α) [Nonempty α] :
    0 < orbitCount p := by
  classical
  unfold orbitCount
  have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid p)) :=
    ⟨Quotient.mk _ (Classical.arbitrary α)⟩
  exact Nat.card_pos

/-- The face permutation of a combinatorial embedding: alternate the rotation
at a vertex and the rotation at a hyperedge. -/
def Hypermap.facePerm {H : MultiHypergraph V ι} (M : Hypermap H) : Equiv.Perm H.Incidence :=
  M.rotE * M.rotV

/-- The number of faces of the embedding. -/
noncomputable def Hypermap.faceCount {H : MultiHypergraph V ι} (M : Hypermap H) : ℕ :=
  orbitCount M.facePerm

/-- The Euler characteristic of the incidence graph embedding:
`(n + m) - ∑ |e_i| + f`. -/
noncomputable def Hypermap.eulerChar {H : MultiHypergraph V ι} (M : Hypermap H) : ℤ :=
  (H.verts.card : ℤ) + (H.size : ℤ) - (∑ i, ((H.edge i).card : ℤ)) +
    (M.faceCount : ℤ)

/-- A cellular embedding of the incidence graph on the sphere: Euler
characteristic `2` in every connected component. -/
def Hypermap.IsSphereEmbedding {H : MultiHypergraph V ι} (M : Hypermap H) : Prop :=
  M.eulerChar = 2 * (H.components.card : ℤ)

/-- The number of faces of the plane embedding: in the plane the outer faces of
the components are identified, so `f_plane = f_sphere - c + 1`. -/
noncomputable def Hypermap.planeFaceCount {H : MultiHypergraph V ι} (M : Hypermap H) : ℕ :=
  M.faceCount - H.components.card + 1

omit [DecidableEq V] in
/-- Proposition 4.13 (§4.6, p. 81), first display, with the E14 correction:
for a hypergraph embedded in the plane with `f` faces,
`n - ∑ (|e_i| - 1) + f = 1 + c` where `c` is the number of components
(the book prints `= 2`, valid only when connected). Here faces are the
rotation-system faces of a combinatorial embedding; `hle` records that the
sphere faces cover the components. -/
@[bretto "B4.13-prop" (page := 81) (status := proved) (fidelity := corrected)
  (note := "E14: printed = 2 corrected to 1 + c; combinatorial rotation-system faces, topological extraction not formalised")]
theorem Hypermap.plane_euler {H : MultiHypergraph V ι} (M : Hypermap H) (h : M.IsSphereEmbedding)
    (hle : H.components.card ≤ M.faceCount) :
    (H.verts.card : ℤ) - (∑ i, ((H.edge i).card : ℤ) - (H.size : ℤ)) +
        (M.planeFaceCount : ℤ) = 1 + (H.components.card : ℤ) := by
  have hplane : (M.planeFaceCount : ℤ) =
      (M.faceCount : ℤ) - (H.components.card : ℤ) + 1 := by
    unfold Hypermap.planeFaceCount
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hle]
  have h' : (H.verts.card : ℤ) + (H.size : ℤ) -
      (∑ i, ((H.edge i).card : ℤ)) + (M.faceCount : ℤ) =
      2 * (H.components.card : ℤ) := h
  rw [hplane]
  linarith

/-- Proposition 4.13 (§4.6, p. 81), second display (E14-corrected): in terms of
the star cardinalities, `m - ∑ (|H(x_j)| - 1) + f = 1 + c`. -/
@[bretto "B4.13-prop-star" (page := 81) (status := proved) (fidelity := corrected)
  (note := "E14: printed = 2 corrected to 1 + c; equivalent to the first display by ∑|H(x)| = ∑|e_i|")]
theorem Hypermap.plane_euler_star {H : MultiHypergraph V ι} (M : Hypermap H) (h : M.IsSphereEmbedding)
    (hle : H.components.card ≤ M.faceCount) :
    (H.size : ℤ) - (∑ x ∈ H.verts, ((H.star x).card : ℤ) - (H.verts.card : ℤ)) +
        (M.planeFaceCount : ℤ) = 1 + (H.components.card : ℤ) := by
  have h1 := M.plane_euler h hle
  have hstar : (∑ x ∈ H.verts, ((H.star x).card : ℤ)) =
      ∑ i, ((H.edge i).card : ℤ) := by
    exact_mod_cast sum_star_card_eq_sum_edge_card H
  rw [← hstar] at h1
  linarith

omit [DecidableEq V] in
/-- Proposition 4.13 (§4.6, p. 81) for a connected hypergraph, in the book's
printed shape `= 2`. The book's standing assumptions (nonempty vertices,
nonempty edges, no isolated vertex) give the dart set and make the outer-face
bookkeeping of E14 trivial: `f_plane = f_sphere`. -/
@[bretto "B4.13-prop-connected" (page := 81) (status := proved) (fidelity := faithful)
  (note := "connected case: book prints = 2; E14 correction trivial here")]
theorem Hypermap.plane_euler_connected {H : MultiHypergraph V ι} (M : Hypermap H) (h : M.IsSphereEmbedding)
    (hconn : H.IsConnected) (hv : H.verts.Nonempty) (hd : Nonempty H.Incidence) :
    (H.verts.card : ℤ) - (∑ i, ((H.edge i).card : ℤ) - (H.size : ℤ)) +
        (M.faceCount : ℤ) = 2 := by
  classical
  let : DecidableEq (Quotient H.sameComponentSetoid) := Classical.decEq _
  have hc1 : H.components.card = 1 := by
    obtain ⟨x0, hx0⟩ := hv
    have himg : H.components = {Quotient.mk H.sameComponentSetoid x0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      constructor
      · exact Finset.mem_image.mpr ⟨x0, hx0, rfl⟩
      · intro q hq
        obtain ⟨x, hx, hq⟩ := Finset.mem_image.mp hq
        rw [← hq]
        exact Quotient.sound (hconn x hx x0 hx0)
    rw [himg, Finset.card_singleton]
  have hF1 : 1 ≤ M.faceCount := by
    have := hd
    exact orbitCount_pos M.facePerm
  have hplane : M.planeFaceCount = M.faceCount := by
    unfold Hypermap.planeFaceCount
    rw [hc1, Nat.sub_add_cancel hF1]
  have h := M.plane_euler h (by omega)
  rw [hplane, hc1] at h
  push_cast at h
  linarith

end MultiHypergraph

end Bretto
