import Bretto.Core
import Bretto.Meta.Tag

set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Chapter 1: algebraic definitions (§§1.3.1–1.3.3)

Definitions for matrices/entropy, similarity/kernel, and morphisms (§1.3),
split out of the former `Bretto/Defs.lean`; see `Bretto/Core.lean` for
§§1.1–1.2. Declaration names are unchanged.
-/

namespace Bretto

universe u v w

namespace MultiHypergraph

variable {V : Type u} {ι : Type v} [Fintype ι]

section FinsetViews

variable [DecidableEq V]

/-! ### §1.3.1 Matrices, hypergraphs and entropy -/

/-- Entry `a_{x,y}` of the adjacency matrix (§1.3.1, p. 8): number of hyperedges
containing both `x` and `y`, with zero diagonal. -/
def adjEntry (H : MultiHypergraph V ι) (x y : V) : ℕ :=
  if x = y then 0
  else (Finset.univ.filter fun i => x ∈ H.edge i ∧ y ∈ H.edge i).card

/-- The adjacency entry is symmetric in the vertices (§1.3.1, p. 8). -/
theorem adjEntry_symm (H : MultiHypergraph V ι) (x y : V) :
    H.adjEntry x y = H.adjEntry y x := by
  unfold adjEntry
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun hyx => h hyx.symm]
    congr 1
    apply Finset.filter_congr
    intro i _
    exact and_comm

/-- The weighted degree `D(x) = ∑_{y∈V} a_{x,y}` of §1.3.1 (p. 8) — not the
star degree `degree`. -/
def adjDegree (H : MultiHypergraph V ι) (x : V) : ℕ :=
  ∑ y ∈ H.verts, H.adjEntry x y

/-- The incidence matrix (p. 7): rows indexed by an enumeration of the vertex
finset, columns by an enumeration of the edge indices; entry `1` iff the vertex
lies in the edge. Bretto assumes no isolated vertex for this definition. -/
def incidenceMatrix (H : MultiHypergraph V ι) {n : ℕ} (ev : Fin n ≃ V)
    (_hv : ∀ a, ev a ∈ H.verts) {m : ℕ} (ei : Fin m ≃ ι) : Matrix (Fin n) (Fin m) ℕ :=
  fun a b => if ev a ∈ H.edge (ei b) then 1 else 0

/-- The adjacency matrix `A(H)` of §1.3.1 (p. 8). -/
def adjacencyMatrix (H : MultiHypergraph V ι) {n : ℕ} (ev : Fin n ≃ V) :
    Matrix (Fin n) (Fin n) ℕ :=
  fun a b => H.adjEntry (ev a) (ev b)

/-- The adjacency matrix is symmetric (§1.3.1, p. 8). -/
theorem adjacencyMatrix_isSymm (H : MultiHypergraph V ι) {n : ℕ} (ev : Fin n ≃ V) :
    (H.adjacencyMatrix ev).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, adjacencyMatrix]
  exact H.adjEntry_symm _ _

/-- The Laplacian matrix `L(H) = D − A(H)` over `ℤ` (§1.3.1, p. 8). -/
def laplacianMatrix (H : MultiHypergraph V ι) {n : ℕ} (ev : Fin n ≃ V) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal (fun a => (H.adjDegree (ev a) : ℤ)) -
    (H.adjacencyMatrix ev).map (fun x => (x : ℤ))

/-- The normalized Laplacian `ℒ(H) = (∑_{x∈V} D(x))⁻¹ • L(H)` over `ℝ`
(§1.3.1, p. 9). With zero total weighted degree the scalar is `0⁻¹ = 0` and
`ℒ(H) = 0`, per real division convention. -/
noncomputable def normalizedLaplacian (H : MultiHypergraph V ι) {n : ℕ}
    (ev : Fin n ≃ V) : Matrix (Fin n) (Fin n) ℝ :=
  ((∑ x ∈ H.verts, H.adjDegree x : ℕ) : ℝ)⁻¹ •
    (H.laplacianMatrix ev).map (fun x => (x : ℝ))

/-- The normalized Laplacian is Hermitian (it is a real symmetric matrix). -/
theorem normalizedLaplacian_isHermitian (H : MultiHypergraph V ι) {n : ℕ}
    (ev : Fin n ≃ V) : (H.normalizedLaplacian ev).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, normalizedLaplacian,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  congr 2
  rw [← Int.cast_inj (α := ℝ)]
  unfold laplacianMatrix
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.diagonal, Matrix.of_apply,
    adjacencyMatrix]
  by_cases hab : a = b
  · subst hab
    simp
  · rw [ite_eq_right hab, ite_eq_right fun h => hab h.symm, H.adjEntry_symm]

/-- The algebraic hypergraph entropy `I(H)` (Eq. 1.2, p. 9):
`−∑ᵢ λᵢ log₂ λᵢ` over the eigenvalues of the normalized Laplacian. -/
noncomputable def hypergraphEntropy (H : MultiHypergraph V ι) {n : ℕ}
    (ev : Fin n ≃ V) : ℝ :=
  -∑ i, (H.normalizedLaplacian_isHermitian ev).eigenvalues i *
    Real.logb 2 ((H.normalizedLaplacian_isHermitian ev).eigenvalues i)

/-- Enumeration of the vertex finset induced by an enumeration of `V`. -/
def enumEquivSubtype (H : MultiHypergraph V ι) {n : ℕ} (ev : Fin n ≃ V)
    (hv : ∀ a, ev a ∈ H.verts) : Fin n ≃ ↥H.verts where
  toFun a := ⟨ev a, hv a⟩
  invFun x := ev.symm x.val
  left_inv a := by simp
  right_inv x := by
    ext
    simp

/-- The incidence matrix of the dual is the transpose of the incidence matrix
(§1.3.1, p. 8; also p. 7: `(H*)` has incidence matrix `Aᵗ`). -/
theorem incidenceMatrix_dual_transpose (H : MultiHypergraph V ι) [DecidableEq ι] {n m : ℕ}
    (ev : Fin n ≃ V) (hv : ∀ a, ev a ∈ H.verts) (ei : Fin m ≃ ι) :
    H.dual.incidenceMatrix ei (fun _ => Finset.mem_univ _) (H.enumEquivSubtype ev hv) =
      Matrix.transpose (H.incidenceMatrix ev hv ei) := by
  ext b a
  show (if ei b ∈ H.dual.edge ((H.enumEquivSubtype ev hv) a) then 1 else 0) =
    (if ev a ∈ H.edge (ei b) then 1 else 0)
  have hmem : ei b ∈ H.dual.edge ((H.enumEquivSubtype ev hv) a) ↔
      ev a ∈ H.edge (ei b) := by
    show ei b ∈ H.star (ev a) ↔ ev a ∈ H.edge (ei b)
    simp [star]
  by_cases h : ev a ∈ H.edge (ei b)
  · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hm => h (hmem.mp hm)), ite_eq_right h]

/-! ### §1.3.2 Similarity and metric on hypergraphs -/

/-- The general similarity function `s(A; B)` of §1.3.2 (p. 10): the Jaccard
ratio `|F(A) ∩ F'(B)| / |F(A) ∪ F'(B)|` in an ambient finite type `γ`. Bretto
assumes `A, B` nonempty and `F(A) = ∅ → A = ∅` (and symmetrically), so the
denominator is nonzero in the intended regime; here real division gives `0`
for an empty union by convention. -/
noncomputable def similarity {γ : Type*} [DecidableEq γ] {ι' : Type*}
    (F : Finset ι → Finset γ) (F' : Finset ι' → Finset γ)
    (A : Finset ι) (B : Finset ι') : ℝ :=
  ((F A ∩ F' B).card : ℝ) / ((F A ∪ F' B).card : ℝ)

/-- Edge similarity `s(e, e')` (§1.3.2, p. 10): the singleton case of
`similarity`, via maps `f : E → 𝒫(E)` in Bretto's notation. -/
noncomputable def edgeSimilarity {γ : Type*} [DecidableEq γ] {ι' : Type*}
    (f : ι → Finset γ) (f' : ι' → Finset γ) (i : ι) (j : ι') : ℝ :=
  ((f i ∩ f' j).card : ℝ) / ((f i ∪ f' j).card : ℝ)

omit [Fintype ι] in
/-- Edge similarity is the singleton case of the general similarity, for
`F(A) = ⋃_{a∈A} f(a)` (§1.3.2, p. 10). -/
theorem edgeSimilarity_eq_similarity_singleton {γ : Type*} [DecidableEq γ]
    {ι' : Type*} (f : ι → Finset γ) (f' : ι' → Finset γ) (i : ι) (j : ι') :
    edgeSimilarity f f' i j =
      similarity (fun A => A.biUnion f) (fun A => A.biUnion f') {i} {j} := by
  simp [similarity, edgeSimilarity]

omit [Fintype ι] in
/-- Edge similarity swaps symmetrically. -/
theorem edgeSimilarity_comm {γ : Type*} [DecidableEq γ] {ι' : Type*}
    {f : ι → Finset γ} {f' : ι' → Finset γ} (i : ι) (j : ι') :
    edgeSimilarity f f' i j = edgeSimilarity f' f j i := by
  simp only [edgeSimilarity, Finset.inter_comm, Finset.union_comm]

/-- The touching function `f^𝒫(E)` of the Fig. 1.5 example (§1.3.2, p. 10):
the indices of edges meeting `⋃_{a∈A} eₐ`. -/
def touchingSets (H : MultiHypergraph V ι) (A : Finset ι) : Finset ι :=
  Finset.univ.filter fun j => ((A.biUnion H.edge) ∩ H.edge j).Nonempty

/-- The touching function on single edges, `f^E(e)` (§1.3.2, p. 10). -/
def touchingEdges (H : MultiHypergraph V ι) (i : ι) : Finset ι :=
  H.touchingSets {i}

/-- A nonempty edge touches itself. -/
theorem mem_touchingEdges_self (H : MultiHypergraph V ι) {i : ι}
    (h : (H.edge i).Nonempty) : i ∈ H.touchingEdges i := by
  simp [touchingEdges, touchingSets, h]

/-- Proposition 1.1(a) (§1.3.2, p. 12), general form: for arbitrary maps
`F : P(E) → P(E)` and `F' : P(E') → P(E')` satisfying `e_i ∈ F({e_i})` and
`e'_j ∈ F'({e'_j})` (on indices), all similarity values `s(e_i, e'_j)` are `0`
iff the supports are disjoint. The book's `f_{P(E)}` hypotheses
`e ∈ f_E(e)`, `f_E(e) ≠ ∅` are exactly `hF`/`hF'` here (with the no-empty-edge
standing assumption for the touching instance). -/
@[bretto "B1.1-prop-a" (page := 12) (status := proved) (fidelity := faithful)
  (note := "general F, F' with i ∈ F {i}; touching maps are a corollary")]
theorem similarity_eq_zero_iff_of_mem_self (H : MultiHypergraph V ι) {ι' : Type*}
    [Fintype ι'] (H' : MultiHypergraph V ι')
    (F : Finset ι → Finset ι) (F' : Finset ι' → Finset ι')
    (hF : ∀ i, i ∈ F {i}) (hF' : ∀ j, j ∈ F' {j}) :
    (∀ i j, edgeSimilarity (fun i => (F {i}).image H.edge)
      (fun j => (F' {j}).image H'.edge) i j = 0) ↔
      Disjoint H.support H'.support := by
  constructor
  · intro hz
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he'
    have hmem : e ∈ ((F {i}).image H.edge ∩ (F' {j}).image H'.edge) :=
      Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨i, hF i, hi⟩,
         Finset.mem_image.mpr ⟨j, hF' j, hj⟩⟩
    have hpos : (0 : ℝ) < (((F {i}).image H.edge ∩
        (F' {j}).image H'.edge).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨e, hmem⟩
    have hz0 := hz i j
    unfold edgeSimilarity at hz0
    rw [div_eq_zero_iff] at hz0
    rcases hz0 with h0 | h0
    · exact absurd h0 (ne_of_gt hpos)
    · have hle : (((F {i}).image H.edge ∩
          (F' {j}).image H'.edge).card : ℝ) ≤
          (((F {i}).image H.edge ∪
            (F' {j}).image H'.edge).card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_union
      rw [h0] at hle
      exact absurd hle (not_le_of_gt hpos)
  · intro hdis i j
    unfold edgeSimilarity
    have hsub1 : (F {i}).image H.edge ⊆ H.support :=
      Finset.image_subset_image (Finset.subset_univ _)
    have hsub2 : (F' {j}).image H'.edge ⊆ H'.support :=
      Finset.image_subset_image (Finset.subset_univ _)
    have hinter : ((F {i}).image H.edge ∩ (F' {j}).image H'.edge) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro e he
      exact (Finset.disjoint_left.mp hdis)
        (hsub1 (Finset.mem_inter.mp he).1) (hsub2 (Finset.mem_inter.mp he).2)
    rw [hinter]
    simp

/-- Proposition 1.1(a) for the touching maps: the similarity values are all `0`
iff the supports are disjoint. -/
theorem similarity_touching_eq_zero_iff (H : MultiHypergraph V ι) {ι' : Type*}
    [Fintype ι'] (H' : MultiHypergraph V ι')
    (hH : ∀ i, (H.edge i).Nonempty) (hH' : ∀ i, (H'.edge i).Nonempty) :
    (∀ i j, edgeSimilarity (fun i => (H.touchingEdges i).image H.edge)
      (fun j => (H'.touchingEdges j).image H'.edge) i j = 0) ↔
      Disjoint H.support H'.support := by
  have h := similarity_eq_zero_iff_of_mem_self H H'
    (fun A => H.touchingSets A) (fun A => H'.touchingSets A)
    (fun i => by
      have hm := H.mem_touchingEdges_self (hH i)
      simpa [touchingEdges] using hm)
    (fun j => by
      have hm := H'.mem_touchingEdges_self (hH' j)
      simpa [touchingEdges] using hm)
  simpa [touchingEdges] using h

/-- Proposition 1.1(b) (§1.3.2, p. 12), general form: if all similarity values
are `1` (and both edge families are nonempty, to exclude the vacuous case
Bretto does not address), the supports are equal. -/
@[bretto "B1.1-prop-b" (page := 12) (status := proved) (fidelity := faithful)
  (note := "general F, F' with i ∈ F {i}; adds Nonempty index types")]
theorem support_eq_of_similarity_eq_one (H : MultiHypergraph V ι)
    {ι' : Type*} [Fintype ι'] [Nonempty ι'] (H' : MultiHypergraph V ι')
    [Nonempty ι]
    (F : Finset ι → Finset ι) (F' : Finset ι' → Finset ι')
    (hF : ∀ i, i ∈ F {i}) (hF' : ∀ j, j ∈ F' {j})
    (h1 : ∀ i j, edgeSimilarity (fun i => (F {i}).image H.edge)
      (fun j => (F' {j}).image H'.edge) i j = 1) :
    H.support = H'.support := by
  have hkey : ∀ i j, (F {i}).image H.edge =
      (F' {j}).image H'.edge := by
    intro i j
    have hne : ((F {i}).image H.edge ∪
        (F' {j}).image H'.edge).Nonempty :=
      ⟨H.edge i, Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨i, hF i, rfl⟩))⟩
    have hcard : (((F {i}).image H.edge ∩
        (F' {j}).image H'.edge).card : ℝ) =
        (((F {i}).image H.edge ∪
          (F' {j}).image H'.edge).card : ℝ) := by
      have h := h1 i j
      unfold edgeSimilarity at h
      rw [div_eq_one_iff_eq (b := (((F {i}).image H.edge ∪
          (F' {j}).image H'.edge).card : ℝ))
        (by exact_mod_cast (Finset.card_pos.mpr hne).ne')] at h
      exact h
    have hcard' : ((F {i}).image H.edge ∩
        (F' {j}).image H'.edge).card =
        ((F {i}).image H.edge ∪
          (F' {j}).image H'.edge).card := by
      exact_mod_cast hcard
    have hiu : (F {i}).image H.edge ∩
        (F' {j}).image H'.edge =
        (F {i}).image H.edge ∪
          (F' {j}).image H'.edge :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_union
        (le_of_eq hcard'.symm)
    apply Finset.Subset.antisymm
    · intro e he
      have hmem : e ∈ (F {i}).image H.edge ∪
          (F' {j}).image H'.edge :=
        Finset.mem_union.mpr (Or.inl he)
      rw [← hiu] at hmem
      exact (Finset.mem_inter.mp hmem).2
    · intro e he
      have hmem : e ∈ (F {i}).image H.edge ∪
          (F' {j}).image H'.edge :=
        Finset.mem_union.mpr (Or.inr he)
      rw [← hiu] at hmem
      exact (Finset.mem_inter.mp hmem).1
  ext e
  constructor
  · intro he
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    obtain ⟨j0⟩ := ‹Nonempty ι'›
    have hmem : e ∈ (F' {j0}).image H'.edge := by
      rw [← hkey i j0]
      exact Finset.mem_image.mpr ⟨i, hF i, hi⟩
    exact Finset.image_subset_image (Finset.subset_univ _) hmem
  · intro he
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
    obtain ⟨i0⟩ := ‹Nonempty ι›
    have hmem : e ∈ (F {i0}).image H.edge := by
      rw [hkey i0 j]
      exact Finset.mem_image.mpr ⟨j, hF' j, hj⟩
    exact Finset.image_subset_image (Finset.subset_univ _) hmem

/-- Proposition 1.1(b) for the touching maps: if all similarity values are `1`
the supports are equal. -/
theorem support_eq_of_similarity_touching_eq_one (H : MultiHypergraph V ι)
    {ι' : Type*} [Fintype ι'] [Nonempty ι'] (H' : MultiHypergraph V ι')
    (hH : ∀ i, (H.edge i).Nonempty) (hH' : ∀ i, (H'.edge i).Nonempty) [Nonempty ι]
    (h1 : ∀ i j, edgeSimilarity (fun i => (H.touchingEdges i).image H.edge)
      (fun j => (H'.touchingEdges j).image H'.edge) i j = 1) :
    H.support = H'.support := by
  have h := support_eq_of_similarity_eq_one H H'
    (fun A => H.touchingSets A) (fun A => H'.touchingSets A)
    (fun i => by
      have hm := H.mem_touchingEdges_self (hH i)
      simpa [touchingEdges] using hm)
    (fun j => by
      have hm := H'.mem_touchingEdges_self (hH' j)
      simpa [touchingEdges] using hm)
    (by simpa [touchingEdges] using h1)
  exact h

/-- A positive definite kernel in the sense of §1.3.2.1 (p. 13): symmetric,
with nonnegative quadratic form on every finite family. -/
def IsKernel {X : Type*} (K : X → X → ℝ) : Prop :=
  (∀ x y, K x y = K y x) ∧
    ∀ {n : ℕ} (xs : Fin n → X) (c : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, c i * K (xs i) (xs j) * c j

/-- The similarity matrix `M = (s(eᵢ, eⱼ))` of §1.3.2 (p. 15). Its positive
semidefiniteness is proved below as `similarityMatrix_posSemidef` (Bretto's
Theorem 1.1; see `docs/ERRATA.md` E5 for the strict PD / proof issue). -/
noncomputable def similarityMatrix (_H : MultiHypergraph V ι) [DecidableEq ι]
    (f : ι → Finset ι) : Matrix ι ι ℝ :=
  fun i j => edgeSimilarity f f i j

/-- The similarity metric `s̃(e, e') = 1 − s(e, e')` of Proposition 1.3
(§1.3.2.2, p. 17). -/
noncomputable def similarityMetric {γ : Type*} [DecidableEq γ] {ι' : Type*}
    (f : ι → Finset γ) (f' : ι' → Finset γ) (i : ι) (j : ι') : ℝ :=
  1 - edgeSimilarity f f' i j

omit [Fintype ι] in
/-- `s̃` is the symmetric-difference ratio `|f ∆ f'| / |f ∪ f'|` (p. 17). -/
theorem similarityMetric_eq {γ : Type*} [DecidableEq γ] {ι' : Type*}
    {f : ι → Finset γ} {f' : ι' → Finset γ} {i : ι} {j : ι'}
    (hne : (f i ∪ f' j).Nonempty) :
    similarityMetric f f' i j =
      (((symmDiff (f i) (f' j)).card : ℝ) / ((f i ∪ f' j).card : ℝ)) := by
  have hb : ((f i ∪ f' j).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hne).ne'
  have hunion : f i ∪ f' j = (f i ∩ f' j) ∪ (symmDiff (f i) (f' j)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff]
    tauto
  have hdisj : Disjoint (f i ∩ f' j) (symmDiff (f i) (f' j)) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    simp only [Finset.mem_inter, Finset.mem_symmDiff] at hx hx2
    tauto
  have hcard : (symmDiff (f i) (f' j)).card + (f i ∩ f' j).card = (f i ∪ f' j).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    exact Nat.add_comm _ _
  have hcardR : ((symmDiff (f i) (f' j)).card : ℝ) + ((f i ∩ f' j).card : ℝ) =
      ((f i ∪ f' j).card : ℝ) := by
    exact_mod_cast hcard
  unfold similarityMetric edgeSimilarity
  field_simp
  linarith [hcardR]

/-! ### §1.3.2.1 kernels: the Jaccard kernel is positive semidefinite

The book's proof of Theorem 1.1 is invalid as written (ERRATA E5): it applies
Schur's theorem to non-symmetric matrices. The proof here is the standard
integral one: for `r = exp(-s) ∈ (0,1]`, the per-element kernel
`k(v, A, B) = r + (1-r)(1-1_A v)(1-1_B v)` is positive semidefinite, products
over the universe stay positive semidefinite by Schur's theorem
(`Matrix.PosSemidef.hadamard`, Mathlib `Analysis/Matrix/Order.lean`), the
`u`-summed kernel is positive semidefinite, and integrating in `s` gives the
Jaccard ratio `|A ∩ B| / |A ∪ B|`. -/

open scoped Matrix

/-- The Gram matrix of a kernel (on finitely many points) is positive
semidefinite, and conversely positive semidefiniteness gives the kernel
quadratic inequality. -/
theorem IsKernel.posSemidef_gram {X : Type*} {K : X → X → ℝ} (hK : IsKernel K)
    {n : ℕ} (xs : Fin n → X) :
    (Matrix.of fun i j => K (xs i) (xs j)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    exact hK.1 _ _
  · intro c
    have h := hK.2 xs c
    calc (0 : ℝ) ≤ ∑ i, ∑ j, c i * K (xs i) (xs j) * c j := h
      _ = Star.star c ⬝ᵥ ((Matrix.of fun i j => K (xs i) (xs j)) *ᵥ c) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply,
            Pi.star_apply, star_trivial, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring

/-- The quadratic form of a positive semidefinite matrix in sum form. -/
theorem posSemidef_quadratic_eq_sum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (c : Fin n → ℝ) :
    (0 : ℝ) ≤ ∑ i, ∑ j, c i * M i j * c j := by
  have h := hM.dotProduct_mulVec_nonneg c
  have heq : Star.star c ⬝ᵥ (M *ᵥ c) = ∑ i, ∑ j, c i * M i j * c j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rwa [heq] at h

/-- The per-element matrix `r + (1-r) z_i z_j` is positive semidefinite for
`0 ≤ r ≤ 1`: its quadratic form is `r (Σc)² + (1-r) (Σ z c)²`. -/
theorem posSemidef_perElement {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (z : Fin n → ℝ) :
    (Matrix.of fun i j => r + (1 - r) * z i * z j).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    ring_nf
  · intro c
    have heq : Star.star c ⬝ᵥ
        ((Matrix.of fun i j => r + (1 - r) * z i * z j) *ᵥ c) =
        r * (∑ i, c i) ^ 2 + (1 - r) * (∑ i, z i * c i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
        star_trivial, Finset.mul_sum]
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq]
    have h1 : (0 : ℝ) ≤ r * (∑ i, c i) ^ 2 :=
      mul_nonneg hr0 (sq_nonneg _)
    have h2 : (0 : ℝ) ≤ (1 - r) * (∑ i, z i * c i) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- The all-ones matrix is positive semidefinite (empty Hadamard product). -/
theorem posSemidef_ones {n : ℕ} :
    (Matrix.of fun _ _ : Fin n => (1 : ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp
  · intro c
    have heq : Star.star c ⬝ᵥ ((Matrix.of fun _ _ : Fin n => (1 : ℝ)) *ᵥ c) =
        (∑ i, c i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
        star_trivial]
      rw [pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq]
    exact sq_nonneg _

open MeasureTheory

/-- A Hadamard product of per-element matrices over a finset of elements is
positive semidefinite (Schur's theorem, by induction on the finset). -/
theorem posSemidef_prod_perElement {γ : Type*} [Fintype γ] [DecidableEq γ]
    {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (xs : Fin n → Finset γ)
    (S : Finset γ) :
    (Matrix.of fun i j => ∏ v ∈ S,
      (r + (1 - r) * (if v ∈ xs i then 0 else 1) *
        (if v ∈ xs j then 0 else 1))).PosSemidef := by
  induction S using Finset.induction with
  | empty =>
      simpa using posSemidef_ones (n := n)
  | insert v S hv ih =>
      have hMv := posSemidef_perElement hr0 hr1
        (z := fun i => if v ∈ xs i then 0 else 1)
      have h := ih.hadamard hMv
      convert h using 2
      ext i j
      simp only [Matrix.of_apply, Matrix.hadamard_apply, Finset.prod_insert hv]
      ring

/-- The integrand matrix at `s ≥ 0` is positive semidefinite: it is the sum
over `u` of Hadamard products of a rank-one indicator matrix with the
per-element product matrix. -/
theorem posSemidef_jaccardIntegrand {γ : Type*} [Fintype γ] [DecidableEq γ]
    {n : ℕ} (xs : Fin n → Finset γ) (s : ℝ) (hs : 0 ≤ s) :
    (Matrix.of fun i j => ∑ _u ∈ xs i ∩ xs j,
      ∏ v ∈ Finset.univ,
        (Real.exp (-s) + (1 - Real.exp (-s)) *
          (if v ∈ xs i then 0 else 1) * (if v ∈ xs j then 0 else 1))).PosSemidef := by
  classical
  set r := Real.exp (-s) with hrdef
  have hr0 : 0 ≤ r := Real.exp_pos _ |>.le
  have hr1 : r ≤ 1 := by
    rw [hrdef, ← Real.exp_zero]
    exact Real.exp_monotone (by linarith)
  have hP := posSemidef_prod_perElement hr0 hr1 xs Finset.univ
  have hsum : (∑ u ∈ (Finset.univ : Finset γ),
      Matrix.hadamard
        (Matrix.of fun i j => (if u ∈ xs i then (1 : ℝ) else 0) *
          (if u ∈ xs j then 1 else 0))
        (Matrix.of fun i j => ∏ v ∈ Finset.univ,
          (r + (1 - r) * (if v ∈ xs i then 0 else 1) *
            (if v ∈ xs j then 0 else 1)))).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro u _
    have hrank : (Matrix.of fun i j => (if u ∈ xs i then (1 : ℝ) else 0) *
        (if u ∈ xs j then 1 else 0)).PosSemidef := by
      have h := posSemidef_perElement (r := 0) (le_refl 0) (by norm_num)
        (z := fun i => if u ∈ xs i then (1 : ℝ) else 0)
      simpa using h
    exact hrank.hadamard hP
  convert hsum using 2
  ext i j
  simp only [Matrix.sum_apply, Matrix.hadamard_apply, Matrix.of_apply]
  have hfilter : (Finset.univ.filter (· ∈ xs i ∩ xs j)) = xs i ∩ xs j := by
    ext x
    simp
  rw [← hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hui : u ∈ xs i <;> by_cases huj : u ∈ xs j <;> simp [hui, huj]

/-- Integrability of `exp (-m s)` on `(0, ∞)` for `m > 0`. -/
theorem integrableOn_exp_neg_mul_Ioi {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun s : ℝ => Real.exp (-(m * s))) (Set.Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (a := -m) (by linarith) 0
  have heq : (fun s : ℝ => Real.exp (-(m * s))) =
      fun s : ℝ => Real.exp ((-m) * s) := by
    funext s
    rw [neg_mul]
  rw [heq]
  exact h

/-- The Jaccard ratio is the integral of the per-element product kernel. -/
theorem jaccard_eq_integral {γ : Type*} [Fintype γ] [DecidableEq γ]
    (A B : Finset γ) :
    ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ) =
      ∫ s in Set.Ioi (0 : ℝ), ∑ _u ∈ A ∩ B, ∏ v ∈ Finset.univ,
        (Real.exp (-s) + (1 - Real.exp (-s)) *
          (if v ∈ A then 0 else 1) * (if v ∈ B then 0 else 1)) := by
  classical
  have hfactor : ∀ s : ℝ, (∏ v ∈ Finset.univ,
        (Real.exp (-s) + (1 - Real.exp (-s)) *
          (if v ∈ A then 0 else 1) * (if v ∈ B then 0 else 1))) =
      Real.exp (-(((A ∪ B).card : ℝ) * s)) := by
    intro s
    have h1 : ∀ v : γ, (Real.exp (-s) + (1 - Real.exp (-s)) *
          (if v ∈ A then 0 else 1) * (if v ∈ B then 0 else 1)) =
        if v ∈ A ∪ B then Real.exp (-s) else 1 := by
      intro v
      by_cases hvA : v ∈ A
      · have hvU : v ∈ A ∪ B := Finset.mem_union_left B hvA
        by_cases hvB : v ∈ B <;> simp [hvA, hvB, hvU]
      · by_cases hvB : v ∈ B
        · have hvU : v ∈ A ∪ B := Finset.mem_union_right A hvB
          simp [hvA, hvB, hvU]
        · have hvU : v ∉ A ∪ B := by simp [hvA, hvB]
          simp [hvA, hvB, hvU]
    rw [Finset.prod_congr rfl (fun v _ => h1 v)]
    calc (∏ v ∈ Finset.univ, (if v ∈ A ∪ B then Real.exp (-s) else 1))
        = ∏ v ∈ A ∪ B, Real.exp (-s) :=
          (Finset.prod_subset (Finset.subset_univ (A ∪ B))
            (fun v _ hv => ite_eq_right hv)).symm.trans
            (Finset.prod_congr rfl (fun v hv => ite_eq_left hv))
      _ = (Real.exp (-s)) ^ ((A ∪ B).card) := Finset.prod_const _
      _ = Real.exp (-(((A ∪ B).card : ℝ) * s)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  by_cases hU : A ∪ B = ∅
  · have hA : A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have : x ∈ A ∪ B := Finset.mem_union_left B hx
      rw [hU] at this
      exact Finset.notMem_empty x this
    have hAB : A ∩ B = ∅ := by rw [hA]; simp
    simp [hU, hAB]
  · have hm : (0 : ℝ) < ((A ∪ B).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
    have hinteq : (∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-(((A ∪ B).card : ℝ) * s))) = 1 / ((A ∪ B).card : ℝ) := by
      have h := integral_exp_mul_Ioi (a := -((A ∪ B).card : ℝ)) (by linarith) 0
      have heq : (fun s : ℝ => Real.exp (-(((A ∪ B).card : ℝ) * s))) =
          fun s : ℝ => Real.exp ((-((A ∪ B).card : ℝ)) * s) := by
        funext s
        rw [neg_mul]
      rw [heq, h]
      simp
    calc ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ)
        = ((A ∩ B).card : ℝ) *
            ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(((A ∪ B).card : ℝ) * s)) := by
          rw [hinteq, div_eq_mul_one_div]
      _ = ∫ s in Set.Ioi (0 : ℝ), ((A ∩ B).card : ℝ) *
            Real.exp (-(((A ∪ B).card : ℝ) * s)) := by
          rw [MeasureTheory.integral_const_mul]
      _ = ∫ s in Set.Ioi (0 : ℝ), ∑ u ∈ A ∩ B,
            Real.exp (-(((A ∪ B).card : ℝ) * s)) := by
          congr 1
          funext s
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∫ s in Set.Ioi (0 : ℝ), ∑ u ∈ A ∩ B, ∏ v ∈ Finset.univ,
            (Real.exp (-s) + (1 - Real.exp (-s)) *
              (if v ∈ A then 0 else 1) * (if v ∈ B then 0 else 1)) := by
          congr 1
          funext s
          apply Finset.sum_congr rfl
          intro u _
          rw [hfactor s]

/-- The Jaccard similarity is a positive semidefinite kernel. -/
theorem isKernel_jaccard {γ : Type*} [Fintype γ] [DecidableEq γ] :
    IsKernel (fun A B : Finset γ =>
      ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ)) := by
  classical
  refine ⟨fun A B => by
    show ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ) =
      ((B ∩ A).card : ℝ) / ((B ∪ A).card : ℝ)
    rw [Finset.inter_comm, Finset.union_comm], fun {n} xs c => ?_⟩
  have hFint : ∀ i j : Fin n, IntegrableOn
      (fun s : ℝ => ∑ u ∈ xs i ∩ xs j, ∏ v ∈ Finset.univ,
        (Real.exp (-s) + (1 - Real.exp (-s)) *
          (if v ∈ xs i then 0 else 1) * (if v ∈ xs j then 0 else 1)))
      (Set.Ioi 0) := by
    intro i j
    by_cases hcap : xs i ∩ xs j = ∅
    · simp only [hcap, Finset.sum_empty]
      exact integrableOn_zero
    · obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr hcap
      have hm : (0 : ℝ) < (((xs i ∪ xs j).card : ℝ)) := by
        have hmem : u0 ∈ xs i ∪ xs j :=
          Finset.mem_union_left _ (Finset.mem_inter.mp hu0).1
        exact_mod_cast Finset.card_pos.mpr ⟨u0, hmem⟩
      have hfun : (fun s : ℝ => ∑ u ∈ xs i ∩ xs j, ∏ v ∈ Finset.univ,
            (Real.exp (-s) + (1 - Real.exp (-s)) *
              (if v ∈ xs i then 0 else 1) * (if v ∈ xs j then 0 else 1))) =
          fun s : ℝ => ∑ _u ∈ xs i ∩ xs j,
            Real.exp (-(((xs i ∪ xs j).card : ℝ) * s)) := by
        funext s
        apply Finset.sum_congr rfl
        intro u _
        have hfactor : ∀ v : γ, (Real.exp (-s) + (1 - Real.exp (-s)) *
              (if v ∈ xs i then 0 else 1) * (if v ∈ xs j then 0 else 1)) =
            if v ∈ xs i ∪ xs j then Real.exp (-s) else 1 := by
          intro v
          by_cases hvA : v ∈ xs i
          · have hvU : v ∈ xs i ∪ xs j := Finset.mem_union_left _ hvA
            by_cases hvB : v ∈ xs j <;> simp [hvA, hvB, hvU]
          · by_cases hvB : v ∈ xs j
            · have hvU : v ∈ xs i ∪ xs j := Finset.mem_union_right _ hvB
              simp [hvA, hvB, hvU]
            · have hvU : v ∉ xs i ∪ xs j := by simp [hvA, hvB]
              simp [hvA, hvB, hvU]
        calc (∏ v ∈ Finset.univ,
              (Real.exp (-s) + (1 - Real.exp (-s)) *
                (if v ∈ xs i then 0 else 1) * (if v ∈ xs j then 0 else 1)))
            = ∏ v ∈ Finset.univ,
                (if v ∈ xs i ∪ xs j then Real.exp (-s) else 1) :=
              Finset.prod_congr rfl (fun v _ => hfactor v)
          _ = ∏ v ∈ xs i ∪ xs j, Real.exp (-s) :=
              (Finset.prod_subset (Finset.subset_univ (xs i ∪ xs j))
                (fun v _ hv => ite_eq_right hv)).symm.trans
                (Finset.prod_congr rfl (fun v hv => ite_eq_left hv))
          _ = (Real.exp (-s)) ^ ((xs i ∪ xs j).card) := Finset.prod_const _
          _ = Real.exp (-(((xs i ∪ xs j).card : ℝ) * s)) := by
              rw [← Real.exp_nat_mul]
              congr 1
              ring
      rw [hfun]
      exact MeasureTheory.integrable_finsetSum _ (fun u _ =>
        integrableOn_exp_neg_mul_Ioi hm)
  have hquad_nonneg : ∀ s ∈ Set.Ioi (0 : ℝ),
      (0 : ℝ) ≤ ∑ i, ∑ j, c i * (∑ u ∈ xs i ∩ xs j, ∏ v ∈ Finset.univ,
        (Real.exp (-s) + (1 - Real.exp (-s)) *
          (if v ∈ xs i then 0 else 1) * (if v ∈ xs j then 0 else 1))) * c j := by
    intro s hs
    exact posSemidef_quadratic_eq_sum
      (posSemidef_jaccardIntegrand xs s hs.le) c
  calc (0 : ℝ) ≤ ∫ s in Set.Ioi (0 : ℝ), ∑ i, ∑ j, c i *
        (∑ u ∈ xs i ∩ xs j, ∏ v ∈ Finset.univ,
          (Real.exp (-s) + (1 - Real.exp (-s)) *
            (if v ∈ xs i then 0 else 1) * (if v ∈ xs j then 0 else 1))) * c j :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi hquad_nonneg
    _ = ∑ i, ∑ j, c i * (((xs i ∩ xs j).card : ℝ) /
          ((xs i ∪ xs j).card : ℝ)) * c j := by
        rw [MeasureTheory.integral_finsetSum _
          (fun i _ => MeasureTheory.integrable_finsetSum _
            (fun j _ => ((hFint i j).const_mul _).mul_const _))]
        apply Finset.sum_congr rfl
        intro i _
        rw [MeasureTheory.integral_finsetSum _
          (fun j _ => ((hFint i j).const_mul _).mul_const _)]
        apply Finset.sum_congr rfl
        intro j _
        have hconst : (∫ s in Set.Ioi (0 : ℝ), c i *
              (∑ u ∈ xs i ∩ xs j, ∏ v ∈ Finset.univ,
                (Real.exp (-s) + (1 - Real.exp (-s)) *
                  (if v ∈ xs i then 0 else 1) * (if v ∈ xs j then 0 else 1))) * c j) =
            c i * (∫ s in Set.Ioi (0 : ℝ), ∑ u ∈ xs i ∩ xs j,
              ∏ v ∈ Finset.univ,
                (Real.exp (-s) + (1 - Real.exp (-s)) *
                  (if v ∈ xs i then 0 else 1) * (if v ∈ xs j then 0 else 1))) * c j := by
          rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
        rw [hconst, ← jaccard_eq_integral]

omit [DecidableEq V] in
/-- Theorem 1.1 (§1.3.2.1, p. 14), in positive-semidefinite form: the
similarity matrix is positive semidefinite. The book's proof is invalid
(ERRATA E5) and its strict "positive definite" wording is false without
injectivity of `f` (duplicate values give a zero row-pair quadratic form;
see `Chapter1/Examples.lean`); the kernel sense of §1.3.2.1 is the
positive-semidefinite form proved here. -/
@[bretto "B1.1-thm" (page := 14) (status := proved) (fidelity := corrected) (note := "book proof invalid (ERRATA E5); strict PD false without injectivity, PSD proved")]
theorem similarityMatrix_posSemidef (H : MultiHypergraph V ι) [DecidableEq ι]
    (f : ι → Finset ι) :
    (H.similarityMatrix f).PosSemidef := by
  classical
  have hgram := (isKernel_jaccard (γ := ι)).posSemidef_gram
    (xs := fun k : Fin (Fintype.card ι) => f ((Fintype.equivFin ι).symm k))
  have hsub := hgram.submatrix (fun i : ι => (Fintype.equivFin ι) i)
  convert hsub using 2
  ext i j
  simp only [similarityMatrix, edgeSimilarity, Matrix.submatrix_apply,
    Matrix.of_apply, Equiv.symm_apply_apply]

section JaccardStrictPD

open Filter

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The Jaccard integrand kernel at parameter `s`: the per-element product
kernel summed over the intersection. -/
noncomputable abbrev jaccardKernel {κ : Type*} (xs : κ → Finset γ) (s : ℝ)
    (i j : κ) : ℝ :=
  ∑ _u ∈ xs i ∩ xs j, ∏ v ∈ Finset.univ,
    (Real.exp (-s) + (1 - Real.exp (-s)) *
      (if v ∈ xs i then 0 else 1) * (if v ∈ xs j then 0 else 1))

/-- The kernel factorises: it is `|A ∩ B| * exp(-|A ∪ B| * s)`. -/
theorem jaccardKernel_eq {κ : Type*} (xs : κ → Finset γ) (s : ℝ) (i j : κ) :
    jaccardKernel xs s i j =
      ((xs i ∩ xs j).card : ℝ) * Real.exp (-(((xs i ∪ xs j).card : ℝ) * s)) := by
  classical
  have hfactor : ∀ v : γ, (Real.exp (-s) + (1 - Real.exp (-s)) *
        (if v ∈ xs i then 0 else 1) * (if v ∈ xs j then 0 else 1)) =
      if v ∈ xs i ∪ xs j then Real.exp (-s) else 1 := by
    intro v
    by_cases hvA : v ∈ xs i
    · have hvU : v ∈ xs i ∪ xs j := Finset.mem_union_left _ hvA
      by_cases hvB : v ∈ xs j <;> simp [hvA, hvB, hvU]
    · by_cases hvB : v ∈ xs j
      · have hvU : v ∈ xs i ∪ xs j := Finset.mem_union_right _ hvB
        simp [hvA, hvB, hvU]
      · have hvU : v ∉ xs i ∪ xs j := by simp [hvA, hvB]
        simp [hvA, hvB, hvU]
  have hprod : (∏ v ∈ Finset.univ,
        (Real.exp (-s) + (1 - Real.exp (-s)) *
          (if v ∈ xs i then 0 else 1) * (if v ∈ xs j then 0 else 1))) =
      Real.exp (-(((xs i ∪ xs j).card : ℝ) * s)) := by
    calc (∏ v ∈ Finset.univ,
          (Real.exp (-s) + (1 - Real.exp (-s)) *
            (if v ∈ xs i then 0 else 1) * (if v ∈ xs j then 0 else 1)))
        = ∏ v ∈ Finset.univ, (if v ∈ xs i ∪ xs j then Real.exp (-s) else 1) :=
          Finset.prod_congr rfl (fun v _ => hfactor v)
      _ = ∏ v ∈ xs i ∪ xs j, Real.exp (-s) :=
          (Finset.prod_subset (Finset.subset_univ (xs i ∪ xs j))
            (fun v _ hv => by simp [hv])).symm.trans
            (Finset.prod_congr rfl (fun v hv => by simp [hv]))
      _ = (Real.exp (-s)) ^ ((xs i ∪ xs j).card) := Finset.prod_const _
      _ = Real.exp (-(((xs i ∪ xs j).card : ℝ) * s)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  simp only [jaccardKernel, hprod, Finset.sum_const, nsmul_eq_mul]

/-- Integrability of the kernel on `(0, ∞)`. -/
theorem integrableOn_jaccardKernel {κ : Type*} (xs : κ → Finset γ) (i j : κ) :
    IntegrableOn (fun s : ℝ => jaccardKernel xs s i j) (Set.Ioi 0) := by
  have hfun : (fun s : ℝ => jaccardKernel xs s i j) =
      fun s : ℝ => ((xs i ∩ xs j).card : ℝ) *
        Real.exp (-(((xs i ∪ xs j).card : ℝ) * s)) :=
    funext fun s => jaccardKernel_eq xs s i j
  rw [hfun]
  by_cases h : xs i ∩ xs j = ∅
  · have hzero : (fun s : ℝ => ((xs i ∩ xs j).card : ℝ) *
        Real.exp (-(((xs i ∪ xs j).card : ℝ) * s))) = fun _ => 0 := by
      funext s
      rw [h]
      simp
    rw [hzero]
    exact integrableOn_zero
  · have hm : (0 : ℝ) < ((xs i ∪ xs j).card : ℝ) := by
      have hne : (xs i ∪ xs j).Nonempty := by
        obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr h
        exact ⟨u, Finset.mem_union_left _ (Finset.mem_inter.mp hu).1⟩
      exact_mod_cast Finset.card_pos.mpr hne
    exact (integrableOn_exp_neg_mul_Ioi hm).const_mul _

/-- Continuity of the kernel in `s`. -/
theorem continuous_jaccardKernel {κ : Type*} (xs : κ → Finset γ) (i j : κ) :
    Continuous (fun s : ℝ => jaccardKernel xs s i j) := by
  have hfun : (fun s : ℝ => jaccardKernel xs s i j) =
      fun s : ℝ => ((xs i ∩ xs j).card : ℝ) *
        Real.exp (-(((xs i ∪ xs j).card : ℝ) * s)) :=
    funext fun s => jaccardKernel_eq xs s i j
  rw [hfun]
  exact continuous_const.mul (Real.continuous_exp.comp (by continuity))

/-- Positive semidefiniteness of the integrand matrix, for an arbitrary
finite index type. -/
theorem posSemidef_jaccardKernel {κ : Type*} [Fintype κ] (xs : κ → Finset γ) (s : ℝ)
    (hs : 0 ≤ s) : (Matrix.of (jaccardKernel xs s)).PosSemidef := by
  classical
  have h := posSemidef_jaccardIntegrand
    (xs := fun k : Fin (Fintype.card κ) => xs ((Fintype.equivFin κ).symm k)) s hs
  have hsub := h.submatrix (fun i : κ => (Fintype.equivFin κ) i)
  convert hsub using 2
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, jaccardKernel,
    Equiv.symm_apply_apply]

/-- The quadratic form of a positive semidefinite matrix in sum form, for an
arbitrary finite index type. -/
theorem posSemidef_quadratic_eq_sum' {κ : Type*} [Fintype κ] {M : Matrix κ κ ℝ}
    (hM : M.PosSemidef) (c : κ → ℝ) :
    (0 : ℝ) ≤ ∑ i, ∑ j, c i * M i j * c j := by
  have h := hM.dotProduct_mulVec_nonneg c
  have heq : Star.star c ⬝ᵥ (M *ᵥ c) = ∑ i, ∑ j, c i * M i j * c j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rwa [heq] at h

/-- The quadratic form of the Jaccard integrand. -/
noncomputable abbrev jaccardQuadratic {κ : Type*} [Fintype κ] (xs : κ → Finset γ)
    (c : κ → ℝ) (s : ℝ) : ℝ :=
  ∑ i, ∑ j, c i * jaccardKernel xs s i j * c j

theorem jaccardQuadratic_nonneg {κ : Type*} [Fintype κ] (xs : κ → Finset γ)
    (c : κ → ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ jaccardQuadratic xs c s :=
  posSemidef_quadratic_eq_sum' (posSemidef_jaccardKernel xs s hs) c

theorem continuous_jaccardQuadratic {κ : Type*} [Fintype κ] (xs : κ → Finset γ)
    (c : κ → ℝ) : Continuous (fun s : ℝ => jaccardQuadratic xs c s) := by
  unfold jaccardQuadratic
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact ((continuous_jaccardKernel xs i j).const_mul _).mul_const _

theorem integrableOn_jaccardQuadratic {κ : Type*} [Fintype κ] (xs : κ → Finset γ)
    (c : κ → ℝ) : IntegrableOn (fun s : ℝ => jaccardQuadratic xs c s) (Set.Ioi 0) := by
  unfold jaccardQuadratic
  exact MeasureTheory.integrable_finsetSum _ (fun i _ =>
    MeasureTheory.integrable_finsetSum _ (fun j _ =>
      ((integrableOn_jaccardKernel xs i j).const_mul _).mul_const _))

/-- The integral of the quadratic form is the Jaccard quadratic form. -/
theorem integral_jaccardQuadratic {κ : Type*} [Fintype κ] (xs : κ → Finset γ)
    (c : κ → ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), jaccardQuadratic xs c s =
      ∑ i, ∑ j, c i * (((xs i ∩ xs j).card : ℝ) / ((xs i ∪ xs j).card : ℝ)) * c j := by
  classical
  unfold jaccardQuadratic
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => ?_)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [MeasureTheory.integral_finsetSum _ (fun j _ => ?_)]
    · apply Finset.sum_congr rfl
      intro j _
      rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
      rw [← jaccard_eq_integral]
    · exact ((integrableOn_jaccardKernel xs i j).const_mul _).mul_const _
  · exact MeasureTheory.integrable_finsetSum _ (fun j _ =>
      ((integrableOn_jaccardKernel xs i j).const_mul _).mul_const _)

/-- If the integral of the (nonnegative) quadratic form vanishes, the quadratic
form vanishes identically on `(0, ∞)`. -/
theorem jaccardQuadratic_eq_zero {κ : Type*} [Fintype κ] (xs : κ → Finset γ)
    (c : κ → ℝ) (h : ∫ s in Set.Ioi (0 : ℝ), jaccardQuadratic xs c s = 0) :
    ∀ s ∈ Set.Ioi (0 : ℝ), jaccardQuadratic xs c s = 0 := by
  have hae : (fun s : ℝ => jaccardQuadratic xs c s) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 := by
    rw [← MeasureTheory.integral_eq_zero_iff_of_nonneg_ae]
    · exact h
    · change ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), (0 : ℝ) ≤ jaccardQuadratic xs c s
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
      exact Filter.Eventually.of_forall
        (fun s hs => jaccardQuadratic_nonneg xs c hs.le)
    · exact integrableOn_jaccardQuadratic xs c
  have heq : Set.EqOn (fun s : ℝ => jaccardQuadratic xs c s) (fun _ => (0 : ℝ))
      (Set.Ioi (0 : ℝ)) :=
    MeasureTheory.Measure.eqOn_of_ae_eq hae
      (continuous_jaccardQuadratic xs c).continuousOn continuous_zero.continuousOn (by
        rw [interior_Ioi, closure_Ioi]
        exact Set.Ioi_subset_Ici_self)
  exact heq

/-- Limit of a finite sum of exponentials with distinct decay rates: only the
terms of slope zero survive. -/
theorem tendsto_sum_exp {κ : Type*} [Fintype κ] (b d : κ → ℝ) (j₀ : κ)
    (hd₀ : d j₀ = 0) (hd : ∀ j ≠ j₀, b j = 0 ∨ d j < 0) :
    Tendsto (fun s : ℝ => ∑ j, b j * Real.exp (d j * s)) atTop (nhds (b j₀)) := by
  classical
  have hterm : ∀ j : κ, Tendsto (fun s : ℝ => b j * Real.exp (d j * s)) atTop
      (nhds (if j = j₀ then b j else 0)) := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp [hd₀]
    · rcases hd j hj with hb | hdneg
      · simp [hj, hb]
      · have h1 : Tendsto (fun s : ℝ => d j * s) atTop atBot :=
          (tendsto_const_mul_atBot_of_neg hdneg).mpr tendsto_id
        have h2 : Tendsto (fun s : ℝ => Real.exp (d j * s)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp h1
        have h3 := h2.const_mul (b j)
        simpa [hj] using h3
  have hsum : ∀ t : Finset κ, Tendsto (fun s : ℝ => ∑ j ∈ t, b j * Real.exp (d j * s))
      atTop (nhds (∑ j ∈ t, if j = j₀ then b j else 0)) := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
        simpa only [Finset.sum_insert ha] using (hterm a).add ih
  have := hsum Finset.univ
  simpa using this

/-- Strict positive definiteness of the Jaccard matrix, in quadratic-form
form: the quadratic form is positive for every nonzero coefficient vector,
assuming the edge map is injective and all edges are nonempty. -/
theorem jaccard_quadratic_pos {κ : Type*} [Fintype κ]
    (xs : κ → Finset γ) (hinj : Function.Injective xs)
    (hne : ∀ i, (xs i).Nonempty) {c : κ → ℝ} (hc : c ≠ 0) :
    0 < ∑ i, ∑ j, c i * (((xs i ∩ xs j).card : ℝ) / ((xs i ∪ xs j).card : ℝ)) * c j := by
  classical
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hc
  have hi₁' : c i₁ ≠ 0 := by simpa using hi₁
  have hex : ∃ p : ℕ, ∃ i, c i ≠ 0 ∧ (xs i).card = p := ⟨_, i₁, hi₁', rfl⟩
  obtain ⟨i₀, hi₀c, hi₀card⟩ := Nat.find_spec hex
  have hmin : ∀ j, c j ≠ 0 → (xs i₀).card ≤ (xs j).card := by
    intro j hj
    have := Nat.find_min' hex ⟨j, hj, rfl⟩
    rwa [← hi₀card] at this
  have hp : 0 < (xs i₀).card := Finset.card_pos.mpr (hne i₀)
  have hunion_gt : ∀ j, j ≠ i₀ → c j ≠ 0 → (xs i₀).card < (xs i₀ ∪ xs j).card := by
    intro j hj hcj
    have hle : (xs i₀).card ≤ (xs i₀ ∪ xs j).card :=
      Finset.card_le_card Finset.subset_union_left
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      apply hj
      have hunion_eq : xs i₀ ∪ xs j = xs i₀ := by
        refine (Finset.eq_of_subset_of_card_le Finset.subset_union_left ?_).symm
        exact le_of_eq h.symm
      have hsub : xs j ⊆ xs i₀ := by
        rw [← hunion_eq]
        exact Finset.subset_union_right
      have heq_card : (xs j).card = (xs i₀).card := by
        apply le_antisymm (Finset.card_le_card hsub)
        exact hmin j hcj
      exact hinj (Finset.eq_of_subset_of_card_le hsub (le_of_eq heq_card.symm))
  have hd0 : ((xs i₀).card : ℝ) - ((xs i₀ ∪ xs i₀).card : ℝ) = 0 := by simp
  have hd : ∀ j ≠ i₀, (c j * ((xs i₀ ∩ xs j).card : ℝ)) = 0 ∨
      ((xs i₀).card : ℝ) - ((xs i₀ ∪ xs j).card : ℝ) < 0 := by
    intro j hj
    by_cases hcj : c j = 0
    · left
      simp [hcj]
    · right
      have hgt : (xs i₀).card < (xs i₀ ∪ xs j).card := hunion_gt j hj hcj
      have : ((xs i₀).card : ℝ) < ((xs i₀ ∪ xs j).card : ℝ) := by exact_mod_cast hgt
      linarith
  have hlim : Tendsto (fun s : ℝ => ∑ j, c j * ((xs i₀ ∩ xs j).card : ℝ) *
      Real.exp ((((xs i₀).card : ℝ) - ((xs i₀ ∪ xs j).card : ℝ)) * s)) atTop
      (nhds (c i₀ * ((xs i₀ ∩ xs i₀).card : ℝ))) :=
    tendsto_sum_exp (fun j => c j * ((xs i₀ ∩ xs j).card : ℝ))
      (fun j => ((xs i₀).card : ℝ) - ((xs i₀ ∪ xs j).card : ℝ)) i₀ hd0 hd
  -- the quadratic form is nonnegative with vanishing integral
  have hQ_nonneg : 0 ≤ ∑ i, ∑ j,
      c i * (((xs i ∩ xs j).card : ℝ) / ((xs i ∪ xs j).card : ℝ)) * c j := by
    have hgram : (Matrix.of fun i j : κ =>
        ((xs i ∩ xs j).card : ℝ) / ((xs i ∪ xs j).card : ℝ)).PosSemidef := by
      have h := (isKernel_jaccard (γ := γ)).posSemidef_gram
        (xs := fun k : Fin (Fintype.card κ) => xs ((Fintype.equivFin κ).symm k))
      have hsub := h.submatrix (fun i : κ => (Fintype.equivFin κ) i)
      convert hsub using 2
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply]
    exact posSemidef_quadratic_eq_sum' hgram c
  by_contra hlt
  have hQ0 : ∑ i, ∑ j,
      c i * (((xs i ∩ xs j).card : ℝ) / ((xs i ∪ xs j).card : ℝ)) * c j = 0 :=
    le_antisymm (not_lt.mp hlt) hQ_nonneg
  have hq_zero : ∀ s ∈ Set.Ioi (0 : ℝ), jaccardQuadratic xs c s = 0 :=
    jaccardQuadratic_eq_zero xs c (by rw [integral_jaccardQuadratic]; exact hQ0)
  have hMv_zero : ∀ s : ℝ, 0 < s → (Matrix.of (jaccardKernel xs s)) *ᵥ c = 0 := by
    intro s hs
    have hpsd : (Matrix.of (jaccardKernel xs s)).PosSemidef :=
      posSemidef_jaccardKernel xs s hs.le
    have hdp : Star.star c ⬝ᵥ ((Matrix.of (jaccardKernel xs s)) *ᵥ c) = 0 := by
      have heq : Star.star c ⬝ᵥ ((Matrix.of (jaccardKernel xs s)) *ᵥ c) =
          jaccardQuadratic xs c s := by
        have h : Star.star c ⬝ᵥ ((Matrix.of (jaccardKernel xs s)) *ᵥ c) =
            ∑ i, ∑ j, c i * jaccardKernel xs s i j * c j := by
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
            star_trivial]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        exact h
      rw [heq, hq_zero s hs]
    exact (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hpsd).mp hdp
  have hrow : ∀ s : ℝ, 0 < s → ∑ j, jaccardKernel xs s i₀ j * c j = 0 := by
    intro s hs
    have := congrFun (hMv_zero s hs) i₀
    simpa [Matrix.mulVec, dotProduct] using this
  have hrow' : ∀ s : ℝ, 0 < s → ∑ j, c j * ((xs i₀ ∩ xs j).card : ℝ) *
      Real.exp (-(((xs i₀ ∪ xs j).card : ℝ) * s)) = 0 := by
    intro s hs
    have h := hrow s hs
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    rw [jaccardKernel_eq]
    ring
  have hrow'' : ∀ s : ℝ, 0 < s → ∑ j, c j * ((xs i₀ ∩ xs j).card : ℝ) *
      Real.exp ((((xs i₀).card : ℝ) - ((xs i₀ ∪ xs j).card : ℝ)) * s) = 0 := by
    intro s hs
    have h := hrow' s hs
    have hmul : Real.exp (((xs i₀).card : ℝ) * s) *
        (∑ j, c j * ((xs i₀ ∩ xs j).card : ℝ) *
          Real.exp (-(((xs i₀ ∪ xs j).card : ℝ) * s))) = 0 := by
      rw [h, mul_zero]
    calc ∑ j, c j * ((xs i₀ ∩ xs j).card : ℝ) *
          Real.exp ((((xs i₀).card : ℝ) - ((xs i₀ ∪ xs j).card : ℝ)) * s)
        = ∑ j, Real.exp (((xs i₀).card : ℝ) * s) *
            (c j * ((xs i₀ ∩ xs j).card : ℝ) *
              Real.exp (-(((xs i₀ ∪ xs j).card : ℝ) * s))) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [show Real.exp (((xs i₀).card : ℝ) * s) *
                (c j * ((xs i₀ ∩ xs j).card : ℝ) *
                  Real.exp (-(((xs i₀ ∪ xs j).card : ℝ) * s))) =
              c j * ((xs i₀ ∩ xs j).card : ℝ) *
                (Real.exp (((xs i₀).card : ℝ) * s) *
                  Real.exp (-(((xs i₀ ∪ xs j).card : ℝ) * s))) by ring,
            ← Real.exp_add]
          rw [show ((xs i₀).card : ℝ) * s + -(((xs i₀ ∪ xs j).card : ℝ) * s) =
              (((xs i₀).card : ℝ) - ((xs i₀ ∪ xs j).card : ℝ)) * s by ring]
      _ = Real.exp (((xs i₀).card : ℝ) * s) *
            (∑ j, c j * ((xs i₀ ∩ xs j).card : ℝ) *
              Real.exp (-(((xs i₀ ∪ xs j).card : ℝ) * s))) := by
          rw [Finset.mul_sum]
      _ = 0 := hmul
  have hzero_ev : (fun s : ℝ => ∑ j, c j * ((xs i₀ ∩ xs j).card : ℝ) *
      Real.exp ((((xs i₀).card : ℝ) - ((xs i₀ ∪ xs j).card : ℝ)) * s)) =ᶠ[atTop] 0 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
    exact hrow'' s hs
  have hlim0 : Tendsto (fun s : ℝ => ∑ j, c j * ((xs i₀ ∩ xs j).card : ℝ) *
      Real.exp ((((xs i₀).card : ℝ) - ((xs i₀ ∪ xs j).card : ℝ)) * s)) atTop (nhds 0) :=
    (tendsto_congr' hzero_ev).mpr tendsto_const_nhds
  have hcp : c i₀ * ((xs i₀ ∩ xs i₀).card : ℝ) = 0 := tendsto_nhds_unique hlim hlim0
  rw [Finset.inter_self] at hcp
  exact (mul_ne_zero hi₀c (Nat.cast_ne_zero.mpr hp.ne')) hcp

/-- The task's `Fin n` form of strict positive definiteness. -/
theorem jaccard_quadratic_pos_fin {n : ℕ} (xs : Fin n → Finset γ)
    (hinj : Function.Injective xs) (hne : ∀ i, (xs i).Nonempty) {c : Fin n → ℝ}
    (hc : c ≠ 0) :
    0 < ∑ i, ∑ j, c i * (((xs i ∩ xs j).card : ℝ) / ((xs i ∪ xs j).card : ℝ)) * c j :=
  jaccard_quadratic_pos xs hinj hne hc

/-- Strict positive definiteness of the similarity matrix: for an injective
edge family with nonempty edges, the Jaccard similarity matrix is positive
definite (in the sense of `Matrix.PosDef`). -/
@[bretto "B1.1-thm-pd" (page := 14) (status := proved) (fidelity := strengthenedHyp)
  (note := "strict form of B1.1-thm: Jaccard similarity matrix is positive definite for injective f with nonempty values")]
theorem similarityMatrix_posDef {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Bretto.MultiHypergraph V ι) (f : ι → Finset ι)
    (hinj : Function.Injective f) (hne : ∀ i, (f i).Nonempty) :
    (H.similarityMatrix f).PosDef := by
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.isHermitian_iff_isSymm]
    exact Matrix.IsSymm.ext (fun i j => edgeSimilarity_comm j i)
  · intro c hc
    have h := jaccard_quadratic_pos (γ := ι) (xs := f) hinj hne hc
    have heq : Star.star c ⬝ᵥ ((H.similarityMatrix f) *ᵥ c) =
        ∑ i, ∑ j, c i * edgeSimilarity f f i j * c j := by
      simp only [dotProduct, Matrix.mulVec, similarityMatrix, Pi.star_apply, star_trivial]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq]
    simpa [edgeSimilarity] using h

/-- Strict Theorem 1.1 refines the kernel form: under injectivity and nonempty
values, positive definiteness recovers the positive-semidefinite statement
`B1.1-thm`. -/
theorem similarityMatrix_posSemidef_of_injective {V : Type*} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (H : Bretto.MultiHypergraph V ι) (f : ι → Finset ι)
    (hinj : Function.Injective f) (hne : ∀ i, (f i).Nonempty) :
    (H.similarityMatrix f).PosSemidef :=
  (similarityMatrix_posDef H f hinj hne).posSemidef

end JaccardStrictPD

/-- Corollary 1.1 (§1.3.2.1, p. 16): the similarity `s` is a kernel. -/
@[bretto "B1.1-cor" (page := 16) (status := proved) (fidelity := faithful) (note := "via Thm 1.1 integral proof")]
theorem edgeSimilarity_isKernel [DecidableEq ι] (f : ι → Finset ι) :
    IsKernel (fun i j => edgeSimilarity f f i j) := by
  obtain ⟨hsym, hquad⟩ := isKernel_jaccard (γ := ι)
  refine ⟨fun i j => hsym _ _, fun {n} xs c => hquad (fun k => f (xs k)) c⟩

/-- General ambient-type form of Corollary 1.1: the Jaccard edge similarity
on a family of subsets of any finite type is a kernel. -/
theorem edgeSimilarity_isKernel_gen {γ : Type*} [Fintype γ] [DecidableEq γ]
    {ι' : Type*} (f : ι' → Finset γ) :
    IsKernel (fun i j => edgeSimilarity f f i j) := by
  obtain ⟨hsym, hquad⟩ := isKernel_jaccard (γ := γ)
  refine ⟨fun i j => hsym (f i) (f j), fun {n} xs c => hquad (fun k => f (xs k)) c⟩

/-- Proposition 1.2 (§1.3.2.1, p. 16), in general tensor form: the product
of two kernels is a kernel. For the similarity kernels of Corollary 1.1
this is the book's `s ⊗ s'` statement. Proof via Gram matrices and Schur's
theorem (`Matrix.PosSemidef.hadamard`). -/
@[bretto "B1.2-prop" (page := 16) (status := proved) (fidelity := faithful) (note := "general tensor form; book s (x) s' is the special case")]
theorem IsKernel.tensor {X Y : Type*} {K : X → X → ℝ} {K' : Y → Y → ℝ}
    (hK : IsKernel K) (hK' : IsKernel K') :
    IsKernel (fun p q : X × Y => K p.1 q.1 * K' p.2 q.2) := by
  refine ⟨fun p q => by
    show K p.1 q.1 * K' p.2 q.2 = K q.1 p.1 * K' q.2 p.2
    rw [hK.1, hK'.1], fun {n} xs c => ?_⟩
  have hA := hK.posSemidef_gram (fun t => (xs t).1)
  have hB := hK'.posSemidef_gram (fun t => (xs t).2)
  have h := posSemidef_quadratic_eq_sum (hA.hadamard hB) c
  exact h

/-- Proposition 1.2 (§1.3.2.1, p. 16), explicit corollary for similarity
kernels: if `s` is the similarity of a family on `γ` and `s'` that of a family
on `δ`, then `s ⊗ s'` (on the product index type) is a kernel. -/
@[bretto "B1.2-cor" (page := 16) (status := proved) (fidelity := faithful)
  (note := "explicit s ⊗ s' corollary of IsKernel.tensor")]
theorem edgeSimilarity_tensor_isKernel {γ δ : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] {ι' κ' : Type*}
    (f : ι' → Finset γ) (g : κ' → Finset δ) :
    IsKernel (fun p q : ι' × κ' =>
      edgeSimilarity f f p.1 q.1 * edgeSimilarity g g p.2 q.2) :=
  (edgeSimilarity_isKernel_gen f).tensor (edgeSimilarity_isKernel_gen g)

set_option maxRecDepth 8192 in
/-- The Jaccard distance satisfies the triangle inequality, by expansion
over the seven Venn regions of three sets: after clearing denominators the
inequality is a polynomial in the region sizes with nonnegative coefficients
(verified by `ring_nf` + `positivity`). -/
theorem jaccardDistance_triangle {γ : Type*} [DecidableEq γ]
    {A B C : Finset γ} (hA : A.Nonempty) (hB : B.Nonempty) (_hC : C.Nonempty) :
    ((symmDiff A C).card : ℝ) / ((A ∪ C).card : ℝ) ≤
      ((symmDiff A B).card : ℝ) / ((A ∪ B).card : ℝ) +
        ((symmDiff B C).card : ℝ) / ((B ∪ C).card : ℝ) := by
  classical
  set U := A ∪ B ∪ C with hUdef
  set a : ℝ := ((U.filter (fun x => x ∈ A ∧ x ∉ B ∧ x ∉ C)).card : ℝ) with hadef
  set b : ℝ := ((U.filter (fun x => x ∉ A ∧ x ∈ B ∧ x ∉ C)).card : ℝ) with hbdef
  set c : ℝ := ((U.filter (fun x => x ∉ A ∧ x ∉ B ∧ x ∈ C)).card : ℝ) with hcdef
  set ab : ℝ := ((U.filter (fun x => x ∈ A ∧ x ∈ B ∧ x ∉ C)).card : ℝ) with habdef
  set ac : ℝ := ((U.filter (fun x => x ∈ A ∧ x ∉ B ∧ x ∈ C)).card : ℝ) with hacdef
  set bc : ℝ := ((U.filter (fun x => x ∉ A ∧ x ∈ B ∧ x ∈ C)).card : ℝ) with hbcdef
  set abc : ℝ := ((U.filter (fun x => x ∈ A ∧ x ∈ B ∧ x ∈ C)).card : ℝ) with habcdef
  have hcardU : ∀ P : γ → Prop, ∀ [DecidablePred P],
      ((U.filter P).card : ℝ) = ∑ x ∈ U, (if P x then (1 : ℝ) else 0) := by
    intro P _
    exact_mod_cast Finset.card_filter P U
  have hunion_eq : ∀ X Y : Finset γ, X ∪ Y ⊆ U →
      X ∪ Y = U.filter (fun x => x ∈ X ∨ x ∈ Y) := by
    intro X Y hXY
    ext x
    simp only [hUdef, Finset.mem_filter, Finset.mem_union]
    constructor
    · intro hx
      exact ⟨Or.imp Finset.mem_union.mp id (Finset.mem_union.mp (hXY (Finset.mem_union.mpr hx))), hx⟩
    · intro hx
      exact hx.2
  have hsymm_eq : ∀ X Y : Finset γ, X ⊆ U → Y ⊆ U → symmDiff X Y =
      U.filter (fun x => (x ∈ X ∧ x ∉ Y) ∨ (x ∈ Y ∧ x ∉ X)) := by
    intro X Y hX hY
    ext x
    simp only [hUdef, Finset.mem_filter, Finset.mem_union, Finset.mem_symmDiff]
    constructor
    · intro hx
      refine ⟨?_, hx⟩
      rcases hx with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.imp Finset.mem_union.mp id (Finset.mem_union.mp (hX h1))
      · exact Or.imp Finset.mem_union.mp id (Finset.mem_union.mp (hY h1))
    · intro hx
      exact hx.2
  have hsub1 : A ∪ B ⊆ U := Finset.subset_union_left
  have hsub2 : B ∪ C ⊆ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  have hsub3 : A ∪ C ⊆ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ h
  have hAB : ((A ∪ B).card : ℝ) = a + b + ab + ac + bc + abc := by
    rw [hunion_eq A B hsub1, hcardU, hadef, hbdef, habdef, hacdef, hbcdef, habcdef,
      hcardU, hcardU, hcardU, hcardU, hcardU, hcardU,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ C <;>
      simp [hxA, hxB, hxC]
  have hBC : ((B ∪ C).card : ℝ) = b + c + ab + ac + bc + abc := by
    rw [hunion_eq B C hsub2, hcardU, hbdef, hcdef, habdef, hacdef, hbcdef, habcdef,
      hcardU, hcardU, hcardU, hcardU, hcardU, hcardU,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ C <;>
      simp [hxA, hxB, hxC]
  have hAC : ((A ∪ C).card : ℝ) = a + c + ab + ac + bc + abc := by
    rw [hunion_eq A C hsub3, hcardU, hadef, hcdef, habdef, hacdef, hbcdef, habcdef,
      hcardU, hcardU, hcardU, hcardU, hcardU, hcardU,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ C <;>
      simp [hxA, hxB, hxC]
  have hsAB : ((symmDiff A B).card : ℝ) = a + b + ac + bc := by
    rw [hsymm_eq A B (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)) (fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)), hcardU, hadef, hbdef, hacdef, hbcdef,
      hcardU, hcardU, hcardU, hcardU,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ C <;>
      simp [hxA, hxB, hxC]
  have hsBC : ((symmDiff B C).card : ℝ) = b + c + ab + ac := by
    rw [hsymm_eq B C (fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)) (fun x hx => Finset.mem_union_right _ hx), hcardU, hbdef, hcdef, habdef, hacdef,
      hcardU, hcardU, hcardU, hcardU,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ C <;>
      simp [hxA, hxB, hxC]
  have hsAC : ((symmDiff A C).card : ℝ) = a + c + ab + bc := by
    rw [hsymm_eq A C (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)) (fun x hx => Finset.mem_union_right _ hx), hcardU, hadef, hcdef, habdef, hbcdef,
      hcardU, hcardU, hcardU, hcardU,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ C <;>
      simp [hxA, hxB, hxC]
  have hpos : ∀ (s : Finset γ), s.Nonempty → (0 : ℝ) < (s.card : ℝ) :=
    fun s hs => by exact_mod_cast Finset.card_pos.mpr hs
  have hABpos : (0 : ℝ) < a + b + ab + ac + bc + abc := by
    rw [← hAB]
    exact hpos _ (hA.mono Finset.subset_union_left)
  have hBCpos : (0 : ℝ) < b + c + ab + ac + bc + abc := by
    rw [← hBC]
    exact hpos _ (hB.mono Finset.subset_union_left)
  have hACpos : (0 : ℝ) < a + c + ab + ac + bc + abc := by
    rw [← hAC]
    exact hpos _ (hA.mono Finset.subset_union_left)
  rw [hsAC, hAC, hsAB, hAB, hsBC, hBC,
    div_add_div _ _ hABpos.ne' hBCpos.ne',
    div_le_div_iff₀ hACpos (mul_pos hABpos hBCpos)]
  have ha0 : (0 : ℝ) ≤ a := by rw [hadef]; exact Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ b := by rw [hbdef]; exact Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := by rw [hcdef]; exact Nat.cast_nonneg _
  have hab0 : (0 : ℝ) ≤ ab := by rw [habdef]; exact Nat.cast_nonneg _
  have hac0 : (0 : ℝ) ≤ ac := by rw [hacdef]; exact Nat.cast_nonneg _
  have hbc0 : (0 : ℝ) ≤ bc := by rw [hbcdef]; exact Nat.cast_nonneg _
  have habc0 : (0 : ℝ) ≤ abc := by rw [habcdef]; exact Nat.cast_nonneg _
  have hdiff : (0 : ℝ) ≤ ((a + b + ac + bc) * (b + c + ab + ac + bc + abc) +
        (b + c + ab + ac) * (a + b + ab + ac + bc + abc)) *
        (a + c + ab + ac + bc + abc) -
      (a + c + ab + bc) * ((a + b + ab + ac + bc + abc) *
        (b + c + ab + ac + bc + abc)) := by
    clear_value a b c ab ac bc abc
    ring_nf
    positivity
  linarith

/-- Proposition 1.3 (§1.3.2.2, p. 17): `1 − Jaccard` is a metric on the index
set when `f` is injective and takes nonempty values. (In the Lean division
convention a nonempty-value hypothesis is needed: for `f i = f j = ∅` the
similarity is `0/0 = 0` and the "metric" would give `1` at `(i,i)`; see the
counterexample in `Chapter1/Examples.lean`. The book's proof via the
unnormalized symmetric-difference metric and a basepoint transform does not
justify the triangle inequality; the proof here is the Venn-region expansion
of `jaccardDistance_triangle`, giving the min-hash inequality directly.) -/
@[bretto "B1.3-prop" (page := 17) (status := proved) (fidelity := strengthenedHyp) (note := "statement true; book proof unjustified (ERRATA E6); nonempty f values made explicit")]
theorem similarityMetric_isMetric {γ : Type*} [DecidableEq γ] {ι : Type*} [Fintype ι]
    (f : ι → Finset γ) (hf : Function.Injective f)
    (hne : ∀ i, (f i).Nonempty) :
    (∀ i, similarityMetric f f i i = 0) ∧
    (∀ i j, similarityMetric f f i j = similarityMetric f f j i) ∧
    (∀ i j, 0 ≤ similarityMetric f f i j) ∧
    (∀ i j k, similarityMetric f f i k ≤
      similarityMetric f f i j + similarityMetric f f j k) ∧
    (∀ i j, similarityMetric f f i j = 0 → i = j) := by
  classical
  have hformula : ∀ i j, similarityMetric f f i j =
      ((symmDiff (f i) (f j)).card : ℝ) / ((f i ∪ f j).card : ℝ) := by
    intro i j
    obtain ⟨x, hx⟩ := hne i
    exact similarityMetric_eq ⟨x, Finset.mem_union_left _ hx⟩
  refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_, fun i j k => ?_,
    fun i j h0 => ?_⟩
  · rw [hformula i i]
    have hself : symmDiff (f i) (f i) = ∅ := Finset.symmDiff_eq_empty.mpr rfl
    rw [hself]
    simp
  · unfold similarityMetric
    rw [edgeSimilarity_comm]
  · rw [hformula i j]
    positivity
  · rw [hformula i k, hformula i j, hformula j k]
    exact jaccardDistance_triangle (hne i) (hne j) (hne k)
  · rw [hformula i j] at h0
    have hden : ((f i ∪ f j).card : ℝ) ≠ 0 := by
      obtain ⟨x, hx⟩ := hne i
      exact_mod_cast (Finset.card_pos.mpr
        ⟨x, Finset.mem_union_left _ hx⟩).ne'
    have hcard : ((symmDiff (f i) (f j)).card : ℝ) = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right hden
    have hsymm : symmDiff (f i) (f j) = ∅ :=
      Finset.card_eq_zero.mp (by exact_mod_cast hcard)
    have hEq : f i = f j := by
      ext x
      constructor
      · intro hx
        by_contra hxnot
        have hmem : x ∈ symmDiff (f i) (f j) :=
          Finset.mem_symmDiff.mpr (Or.inl ⟨hx, hxnot⟩)
        rw [hsymm] at hmem
        exact Finset.notMem_empty x hmem
      · intro hx
        by_contra hxnot
        have hmem : x ∈ symmDiff (f i) (f j) :=
          Finset.mem_symmDiff.mpr (Or.inr ⟨hx, hxnot⟩)
        rw [hsymm] at hmem
        exact Finset.notMem_empty x hmem
    exact hf hEq

/-- Remark (§1.3.2.2, p. 18): without injectivity of `f`, `s̃` is still a
pseudo-metric (reflexive, symmetric, nonnegative, triangle inequality). -/
@[bretto "B1.3.2.2-pseudometric" (page := 18) (status := proved) (fidelity := strengthenedHyp)
  (note := "nonempty f values made explicit")]
theorem similarityMetric_isPseudoMetric {γ : Type*} [DecidableEq γ] {ι : Type*}
    [Fintype ι] (f : ι → Finset γ) (hne : ∀ i, (f i).Nonempty) :
    (∀ i, similarityMetric f f i i = 0) ∧
    (∀ i j, similarityMetric f f i j = similarityMetric f f j i) ∧
    (∀ i j, 0 ≤ similarityMetric f f i j) ∧
    (∀ i j k, similarityMetric f f i k ≤
      similarityMetric f f i j + similarityMetric f f j k) := by
  classical
  have hformula : ∀ i j, similarityMetric f f i j =
      ((symmDiff (f i) (f j)).card : ℝ) / ((f i ∪ f j).card : ℝ) := by
    intro i j
    obtain ⟨x, hx⟩ := hne i
    exact similarityMetric_eq ⟨x, Finset.mem_union_left _ hx⟩
  refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_, fun i j k => ?_⟩
  · rw [hformula i i, Finset.symmDiff_eq_empty.mpr rfl]
    simp
  · unfold similarityMetric
    rw [edgeSimilarity_comm]
  · rw [hformula i j]
    positivity
  · rw [hformula i k, hformula i j, hformula j k]
    exact jaccardDistance_triangle (hne i) (hne j) (hne k)

/-- The (unnormalized) Laplacian matrix of §1.3.1 is positive semidefinite:
it is the weighted graph Laplacian for the pair weights `adjEntry`, with
quadratic form `½ Σ_{a,b} w_{ab} (x_a - x_b)²`. (PaperLib's Laplacian is
Banerjee's differently-weighted matrix; conventions do not match — see
`docs/GAPS.md` §12.) -/
theorem laplacianMatrix_map_posSemidef (H : MultiHypergraph V ι) {n : ℕ}
    (ev : Fin n ≃ V) :
    ((H.laplacianMatrix ev).map (fun x : ℤ => (x : ℝ))).PosSemidef := by
  classical
  have : Fintype V := Fintype.ofEquiv (Fin n) ev
  set w : Fin n → Fin n → ℝ := fun a b => (H.adjEntry (ev a) (ev b) : ℝ) with hwdef
  have hw0 : ∀ a b, ev b ∉ H.verts → w a b = 0 := by
    intro a b hb
    show (H.adjEntry (ev a) (ev b) : ℝ) = 0
    by_cases h : ev a = ev b
    · simp [adjEntry, h]
    · have hfilter : (Finset.univ.filter
          fun i => ev a ∈ H.edge i ∧ ev b ∈ H.edge i) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        exact hb (H.edge_subset_verts i (Finset.mem_filter.mp hi).2.2)
      simp [adjEntry, h, hfilter]
  have hw0' : ∀ a b, ev a ∉ H.verts → w a b = 0 := by
    intro a b ha
    show (H.adjEntry (ev a) (ev b) : ℝ) = 0
    by_cases h : ev a = ev b
    · simp [adjEntry, h]
    · have hfilter : (Finset.univ.filter
          fun i => ev a ∈ H.edge i ∧ ev b ∈ H.edge i) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        exact ha (H.edge_subset_verts i (Finset.mem_filter.mp hi).2.1)
      simp [adjEntry, h, hfilter]
  have hsumw : ∀ a, ∑ b, w a b = (H.adjDegree (ev a) : ℝ) := by
    intro a
    calc (∑ b, w a b) = ∑ y : V, (H.adjEntry (ev a) y : ℝ) := by
          rw [hwdef]
          exact Equiv.sum_comp ev (fun y => (H.adjEntry (ev a) y : ℝ))
      _ = ∑ y ∈ H.verts, (H.adjEntry (ev a) y : ℝ) :=
          (Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => by
            have h0 := hw0 a (ev.symm y) (by
              rw [Equiv.apply_symm_apply]
              exact hy)
            rw [hwdef] at h0
            simpa using h0)).symm
      _ = ((∑ y ∈ H.verts, H.adjEntry (ev a) y : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
      _ = (H.adjDegree (ev a) : ℝ) := rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.map_apply,
      laplacianMatrix, Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal,
      adjacencyMatrix]
    by_cases hab : a = b
    · subst hab
      simp [adjEntry]
    · rw [ite_eq_right hab, ite_eq_right (fun h => hab h.symm), H.adjEntry_symm]
  · intro x
    have hquad : Star.star x ⬝ᵥ
        (((H.laplacianMatrix ev).map (fun x : ℤ => (x : ℝ))) *ᵥ x) =
        (1 / 2 : ℝ) * ∑ a, ∑ b, w a b * (x a - x b) ^ 2 := by
      have hsymm : (∑ a, ∑ b, w a b * x b ^ 2) = ∑ a, ∑ b, w a b * x a ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        show w b a * x a ^ 2 = w a b * x a ^ 2
        rw [hwdef]
        simp only []
        rw [H.adjEntry_symm]
      have hexpand : ∀ a b : Fin n, w a b * (x a - x b) ^ 2 =
          w a b * x a ^ 2 - 2 * (w a b * (x a * x b)) + w a b * x b ^ 2 :=
        fun a b => by ring
      calc Star.star x ⬝ᵥ
            (((H.laplacianMatrix ev).map (fun x : ℤ => (x : ℝ))) *ᵥ x)
          = ∑ a, x a * ((H.adjDegree (ev a) : ℝ) * x a -
              ∑ b, w a b * x b) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
              laplacianMatrix, Matrix.map_apply, Matrix.sub_apply, Matrix.diagonal,
              Matrix.of_apply, adjacencyMatrix, hwdef, Int.cast_sub, Int.cast_natCast,
              Int.cast_ite]
            apply Finset.sum_congr rfl
            intro a _
            have hper : (∑ b, x a * (((if a = b then (H.adjDegree (ev a) : ℝ) else 0) -
                  w a b) * x b)) =
                x a * ((H.adjDegree (ev a) : ℝ) * x a - ∑ b, w a b * x b) := by
              calc (∑ b, x a * (((if a = b then (H.adjDegree (ev a) : ℝ) else 0) -
                      w a b) * x b))
                  = ∑ b, (x a * ((if a = b then (H.adjDegree (ev a) : ℝ) else 0) * x b) -
                      x a * (w a b * x b)) := by
                    apply Finset.sum_congr rfl
                    intro b _
                    ring
                _ = (∑ b, x a * ((if a = b then (H.adjDegree (ev a) : ℝ) else 0) * x b)) -
                      ∑ b, x a * (w a b * x b) := by rw [Finset.sum_sub_distrib]
                _ = x a * ((H.adjDegree (ev a) : ℝ) * x a) -
                      x a * (∑ b, w a b * x b) := by
                    congr 1
                    · rw [← Finset.mul_sum]
                      congr 1
                      rw [Finset.sum_eq_single a]
                      · simp
                      · intro b _ hb
                        simp [show a ≠ b from fun h => hb h.symm]
                      · intro h
                        exact absurd (Finset.mem_univ a) h
                    · rw [Finset.mul_sum]
                _ = x a * ((H.adjDegree (ev a) : ℝ) * x a -
                      ∑ b, w a b * x b) := by ring
            rw [Finset.mul_sum]
            exact hper
        _ = (∑ a, ∑ b, w a b * x a ^ 2) - ∑ a, ∑ b, w a b * (x a * x b) := by
            have hper2 : ∀ a : Fin n, x a * ((H.adjDegree (ev a) : ℝ) * x a -
                  ∑ b, w a b * x b) =
                (∑ b, w a b * x a ^ 2) - ∑ b, w a b * (x a * x b) := by
              intro a
              rw [← hsumw a, mul_sub, Finset.sum_mul, Finset.mul_sum]
              congr 1
              · apply Finset.sum_congr rfl
                intro b _
                ring
              · rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro b _
                ring
            simp_rw [hper2]
            rw [Finset.sum_sub_distrib]
        _ = (1 / 2 : ℝ) * ∑ a, ∑ b, w a b * (x a - x b) ^ 2 := by
            have hexp2 : (∑ a, ∑ b, w a b * (x a - x b) ^ 2) =
                2 * ((∑ a, ∑ b, w a b * x a ^ 2) -
                  ∑ a, ∑ b, w a b * (x a * x b)) := by
              simp_rw [hexpand]
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              rw [hsymm]
              have hmid : (∑ a, ∑ b, 2 * (w a b * (x a * x b))) =
                  2 * (∑ a, ∑ b, w a b * (x a * x b)) := by
                simp only [Finset.mul_sum]
              rw [hmid]
              ring
            rw [hexp2]
            ring
    rw [hquad]
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- The normalized Laplacian `ℒ(H)` is positive semidefinite (a nonnegative
scalar multiple of the PSD matrix above; the scalar is `0` in the degenerate
zero-total-degree case, by the real-division convention). -/
theorem normalizedLaplacian_posSemidef (H : MultiHypergraph V ι) {n : ℕ}
    (ev : Fin n ≃ V) :
    (H.normalizedLaplacian ev).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (H.normalizedLaplacian_isHermitian ev) (fun x => ?_)
  have hscalar : (0 : ℝ) ≤ ((∑ x ∈ H.verts, H.adjDegree x : ℕ) : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  have hL := (laplacianMatrix_map_posSemidef H ev).dotProduct_mulVec_nonneg x
  have heq : Star.star x ⬝ᵥ ((H.normalizedLaplacian ev) *ᵥ x) =
      ((∑ x ∈ H.verts, H.adjDegree x : ℕ) : ℝ)⁻¹ *
        (Star.star x ⬝ᵥ
          (((H.laplacianMatrix ev).map (fun x : ℤ => (x : ℝ))) *ᵥ x)) := by
    simp only [normalizedLaplacian, dotProduct, Matrix.mulVec, Matrix.smul_apply,
      Pi.star_apply, star_trivial]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp [smul_eq_mul]
    ring
  rw [heq]
  exact mul_nonneg hscalar hL

/-- Entropy spectral facts (§1.3.1, p. 9): under the positive-total-degree
hypothesis (without it the normalized scalar is `0⁻¹ = 0` and the eigenvalue
sum is `0`, not `1`), the eigenvalues of `ℒ(H)` lie in `[0,1]` and sum to
`1` — a discrete probability distribution. -/
@[bretto "B1.3.1-spectral" (page := 9) (status := proved) (fidelity := faithful) (note := "positive-total-degree hypothesis made explicit (zero case gives sum 0)")]
theorem normalizedLaplacian_eigenvalues_bounds (H : MultiHypergraph V ι) {n : ℕ}
    (ev : Fin n ≃ V) (hS : 0 < ∑ x ∈ H.verts, H.adjDegree x) :
    (∀ i, 0 ≤ (H.normalizedLaplacian_isHermitian ev).eigenvalues i ∧
      (H.normalizedLaplacian_isHermitian ev).eigenvalues i ≤ 1) ∧
    ∑ i, (H.normalizedLaplacian_isHermitian ev).eigenvalues i = 1 := by
  classical
  have : Fintype V := Fintype.ofEquiv (Fin n) ev
  have hPSD := normalizedLaplacian_posSemidef H ev
  have hHerm := H.normalizedLaplacian_isHermitian ev
  have hnonneg : ∀ i, 0 ≤ hHerm.eigenvalues i := by
    intro i
    rw [hHerm.eigenvalues_eq i]
    simpa only [RCLike.re_to_real, star_trivial] using
      hPSD.dotProduct_mulVec_nonneg _
  have hsum : ∑ i, hHerm.eigenvalues i = 1 := by
    have htrace := hHerm.trace_eq_sum_eigenvalues
    have htrace1 : (H.normalizedLaplacian ev).trace = 1 := by
      have hw0' : ∀ y ∉ H.verts, H.adjDegree y = 0 := by
        intro y hy
        apply Finset.sum_eq_zero
        intro z hz
        show H.adjEntry y z = 0
        by_cases h : y = z
        · subst h
          simp [adjEntry]
        · have hfilter : (Finset.univ.filter
              fun i => y ∈ H.edge i ∧ z ∈ H.edge i) = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro i hi
            exact hy (H.edge_subset_verts i (Finset.mem_filter.mp hi).2.1)
          simp [adjEntry, h, hfilter]
      have hsumdeg : (∑ a : Fin n, H.adjDegree (ev a)) =
          ∑ x ∈ H.verts, H.adjDegree x := by
        calc (∑ a : Fin n, H.adjDegree (ev a)) = ∑ y : V, H.adjDegree y :=
              Equiv.sum_comp ev _
          _ = ∑ y ∈ H.verts, H.adjDegree y :=
              (Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => hw0' y hy)).symm
      have hdiag : ∀ a : Fin n, (H.normalizedLaplacian ev) a a =
          ((∑ x ∈ H.verts, H.adjDegree x : ℕ) : ℝ)⁻¹ *
            (H.adjDegree (ev a) : ℝ) := by
        intro a
        simp only [normalizedLaplacian, Matrix.smul_apply, Matrix.map_apply,
          laplacianMatrix, Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal,
          smul_eq_mul, Int.cast_sub, Int.cast_natCast]
        simp [adjacencyMatrix, adjEntry]
      calc (H.normalizedLaplacian ev).trace
          = ∑ a, ((∑ x ∈ H.verts, H.adjDegree x : ℕ) : ℝ)⁻¹ *
              (H.adjDegree (ev a) : ℝ) := by
            simp only [Matrix.trace, Matrix.diag]
            exact Finset.sum_congr rfl (fun a _ => hdiag a)
        _ = ((∑ x ∈ H.verts, H.adjDegree x : ℕ) : ℝ)⁻¹ *
              ∑ a, (H.adjDegree (ev a) : ℝ) := by
            rw [Finset.mul_sum]
        _ = ((∑ x ∈ H.verts, H.adjDegree x : ℕ) : ℝ)⁻¹ *
              ((∑ x ∈ H.verts, H.adjDegree x : ℕ) : ℝ) := by
            congr 1
            rw [← Nat.cast_sum, hsumdeg]
        _ = 1 := inv_mul_cancel₀ (by exact_mod_cast hS.ne')
    exact htrace.symm.trans htrace1
  refine ⟨fun i => ⟨hnonneg i, ?_⟩, hsum⟩
  have hle := Finset.single_le_sum (f := hHerm.eigenvalues)
    (fun i _ => hnonneg i) (Finset.mem_univ i)
  rwa [hsum] at hle

/-- The incidence matrix with subtype enumerations (rows indexed by
`Fin n ≃ ↥H.verts`). The existing `incidenceMatrix` enumerates the ambient
vertex type, which forces `verts` to be everything; this variant is the one
for which the p. 8 submatrix remark can be stated for proper induced
subhypergraphs. -/
def incidenceMatrixOfEnumeration (H : MultiHypergraph V ι) {n m : ℕ}
    (ev : Fin n ≃ ↥H.verts) (ei : Fin m ≃ ι) : Matrix (Fin n) (Fin m) ℕ :=
  fun a b => if (ev a).val ∈ H.edge (ei b) then 1 else 0

/-- P. 8 remark: the incidence matrices of induced, sub- and partial
hypergraphs are submatrices of the incidence matrix of `H` (for compatible
enumerations: each subhypergraph enumeration is pulled back along the
ambient enumeration). -/
@[bretto "B1.8-remark" (page := 8) (status := proved) (fidelity := convention) (note := "subtype enumerations; existing incidenceMatrix forces ambient type = verts")]
theorem incidenceMatrix_submatrix (H : MultiHypergraph V ι) {n m : ℕ}
    (ev : Fin n ≃ ↥H.verts) (ei : Fin m ≃ ι) :
    (∀ (V' : Finset V) (hV' : V' ⊆ H.verts) {n' m'}
      (ev' : Fin n' ≃ ↥(H.induced V' hV').verts)
      (ei' : Fin m' ≃ ↥(H.inducedIndices V')),
      (H.induced V' hV').incidenceMatrixOfEnumeration ev' ei' =
        (H.incidenceMatrixOfEnumeration ev ei).submatrix
          (fun a => ev.symm ⟨(ev' a).val, hV' (ev' a).property⟩)
          (fun b => ei.symm (ei' b).val)) ∧
    (∀ (V' : Finset V) (hV' : V' ⊆ H.verts) {n' m'}
      (ev' : Fin n' ≃ ↥(H.subhypergraph V' hV').verts)
      (ei' : Fin m' ≃ ↥(H.subhypergraphIndices V')),
      (H.subhypergraph V' hV').incidenceMatrixOfEnumeration ev' ei' =
        (H.incidenceMatrixOfEnumeration ev ei).submatrix
          (fun a => ev.symm ⟨(ev' a).val, hV' (ev' a).property⟩)
          (fun b => ei.symm (ei' b).val)) ∧
    (∀ (J : Finset ι) {n' m'}
      (ev' : Fin n' ≃ ↥(H.partialHypergraph J).verts)
      (ei' : Fin m' ≃ ↥J),
      (H.partialHypergraph J).incidenceMatrixOfEnumeration ev' ei' =
        (H.incidenceMatrixOfEnumeration ev ei).submatrix
          (fun a => ev.symm ⟨(ev' a).val, by
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (ev' a).property
            exact H.edge_subset_verts i hi⟩)
          (fun b => ei.symm (ei' b).val)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro V' hV' n' m' ev' ei'
    have hedge : ∀ j : ↥(H.inducedIndices V'),
        (H.induced V' hV').edge j = H.trace V' j.val := fun j => rfl
    ext a b
    by_cases hmem : (ev' a).val ∈ H.edge (ei' b).val
    · have hprop : (ev' a).val ∈ V' := (ev' a).property
      simp [hedge, incidenceMatrixOfEnumeration, Matrix.submatrix_apply, trace,
        hmem, Finset.mem_inter, hprop]
    · simp [hedge, incidenceMatrixOfEnumeration, Matrix.submatrix_apply, trace,
        hmem, Finset.mem_inter]
  · intro V' hV' n' m' ev' ei'
    have hedge : ∀ j : ↥(H.subhypergraphIndices V'),
        (H.subhypergraph V' hV').edge j = H.edge j.val := fun j => rfl
    ext a b
    simp [hedge, incidenceMatrixOfEnumeration, Matrix.submatrix_apply]
  · intro J n' m' ev' ei'
    have hedge : ∀ j : ↥J, (H.partialHypergraph J).edge j = H.edge j.val :=
      fun j => rfl
    ext a b
    simp [hedge, incidenceMatrixOfEnumeration, Matrix.submatrix_apply]

/-! ### §1.3.3 Hypergraph morphism; groups and symmetries -/

/-- A hypergraph morphism in the sense of §1.3.3 (p. 18): a vertex map whose
image of every hyperedge is again a hyperedge. Bretto states this for
hypergraphs without repeated hyperedges. This is the *equality* convention;
Chapter 5 (p. 84) uses a different, containment-based notion
(`docs/GAPS.md` §7) — the two must never be unified. -/
def IsEdgeMorphism {V' : Type*} [DecidableEq V'] {ι' : Type*} [Fintype ι']
    (H : MultiHypergraph V ι) (H' : MultiHypergraph V' ι') (f : V → V') : Prop :=
  ∀ i, ∃ j, (H.edge i).image f = H'.edge j

/-- The identity map is an edge morphism. -/
theorem isEdgeMorphism_id (H : MultiHypergraph V ι) :
    IsEdgeMorphism H H id := by
  intro i
  exact ⟨i, by simp only [Finset.image_id]⟩

omit [DecidableEq V] in
/-- Edge morphisms compose (§1.3.3, p. 18: hypergraphs form a category under
these morphisms; we record identity and composition without formalising the
category instance). -/
theorem IsEdgeMorphism.comp {V' : Type*} [DecidableEq V'] {ι' : Type*} [Fintype ι']
    {V'' : Type*} [DecidableEq V''] {ι'' : Type*} [Fintype ι'']
    {H : MultiHypergraph V ι} {H' : MultiHypergraph V' ι'}
    {H'' : MultiHypergraph V'' ι''}
    {f : V → V'} {g : V' → V''}
    (hf : IsEdgeMorphism H H' f) (hg : IsEdgeMorphism H' H'' g) :
    IsEdgeMorphism H H'' (g ∘ f) := by
  intro i
  obtain ⟨j, hj⟩ := hf i
  obtain ⟨k, hk⟩ := hg j
  refine ⟨k, ?_⟩
  rw [← hk, ← hj, Finset.image_image]

/-- An isomorphism of hypergraphs (§1.3.3, pp. 18–19): bijections on vertices
and edge indices intertwining the edge families. -/
structure HypergraphIso {V' : Type*} [DecidableEq V'] {ι' : Type*} [Fintype ι']
    (H : MultiHypergraph V ι) (H' : MultiHypergraph V' ι') where
  vertEquiv : V ≃ V'
  edgeEquiv : ι ≃ ι'
  image_edge : ∀ i, H'.edge (edgeEquiv i) = (H.edge i).image vertEquiv

/-- `H ≃ H'` in Bretto's notation (§1.3.3, p. 19). -/
def Isomorphic {V' : Type*} [DecidableEq V'] {ι' : Type*} [Fintype ι']
    (H : MultiHypergraph V ι) (H' : MultiHypergraph V' ι') : Prop :=
  Nonempty (HypergraphIso H H')

/-- The identity isomorphism. -/
def HypergraphIso.refl (H : MultiHypergraph V ι) : HypergraphIso H H where
  vertEquiv := Equiv.refl _
  edgeEquiv := Equiv.refl _
  image_edge := fun _i => by
    ext x
    simp

/-- Isomorphisms are symmetric. -/
def HypergraphIso.symm {V' : Type*} [DecidableEq V'] {ι' : Type*} [Fintype ι']
    {H : MultiHypergraph V ι} {H' : MultiHypergraph V' ι'}
    (e : HypergraphIso H H') : HypergraphIso H' H where
  vertEquiv := e.vertEquiv.symm
  edgeEquiv := e.edgeEquiv.symm
  image_edge := by
    intro j
    have h := e.image_edge (e.edgeEquiv.symm j)
    rw [Equiv.apply_symm_apply] at h
    rw [h, Finset.image_image]
    have hcomp : (⇑e.vertEquiv.symm ∘ ⇑e.vertEquiv) = id :=
      funext fun x => Equiv.symm_apply_apply _ _
    rw [hcomp, Finset.image_id]

/-- Isomorphisms compose. -/
def HypergraphIso.trans {V' : Type*} [DecidableEq V'] {ι' : Type*} [Fintype ι']
    {V'' : Type*} [DecidableEq V''] {ι'' : Type*} [Fintype ι'']
    {H : MultiHypergraph V ι} {H' : MultiHypergraph V' ι'}
    {H'' : MultiHypergraph V'' ι''}
    (e₁ : HypergraphIso H H') (e₂ : HypergraphIso H' H'') :
    HypergraphIso H H'' where
  vertEquiv := e₁.vertEquiv.trans e₂.vertEquiv
  edgeEquiv := e₁.edgeEquiv.trans e₂.edgeEquiv
  image_edge := by
    intro i
    simp only [Equiv.trans_apply, Equiv.coe_trans]
    rw [e₂.image_edge, e₁.image_edge, Finset.image_image]

/-- The automorphism group `Aut(H)` (§1.3.3, p. 20), as a subgroup of vertex
and edge-index permutations whose pairs intertwine the edge families. -/
def autSubgroup (H : MultiHypergraph V ι) :
    Subgroup (Equiv.Perm V × Equiv.Perm ι) where
  carrier := {p | ∀ i, H.edge (p.2 i) = (H.edge i).image p.1}
  mul_mem' := by
    intro p q hp hq i
    simp only [Prod.fst_mul, Prod.snd_mul, Equiv.Perm.mul_apply, Equiv.Perm.coe_mul]
    rw [hp (q.2 i), hq i, Finset.image_image]
  one_mem' := by
    intro i
    simp
  inv_mem' := by
    intro p hp i
    have h := hp (p.2.symm i)
    rw [Equiv.apply_symm_apply] at h
    simp only [Prod.fst_inv, Prod.snd_inv, Equiv.Perm.inv_def]
    rw [h, Finset.image_image]
    have hcomp : (⇑p.1.symm ∘ ⇑p.1) = id :=
      funext fun x => Equiv.symm_apply_apply _ _
    rw [hcomp, Finset.image_id]

/-- Vertex transitivity (§1.3.3, p. 20). Bretto states this for simple
hypergraphs; the definition makes sense for every `H`. -/
def IsVertexTransitive (H : MultiHypergraph V ι) : Prop :=
  ∀ x ∈ H.verts, ∀ y ∈ H.verts, ∃ p ∈ H.autSubgroup, p.1 x = y

/-- Hyperedge transitivity (§1.3.3, p. 20). -/
def IsEdgeTransitive (H : MultiHypergraph V ι) : Prop :=
  ∀ i j, ∃ p ∈ H.autSubgroup, p.2 i = j

/-- A symmetric hypergraph is both vertex- and hyperedge-transitive
(§1.3.3, p. 20). -/
def IsSymmetricHypergraph (H : MultiHypergraph V ι) : Prop :=
  H.IsVertexTransitive ∧ H.IsEdgeTransitive

/-- Proposition 1.4, forward direction (§1.3.3, p. 20): an isomorphism induces
an isomorphism of duals (for hypergraphs without isolated vertices). -/
def HypergraphIso.dualIso {V' : Type*} [DecidableEq V'] {ι' : Type*} [Fintype ι']
    [DecidableEq ι'] {H : MultiHypergraph V ι} {H' : MultiHypergraph V' ι'}
    (e : HypergraphIso H H') (hH : H.IsWithoutIsolatedVertex)
    (hH' : H'.IsWithoutIsolatedVertex) : HypergraphIso H.dual H'.dual := by
  refine ⟨e.edgeEquiv, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    refine ⟨e.vertEquiv x.val, ?_⟩
    have hx : x.val ∈ H.edgeUnion := by
      rw [hH]
      exact x.property
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    have hmem : e.vertEquiv x.val ∈ (H.edge i).image e.vertEquiv :=
      Finset.mem_image.mpr ⟨x.val, hxi, rfl⟩
    rw [← e.image_edge i] at hmem
    exact H'.edge_subset_verts _ hmem
  · intro y
    refine ⟨e.vertEquiv.symm y.val, ?_⟩
    have hy : y.val ∈ H'.edgeUnion := by
      rw [hH']
      exact y.property
    obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hy
    have h1 : y.val ∈ H'.edge (e.edgeEquiv (e.edgeEquiv.symm j)) := by
      rw [Equiv.apply_symm_apply]
      exact hyj
    rw [e.image_edge] at h1
    obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp h1
    have hw2 : w = e.vertEquiv.symm y.val := by
      rw [← hfw, Equiv.symm_apply_apply]
    exact H.edge_subset_verts _ (hw2 ▸ hw)
  · intro x
    exact Subtype.ext (Equiv.symm_apply_apply _ _)
  · intro y
    exact Subtype.ext (Equiv.apply_symm_apply _ _)
  · intro x
    ext j
    show j ∈ H'.star (e.vertEquiv x.val) ↔
      j ∈ (H.star x.val).image e.edgeEquiv
    simp only [star, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      refine ⟨e.edgeEquiv.symm j, ?_, Equiv.apply_symm_apply _ _⟩
      have h1 : e.vertEquiv x.val ∈ H'.edge (e.edgeEquiv (e.edgeEquiv.symm j)) := by
        rw [Equiv.apply_symm_apply]
        exact hj
      rw [e.image_edge] at h1
      obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp h1
      have hw2 : w = x.val := by
        have h := congrArg (⇑e.vertEquiv.symm) hfw
        simpa using h
      rw [hw2] at hw
      exact hw
    · rintro ⟨i, hi, rfl⟩
      rw [e.image_edge i]
      exact Finset.mem_image.mpr ⟨x.val, hi, rfl⟩

/-- The double dual is isomorphic to the original hypergraph, when every
element of the vertex type is a vertex. -/
def HypergraphIso.dualDual {H : MultiHypergraph V ι} [DecidableEq ι]
    (hv : ∀ x, x ∈ H.verts) : HypergraphIso H.dual.dual H where
  vertEquiv :=
    ⟨Subtype.val, fun x => ⟨x, hv x⟩, fun _x => rfl, fun _x => rfl⟩
  edgeEquiv :=
    ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ i⟩, fun _i => rfl, fun _i => rfl⟩
  image_edge := by
    intro k
    ext v
    simp only [Finset.mem_image]
    constructor
    · intro hv2
      refine ⟨⟨v, H.edge_subset_verts _ hv2⟩, ?_, rfl⟩
      have hv3 : v ∈ H.edge k.val := hv2
      simpa [dual, star] using hv3
    · rintro ⟨x, hx, rfl⟩
      have hx2 : x.val ∈ H.edge k.val := by
        simpa [dual, star] using hx
      exact hx2

/-- Proposition 1.4 (§1.3.3, p. 20): two hypergraphs without isolated vertices
(and with every element of the vertex type a vertex, no empty hyperedge) are
isomorphic iff their duals are. -/
@[bretto "B1.4-prop" (page := 20) (status := proved) (fidelity := strengthenedHyp)
  (note := "adds nonempty-edge and full-vertex-type hypotheses")]
theorem isomorphic_dual_iff {V' : Type*} [DecidableEq V'] {ι' : Type*} [Fintype ι']
    [DecidableEq ι'] {H : MultiHypergraph V ι} {H' : MultiHypergraph V' ι'}
    [DecidableEq ι]
    (hH : H.IsWithoutIsolatedVertex) (hH' : H'.IsWithoutIsolatedVertex)
    (hne : ∀ i, (H.edge i).Nonempty) (hne' : ∀ i, (H'.edge i).Nonempty)
    (hv : ∀ x, x ∈ H.verts) (hv' : ∀ x, x ∈ H'.verts) :
    Isomorphic H H' ↔ Isomorphic H.dual H'.dual := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.dualIso hH hH'⟩
  · intro hd
    obtain ⟨e⟩ := hd
    have hdual : H.dual.IsWithoutIsolatedVertex := by
      show H.dual.edgeUnion = H.dual.verts
      ext i
      have hmem : i ∈ H.dual.edgeUnion ↔ ∃ x : ↥H.verts, i ∈ H.dual.edge x := by
        simp [edgeUnion]
      rw [hmem]
      constructor
      · intro _
        exact Finset.mem_univ i
      · intro _
        obtain ⟨v, hv2⟩ := hne i
        exact ⟨⟨v, hv v⟩, by simpa [dual, star] using hv2⟩
    have hdual' : H'.dual.IsWithoutIsolatedVertex := by
      show H'.dual.edgeUnion = H'.dual.verts
      ext i
      have hmem : i ∈ H'.dual.edgeUnion ↔ ∃ x : ↥H'.verts, i ∈ H'.dual.edge x := by
        simp [edgeUnion]
      rw [hmem]
      constructor
      · intro _
        exact Finset.mem_univ i
      · intro _
        obtain ⟨v, hv2⟩ := hne' i
        exact ⟨⟨v, hv' v⟩, by simpa [dual, star] using hv2⟩
    exact ⟨(HypergraphIso.dualDual hv).symm.trans
      ((e.dualIso hdual hdual').trans (HypergraphIso.dualDual hv'))⟩

end FinsetViews

end MultiHypergraph

end Bretto
