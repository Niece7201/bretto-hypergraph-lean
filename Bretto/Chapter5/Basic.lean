import Bretto.Chapter4.Basic
import Bretto.Meta.Tag

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chapter 5: reduction and contraction of hypergraphs (§§5.1–5.2)

Definitions for the Chapter 5 morphism (containment sense), the reduced
hypergraph `RH` of Algorithm 6, its associated graph (Algorithm 8), and
eccentricity (used by HR-MST, Algorithm 9). The executable Algorithms 6–9
themselves are stubs, as with Algorithms 1–5; `RH` is parameterized by the
covering family `B` of Step 2. Deferred statements live in
`Bretto/Chapter5/Statements.lean`; conventions and audit notes are in
`docs/GAPS.md` §22.

Bretto's standing assumptions for the chapter (§5.1, p. 83: no loops except
isolated loop edges, simple, no isolated vertices) are carried as explicit
hypotheses where needed (`docs/GAPS.md` §22).
-/

namespace Bretto

universe u v

namespace MultiHypergraph

variable {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]

/-! ## §5.1 Introduction -/

/-- An isolated hyperedge (§5.1, p. 83): disjoint from every other hyperedge. -/
def IsIsolatedHyperedge (H : MultiHypergraph V ι) (i : ι) : Prop :=
  ∀ j, j ≠ i → Disjoint (H.edge i) (H.edge j)

/-! ## §5.2 Reduction algorithms: the Chapter 5 morphism -/

/-- A morphism in the Chapter 5 sense (§5.2, p. 84): the image of every
hyperedge is *contained in* a hyperedge. This is distinct from the §1.3.3
equality notion `IsEdgeMorphism` and is never unified with it
(`docs/GAPS.md` §7). Bretto states it for simple hypergraphs; simplicity is
not part of the predicate. -/
@[bretto "B5.1-def-morph" (page := 84) (status := defined) (fidelity := convention)
  (note := "containment morphism; distinct from Ch. 1 equality morphism")]
def IsContainedMorphism {V' : Type*} [DecidableEq V'] {ι' : Type*} [Fintype ι']
    (H : MultiHypergraph V ι) (H' : MultiHypergraph V' ι') (f : V → V') : Prop :=
  ∀ i, ∃ j, (H.edge i).image f ⊆ H'.edge j

/-- The identity is a Chapter 5 morphism. -/
theorem isContainedMorphism_id (H : MultiHypergraph V ι) :
    IsContainedMorphism H H id := by
  intro i
  exact ⟨i, by simp⟩

omit [DecidableEq V] in
/-- Chapter 5 morphisms compose. -/
theorem IsContainedMorphism.comp {V' : Type*} [DecidableEq V'] {ι' : Type*}
    [Fintype ι'] {V'' : Type*} [DecidableEq V''] {ι'' : Type*} [Fintype ι'']
    {H : MultiHypergraph V ι} {H' : MultiHypergraph V' ι'}
    {H'' : MultiHypergraph V'' ι''} {f : V → V'} {g : V' → V''}
    (hf : IsContainedMorphism H H' f) (hg : IsContainedMorphism H' H'' g) :
    IsContainedMorphism H H'' (g ∘ f) := by
  intro i
  obtain ⟨j, hj⟩ := hf i
  obtain ⟨k, hk⟩ := hg j
  refine ⟨k, ?_⟩
  rw [← Finset.image_image]
  exact (Finset.image_subset_image hj).trans hk

omit [DecidableEq V] in
/-- Every §1.3.3 edge morphism is a Chapter 5 morphism (equality implies
containment); the converse is false. -/
theorem IsEdgeMorphism.isContainedMorphism {V' : Type*} [DecidableEq V']
    {ι' : Type*} [Fintype ι'] {H : MultiHypergraph V ι}
    {H' : MultiHypergraph V' ι'} {f : V → V'}
    (hf : IsEdgeMorphism H H' f) : IsContainedMorphism H H' f := by
  intro i
  obtain ⟨j, hj⟩ := hf i
  exact ⟨j, le_of_eq hj⟩

/-! ## §5.2.1 A generic algorithm: the reduced hypergraph -/

/-- The touching-cover property of Step 2 (§5.2.1, p. 84): every hyperedge
index lies in `W_b` (is `touchingEdges b`) for some selected `b ∈ B`. -/
def IsTouchingCover (H : MultiHypergraph V ι) (B : Finset ι) : Prop :=
  ∀ i, ∃ b ∈ B, i ∈ H.touchingEdges b

/-- The reduced hypergraph of Algorithm 6, Step 3 (§5.2.1, pp. 84–85),
parameterized by the selected family `B ⊆ ι`: vertices are the elements of
`B`, and the hyperedge at `b` is `A_b = {b' ∈ B | W_b ∩ W_{b'} ≠ ∅}`, where
`W_b = touchingEdges b` is the family of hyperedges meeting `e_b`. (The
printed `∩ = ∅` in the algorithm is `≠ ∅`; `docs/GAPS.md` §22.) With the
book's set semantics `RE` deduplicates equal `A_b`; here indices keep
multiplicity, as everywhere in this project. -/
@[bretto "B5.2.1-def-rh" (page := 84) (status := defined) (fidelity := convention)
  (note := "B-parameterized indexed RH; duplicate edges kept")]
def reductionHypergraph [DecidableEq ι] (H : MultiHypergraph V ι) (B : Finset ι) :
    MultiHypergraph ↥B ↥B where
  verts := Finset.univ
  edge := fun b => Finset.univ.filter fun b' =>
    (H.touchingEdges b.val ∩ H.touchingEdges b'.val).Nonempty
  edge_subset_verts := fun _b => Finset.subset_univ _

/-- The deduplicated (set-valued) reduction `RE` of Algorithm 6 Step 3:
its edge indices are the *distinct* hyperedge values in the support of the
indexed `RH`. This is the book's set-semantics `RH = (RV; RE)` (where
`RE := RE ∪ {A_{e_i}}`), and it has no repeated hyperedge by construction. -/
@[bretto "B5.2.1-def-re" (page := 84) (status := defined) (fidelity := faithful)
  (note := "set-valued deduplicated RE view of the indexed RH")]
def reductionSetHypergraph [DecidableEq ι] (H : MultiHypergraph V ι) (B : Finset ι) :
    MultiHypergraph ↥B ↥(H.reductionHypergraph B).support where
  verts := Finset.univ
  edge := fun s => s.val
  edge_subset_verts := fun _s => Finset.subset_univ _

/-- The graph associated to a reduced hypergraph (Algorithm 8, §5.2.1,
p. 87; also Proposition 5.1's proof): vertices `B`, with `b ~ b'` iff
`W_b ∩ W_{b'} ≠ ∅`. -/
@[bretto "B5.2.2-alg8-graph" (page := 90) (status := defined) (fidelity := faithful)]
def reductionGraph [DecidableEq ι] (H : MultiHypergraph V ι) (B : Finset ι) :
    MultiHypergraph ↥B
      ↥(Finset.univ.powerset.filter fun p : Finset ↥B =>
        p.card = 2 ∧ ∃ a b : ↥B, a ≠ b ∧ p = {a, b} ∧
          (H.touchingEdges a.val ∩ H.touchingEdges b.val).Nonempty) where
  verts := Finset.univ
  edge := fun p => p.val
  edge_subset_verts := fun _p => Finset.subset_univ _

/-- Every vertex of the reduced hypergraph lies in its own hyperedge (so
`RH` has no isolated vertex) when no hyperedge of `H` is empty: the
`W_b` is then nonempty, containing `b` itself. -/
theorem mem_reductionHypergraph_self [DecidableEq ι] {H : MultiHypergraph V ι} {B : Finset ι}
    (hne : ∀ i, (H.edge i).Nonempty) (b : ↥B) :
    b ∈ (H.reductionHypergraph B).edge b := by
  have hb : b.val ∈ H.touchingEdges b.val := H.mem_touchingEdges_self (hne b.val)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,
    ⟨b.val, Finset.mem_inter.mpr ⟨hb, hb⟩⟩⟩

/-- Proposition 5.1, neighborhood form (§5.2.1, p. 87): each hyperedge of
`RH` is `{b} ∪ Γ(b)` for the associated graph `Γ` (Algorithm 8) — i.e. `RH`
is a neighborhood hypergraph in the sense of §2.1.1. (Nonempty edges are
needed for `A_b` to contain `b` itself; the complexity claim and the
set-semantics "without repeated hyperedge" claim are deferred in
`Statements.lean`.) -/
@[bretto "B5.1-prop" (page := 86) (status := proved) (fidelity := strengthenedHyp)
  (note := "neighborhood form for arbitrary B; dedup and O(m^2) deferred")]
theorem reductionHypergraph_edge_eq_insert_neighborSet [DecidableEq ι]
    {H : MultiHypergraph V ι} {B : Finset ι}
    (hne : ∀ i, (H.edge i).Nonempty) (b : ↥B) :
    (H.reductionHypergraph B).edge b =
      insert b ((H.reductionGraph B).neighborSet b) := by
  classical
  ext y
  constructor
  · intro h
    have h' : (H.touchingEdges b.val ∩ H.touchingEdges y.val).Nonempty :=
      (Finset.mem_filter.mp h).2
    by_cases hyb : y = b
    · rw [hyb]
      exact Finset.mem_insert_self b _
    · have hby : b ≠ y := fun hb => hyb hb.symm
      apply Finset.mem_insert_of_mem
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨⟨{b, y}, ?_⟩, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.subset_univ _), Finset.card_pair hby, b, y, hby, rfl, h'⟩
  · intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · have hb : y.val ∈ H.touchingEdges y.val :=
        H.mem_touchingEdges_self (hne y.val)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,
        ⟨y.val, Finset.mem_inter.mpr ⟨hb, hb⟩⟩⟩
    · obtain ⟨p, hp⟩ := (Finset.mem_filter.mp h).2
      obtain ⟨hcard, a, c, hac, hpac, hinter⟩ :=
        (Finset.mem_filter.mp p.property).2
      have hp' : p.val = {b, y} := hp
      have hby : b ≠ y := by
        intro hby
        subst hby
        rw [hp'] at hcard
        simp at hcard
      have hpair : ({a, c} : Finset ↥B) = {b, y} := hpac.symm.trans hp'
      have ha : a ∈ ({b, y} : Finset ↥B) :=
        hpair ▸ Finset.mem_insert_self a {c}
      have hc : c ∈ ({b, y} : Finset ↥B) := hpair ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self c)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
      rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
      · exact absurd rfl hac
      · exact hinter
      · rw [Finset.inter_comm]
        exact hinter
      · exact absurd rfl hac

/-- The set-valued reduction `RE` has no repeated hyperedge (Proposition 5.1's
"without repeated hyperedge" clause, in the book's set semantics). The indexed
`RH` may repeat equal edges when two selected indices have the same
neighbourhood; `reductionSetHypergraph` removes that multiplicity. -/
theorem reductionSetHypergraph_hasNoRepeatedHyperedge [DecidableEq ι]
    (H : MultiHypergraph V ι) (B : Finset ι) :
    (H.reductionSetHypergraph B).HasNoRepeatedHyperedge := by
  intro s t hst
  exact Subtype.ext hst

/-- Every edge of the set-valued reduction is a neighbourhood-hypergraph edge
`{b} ∪ Γ(b)` for the associated graph `Γ` (Proposition 5.1, p. 86). -/
theorem reductionSetHypergraph_edge_eq_insert_neighborSet [DecidableEq ι]
    {H : MultiHypergraph V ι} {B : Finset ι}
    (hne : ∀ i, (H.edge i).Nonempty)
    (s : ↥(H.reductionHypergraph B).support) :
    ∃ b : ↥B, (H.reductionSetHypergraph B).edge s =
      insert b ((H.reductionGraph B).neighborSet b) := by
  obtain ⟨b, -, hb⟩ := Finset.mem_image.mp s.property
  refine ⟨b, ?_⟩
  change s.val = insert b ((H.reductionGraph B).neighborSet b)
  rw [← hb]
  exact H.reductionHypergraph_edge_eq_insert_neighborSet hne b

/-- Proposition 5.2 (§5.2.1, pp. 87–88): there is a Chapter 5 morphism from
`H` to its reduced hypergraph. The cover hypothesis is the star-cover form
the book's proof actually uses (every vertex of `H` lies in the selected
hyperedge `e_b`; see `docs/GAPS.md` §22 for the gap in the printed proof,
which defines `f` via `V(W_b)` unions). -/
@[bretto "B5.2-prop-star" (page := 87) (status := proved) (fidelity := strengthenedHyp)
  (note := "star-cover special case of B5.2-prop")]
theorem exists_isContainedMorphism_reductionHypergraph [DecidableEq ι]
    {H : MultiHypergraph V ι} {B : Finset ι} (hB : B.Nonempty)
    (hcover : ∀ v ∈ H.verts, ∃ b ∈ B, v ∈ H.edge b) :
    ∃ f : V → ↥B, IsContainedMorphism H (H.reductionHypergraph B) f := by
  classical
  obtain ⟨b0, hb0⟩ := hB
  have hex : ∀ v : V, ∃ b : ↥B, v ∈ H.verts → v ∈ H.edge b.val := by
    intro v
    by_cases hv : v ∈ H.verts
    · obtain ⟨b, hbB, hbv⟩ := hcover v hv
      exact ⟨⟨b, hbB⟩, fun _ => hbv⟩
    · exact ⟨⟨b0, hb0⟩, fun h => absurd h hv⟩
  choose f hf using hex
  refine ⟨f, ?_⟩
  intro i
  by_cases hne : (H.edge i).Nonempty
  · obtain ⟨v0, hv0⟩ := hne
    refine ⟨f v0, ?_⟩
    have hmem : ∀ w ∈ H.edge i, i ∈ H.touchingEdges (f w).val := by
      intro w hw
      have hwv : w ∈ H.verts := H.edge_subset_verts i hw
      have hfw : w ∈ H.edge (f w).val := hf w hwv
      simp only [touchingEdges, touchingSets, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.singleton_biUnion]
      exact ⟨w, Finset.mem_inter.mpr ⟨hfw, hw⟩⟩
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨i, Finset.mem_inter.mpr ⟨hmem v0 hv0, hmem u hu⟩⟩⟩
  · refine ⟨⟨b0, hb0⟩, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Proposition 5.2 in the algorithm's actual Step 2 hypothesis (§5.2.1,
pp. 87–88): if `B` is a touching cover (`∀ i, ∃ b ∈ B, i ∈ W_b`), there is a
Chapter 5 containment morphism from `H` to `RH`. The witness is a constant map
to any `b ∈ B` meeting some edge; then `b ∈ A_b`, so every edge image is `⊆ A_b`.
This repairs the printed proof's invalid deduction `v ∈ V(W_{e_t}) → e_i ∈ W_{e_t}`
(the specific RAO map can fail; counterexample `raoMapCounterexample` in
`Chapter5/Examples.lean`). -/
@[bretto "B5.2-prop" (page := 87) (status := proved) (fidelity := faithful)
  (note := "proved under Algorithm 6 touching cover via constant morphism; printed RAO map counterexample in Examples; ERRATA E21")]
theorem exists_isContainedMorphism_reductionHypergraph_of_isTouchingCover
    [DecidableEq ι] {H : MultiHypergraph V ι} {B : Finset ι}
    [Nonempty ι] (hcover : H.IsTouchingCover B) :
    ∃ f : V → ↥B, IsContainedMorphism H (H.reductionHypergraph B) f := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  obtain ⟨b0, hb0B, hmemb0⟩ := hcover i0
  let b : ↥B := ⟨b0, hb0B⟩
  have hb_edge : b ∈ (H.reductionHypergraph B).edge b := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨i0, ?_⟩⟩
    exact Finset.mem_inter.mpr ⟨hmemb0, hmemb0⟩
  refine ⟨fun _ => b, ?_⟩
  intro i
  refine ⟨b, ?_⟩
  intro y hy
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
  exact hb_edge

/-- Proposition 5.4 (§5.2.2, pp. 93–94): reductions of isomorphic
hypergraphs are isomorphic (with the covering family transported along the
edge bijection). -/
@[bretto "B5.4-prop" (page := 93) (status := proved) (fidelity := faithful)]
theorem HypergraphIso.reductionHypergraph_isomorphic {V' : Type*}
    [DecidableEq V'] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    [DecidableEq ι] {H : MultiHypergraph V ι} {H' : MultiHypergraph V' ι'}
    (e : HypergraphIso H H') (B : Finset ι) :
    Isomorphic (H.reductionHypergraph B)
      (H'.reductionHypergraph (B.image e.edgeEquiv)) := by
  classical
  have htouch : ∀ {b j : ι}, j ∈ H.touchingEdges b ↔
      e.edgeEquiv j ∈ H'.touchingEdges (e.edgeEquiv b) := by
    intro b j
    simp only [touchingEdges, touchingSets, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.singleton_biUnion]
    rw [e.image_edge b, e.image_edge j,
      ← Finset.image_inter _ _ e.vertEquiv.injective, Finset.image_nonempty]
  have hsub : ∀ a : ι, a ∈ B ↔ e.edgeEquiv a ∈ B.image e.edgeEquiv := by
    intro a
    constructor
    · intro ha
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    · intro ha
      obtain ⟨x, hx, hxx⟩ := Finset.mem_image.mp ha
      have hxa : x = a := e.edgeEquiv.injective hxx
      subst hxa
      exact hx
  set ve := e.edgeEquiv.subtypeEquiv hsub with hve
  refine ⟨{
    vertEquiv := ve
    edgeEquiv := ve
    image_edge := ?_ }⟩
  intro b
  ext y'
  constructor
  · intro hy'
    have h2 : (H'.touchingEdges (e.edgeEquiv b.val) ∩
        H'.touchingEdges y'.val).Nonempty := (Finset.mem_filter.mp hy').2
    obtain ⟨j', hj'⟩ := h2
    obtain ⟨hb2, hj2⟩ := Finset.mem_inter.mp hj'
    have h1 : e.edgeEquiv.symm j' ∈ H.touchingEdges b.val :=
      htouch.mpr (by simpa only [Equiv.apply_symm_apply] using hb2)
    have h2' : e.edgeEquiv.symm j' ∈
        H.touchingEdges (e.edgeEquiv.symm y'.val) :=
      htouch.mpr (by simpa only [Equiv.apply_symm_apply] using hj2)
    refine Finset.mem_image.mpr ⟨ve.symm y', ?_, Equiv.apply_symm_apply ve y'⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨e.edgeEquiv.symm j', Finset.mem_inter.mpr ⟨h1, h2'⟩⟩⟩
  · intro hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hjb, hjx⟩ := Finset.mem_inter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨e.edgeEquiv j, Finset.mem_inter.mpr ⟨htouch.mp hjb, htouch.mp hjx⟩⟩⟩

/-! ## Algorithm 6 Step 2: the greedy touching cover -/

/-- One iteration of Algorithm 6 Step 2 on a current state `(E, B)`: remove
from `E` all edges touching `e_i`; if this removes at least one edge, add `i`
to `B` (the loop's `if |U| < |E| then B := B ∪ {W_i}`). The remaining set is
updated to `E \ W_i` in both cases, matching the printed algorithm. -/
def greedyStep [DecidableEq ι] (H : MultiHypergraph V ι) (i : ι)
    (st : Finset ι × Finset ι) : Finset ι × Finset ι :=
  let U := st.1 \ H.touchingEdges i
  if U.card < st.1.card then (U, insert i st.2) else (U, st.2)

/-- State after the first `k` iterations of Algorithm 6 Step 2 along the
enumeration `e : Fin m ≃ ι` of the edge indices. -/
def greedyState [DecidableEq ι] (H : MultiHypergraph V ι) {m : ℕ}
    (e : Fin m ≃ ι) : ℕ → Finset ι × Finset ι
  | 0 => (Finset.univ, ∅)
  | k + 1 =>
      if hk : k < m then
        H.greedyStep (e ⟨k, hk⟩) (H.greedyState e k)
      else H.greedyState e k

/-- The covering family `B` produced by Algorithm 6 Step 2 for the edge order
`e : Fin m ≃ ι`. (Executable algorithms are otherwise stubs; this is the
mathematical value of Step 2 needed for Proposition 5.1's set form and
Lemma 5.1.) -/
def greedyCover [DecidableEq ι] (H : MultiHypergraph V ι) {m : ℕ}
    (e : Fin m ≃ ι) : Finset ι :=
  (H.greedyState e m).2

lemma greedyStep_fst [DecidableEq ι] (H : MultiHypergraph V ι) (i : ι)
    (st : Finset ι × Finset ι) :
    (H.greedyStep i st).1 = st.1 \ H.touchingEdges i := by
  unfold greedyStep
  dsimp only
  by_cases h : (st.1 \ H.touchingEdges i).card < st.1.card <;>
    simp [h]

lemma greedyStep_fst_subset [DecidableEq ι] (H : MultiHypergraph V ι) (i : ι)
    (st : Finset ι × Finset ι) :
    (H.greedyStep i st).1 ⊆ st.1 := by
  rw [greedyStep_fst]
  exact Finset.sdiff_subset

lemma greedyStep_invariant [DecidableEq ι] {H : MultiHypergraph V ι} {i : ι}
    {st : Finset ι × Finset ι}
    (h : st.1 = Finset.univ \ st.2.biUnion H.touchingEdges) :
    (H.greedyStep i st).1 =
      Finset.univ \ (H.greedyStep i st).2.biUnion H.touchingEdges := by
  classical
  set U := st.1 \ H.touchingEdges i with hU
  by_cases hc : U.card < st.1.card
  · have hstep : H.greedyStep i st = (U, insert i st.2) := by
      unfold greedyStep
      dsimp only
      rw [ite_eq_left hc]
    rw [hstep]
    change U = Finset.univ \ (insert i st.2).biUnion H.touchingEdges
    rw [hU, h]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_univ, true_and]
    constructor
    · intro hx hmem
      obtain ⟨a, ha, hxa⟩ := hmem
      rcases ha with rfl | ha'
      · exact hx.2 hxa
      · exact hx.1 ⟨a, ha', hxa⟩
    · intro hx
      constructor
      · intro hmem
        obtain ⟨a, ha, hxa⟩ := hmem
        exact hx ⟨a, Or.inr ha, hxa⟩
      · intro hWi
        exact hx ⟨i, Or.inl rfl, hWi⟩
  · have hUsub : U ⊆ st.1 := Finset.sdiff_subset
    have hcard : st.1.card ≤ U.card := by
      have hle : U.card ≤ st.1.card := Finset.card_le_card hUsub
      omega
    have heq : U = st.1 := Finset.eq_of_subset_of_card_le hUsub hcard
    have hstep : H.greedyStep i st = (U, st.2) := by
      unfold greedyStep
      dsimp only
      rw [ite_eq_right hc]
    rw [hstep]
    change U = Finset.univ \ st.2.biUnion H.touchingEdges
    rw [heq, h]

lemma greedyState_fst_succ_subset [DecidableEq ι] (H : MultiHypergraph V ι)
    {m : ℕ} (e : Fin m ≃ ι) (k : ℕ) :
    (H.greedyState e (k + 1)).1 ⊆ (H.greedyState e k).1 := by
  by_cases hk : k < m
  · simp only [greedyState, hk, dite_eq_left]
    exact greedyStep_fst_subset H _ _
  · simp only [greedyState, hk, dite_eq_right, not_false_eq_true]
    exact Finset.Subset.rfl

lemma greedyState_fst_subset_of_le [DecidableEq ι] (H : MultiHypergraph V ι)
    {m : ℕ} (e : Fin m ≃ ι) {a b : ℕ} (hab : a ≤ b) :
    (H.greedyState e b).1 ⊆ (H.greedyState e a).1 := by
  induction b, hab using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ k hk ih =>
      exact (greedyState_fst_succ_subset H e k).trans ih

lemma greedyState_invariant [DecidableEq ι] (H : MultiHypergraph V ι)
    {m : ℕ} (e : Fin m ≃ ι) (k : ℕ) :
    (H.greedyState e k).1 =
      Finset.univ \ (H.greedyState e k).2.biUnion H.touchingEdges := by
  induction k with
  | zero => simp [greedyState]
  | succ k ih =>
      by_cases hk : k < m
      · have hstep : H.greedyState e (k + 1) =
            H.greedyStep (e ⟨k, hk⟩) (H.greedyState e k) := by
          simp [greedyState, hk]
        rw [hstep]
        exact greedyStep_invariant ih
      · have hstep : H.greedyState e (k + 1) = H.greedyState e k := by
          simp [greedyState, hk]
        rw [hstep]
        exact ih

lemma greedyState_step_remove [DecidableEq ι] (H : MultiHypergraph V ι)
    {m : ℕ} (e : Fin m ≃ ι) {k : ℕ} (hk : k < m) {x : ι}
    (hx : x ∈ H.touchingEdges (e ⟨k, hk⟩)) :
    x ∉ (H.greedyState e (k + 1)).1 := by
  have hstep : H.greedyState e (k + 1) =
      H.greedyStep (e ⟨k, hk⟩) (H.greedyState e k) := by
    simp [greedyState, hk]
  rw [hstep, greedyStep_fst]
  intro hmem
  exact (Finset.mem_sdiff.mp hmem).2 hx

lemma greedyState_not_mem_of_lt [DecidableEq ι] (H : MultiHypergraph V ι)
    {m : ℕ} (e : Fin m ≃ ι) {k l : ℕ} (hk : k < m) (hkl : k + 1 ≤ l)
    {x : ι} (hx : x ∈ H.touchingEdges (e ⟨k, hk⟩)) :
    x ∉ (H.greedyState e l).1 :=
  fun hmem => greedyState_step_remove H e hk hx
    ((greedyState_fst_subset_of_le H e hkl) hmem)

lemma greedyState_not_mem_self [DecidableEq ι] (H : MultiHypergraph V ι)
    {m : ℕ} (e : Fin m ≃ ι) (hne : ∀ i, (H.edge i).Nonempty) (i : Fin m) :
    e i ∉ (H.greedyState e m).1 := by
  have hk : i.val < m := i.isLt
  have hself : e i ∈ H.touchingEdges (e ⟨i.val, hk⟩) := by
    have : e ⟨i.val, hk⟩ = e i := by congr
    rw [this]
    exact H.mem_touchingEdges_self (hne (e i))
  exact greedyState_not_mem_of_lt H e hk (Nat.succ_le_of_lt hk) hself

lemma greedyState_B_subset_image [DecidableEq ι] (H : MultiHypergraph V ι)
    {m : ℕ} (e : Fin m ≃ ι) (k : ℕ) :
    (H.greedyState e k).2 ⊆
      (Finset.univ.filter fun l : Fin m => l.val < k).image e := by
  induction k with
  | zero => simp [greedyState]
  | succ k ih =>
      by_cases hk : k < m
      · -- unfold one step
        have hstep : H.greedyState e (k + 1) =
            H.greedyStep (e ⟨k, hk⟩) (H.greedyState e k) := by
          simp [greedyState, hk]
        rw [hstep]
        by_cases hc : ((H.greedyState e k).1 \ H.touchingEdges (e ⟨k, hk⟩)).card <
            (H.greedyState e k).1.card
        · have hstep2 : H.greedyStep (e ⟨k, hk⟩) (H.greedyState e k) =
              ((H.greedyState e k).1 \ H.touchingEdges (e ⟨k, hk⟩),
                insert (e ⟨k, hk⟩) (H.greedyState e k).2) := by
            unfold greedyStep
            dsimp only
            rw [ite_eq_left hc]
          rw [hstep2]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · refine Finset.mem_image.mpr ⟨⟨k, hk⟩, ?_, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self k⟩
          · exact Finset.mem_image.mpr (by
              obtain ⟨l, hl, hle⟩ := Finset.mem_image.mp (ih hx)
              refine ⟨l, ?_, hle⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              exact Nat.lt_succ_of_lt (Finset.mem_filter.mp hl).2)
        · have hstep2 : H.greedyStep (e ⟨k, hk⟩) (H.greedyState e k) =
              ((H.greedyState e k).1 \ H.touchingEdges (e ⟨k, hk⟩),
                (H.greedyState e k).2) := by
            unfold greedyStep
            dsimp only
            rw [ite_eq_right hc]
          rw [hstep2]
          exact ih.trans (Finset.image_subset_image (by
            intro l hl
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Nat.lt_succ_of_lt (Finset.mem_filter.mp hl).2⟩))
      · have hstep : H.greedyState e (k + 1) = H.greedyState e k := by
          simp [greedyState, hk]
        rw [hstep]
        exact ih.trans (Finset.image_subset_image (by
          intro l hl
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.lt_succ_of_lt (Finset.mem_filter.mp hl).2⟩))

lemma greedyState_B_mono [DecidableEq ι] (H : MultiHypergraph V ι)
    {m : ℕ} (e : Fin m ≃ ι) (k : ℕ) :
    (H.greedyState e k).2 ⊆ (H.greedyState e (k + 1)).2 := by
  by_cases hk : k < m
  · have hstep : H.greedyState e (k + 1) =
        H.greedyStep (e ⟨k, hk⟩) (H.greedyState e k) := by
      simp [greedyState, hk]
    rw [hstep]
    by_cases hc : ((H.greedyState e k).1 \ H.touchingEdges (e ⟨k, hk⟩)).card <
        (H.greedyState e k).1.card
    · have hstep2 : H.greedyStep (e ⟨k, hk⟩) (H.greedyState e k) =
          ((H.greedyState e k).1 \ H.touchingEdges (e ⟨k, hk⟩),
            insert (e ⟨k, hk⟩) (H.greedyState e k).2) := by
        unfold greedyStep
        dsimp only
        rw [ite_eq_left hc]
      rw [hstep2]
      exact Finset.subset_insert _ _
    · have hstep2 : H.greedyStep (e ⟨k, hk⟩) (H.greedyState e k) =
          ((H.greedyState e k).1 \ H.touchingEdges (e ⟨k, hk⟩),
            (H.greedyState e k).2) := by
        unfold greedyStep
        dsimp only
        rw [ite_eq_right hc]
      rw [hstep2]
  · have hstep : H.greedyState e (k + 1) = H.greedyState e k := by
      simp [greedyState, hk]
    rw [hstep]

lemma greedyState_B_mono_of_le [DecidableEq ι] (H : MultiHypergraph V ι)
    {m : ℕ} (e : Fin m ≃ ι) {a b : ℕ} (hab : a ≤ b) :
    (H.greedyState e a).2 ⊆ (H.greedyState e b).2 := by
  induction b, hab using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ k hk ih =>
      exact ih.trans (greedyState_B_mono H e k)

/-- The greedy cover of Algorithm 6 Step 2 is a touching cover of the edge
family (for nonempty hyperedges). -/
theorem greedyCover_isTouchingCover [DecidableEq ι] (H : MultiHypergraph V ι)
    {m : ℕ} (e : Fin m ≃ ι) (hne : ∀ i, (H.edge i).Nonempty) :
    H.IsTouchingCover (H.greedyCover e) := by
  classical
  intro i
  let k : Fin m := e.symm i
  have hk : k.val < m := k.isLt
  have hie : e k = i := e.apply_symm_apply i
  have hmemnot : i ∉ (H.greedyState e m).1 := by
    have h := greedyState_not_mem_self H e hne k
    simpa [hie] using h
  have hinv := greedyState_invariant H e m
  have hmemunion : i ∈ (H.greedyCover e).biUnion H.touchingEdges := by
    by_contra hnot
    apply hmemnot
    rw [hinv]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩
  obtain ⟨b, hbB, hib⟩ := Finset.mem_biUnion.mp hmemunion
  exact ⟨b, hbB, hib⟩

omit [DecidableEq V] in
private lemma not_isolated_of_inter [DecidableEq V] {H : MultiHypergraph V ι}
    {i j : ι} (hij : i ≠ j) (hint : (H.edge i ∩ H.edge j).Nonempty) :
    ¬ H.IsIsolatedHyperedge i := by
  intro hiso
  obtain ⟨x, hx⟩ := hint
  obtain ⟨hxi, hxj⟩ := Finset.mem_inter.mp hx
  exact Finset.disjoint_left.mp (hiso j hij.symm) hxi hxj

omit [DecidableEq V] in
private lemma isIsolated_of_forall_disjoint [DecidableEq V]
    {H : MultiHypergraph V ι} {i : ι}
    (h : ∀ j, j ≠ i → Disjoint (H.edge i) (H.edge j)) :
    H.IsIsolatedHyperedge i := h

/-- If some hyperedge is not isolated, the greedy cover is not all of `ι`
(needed for Lemma 5.1: equality `|E| = |RE|` forces all edges isolated). -/
theorem greedyCover_ne_univ_of_exists_not_isolated [DecidableEq ι]
    (H : MultiHypergraph V ι) {m : ℕ} (e : Fin m ≃ ι)
    (hne : ∀ i, (H.edge i).Nonempty)
    (hex : ∃ i, ¬ H.IsIsolatedHyperedge i) :
    H.greedyCover e ≠ Finset.univ := by
  classical
  obtain ⟨i0, hi0⟩ := hex
  -- the set of non-isolated edge indices, as `Fin m`
  let N : Finset (Fin m) :=
    Finset.univ.filter fun k => ¬ H.IsIsolatedHyperedge (e k)
  have hNne : N.Nonempty := by
    refine ⟨e.symm i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [e.apply_symm_apply] using hi0
  obtain ⟨k, hkN, hkmax⟩ := Finset.exists_max_image N (fun k => k.val) hNne
  have hklt : k.val < m := k.isLt
  have hk_noniso : ¬ H.IsIsolatedHyperedge (e k) := (Finset.mem_filter.mp hkN).2
  -- find a neighbour of `e k`
  have hneigh : ∃ j, j ≠ e k ∧ (H.edge (e k) ∩ H.edge j).Nonempty := by
    rw [IsIsolatedHyperedge] at hk_noniso
    push Not at hk_noniso
    obtain ⟨j, hjne, hnd⟩ := hk_noniso
    exact ⟨j, hjne, Finset.not_disjoint_iff_nonempty_inter.mp hnd⟩
  obtain ⟨j, hjne, hint⟩ := hneigh
  let i' : Fin m := e.symm j
  have hi'e : e i' = j := e.apply_symm_apply j
  have hi'ne : i' ≠ k := by
    intro hik
    apply hjne
    rw [← hi'e, hik]
  have hi'N : i' ∈ N := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hi'e]
    refine not_isolated_of_inter (H := H) (i := j) (j := e k) hjne ?_
    rwa [Finset.inter_comm]
  have hi'le : i'.val ≤ k.val := hkmax i' hi'N
  have hi'lt : i'.val < k.val := by
    have hvalne : i'.val ≠ k.val := fun h => hi'ne (Fin.ext h)
    omega
  -- `e k` is touched by `j = e i'`, and step `i'` removes it from `E`
  have hk_in_Wi' : e k ∈ H.touchingEdges (e i') := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [hi'e, Finset.inter_comm] using hint
  have hk_not_mem_prefix : e k ∉ (H.greedyState e k.val).1 := by
    have hi'ltm : i'.val < m := lt_trans hi'lt hklt
    have hstep := greedyState_not_mem_of_lt H e hi'ltm
      (Nat.succ_le_of_lt hi'lt) hk_in_Wi'
    simpa using hstep
  -- every element of `W_{e k}` in `E_k` would have to be `e l` with `l` earlier
  have hW_disj : ∀ x ∈ (H.greedyState e k.val).1,
      x ∉ H.touchingEdges (e k) := by
    intro x hxE hxW
    obtain ⟨l, rfl⟩ := e.surjective x
    by_cases hlk : l = k
    · subst hlk
      exact hk_not_mem_prefix hxE
    · have hlne : e l ≠ e k := fun h => hlk (e.injective h)
      have hintlk : (H.edge (e l) ∩ H.edge (e k)).Nonempty := by
        simpa [Finset.inter_comm] using (Finset.mem_filter.mp hxW).2
      have hlN : l ∈ N := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact not_isolated_of_inter hlne hintlk
      have hlle : l.val ≤ k.val := hkmax l hlN
      have hllt : l.val < k.val := by
        have hvalne : l.val ≠ k.val := fun h => hlk (Fin.ext h)
        omega
      have hlltm : l.val < m := lt_trans hllt hklt
      have hself : e l ∈ H.touchingEdges (e ⟨l.val, hlltm⟩) := by
        have heq : e ⟨l.val, hlltm⟩ = e l := by congr
        rw [heq]
        exact H.mem_touchingEdges_self (hne (e l))
      have hnot := greedyState_not_mem_of_lt H e hlltm
        (Nat.succ_le_of_lt hllt) hself
      exact hnot (by simpa using hxE)
  have hUeq : (H.greedyState e k.val).1 \ H.touchingEdges (e k) =
      (H.greedyState e k.val).1 := by
    apply Finset.sdiff_eq_self_iff_disjoint.mpr
    rw [Finset.disjoint_left]
    intro x hxE hxW
    exact hW_disj x hxE hxW
  -- so step `k` does not select `e k`, and no other step can add it
  have hnot_selected : ¬ ((H.greedyState e k.val).1 \ H.touchingEdges (e k)).card <
      (H.greedyState e k.val).1.card := by
    rw [hUeq]
    exact lt_irrefl _
  have hBstep : H.greedyState e (k.val + 1) =
      H.greedyStep (e k) (H.greedyState e k.val) := by
    have hk : k.val < m := hklt
    simp [greedyState, hk]
  have hBstep_eq : (H.greedyState e (k.val + 1)).2 =
      (H.greedyState e k.val).2 := by
    rw [hBstep]
    unfold greedyStep
    rw [ite_eq_right hnot_selected]
  have hk_not_in_Bk : e k ∉ (H.greedyState e k.val).2 := by
    intro hmem
    have hsub := greedyState_B_subset_image H e k.val hmem
    obtain ⟨l, hl, hle⟩ := Finset.mem_image.mp hsub
    have hval : l.val < k.val := (Finset.mem_filter.mp hl).2
    have hkl : l = k := e.injective hle
    subst hkl
    omega
  have hk_not_in_Bm : e k ∉ (H.greedyState e m).2 := by
    have hmono := greedyState_B_mono_of_le H e (Nat.succ_le_of_lt hklt)
    -- show membership would descend through steps after k
    intro hmem
    -- stronger: prove by induction on d that e k never enters after step k
    have hkeep : ∀ d : ℕ, e k ∉ (H.greedyState e (k.val + 1 + d)).2 := by
      intro d
      induction d with
      | zero => simpa [hBstep_eq] using hk_not_in_Bk
      | succ d ih =>
          intro hmem2
          change e k ∈ (H.greedyState e (k.val + 1 + d + 1)).2 at hmem2
          by_cases hlt : k.val + 1 + d < m
          · have hstep : H.greedyState e (k.val + 1 + d + 1) =
                H.greedyStep (e ⟨k.val + 1 + d, hlt⟩) (H.greedyState e (k.val + 1 + d)) := by
              simp [greedyState, hlt]
            rw [hstep] at hmem2
            by_cases hc : ((H.greedyState e (k.val + 1 + d)).1 \
                H.touchingEdges (e ⟨k.val + 1 + d, hlt⟩)).card <
                (H.greedyState e (k.val + 1 + d)).1.card
            · have hstep2 : H.greedyStep (e ⟨k.val + 1 + d, hlt⟩)
                  (H.greedyState e (k.val + 1 + d)) =
                  ((H.greedyState e (k.val + 1 + d)).1 \
                      H.touchingEdges (e ⟨k.val + 1 + d, hlt⟩),
                    insert (e ⟨k.val + 1 + d, hlt⟩)
                      (H.greedyState e (k.val + 1 + d)).2) := by
                unfold greedyStep
                dsimp only
                rw [ite_eq_left hc]
              rw [hstep2] at hmem2
              rcases Finset.mem_insert.mp hmem2 with hEq | hIn
              · have hidx : k = (⟨k.val + 1 + d, hlt⟩ : Fin m) := e.injective hEq
                have : k.val = k.val + 1 + d := congrArg Fin.val hidx
                omega
              · exact ih hIn
            · have hstep2 : H.greedyStep (e ⟨k.val + 1 + d, hlt⟩)
                  (H.greedyState e (k.val + 1 + d)) =
                  ((H.greedyState e (k.val + 1 + d)).1 \
                      H.touchingEdges (e ⟨k.val + 1 + d, hlt⟩),
                    (H.greedyState e (k.val + 1 + d)).2) := by
                unfold greedyStep
                dsimp only
                rw [ite_eq_right hc]
              rw [hstep2] at hmem2
              exact ih hmem2
          · have hstep : H.greedyState e (k.val + 1 + d + 1) =
                H.greedyState e (k.val + 1 + d) := by
              simp [greedyState, hlt]
            rw [hstep] at hmem2
            exact ih hmem2
    have hd : k.val + 1 + (m - (k.val + 1)) = m := by omega
    have hnot := hkeep (m - (k.val + 1))
    rw [hd] at hnot
    exact hnot hmem
  intro hcoverAll
  apply hk_not_in_Bm
  change e k ∈ H.greedyCover e
  rw [hcoverAll]
  exact Finset.mem_univ _

/-- If all hyperedges are isolated, the greedy cover is all of `ι` and the
set-valued reduction has exactly one singleton edge per edge index. -/
theorem greedyCover_setReduction_of_all_isolated [DecidableEq ι]
    (H : MultiHypergraph V ι) {m : ℕ} (e : Fin m ≃ ι)
    (hne : ∀ i, (H.edge i).Nonempty)
    (hiso : ∀ i, H.IsIsolatedHyperedge i) :
    H.greedyCover e = Finset.univ ∧
      (H.reductionHypergraph (H.greedyCover e)).support.card = H.size := by
  classical
  have hW : ∀ b : ι, H.touchingEdges b = {b} := by
    intro b
    ext j
    constructor
    · intro hj
      have hmem : (H.edge b ∩ H.edge j).Nonempty := by
        simpa using (Finset.mem_filter.mp hj).2
      by_contra hjb
      have hjne : j ≠ b := by
        intro h
        apply hjb
        rw [Finset.mem_singleton]
        exact h
      obtain ⟨x, hx⟩ := hmem
      obtain ⟨hxb, hxj⟩ := Finset.mem_inter.mp hx
      exact Finset.disjoint_left.mp (hiso b j hjne) hxb hxj
    · intro hj
      rw [Finset.mem_singleton] at hj
      rw [hj]
      exact H.mem_touchingEdges_self (hne b)
  have hBuniv : H.greedyCover e = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨b, hbB, hib⟩ := greedyCover_isTouchingCover H e hne i
    have hbi : i = b := by
      have := hW b
      rw [this] at hib
      exact Finset.mem_singleton.mp hib
    rwa [hbi]
  refine ⟨hBuniv, ?_⟩
  -- each edge of the indexed reduction is the singleton `{b}`
  have hedge_eq : ∀ b : ↥(H.greedyCover e),
      (H.reductionHypergraph (H.greedyCover e)).edge b = {b} := by
    intro b
    ext b'
    simp only [reductionHypergraph, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := h
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
      have h1x : x = b.val := by
        have hb := hW b.val
        rw [hb] at h1
        exact Finset.mem_singleton.mp h1
      have h2x : x = b'.val := by
        have hb' := hW b'.val
        rw [hb'] at h2
        exact Finset.mem_singleton.mp h2
      exact Subtype.ext (h2x.symm.trans h1x)
    · intro h
      have h1 : b.val ∈ H.touchingEdges b.val :=
        H.mem_touchingEdges_self (hne b.val)
      have h2 : b.val ∈ H.touchingEdges b'.val := by
        rw [h]
        exact h1
      exact ⟨b.val, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
  have hinj : Function.Injective fun b : ↥(H.greedyCover e) =>
      (H.reductionHypergraph (H.greedyCover e)).edge b := by
    intro a b hab
    change (H.reductionHypergraph (H.greedyCover e)).edge a =
      (H.reductionHypergraph (H.greedyCover e)).edge b at hab
    rw [hedge_eq a, hedge_eq b] at hab
    have ha : a ∈ ({b} : Finset ↥(H.greedyCover e)) := by
      rw [← hab]
      exact Finset.mem_singleton_self a
    exact Finset.mem_singleton.mp ha
  have hcard : (H.reductionHypergraph (H.greedyCover e)).support.card =
      Fintype.card ↥(H.greedyCover e) := by
    unfold support
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  rw [hBuniv] at hcard ⊢
  rw [hcard, Fintype.card_coe, Finset.card_univ]
  rfl

/-- The number of distinct reduction edges `|RE|` never exceeds the size
`|E|` (there are at most `|B| ≤ |E|` selected touch sets). -/
lemma reductionHypergraph_support_card_le_size [DecidableEq ι]
    (H : MultiHypergraph V ι) (B : Finset ι) :
    (H.reductionHypergraph B).support.card ≤ H.size := by
  classical
  have h1 : (H.reductionHypergraph B).support.card ≤ Fintype.card ↥B := by
    unfold support
    have himg : (Finset.univ.image (H.reductionHypergraph B).edge).card ≤
        Fintype.card ↥B := by
      simpa [Finset.card_univ] using
        (Finset.card_image_le (s := (Finset.univ : Finset ↥B))
          (f := (H.reductionHypergraph B).edge))
    simpa using himg
  have h2 : Fintype.card ↥B = B.card := Fintype.card_coe B
  have h3 : B.card ≤ Fintype.card ι := Finset.card_le_univ B
  exact h1.trans (h2.le.trans (by simpa [size] using h3))

/-- Lemma 5.1(i) (§5.2.1, pp. 88–89), in the deduplicated set semantics `RE`:
for the greedy touching cover of Algorithm 6 Step 2, `|E| = |RE|` iff every
hyperedge is isolated. (The statement holds without Bretto's simplicity
hypothesis, given nonempty hyperedges.) -/
@[bretto "B5.2.1-lemma-i" (page := 88) (status := proved) (fidelity := faithful)
  (note := "greedy cover from Algorithm 6 Step 2; set-valued RE; holds without simplicity")]
theorem greedyReduction_size_eq_iff_all_isolated [DecidableEq ι]
    (H : MultiHypergraph V ι) {m : ℕ} (e : Fin m ≃ ι)
    (hne : ∀ i, (H.edge i).Nonempty) :
    H.size = (H.reductionHypergraph (H.greedyCover e)).support.card ↔
      ∀ i, H.IsIsolatedHyperedge i := by
  classical
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    have hBuniv : H.greedyCover e = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      have hsb : (H.reductionHypergraph (H.greedyCover e)).support.card ≤
          (H.greedyCover e).card := by
        unfold support
        have himg := Finset.card_image_le
          (s := (Finset.univ : Finset ↥(H.greedyCover e)))
          (f := (H.reductionHypergraph (H.greedyCover e)).edge)
        simpa [Fintype.card_coe] using himg
      have hle : (H.greedyCover e).card ≤ Fintype.card ι :=
        Finset.card_le_univ _
      have hsize : H.size = Fintype.card ι := rfl
      rw [Finset.card_univ]
      omega
    exact greedyCover_ne_univ_of_exists_not_isolated H e hne hnot hBuniv
  · intro hiso
    exact (greedyCover_setReduction_of_all_isolated H e hne hiso).2.symm

/-- Lemma 5.1(ii) (§5.2.1, pp. 88–89), with the E15 correction (`≥ 2`, not
`> 2` hyperedges in a component): `|E| > |RE|` iff `|E| > 1` and `H` has a
connected component with at least two hyperedges, expressed equivalently as
the existence of a non-isolated hyperedge. -/
@[bretto "B5.2.1-lemma-ii" (page := 88) (status := proved) (fidelity := corrected)
  (note := "E15 correction: ≥2 not >2 hyperedges; set-valued RE; component condition as ∃ non-isolated edge")]
theorem greedyReduction_size_gt_iff [DecidableEq ι]
    (H : MultiHypergraph V ι) {m : ℕ} (e : Fin m ≃ ι)
    (hne : ∀ i, (H.edge i).Nonempty) :
    H.size > (H.reductionHypergraph (H.greedyCover e)).support.card ↔
      1 < H.size ∧ ∃ i, ¬ H.IsIsolatedHyperedge i := by
  have hle := reductionHypergraph_support_card_le_size H (H.greedyCover e)
  have hiff := greedyReduction_size_eq_iff_all_isolated H e hne
  constructor
  · intro hgt
    have hneall : ¬ ∀ i, H.IsIsolatedHyperedge i := by
      intro hiso
      have heq := hiff.mpr hiso
      omega
    push Not at hneall
    refine ⟨?_, hneall⟩
    obtain ⟨i, hi⟩ := hneall
    rw [IsIsolatedHyperedge] at hi
    push Not at hi
    obtain ⟨j, hji, _⟩ := hi
    have hneij : i ≠ j := Ne.symm hji
    have hcard2 : 2 ≤ Fintype.card ι := by
      have hpair : ({i, j} : Finset ι).card = 2 := Finset.card_pair hneij
      have hle2 : ({i, j} : Finset ι).card ≤ Fintype.card ι := by
        rw [← Finset.card_univ]
        exact Finset.card_le_univ _
      omega
    show 1 < H.size
    change 1 < Fintype.card ι
    omega
  · rintro ⟨h1, hex⟩
    have hneall : ¬ ∀ i, H.IsIsolatedHyperedge i := by
      intro hall
      obtain ⟨i, hi⟩ := hex
      exact hi (hall i)
    have hneq : H.size ≠ (H.reductionHypergraph (H.greedyCover e)).support.card := by
      intro heq
      exact hneall (hiff.mp heq)
    omega

/-- The underlying simple graph of the line graph: vertices are edge indices,
joined when the two hyperedges intersect. This is the Mathlib `SimpleGraph`
view of `L(H)` used for spanning-tree arguments (Algorithm 9 / Lemma 5.2). -/
def lineSimpleGraph [DecidableEq ι] (H : MultiHypergraph V ι) : SimpleGraph ι where
  Adj a b := a ≠ b ∧ (H.edge a ∩ H.edge b).Nonempty
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

/-- A walk in the hypergraph line graph `L(H)` yields a walk in the underlying
simple graph. -/
theorem lineSimpleGraph_reachable_of_walkIn {H : MultiHypergraph V ι}
    [DecidableEq ι] {n : ℕ} {a b : ι}
    (h : (H.lineGraph).WalkIn n a b) : (lineSimpleGraph H).Reachable a b := by
  induction h with
  | zero x => exact SimpleGraph.Reachable.refl x
  | succ hxy hrest ih =>
      rename_i x y z m
      obtain ⟨p, hxp, hyp⟩ := hxy
      by_cases hxyeq : x = y
      · subst hxyeq
        exact ih
      · have hint : (H.edge x ∩ H.edge y).Nonempty :=
          lineGraph_edge_inter hxp hyp hxyeq
        have hadj : (lineSimpleGraph H).Adj x y := ⟨hxyeq, hint⟩
        exact SimpleGraph.Reachable.trans
          (SimpleGraph.Walk.reachable
            (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)) ih

/-- A reachability in the underlying simple graph gives a walk in the
hypergraph line graph. -/
theorem exists_walkIn_lineGraph_of_reachable {H : MultiHypergraph V ι}
    [DecidableEq ι] {a b : ι} (h : (lineSimpleGraph H).Reachable a b) :
    ∃ n, (H.lineGraph).WalkIn n a b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨0, WalkIn.zero _⟩
  | cons hadj q ih =>
      rename_i u v w
      obtain ⟨hne, hint⟩ := hadj
      obtain ⟨e, heu, hev⟩ := exists_lineGraph_edge hne hint
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, WalkIn.succ ⟨e, heu, hev⟩ hn⟩

theorem lineSimpleGraph_preconnected_iff [DecidableEq ι]
    (H : MultiHypergraph V ι) :
    (lineSimpleGraph H).Preconnected ↔ H.lineGraph.IsConnected := by
  constructor
  · intro h x _ y _
    exact exists_walkIn_lineGraph_of_reachable (h x y)
  · intro h x y
    have hx : x ∈ H.lineGraph.verts := Finset.mem_univ x
    have hy : y ∈ H.lineGraph.verts := Finset.mem_univ y
    obtain ⟨n, hn⟩ := h x hx y hy
    exact lineSimpleGraph_reachable_of_walkIn hn

/-- The covering family `B` produced by Algorithm 9's tier construction
(Lemma 5.2): relative to a spanning tree `T` of `L(H)` and a centre `e`, `B`
contains every edge index reachable from `e` by an even-length `T`-walk (the
`RV` of the even tiers, together with the centre), and is a touching cover. -/
def IsAlg9TierCover [DecidableEq ι] (H : MultiHypergraph V ι)
    (T : SimpleGraph ι) (e : ι) (B : Finset ι) : Prop :=
  T.IsTree ∧ T ≤ lineSimpleGraph H ∧ H.IsTouchingCover B ∧
    ∀ v : ι, (∃ p : T.Walk e v, Even p.length) → v ∈ B

private lemma fin2_eq_of_ne_ne {a b c0 : Fin 2} (hab : a ≠ b) (hbc : b ≠ c0) :
    a = c0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c0 <;> simp_all

omit [Fintype ι] in
/-- In a proper 2-colouring of a graph, an even walk returns to the same
colour and an odd walk ends at a different colour. -/
private lemma coloring_walk_parity {T : SimpleGraph ι} (c : T.Coloring (Fin 2))
    {u v : ι} (p : T.Walk u v) :
    (Even p.length → c u = c v) ∧ (Odd p.length → c u ≠ c v) := by
  induction p with
  | nil =>
      constructor
      · intro _; rfl
      · intro h
        rcases h with ⟨k, hk⟩
        simp at hk
  | cons hadj q ih =>
      have hcol : c _ ≠ c _ := c.valid hadj
      constructor
      · intro heven
        have hqodd : Odd q.length := by
          rcases heven with ⟨k, hk⟩
          exact ⟨k - 1, by simp at hk ⊢; omega⟩
        have hqv : c _ ≠ c _ := ih.2 hqodd
        exact fin2_eq_of_ne_ne hcol hqv
      · intro hodd
        have hqeven : Even q.length := by
          rcases hodd with ⟨k, hk⟩
          exact ⟨k, by simp at hk ⊢; omega⟩
        have hqv : c _ = c _ := ih.1 hqeven
        intro hcu
        exact hcol (hcu.trans hqv.symm)

/-- A concrete tier cover for Algorithm 9 using a fixed 2-colouring of the
spanning tree: take the colour class of the centre. -/
noncomputable def alg9Cover (T : SimpleGraph ι) (hT : T.IsTree) (e : ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun v =>
    hT.coloringTwoOfVert e v = hT.coloringTwoOfVert e e

lemma alg9Cover_isAlg9TierCover [DecidableEq ι] (H : MultiHypergraph V ι)
    {T : SimpleGraph ι} (hT : T.IsTree) (hTle : T ≤ lineSimpleGraph H)
    (hne : ∀ i, (H.edge i).Nonempty) (e : ι) :
    IsAlg9TierCover H T e (alg9Cover T hT e) := by
  classical
  refine ⟨hT, hTle, ?_, ?_⟩
  · intro v
    let c := hT.coloringTwoOfVert e
    by_cases hcv : c v = c e
    · refine ⟨v, ?_, ?_⟩
      · simp [alg9Cover, c, hcv]
      · exact H.mem_touchingEdges_self (hne v)
    · have hpath := hT.connected e v
      obtain ⟨p⟩ := hpath
      have hpodd : Odd p.length := by
        rcases Nat.even_or_odd p.length with hev | hod
        · have hcev := (coloring_walk_parity c p).1 hev
          exact absurd hcev.symm hcv
        · exact hod
      have hrevlen : p.reverse.length = p.length := SimpleGraph.Walk.length_reverse p
      cases hpr : p.reverse with
      | nil =>
          have : p.reverse.length = 0 := by simp [hpr]
          rw [hrevlen] at this
          rcases hpodd with ⟨k, hk⟩
          omega
      | cons hadj q =>
          rename_i u
          have hlenrev : p.reverse.length = q.length + 1 := by
            rw [hpr]
            simp
          have hlenq : q.length + 1 = p.length := by
            rw [← hlenrev, hrevlen]
          have hqeven : Even q.length := by
            rcases hpodd with ⟨k, hk⟩
            exact ⟨k, by omega⟩
          have hcu : c u = c e := (coloring_walk_parity c q).1 hqeven
          have huB : u ∈ alg9Cover T hT e := by
            simp [alg9Cover, c, hcu]
          refine ⟨u, huB, ?_⟩
          have hadj' : T.Adj u v := hadj.symm
          have hline : lineSimpleGraph H |>.Adj u v := hTle hadj'
          obtain ⟨huv, hinter⟩ := hline
          show v ∈ H.touchingEdges u
          simp only [touchingEdges, touchingSets, Finset.mem_filter, Finset.mem_univ,
            true_and]
          simpa using hinter
  · intro v hv
    obtain ⟨p, hp⟩ := hv
    let c := hT.coloringTwoOfVert e
    have hsame : c e = c v := (coloring_walk_parity c p).1 hp
    simp [alg9Cover, c, hsame]

lemma alg9Cover_card_lt (T : SimpleGraph ι) (hT : T.IsTree) (e : ι)
    (hcard : 1 < Fintype.card ι) :
    (alg9Cover T hT e).card < Fintype.card ι := by
  classical
  obtain ⟨v, hv⟩ := Fintype.exists_ne_of_one_lt_card hcard e
  obtain ⟨p⟩ := hT.connected e v
  let c := hT.coloringTwoOfVert e
  cases p with
  | nil => exact absurd rfl hv
  | cons hadj q =>
      rename_i u
      have hcu : c u ≠ c e := (c.valid hadj).symm
      have hssub : alg9Cover T hT e ⊂ (Finset.univ : Finset ι) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, ?_⟩
        intro heq
        have hu : u ∈ alg9Cover T hT e := by rw [heq]; exact Finset.mem_univ u
        have hcu' : c u = c e := by simpa [alg9Cover, c] using hu
        exact hcu hcu'
      have := Finset.card_lt_card hssub
      simpa using this

omit [Fintype ι] in
private lemma exists_adj_even_of_not_even {T : SimpleGraph ι} (hT : T.IsTree)
    {e v : ι} (hnot : ¬ ∃ p : T.Walk e v, Even p.length) :
    ∃ u, T.Adj u v ∧ ∃ q : T.Walk e u, Even q.length := by
  obtain ⟨p⟩ := hT.connected e v
  have hodd : Odd p.length := by
    rcases Nat.even_or_odd p.length with he | ho
    · exact absurd ⟨p, he⟩ hnot
    · exact ho
  cases hpr : p.reverse with
  | nil =>
      have hlen0 : p.length = 0 := by
        have := SimpleGraph.Walk.length_reverse p
        rw [hpr] at this
        simpa using this.symm
      exact absurd ⟨p, by rw [hlen0]; exact ⟨0, by omega⟩⟩ hnot
  | cons hadj q =>
      rename_i u
      have hrevlen : p.reverse.length = q.length + 1 := by
        rw [hpr, SimpleGraph.Walk.length_cons]
      have hpodd : Odd p.reverse.length := by
        rwa [SimpleGraph.Walk.length_reverse]
      have hqeven : Even q.length := by
        rw [hrevlen] at hpodd
        rcases hpodd with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      exact ⟨u, hadj.symm, q.reverse, by rwa [SimpleGraph.Walk.length_reverse]⟩

/-- Existence of an Algorithm 9 tier cover for a connected hypergraph without
isolated vertices and without empty edges (spanning tree of `L(H)`). -/
theorem exists_isAlg9TierCover [DecidableEq ι] (H : MultiHypergraph V ι)
    (hne : ∀ i, (H.edge i).Nonempty) (hiso : H.IsWithoutIsolatedVertex)
    [Nonempty ι] (hconn : H.IsConnected) :
    ∃ (T : SimpleGraph ι) (e : ι) (B : Finset ι), IsAlg9TierCover H T e B := by
  classical
  have hLG : H.lineGraph.IsConnected :=
    (isConnected_lineGraph_iff H hne hiso).mpr hconn
  have hPre : (lineSimpleGraph H).Preconnected :=
    (lineSimpleGraph_preconnected_iff H).mpr hLG
  have hConnSimple : (lineSimpleGraph H).Connected := ⟨hPre⟩
  obtain ⟨T, hTle, hTtree⟩ := hConnSimple.exists_isTree_le
  obtain ⟨e⟩ := ‹Nonempty ι›
  let B : Finset ι :=
    Finset.univ.filter fun v => ∃ p : T.Walk e v, Even p.length
  refine ⟨T, e, B, hTtree, hTle, ?_, ?_⟩
  · -- touching cover
    intro v
    by_cases hev : ∃ p : T.Walk e v, Even p.length
    · refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩, ?_⟩
      exact H.mem_touchingEdges_self (hne v)
    · obtain ⟨p⟩ := hTtree.connected e v
      have hodd : Odd p.length := by
        rcases Nat.even_or_odd p.length with he | ho
        · exact absurd ⟨p, he⟩ hev
        · exact ho
      cases hpr : p.reverse with
      | nil =>
          have hlen0 : p.length = 0 := by
            have := SimpleGraph.Walk.length_reverse p
            rw [hpr] at this
            simpa using this.symm
          exact absurd ⟨p, by rw [hlen0]; exact ⟨0, by omega⟩⟩ hev
      | cons hadj q =>
          rename_i u
          -- hadj : T.Adj v u, q : T.Walk u e
          have hrevlen : p.reverse.length = q.length + 1 := by
            rw [hpr, SimpleGraph.Walk.length_cons]
          have hpodd : Odd p.reverse.length := by
            rwa [SimpleGraph.Walk.length_reverse]
          have hqeven : Even q.length := by
            rw [hrevlen] at hpodd
            rcases hpodd with ⟨k, hk⟩
            exact ⟨k, by omega⟩
          have huB : u ∈ B := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            refine ⟨q.reverse, ?_⟩
            rwa [SimpleGraph.Walk.length_reverse]
          refine ⟨u, huB, ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
          simpa using (hTle hadj.symm).2
  · intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩

/-- Two vertices of `B` whose touching sets intersect are in the same connected
component of `RH`. -/
lemma sameComponent_reductionHypergraph_of_touch_inter [DecidableEq ι]
    {H : MultiHypergraph V ι} {B : Finset ι} {u v : ι}
    (hu : u ∈ B) (hv : v ∈ B)
    (hW : (H.touchingEdges u ∩ H.touchingEdges v).Nonempty) :
    (H.reductionHypergraph B).SameComponent ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  have hW' := hW
  obtain ⟨x, hx⟩ := hW
  obtain ⟨hxu, hxv⟩ := Finset.mem_inter.mp hx
  have hself : (⟨u, hu⟩ : ↥B) ∈ (H.reductionHypergraph B).edge ⟨u, hu⟩ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact ⟨x, Finset.mem_inter.mpr ⟨hxu, hxu⟩⟩
  have hother : (⟨v, hv⟩ : ↥B) ∈ (H.reductionHypergraph B).edge ⟨u, hu⟩ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW'⟩
  exact ⟨1, WalkIn.succ ⟨⟨u, hu⟩, hself, hother⟩ (WalkIn.zero _)⟩

omit [DecidableEq V] in
private lemma sameComponent_trans {H : MultiHypergraph V ι} {x y z : V}
    (h1 : H.SameComponent x y) (h2 : H.SameComponent y z) :
    H.SameComponent x z := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, hn.append hm⟩

/-- Two vertices of `B` at distance two in the spanning tree `T` (with any
middle vertex) lie in the same `RH` component. -/
lemma sameComponent_reductionHypergraph_of_two_step [DecidableEq ι]
    {H : MultiHypergraph V ι} {T : SimpleGraph ι} {B : Finset ι}
    (hTle : T ≤ lineSimpleGraph H) {a b c : ι}
    (ha : a ∈ B) (hc : c ∈ B) (hab : T.Adj a b) (hbc : T.Adj b c) :
    (H.reductionHypergraph B).SameComponent ⟨a, ha⟩ ⟨c, hc⟩ := by
  have ha_b : b ∈ H.touchingEdges a := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
    simpa using (hTle hab).2
  have hc_b : b ∈ H.touchingEdges c := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
    simpa [touchingEdges, touchingSets, Finset.singleton_biUnion, Finset.inter_comm]
      using (hTle hbc).2
  exact sameComponent_reductionHypergraph_of_touch_inter ha hc
    ⟨b, Finset.mem_inter.mpr ⟨ha_b, hc_b⟩⟩

/-- Even `T`-walks from an even-reachable base vertex stay in `RH` components:
if `u` is even-reachable from the root `e`, then an even `T`-walk `u → v`
produces a `v` even-reachable from `e` and puts `u, v` in the same `RH`
component. -/
lemma sameComponent_reductionHypergraph_of_even_walk [DecidableEq ι]
    {H : MultiHypergraph V ι} {T : SimpleGraph ι} {e : ι} {B : Finset ι}
    (hB : IsAlg9TierCover H T e B) :
    ∀ {u v : ι} (p : T.Walk u v),
      (hu : ∃ pu : T.Walk e u, Even pu.length) → Even p.length →
      ∃ hv : ∃ pv : T.Walk e v, Even pv.length,
        (H.reductionHypergraph B).SameComponent
          ⟨u, hB.2.2.2 u hu⟩ ⟨v, hB.2.2.2 v hv⟩ := by
  classical
  have key : ∀ n : ℕ, ∀ {u v : ι} (p : T.Walk u v), p.length = n →
      (hu : ∃ pu : T.Walk e u, Even pu.length) → Even p.length →
      ∃ hv : ∃ pv : T.Walk e v, Even pv.length,
        (H.reductionHypergraph B).SameComponent
          ⟨u, hB.2.2.2 u hu⟩ ⟨v, hB.2.2.2 v hv⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u v p hplen hu hp
      cases p with
      | nil =>
          refine ⟨hu, ?_⟩
          exact ⟨0, WalkIn.zero _⟩
      | cons hadj p1 =>
          rename_i u' a v'
          cases p1 with
          | nil =>
              simp [SimpleGraph.Walk.length_cons] at hp
          | cons hadj2 p2 =>
              rename_i w
              have hp2 : Even p2.length := by
                simp only [SimpleGraph.Walk.length_cons] at hp
                rcases hp with ⟨k, hk⟩
                exact ⟨k - 1, by omega⟩
              have hp2len : p2.length < n := by
                simp only [SimpleGraph.Walk.length_cons] at hplen
                omega
              let pu : T.Walk e u := Classical.choose hu
              have hpu_even : Even pu.length := Classical.choose_spec hu
              let pprefix : T.Walk u w :=
                SimpleGraph.Walk.cons hadj
                  (SimpleGraph.Walk.cons hadj2 SimpleGraph.Walk.nil)
              let pu2 : T.Walk e w := pu.append pprefix
              have hpu2_even : Even pu2.length := by
                have hlen2 : pu2.length = pu.length + 2 := by
                  simp [pu2, pprefix]
                rcases hpu_even with ⟨k, hk⟩
                refine ⟨k + 1, ?_⟩
                omega
              have hwEven : ∃ pv : T.Walk e w, Even pv.length := ⟨pu2, hpu2_even⟩
              obtain ⟨hv, hSame⟩ := ih p2.length hp2len p2 rfl hwEven hp2
              refine ⟨hv, ?_⟩
              have hu_w : (H.reductionHypergraph B).SameComponent
                  ⟨u, hB.2.2.2 u hu⟩ ⟨w, hB.2.2.2 w hwEven⟩ :=
                sameComponent_reductionHypergraph_of_two_step hB.2.1
                  (hB.2.2.2 u hu) (hB.2.2.2 w hwEven) hadj hadj2
              have hw_v : (H.reductionHypergraph B).SameComponent
                  ⟨w, hB.2.2.2 w hwEven⟩ ⟨v, hB.2.2.2 v hv⟩ := hSame
              exact sameComponent_trans hu_w hw_v
  intro u v p hu hp
  exact key p.length p rfl hu hp

omit [DecidableEq V] in
private lemma sameComponent_symm {H : MultiHypergraph V ι} {x y : V}
    (h : H.SameComponent x y) : H.SameComponent y x := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hn.symm⟩

private lemma touch_inter_of_adj [DecidableEq ι] {H : MultiHypergraph V ι}
    {a b : ι} (hne : ∀ i, (H.edge i).Nonempty)
    (hab : (H.edge a ∩ H.edge b).Nonempty) :
    (H.touchingEdges a ∩ H.touchingEdges b).Nonempty := by
  have hWa : a ∈ H.touchingEdges a := H.mem_touchingEdges_self (hne a)
  have hWb : a ∈ H.touchingEdges b := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
    simpa [touchingEdges, touchingSets, Finset.singleton_biUnion, Finset.inter_comm]
      using hab
  exact ⟨a, Finset.mem_inter.mpr ⟨hWa, hWb⟩⟩

private lemma sameComponent_reductionHypergraph_of_tree_adj [DecidableEq ι]
    {H : MultiHypergraph V ι} {T : SimpleGraph ι} {B : Finset ι}
    (hTle : T ≤ lineSimpleGraph H) (hne : ∀ i, (H.edge i).Nonempty)
    {a b : ι} (ha : a ∈ B) (hb : b ∈ B) (hab : T.Adj a b) :
    (H.reductionHypergraph B).SameComponent ⟨a, ha⟩ ⟨b, hb⟩ :=
  sameComponent_reductionHypergraph_of_touch_inter ha hb
    (touch_inter_of_adj hne (hTle hab).2)

/-- Lemma 5.2, forward direction (§5.2.2, p. 92): the Algorithm 9 tier cover
of a connected hypergraph yields a connected reduced hypergraph. -/
@[bretto "B5.2.2-lemma-conn-fwd" (page := 92) (status := proved) (fidelity := faithful)
  (note := "Algorithm 9 tier cover from spanning tree of L(H)")]
theorem isConnected_reductionHypergraph_of_isAlg9TierCover [DecidableEq ι]
    {H : MultiHypergraph V ι} {T : SimpleGraph ι} {e : ι} {B : Finset ι}
    (hne : ∀ i, (H.edge i).Nonempty) (hB : IsAlg9TierCover H T e B) :
    (H.reductionHypergraph B).IsConnected := by
  classical
  let rootEven : ∃ p : T.Walk e e, Even p.length :=
    ⟨SimpleGraph.Walk.nil, ⟨0, rfl⟩⟩
  let eB : ↥B := ⟨e, hB.2.2.2 e rootEven⟩
  have all_to_root : ∀ b : ↥B,
      (H.reductionHypergraph B).SameComponent eB b := by
    intro b
    by_cases hev : ∃ p : T.Walk e b.val, Even p.length
    · obtain ⟨hv, hSame⟩ :=
        sameComponent_reductionHypergraph_of_even_walk hB (u := e) (v := b.val)
          (Classical.choose hev) rootEven (Classical.choose_spec hev)
      have hSame' : (H.reductionHypergraph B).SameComponent
          eB ⟨b.val, hB.2.2.2 b.val hev⟩ := hSame
      convert hSame' using 2
    · have hnb : ¬ ∃ p : T.Walk e b.val, Even p.length := hev
      obtain ⟨u, hadj, q, hqEven⟩ :=
        exists_adj_even_of_not_even hB.1 hnb
      have huEven : ∃ p : T.Walk e u, Even p.length := ⟨q, hqEven⟩
      have huB : u ∈ B := hB.2.2.2 u huEven
      have hbB : b.val ∈ B := b.property
      have hSame_u_b : (H.reductionHypergraph B).SameComponent
          ⟨u, huB⟩ ⟨b.val, hbB⟩ :=
        sameComponent_reductionHypergraph_of_tree_adj hB.2.1 hne huB hbB hadj
      have hSame_b_u : (H.reductionHypergraph B).SameComponent
          ⟨b.val, hbB⟩ ⟨u, huB⟩ := sameComponent_symm hSame_u_b
      obtain ⟨hv, hSame_e_u⟩ :=
        sameComponent_reductionHypergraph_of_even_walk hB (u := e) (v := u)
          (Classical.choose huEven) rootEven (Classical.choose_spec huEven)
      have hSame_e_u' : (H.reductionHypergraph B).SameComponent
          eB ⟨u, hB.2.2.2 u huEven⟩ := hSame_e_u
      have hSame_e_b : (H.reductionHypergraph B).SameComponent eB ⟨b.val, hbB⟩ :=
        sameComponent_trans hSame_e_u' (by
          have hSame_u_b' : (H.reductionHypergraph B).SameComponent
              ⟨u, hB.2.2.2 u huEven⟩ ⟨b.val, hbB⟩ := by
            convert hSame_u_b using 2
          exact hSame_u_b')
      exact hSame_e_b
  intro x _ y _
  have hx := sameComponent_symm (all_to_root x)
  have hy := all_to_root y
  exact sameComponent_trans hx hy

/-- Direct check that a touching intersection of two edge indices yields
reachability in the underlying simple line graph. -/
private lemma lineSimpleGraph_reachable_of_touch_inter [DecidableEq ι]
    {H : MultiHypergraph V ι} {a b : ι}
    (h : (H.touchingEdges a ∩ H.touchingEdges b).Nonempty) :
    (lineSimpleGraph H).Reachable a b := by
  obtain ⟨e, he⟩ := h
  obtain ⟨hae, hbe⟩ := Finset.mem_inter.mp he
  have hae' : (H.edge a ∩ H.edge e).Nonempty := by
    simpa [touchingEdges, touchingSets, Finset.singleton_biUnion] using
      (Finset.mem_filter.mp hae).2
  have hbe' : (H.edge b ∩ H.edge e).Nonempty := by
    simpa [touchingEdges, touchingSets, Finset.singleton_biUnion] using
      (Finset.mem_filter.mp hbe).2
  have hae_reach : (lineSimpleGraph H).Reachable a e := by
    by_cases hEq : a = e
    · subst hEq; exact SimpleGraph.Reachable.refl a
    · exact SimpleGraph.Walk.reachable
        (SimpleGraph.Walk.cons ⟨hEq, hae'⟩ SimpleGraph.Walk.nil)
  have hbe_reach : (lineSimpleGraph H).Reachable b e := by
    by_cases hEq : b = e
    · rw [hEq]
    · exact SimpleGraph.Walk.reachable
        (SimpleGraph.Walk.cons ⟨hEq, hbe'⟩ SimpleGraph.Walk.nil)
  exact hae_reach.trans hbe_reach.symm

/-- Lemma 5.2, backward direction (§5.2.2, p. 92): if a touching cover `B`
has a connected reduction `RH`, then `H` is connected (no empty edges and no
isolated vertices). -/
@[bretto "B5.2.2-lemma-conn-bwd" (page := 92) (status := proved) (fidelity := faithful)
  (note := "any touching cover; via line graph connectivity")]
theorem isConnected_of_isConnected_reductionHypergraph [DecidableEq ι]
    (H : MultiHypergraph V ι) (hne : ∀ i, (H.edge i).Nonempty)
    (hiso : H.IsWithoutIsolatedVertex) {B : Finset ι}
    (hB : H.IsTouchingCover B)
    (hRH : (H.reductionHypergraph B).IsConnected) :
    H.IsConnected := by
  classical
  by_cases hι : Nonempty ι
  · have hLG : H.lineGraph.IsConnected := by
      rw [← lineSimpleGraph_preconnected_iff H]
      intro a b
      obtain ⟨ba, hbaB, hba⟩ := hB a
      obtain ⟨bb, hbbB, hbb⟩ := hB b
      -- a ~ ba and b ~ bb in the simple line graph
      have ha_ba : (lineSimpleGraph H).Reachable a ba := by
        have hW : (H.touchingEdges a ∩ H.touchingEdges ba).Nonempty := by
          have ha_mem : a ∈ H.touchingEdges a := H.mem_touchingEdges_self (hne a)
          exact ⟨a, Finset.mem_inter.mpr ⟨ha_mem, by
            simpa [Finset.inter_comm] using hba⟩⟩
        exact lineSimpleGraph_reachable_of_touch_inter hW
      -- convert the RH walk to simple line graph reachability
      have rh_walk_reach : ∀ {x y : ↥B},
          (H.reductionHypergraph B).SameComponent x y →
            (lineSimpleGraph H).Reachable x.val y.val := by
        intro x y hs
        obtain ⟨n, hn⟩ := hs
        induction hn with
        | zero => exact SimpleGraph.Reachable.refl _
        | succ hstep hrest ih =>
            rename_i p q r m
            obtain ⟨c, hpc, hqc⟩ := hstep
            have hp_c : (lineSimpleGraph H).Reachable p.val c.val := by
              apply lineSimpleGraph_reachable_of_touch_inter
              simpa [Finset.inter_comm] using (Finset.mem_filter.mp hpc).2
            have hq_c : (lineSimpleGraph H).Reachable q.val c.val := by
              apply lineSimpleGraph_reachable_of_touch_inter
              simpa [Finset.inter_comm] using (Finset.mem_filter.mp hqc).2
            have hpq : (lineSimpleGraph H).Reachable p.val q.val :=
              hp_c.trans hq_c.symm
            exact hpq.trans ih
      have hba_bb : (lineSimpleGraph H).Reachable ba bb := by
        have hsame : (H.reductionHypergraph B).SameComponent
            ⟨ba, hbaB⟩ ⟨bb, hbbB⟩ :=
          hRH ⟨ba, hbaB⟩ (Finset.mem_univ _) ⟨bb, hbbB⟩ (Finset.mem_univ _)
        exact rh_walk_reach hsame
      have hbb_b : (lineSimpleGraph H).Reachable bb b := by
        have hbb' : (H.edge bb ∩ H.edge b).Nonempty := by
          simpa [touchingEdges, touchingSets, Finset.singleton_biUnion] using
            (Finset.mem_filter.mp hbb).2
        by_cases hEq : bb = b
        · rw [hEq]
        · exact SimpleGraph.Walk.reachable
            (SimpleGraph.Walk.cons ⟨hEq, hbb'⟩ SimpleGraph.Walk.nil)
      exact ha_ba.trans (hba_bb.trans hbb_b)
    exact (isConnected_lineGraph_iff H hne hiso).mp hLG
  · -- no edge indices: no isolated vertices forces the vertex set empty
    have hempty : H.verts = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have hxunion : x ∈ H.edgeUnion := hiso.symm ▸ hx
      obtain ⟨i, -, -⟩ := Finset.mem_biUnion.mp hxunion
      exact hι ⟨i⟩
    intro x hx
    rw [hempty] at hx
    exact absurd hx (Finset.notMem_empty x)

/-- Lemma 5.2 (§5.2.2, p. 92): for the Algorithm 9 tier cover (which contains
all even levels of a spanning tree of `L(H)` and is a touching cover), the
reduced hypergraph `RH` is connected iff `H` is connected. -/
@[bretto "B5.2.2-lemma" (page := 92) (status := proved) (fidelity := faithful)
  (note := "Algorithm 9 tier cover + standing hne/no-isolated; both directions")]
theorem isConnected_iff_isConnected_reductionHypergraph_of_isAlg9TierCover
    [DecidableEq ι] (H : MultiHypergraph V ι)
    (hne : ∀ i, (H.edge i).Nonempty) (hiso : H.IsWithoutIsolatedVertex)
    {T : SimpleGraph ι} {e : ι} {B : Finset ι} (hB : IsAlg9TierCover H T e B) :
    (H.reductionHypergraph B).IsConnected ↔ H.IsConnected :=
  ⟨isConnected_of_isConnected_reductionHypergraph H hne hiso hB.2.2.1,
   fun _hconn => isConnected_reductionHypergraph_of_isAlg9TierCover hne hB⟩

/-- A partition of the vertex set into induced subhypergraphs: the parts
partition the vertices and every hyperedge is contained in one part. -/
def IsInducedSubhypergraphPartition (H : MultiHypergraph V ι) {k : ℕ}
    (C : Fin k → Finset V) : Prop :=
  H.IsKPartition C ∧ ∀ i, ∃ t, H.edge i ⊆ C t

/-- Proposition 5.5 (§5.2.2, p. 94): any partition of `RH` into induced
subhypergraphs pulls back along a Chapter 5 morphism `f : H → RH` to a
partition of `H` into induced subhypergraphs. (Parts with empty preimage are
allowed, matching `IsKPartition`.) -/
@[bretto "B5.5-prop" (page := 94) (status := proved) (fidelity := faithful)
  (note := "pullback along any contained morphism f : H → RH; empty preimages allowed")]
theorem exists_pullback_isInducedSubhypergraphPartition
    [DecidableEq ι] {H : MultiHypergraph V ι} {B : Finset ι}
    (f : V → ↥B)
    (hf : IsContainedMorphism H (H.reductionHypergraph B) f)
    {k : ℕ} (C : Fin k → Finset ↥B)
    (hC : IsInducedSubhypergraphPartition (H.reductionHypergraph B) C) :
    ∃ C' : Fin k → Finset V,
      IsInducedSubhypergraphPartition H C' ∧
        ∀ t, C' t = H.verts.filter (fun v => f v ∈ C t) := by
  classical
  refine ⟨fun t => H.verts.filter (fun v => f v ∈ C t), ?_, fun _ => rfl⟩
  constructor
  · constructor
    · intro t
      exact Finset.filter_subset _ _
    · intro x hx
      have hxRH : f x ∈ (H.reductionHypergraph B).verts := by
        change f x ∈ (Finset.univ : Finset ↥B)
        exact Finset.mem_univ _
      obtain ⟨t, ht, htuniq⟩ := hC.1.2 (f x) hxRH
      refine ⟨t, Finset.mem_filter.mpr ⟨hx, ht⟩, ?_⟩
      intro s hs
      exact htuniq s (Finset.mem_filter.mp hs).2
  · intro i
    obtain ⟨b, hb⟩ := hf i
    obtain ⟨t, hbt⟩ := hC.2 b
    refine ⟨t, ?_⟩
    intro v hv
    have hvverts : v ∈ H.verts := H.edge_subset_verts i hv
    have hfv : f v ∈ (H.reductionHypergraph B).edge b :=
      hb (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    exact Finset.mem_filter.mpr ⟨hvverts, hbt hfv⟩

/-! ## §5.2.2 HR-MST: eccentricity -/


/-- The eccentricity `ε(x)` (§5.1, p. 83; §5.2.2, p. 91): the supremum of
distances from `x` in a graph, `∞` when some vertex is unreachable (the
project's `dist` already takes the value `⊤` there). -/
noncomputable def eccentricity (Γ : MultiHypergraph V ι) (x : V) : ℕ∞ :=
  Γ.verts.sup fun y => Γ.dist x y

omit [DecidableEq V] in
/-- Every distance from `x` is at most the eccentricity. -/
theorem dist_le_eccentricity {Γ : MultiHypergraph V ι} {x y : V}
    (hy : y ∈ Γ.verts) : Γ.dist x y ≤ Γ.eccentricity x :=
  Finset.le_sup hy

omit [DecidableEq V] in
/-- The eccentricity is `∞` when some vertex is unreachable from `x`. -/
theorem eccentricity_eq_top_of_not_reachable {Γ : MultiHypergraph V ι} {x y : V}
    (hy : y ∈ Γ.verts) (h : ¬ ∃ n, Γ.WalkIn n x y) :
    Γ.eccentricity x = ⊤ := by
  apply top_unique
  have hdist : Γ.dist x y = ⊤ := by
    unfold dist
    rw [dite_eq_right h]
  rw [← hdist]
  exact Finset.le_sup hy

/-- Remark 5.1 (§5.2.2, p. 91): for nonempty hyperedges, the touching family
`touchingEdges i` of Algorithm 6 Step 1 equals the hyperedge at `i` of the
neighborhood hypergraph of the line graph `L(H)`. -/
@[bretto "B5.1-remark" (page := 91) (status := proved) (fidelity := faithful)]
theorem touchingEdges_eq_neighborhoodHypergraph_lineGraph [DecidableEq ι]
    (H : MultiHypergraph V ι) (hne : ∀ i, (H.edge i).Nonempty) (i : ι) :
    H.touchingEdges i =
      H.lineGraph.neighborhoodHypergraph.edge ⟨i, Finset.mem_univ i⟩ := by
  ext j
  simp only [touchingEdges, touchingSets, neighborhoodHypergraph,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.singleton_biUnion,
    Finset.mem_insert, neighborSet]
  constructor
  · intro hij
    by_cases h : j = i
    · exact Or.inl h
    · obtain ⟨p, hi, hj⟩ := exists_lineGraph_edge (Ne.symm h) hij
      exact Or.inr ⟨Finset.mem_univ j, p, by
        have hsub : ({i, j} : Finset ι) ⊆ H.lineGraph.edge p := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hi
          · exact (Finset.mem_singleton.mp hx) ▸ hj
        have hcard : (H.lineGraph.edge p).card = 2 := (Finset.mem_filter.mp p.property).2.1
        exact (Finset.eq_of_subset_of_card_le hsub
          (by rw [hcard, Finset.card_pair (Ne.symm h)])).symm⟩
  · rintro (rfl | ⟨_, p, hp⟩)
    · simpa [Finset.inter_self] using hne j
    · by_cases h : j = i
      · subst h
        simpa [Finset.inter_self] using hne j
      · exact lineGraph_edge_inter (p := p)
          (by rw [hp]; exact Finset.mem_insert_self i {j})
          (by rw [hp]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
          (Ne.symm h)


/-! ## Proposition 5.3: iterated Algorithm 9 reductions -/

/-- A hypergraph state in the common universe `v` of its vertex and index
types (all hypergraphs obtained after at least one reduction have both types
of the form `↥B`). Bundles the finiteness/decidability instances needed to
iterate the reduction. -/
structure Alg9State : Type (v + 1) where
  V : Type v
  ι : Type v
  instFintype : Fintype ι
  instDecEqV : DecidableEq V
  instDecEqI : DecidableEq ι
  H : MultiHypergraph V ι

attribute [instance] Alg9State.instFintype Alg9State.instDecEqV Alg9State.instDecEqI

/-- The state of the reduction `RH` obtained from `H` with selected family `B`. -/
def Alg9State.fromReduction {V : Type u} {ι : Type v} [Fintype ι]
    [DecidableEq V] [DecidableEq ι] (H : MultiHypergraph V ι) (B : Finset ι) :
    Alg9State.{v} where
  V := ↥B
  ι := ↥B
  instFintype := inferInstance
  instDecEqV := inferInstance
  instDecEqI := inferInstance
  H := H.reductionHypergraph B

/-- One more Algorithm 9 reduction of a state (with selected family `B`). -/
def Alg9State.reduction (s : Alg9State.{v}) (B : Finset s.ι) : Alg9State.{v} :=
  Alg9State.fromReduction s.H B

/-- Iterated Algorithm 9 reduction reaches a single hyperedge (an isolated
hyperedge, in the terminology of Proposition 5.3): either the current state
already has exactly one index, or one applies a tier-cover reduction and
continues. -/
inductive Alg9ReachesSingle : Alg9State.{v} → Prop
  | single (s : Alg9State.{v}) (hcard : Fintype.card s.ι = 1) :
      Alg9ReachesSingle s
  | step (s : Alg9State.{v}) (T : SimpleGraph s.ι) (e : s.ι) (B : Finset s.ι)
      (hB : IsAlg9TierCover s.H T e B)
      (hrec : Alg9ReachesSingle (s.reduction B)) :
      Alg9ReachesSingle s

private lemma exists_alg9TierCover_card_lt [DecidableEq ι]
    (H : MultiHypergraph V ι) (hconn : H.IsConnected)
    (hne : ∀ i, (H.edge i).Nonempty) (hiso : H.IsWithoutIsolatedVertex)
    (hcard : 1 < Fintype.card ι) :
    ∃ (T : SimpleGraph ι) (e : ι) (B : Finset ι),
      IsAlg9TierCover H T e B ∧ B.card < Fintype.card ι := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  have hLG : H.lineGraph.IsConnected :=
    (isConnected_lineGraph_iff H hne hiso).mpr hconn
  have hPre : (lineSimpleGraph H).Preconnected :=
    (lineSimpleGraph_preconnected_iff H).mpr hLG
  have hConnSimple : (lineSimpleGraph H).Connected := ⟨hPre⟩
  obtain ⟨T, hTle, hTtree⟩ := hConnSimple.exists_isTree_le
  obtain ⟨e⟩ := ‹Nonempty ι›
  refine ⟨T, e, alg9Cover T hTtree e, ?_, ?_⟩
  · exact alg9Cover_isAlg9TierCover H hTtree hTle hne e
  · exact alg9Cover_card_lt T hTtree e hcard

private lemma reduction_hypergraph_nonempty_edges [DecidableEq ι]
    {H : MultiHypergraph V ι} {B : Finset ι}
    (hne : ∀ i, (H.edge i).Nonempty) :
    ∀ b : ↥B, ((H.reductionHypergraph B).edge b).Nonempty :=
  fun b => ⟨b, H.mem_reductionHypergraph_self hne b⟩

private lemma reduction_hypergraph_without_isolated [DecidableEq ι]
    {H : MultiHypergraph V ι} {B : Finset ι}
    (hne : ∀ i, (H.edge i).Nonempty) :
    (H.reductionHypergraph B).IsWithoutIsolatedVertex := by
  unfold IsWithoutIsolatedVertex
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨b, -, hxb⟩ := Finset.mem_biUnion.mp hx
    exact (H.reductionHypergraph B).edge_subset_verts b hxb
  · intro x hx
    exact Finset.mem_biUnion.mpr
      ⟨x, Finset.mem_univ x, H.mem_reductionHypergraph_self hne x⟩

private lemma isConnected_of_alg9ReachesSingle (s : Alg9State.{v}) :
    ∀ (_ : Alg9ReachesSingle s),
      (∀ i, (s.H.edge i).Nonempty) →
      s.H.IsWithoutIsolatedVertex → s.H.IsConnected := by
  intro h
  induction h with
  | single s hcard =>
      intro hne hiso
      have : Subsingleton s.ι :=
        Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
      intro x hx y hy
      have hxE : x ∈ s.H.edgeUnion := by rw [hiso]; exact hx
      have hyE : y ∈ s.H.edgeUnion := by rw [hiso]; exact hy
      obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hxE
      obtain ⟨j, -, hyj⟩ := Finset.mem_biUnion.mp hyE
      have hij : i = j := Subsingleton.elim i j
      subst hij
      by_cases hxy : x = y
      · subst hxy
        exact ⟨0, WalkIn.zero x⟩
      · exact ⟨1, WalkIn.succ ⟨i, hxi, hyj⟩ (WalkIn.zero y)⟩
  | step s T e B hB hrec ih =>
      intro hne hiso
      have hneR : ∀ b : ↥B, ((s.H.reductionHypergraph B).edge b).Nonempty :=
        reduction_hypergraph_nonempty_edges (H := s.H) (B := B) hne
      have hisoR : (s.H.reductionHypergraph B).IsWithoutIsolatedVertex :=
        reduction_hypergraph_without_isolated (H := s.H) (B := B) hne
      have hRconn : (s.H.reductionHypergraph B).IsConnected :=
        ih hneR hisoR
      exact (isConnected_iff_isConnected_reductionHypergraph_of_isAlg9TierCover
        s.H hne hiso hB).mp hRconn

private theorem exists_alg9ReachesSingle_of_isConnected (s : Alg9State.{v})
    (hconn : s.H.IsConnected)
    (hne : ∀ i, (s.H.edge i).Nonempty)
    (hiso : s.H.IsWithoutIsolatedVertex)
    (hpos : 0 < Fintype.card s.ι) :
    Alg9ReachesSingle s := by
  classical
  have hmain : ∀ n : ℕ, ∀ (s : Alg9State.{v}),
      Fintype.card s.ι = n → 0 < Fintype.card s.ι →
      s.H.IsConnected →
      (∀ i, (s.H.edge i).Nonempty) →
      s.H.IsWithoutIsolatedVertex → Alg9ReachesSingle s := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro s hcardn hpos hconn hne hiso
        by_cases h1 : Fintype.card s.ι = 1
        · exact Alg9ReachesSingle.single s h1
        · have hgt : 1 < Fintype.card s.ι := by omega
          have : Nonempty s.ι := Fintype.card_pos_iff.mp hpos
          obtain ⟨T, e, B, hB, hBcard⟩ :=
            exists_alg9TierCover_card_lt s.H hconn hne hiso hgt
          have hconnR : (s.H.reductionHypergraph B).IsConnected :=
            (isConnected_iff_isConnected_reductionHypergraph_of_isAlg9TierCover
              s.H hne hiso hB).mpr hconn
          have hneR : ∀ b : ↥B, ((s.H.reductionHypergraph B).edge b).Nonempty :=
            reduction_hypergraph_nonempty_edges (H := s.H) (B := B) hne
          have hisoR : (s.H.reductionHypergraph B).IsWithoutIsolatedVertex :=
            reduction_hypergraph_without_isolated (H := s.H) (B := B) hne
          let s' := s.reduction B
          have hcard_eq : Fintype.card s'.ι = B.card := by
            change @Fintype.card ↥B (inferInstance) = B.card
            exact Fintype.card_coe B
          have hcard_lt : Fintype.card s'.ι < n := by
            rw [hcard_eq]
            rw [hcardn] at hBcard
            exact hBcard
          have hBpos : 0 < B.card := by
            obtain ⟨i0⟩ := ‹Nonempty s.ι›
            obtain ⟨b, hbB, -⟩ := hB.2.2.1 i0
            exact Finset.card_pos.mpr ⟨b, hbB⟩
          have hpos' : 0 < Fintype.card s'.ι := by
            rw [hcard_eq]
            exact hBpos
          exact Alg9ReachesSingle.step s T e B hB
            (ih (Fintype.card s'.ι) hcard_lt s' rfl hpos' hconnR hneR hisoR)
  exact hmain (Fintype.card s.ι) s rfl hpos hconn hne hiso

/-- Proposition 5.3 (§5.2.2, p. 92), corrected form: a hypergraph with at
least two hyperedges, nonempty edges and no isolated vertices is connected
iff some Algorithm 9 reduction (a tier-cover reduction) starts an iterated
reduction chain that reaches a hyperedge alone. The printed statement says
`H' ⊆ H` is a "connected component of H" iff `R^i H'` is a single edge; that
wording is false for a connected proper subhypergraph that is not a maximal
component, while the proof only establishes connectedness of `H'`. We state
the latter. The chain records the tier cover at each step (`Alg9ReachesSingle`);
Lemma 5.2 plus strict decrease of the index cardinality gives termination, and
Lemma 5.2 backwards gives connectedness. -/
@[bretto "B5.3-prop" (page := 92) (status := proved) (fidelity := corrected)
  (note := "iterated Algorithm 9 reductions reach single hyperedge iff H connected; printed component wording corrected; ERRATA E24")]
theorem isConnected_iff_exists_alg9TierCover_and_reachesSingle [DecidableEq ι]
    (H : MultiHypergraph V ι) (hne : ∀ i, (H.edge i).Nonempty)
    (hiso : H.IsWithoutIsolatedVertex) (hcard : 1 < Fintype.card ι) :
    H.IsConnected ↔
      ∃ (T : SimpleGraph ι) (e : ι) (B : Finset ι),
        IsAlg9TierCover H T e B ∧
          Nonempty (Alg9ReachesSingle (Alg9State.fromReduction H B)) := by
  constructor
  · intro hconn
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    obtain ⟨T, e, B, hB, hBcard⟩ :=
      exists_alg9TierCover_card_lt H hconn hne hiso hcard
    refine ⟨T, e, B, hB, ?_⟩
    let s := Alg9State.fromReduction H B
    have hBpos : 0 < B.card := by
      obtain ⟨i0⟩ := ‹Nonempty ι›
      obtain ⟨b, hbB, -⟩ := hB.2.2.1 i0
      exact Finset.card_pos.mpr ⟨b, hbB⟩
    have hcard_eq : Fintype.card s.ι = B.card := by
      change @Fintype.card ↥B (inferInstance) = B.card
      exact Fintype.card_coe B
    have hpos : 0 < Fintype.card s.ι := by
      rw [hcard_eq]
      exact hBpos
    have hconnR : s.H.IsConnected := by
      dsimp [s, Alg9State.fromReduction]
      exact (isConnected_iff_isConnected_reductionHypergraph_of_isAlg9TierCover
        H hne hiso hB).mpr hconn
    have hneR : ∀ i, (s.H.edge i).Nonempty := by
      dsimp [s, Alg9State.fromReduction]
      exact reduction_hypergraph_nonempty_edges (H := H) (B := B) hne
    have hisoR : s.H.IsWithoutIsolatedVertex := by
      dsimp [s, Alg9State.fromReduction]
      exact reduction_hypergraph_without_isolated (H := H) (B := B) hne
    exact ⟨exists_alg9ReachesSingle_of_isConnected s hconnR hneR hisoR hpos⟩
  · rintro ⟨T, e, B, hB, ⟨hreach⟩⟩
    let s := Alg9State.fromReduction H B
    have hneR : ∀ i, (s.H.edge i).Nonempty := by
      dsimp [s, Alg9State.fromReduction]
      exact reduction_hypergraph_nonempty_edges (H := H) (B := B) hne
    have hisoR : s.H.IsWithoutIsolatedVertex := by
      dsimp [s, Alg9State.fromReduction]
      exact reduction_hypergraph_without_isolated (H := H) (B := B) hne
    have hconnR : s.H.IsConnected :=
      isConnected_of_alg9ReachesSingle s hreach hneR hisoR
    dsimp [s, Alg9State.fromReduction] at hconnR
    exact (isConnected_iff_isConnected_reductionHypergraph_of_isAlg9TierCover
      H hne hiso hB).mp hconnR

end MultiHypergraph

end Bretto
