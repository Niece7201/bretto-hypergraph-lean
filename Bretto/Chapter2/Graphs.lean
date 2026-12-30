import Bretto.Chapter1.Algebra

import Bretto.Meta.Tag
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Chapter 2: graphs versus hypergraphs (§2.1)

Graphs, line graphs, 2-sections, and Proposition 2.2/Lemma 2.1, split out
of the former `Bretto/Defs.lean`. Declaration names are unchanged.
-/

namespace Bretto

universe u v w

namespace MultiHypergraph

variable {V : Type u} {ι : Type v} [Fintype ι]

section FinsetViews

variable [DecidableEq V]

/-! ### §2.1 Graphs versus hypergraphs -/

/-- A multigraph (§2.1.1, p. 23): a hypergraph of rank at most two. -/
def IsMultigraph (H : MultiHypergraph V ι) : Prop :=
  ∀ i, (H.edge i).card ≤ 2

/-- A graph (§2.1.1, p. 23): a simple (Bretto-sense), loop-free multigraph
with no empty edge. -/
def IsGraph (H : MultiHypergraph V ι) : Prop :=
  H.IsMultigraph ∧ (∀ i, (H.edge i).Nonempty) ∧ (∀ i, ¬ H.IsLoop i) ∧
    H.IsSimpleHypergraph

omit [DecidableEq V] in
/-- Every edge of a graph has exactly two vertices. -/
theorem IsGraph.card_eq_two {H : MultiHypergraph V ι} (hH : H.IsGraph) (i : ι) :
    (H.edge i).card = 2 := by
  obtain ⟨hmulti, hne, hloop, -⟩ := hH
  have h1 : 1 ≤ (H.edge i).card := Finset.card_pos.mpr (hne i)
  have h2 := hmulti i
  have h3 : (H.edge i).card ≠ 1 := fun hc => hloop i hc
  omega

/-- The neighborhood `Γ(x)` (§2.1.1, p. 23). -/
def neighborSet (H : MultiHypergraph V ι) (x : V) : Finset V :=
  H.verts.filter fun y => ∃ i, H.edge i = {x, y}

/-- The neighborhood `Γ(A) = ⋃_{x∈A} Γ(x)` (§2.1.1, p. 23). -/
def neighborhood (H : MultiHypergraph V ι) (A : Finset V) : Finset V :=
  A.biUnion (H.neighborSet)

/-- The open neighborhood `Γ°(A) = Γ(A) \ A` (§2.1.1, p. 23). -/
def openNeighborhood (H : MultiHypergraph V ι) (A : Finset V) : Finset V :=
  H.neighborhood A \ A

/-- A complete graph (§2.1.1, p. 24): every pair of distinct vertices is an
edge. Distinct from the complete *hypergraph* `IsComplete` of §1.2. -/
def IsCompleteGraph (H : MultiHypergraph V ι) : Prop :=
  ∀ x ∈ H.verts, ∀ y ∈ H.verts, x ≠ y → ∃ i, H.edge i = {x, y}

/-- A clique (§2.1.1, p. 24): a complete induced sub-hypergraph. -/
def IsClique (H : MultiHypergraph V ι) (C : Finset V) : Prop :=
  C ⊆ H.verts ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ i, H.edge i = {x, y}

/-- The clique number `ω(Γ)` (§2.1.1, p. 24). -/
noncomputable def cliqueNumber (H : MultiHypergraph V ι) : ℕ := by
  classical
  exact (H.verts.powerset.filter fun C => H.IsClique C).sup Finset.card

/-- A bipartite graph (§2.1.1, p. 24). -/
def IsBipartite (H : MultiHypergraph V ι) : Prop :=
  ∃ V1 V2 : Finset V, V1 ∪ V2 = H.verts ∧ Disjoint V1 V2 ∧
    ∀ i, ∀ x ∈ H.edge i, ∀ y ∈ H.edge i, x ≠ y →
      (x ∈ V1 ∧ y ∈ V2) ∨ (x ∈ V2 ∧ y ∈ V1)

/-- The degree of a hyperedge, `d(e) = |e|` (§2.1.2, p. 27). -/
def edgeDegree (H : MultiHypergraph V ι) (i : ι) : ℕ :=
  (H.edge i).card

/-- The line graph `L(H)` (§2.1.2, p. 24): vertices are the edge indices of
`H`, joined when the hyperedges intersect. Bretto uses `V* := E` instead of
`I` when `H` has no repeated hyperedge; indices are used here
(`docs/GAPS.md` §6). -/
def lineGraph (H : MultiHypergraph V ι) [DecidableEq ι] :
    MultiHypergraph ι
      ↥(Finset.univ.powerset.filter fun p : Finset ι =>
        p.card = 2 ∧ ∃ i j, i ≠ j ∧ p = {i, j} ∧
          (H.edge i ∩ H.edge j).Nonempty) where
  verts := Finset.univ
  edge := fun p => p.val
  edge_subset_verts := fun _p => Finset.subset_univ _

/-- The 2-section `[H]₂` (§2.1.2, p. 25): the graph whose edges are the pairs
of vertices lying in a common hyperedge of `H`. -/
def twoSection (H : MultiHypergraph V ι) :
    MultiHypergraph V
      ↥(H.verts.powerset.filter fun p : Finset V =>
        p.card = 2 ∧ ∃ i, p ⊆ H.edge i) where
  verts := H.verts
  edge := fun p => p.val
  edge_subset_verts := by
    intro p
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp p.property).2.2
    exact hi.trans (H.edge_subset_verts i)

/-- The generalized 2-section `G[H]₂` (§2.1.2, pp. 25–26): labeled edges
`(x y, e)` for each hyperedge `e` and pair `{x, y} ⊆ e`, with multiplicity. -/
def genTwoSection (H : MultiHypergraph V ι) :
    MultiHypergraph V
      (Σ i : ι, ↥(H.verts.powerset.filter fun p : Finset V =>
        p.card = 2 ∧ p ⊆ H.edge i)) where
  verts := H.verts
  edge := fun q => q.2.val
  edge_subset_verts := by
    intro q
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp q.2.property).1

/-- The size of the generalized 2-section is
`∑ᵢ (|eᵢ| choose 2)` (§2.1.2, p. 26). -/
@[bretto "B2.1.2-gen2sec-size" (page := 26) (status := proved) (fidelity := faithful)]
theorem genTwoSection_size (H : MultiHypergraph V ι) :
    (H.genTwoSection).size = ∑ i, (H.edge i).card.choose 2 := by
  unfold MultiHypergraph.size
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_coe]
  have hfilter : H.verts.powerset.filter (fun p : Finset V =>
      p.card = 2 ∧ p ⊆ H.edge i) = (H.edge i).powersetCard 2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · intro hp
      exact ⟨hp.2.2, hp.2.1⟩
    · intro hp
      exact ⟨hp.1.trans (H.edge_subset_verts i), hp.2, hp.1⟩
  rw [hfilter, Finset.card_powersetCard]

/-- The incidence graph `IG(H)` (§2.1.2, p. 27), as a hypergraph: edge indices
are incidences `(i, x)` with `x ∈ eᵢ`. -/
def incidenceGraph (H : MultiHypergraph V ι) [DecidableEq ι] :
    MultiHypergraph (V ⊕ ι) (Σ i : ι, ↥(H.edge i)) where
  verts := (H.verts.image Sum.inl) ∪ (Finset.univ.image Sum.inr)
  edge := fun q => {Sum.inl q.2.val, Sum.inr q.1}
  edge_subset_verts := by
    intro q v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨q.2.val, H.edge_subset_verts q.1 q.2.property, rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨q.1, Finset.mem_univ q.1, rfl⟩)

/-- The neighborhood hypergraph `H_Γ` (§2.1.2, p. 28), indexed version:
edges `eₓ = {x} ∪ Γ(x)` generated by vertices. Bretto's second version
deduplicates these into a set (`docs/GAPS.md` §13). -/
def neighborhoodHypergraph (H : MultiHypergraph V ι) :
    MultiHypergraph V ↥H.verts where
  verts := H.verts
  edge := fun x => insert x.val (H.neighborSet x.val)
  edge_subset_verts := by
    intro x v hv
    simp only [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact x.property
    · exact (Finset.mem_filter.mp hv).1

/-- The deduplicated (set-valued) neighborhood hypergraph of §2.1.2, p. 28:
edges are the distinct sets `{x} ∪ Γ(x)` generated by the vertices, indexed
by the support of the indexed neighborhood hypergraph. -/
def neighborhoodSetHypergraph (H : MultiHypergraph V ι) :
    MultiHypergraph V ↥(H.neighborhoodHypergraph.support) where
  verts := H.verts
  edge := fun s => s.val
  edge_subset_verts := by
    intro s v hv
    obtain ⟨x, -, hxs⟩ := Finset.mem_image.mp s.property
    rw [← hxs] at hv
    exact (H.neighborhoodHypergraph).edge_subset_verts x hv

/-- The deduplicated neighborhood hypergraph has no repeated hyperedge. -/
@[bretto "B2.1.2-neighborhood-dedup" (page := 28) (status := proved) (fidelity := faithful)
  (note := "set-valued second version of the neighborhood hypergraph on p. 28")]
theorem neighborhoodSetHypergraph_hasNoRepeatedHyperedge (H : MultiHypergraph V ι) :
    H.neighborhoodSetHypergraph.HasNoRepeatedHyperedge := by
  intro s t hst
  exact Subtype.ext hst

/-- Every edge of the deduplicated neighborhood hypergraph is the neighborhood
hyperedge of some vertex. -/
theorem exists_neighborhoodSetHypergraph_edge_eq (H : MultiHypergraph V ι)
    (s : ↥(H.neighborhoodHypergraph.support)) :
    ∃ x : ↥H.verts, H.neighborhoodSetHypergraph.edge s =
      H.neighborhoodHypergraph.edge x := by
  obtain ⟨x, -, hxs⟩ := Finset.mem_image.mp s.property
  exact ⟨x, hxs.symm⟩

/-- Proposition 2.2 in star-cardinality form (§2.1.2, p. 27):
`∑_{x∈V} |star x| = ∑_{e∈E} |e|`. As printed, Bretto's statement uses the
§1.1 degree with loop exception, under which it is false for loops
(`docs/GAPS.md` §13); the incidence-graph proof given there is this form. -/
@[bretto "B2.2-prop" (page := 27) (status := proved) (fidelity := corrected) (note := "ERRATA E2")]
theorem sum_star_card_eq_sum_edge_card (H : MultiHypergraph V ι) :
    (∑ x ∈ H.verts, (H.star x).card) = ∑ i, (H.edge i).card := by
  have h1 : ∀ x : V, (H.star x).card =
      ∑ i, if x ∈ H.edge i then 1 else 0 := fun x => Finset.card_filter _ _
  simp_rw [h1]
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
    exact ⟨H.edge_subset_verts i hx, hx⟩

/-- Proposition 2.3, intersection part (§2.1.2, p. 28): distinct dual edges of
a linear hypergraph meet in at most one index. (Dual *simplicity* can fail;
see `docs/GAPS.md` §13.) -/
@[bretto "B2.3-prop" (page := 28) (status := proved) (fidelity := corrected)
  (note := "intersection bound only; dual simplicity fails for true twins (ERRATA E3)")]
theorem dual_star_inter_card_le_one {H : MultiHypergraph V ι} [DecidableEq ι]
    (hH : H.IsLinear)
    {x y : ↥H.verts} (hxy : x ≠ y) :
    ((H.star x.val) ∩ (H.star y.val)).card ≤ 1 := by
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
  have hxi : x.val ∈ H.edge i :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
  have hyi : y.val ∈ H.edge i :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
  have hxj : x.val ∈ H.edge j :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
  have hyj : y.val ∈ H.edge j :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
  have hxy' : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  have hle := hH.2 i j hij
  have hsub : ({x.val, y.val} : Finset V) ⊆ H.edge i ∩ H.edge j := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hxi, hxj⟩
    · exact Finset.mem_inter.mpr ⟨hyi, hyj⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hxy'] at hcard
  omega

/-- Exact characterization behind Proposition 2.3 (§2.1.2, p. 28): the dual
`H*` is linear in Bretto's sense iff (i) no two distinct vertices have
comparable stars (`H*` is simple / antichain) and (ii) distinct vertices lie in
at most one common hyperedge. -/
@[bretto "B2.3-prop-exact" (page := 28) (status := proved) (fidelity := corrected)
  (note := "exact iff characterization: star antichain + pairwise star intersection at most 1; ERRATA E3")]
theorem isLinear_dual_iff [DecidableEq ι] (H : MultiHypergraph V ι) :
    H.dual.IsLinear ↔
      (∀ x y : ↥H.verts, H.star x.val ⊆ H.star y.val → x = y) ∧
      (∀ x y : ↥H.verts, x ≠ y →
        ((H.star x.val) ∩ (H.star y.val)).card ≤ 1) := by
  constructor
  · intro hlin
    exact ⟨hlin.1, hlin.2⟩
  · intro h
    exact ⟨h.1, h.2⟩

/-- For a linear hypergraph, the intersection half of dual linearity is
automatic, so `H*` is linear iff the stars form an antichain (no pair of
distinct vertices has comparable stars; in particular no true twins). -/
theorem IsLinear.isLinear_dual_iff_star_antichain {H : MultiHypergraph V ι}
    [DecidableEq ι] (hH : H.IsLinear) :
    H.dual.IsLinear ↔
      ∀ x y : ↥H.verts, H.star x.val ⊆ H.star y.val → x = y := by
  rw [isLinear_dual_iff]
  constructor
  · exact fun h => h.1
  · intro hanti
    refine ⟨hanti, ?_⟩
    intro x y hxy
    exact dual_star_inter_card_le_one hH hxy

/-- Construction for Proposition 2.1: from a graph `Γ`, the hypergraph
whose hyperedges are the stars of `Γ`-vertices, with one private dummy
point per vertex added to each star. The dummy points make the family
simple even for isolated vertices and for the one-edge graph (where the
book's unmodified stars `X₁ = X₂` collide). -/
def graphLinePreimage [DecidableEq ι] (Γ : MultiHypergraph V ι) :
    MultiHypergraph (ι ⊕ ↥Γ.verts) ↥Γ.verts where
  verts := Finset.univ
  edge := fun x => insert (Sum.inr x) ((Γ.star x.val).image Sum.inl)
  edge_subset_verts := fun _ => Finset.subset_univ _

/-- Proposition 2.1 (§2.1.2, p. 24): every graph is the line graph of a
linear hypergraph. Stated at the adjacency level (the ambient vertex types
of `Γ` and of the preimage differ by the dummy points, so a
`HypergraphIso` is not available): the preimage is linear, and two of its
hyperedges meet iff the corresponding vertices are joined by an edge of
`Γ`. No nontriviality hypothesis is needed with the dummy-point
construction (isolated vertices and the one-edge case included). -/
@[bretto "B2.1-prop" (page := 24) (status := proved) (fidelity := convention) (note := "dummy point per star keeps family simple (isolated/one-edge cases); adjacency-level statement")]
theorem graphLinePreimage_isLinear [DecidableEq ι] (Γ : MultiHypergraph V ι) (hΓ : Γ.IsGraph) :
    (graphLinePreimage Γ).IsLinear ∧
      ∀ a b : ↥Γ.verts, a ≠ b →
        (((graphLinePreimage Γ).edge a ∩ (graphLinePreimage Γ).edge b).Nonempty ↔
          ∃ i, Γ.edge i = {a.val, b.val}) := by
  classical
  have hsimple : ∀ i j : ι, Γ.edge i ⊆ Γ.edge j → i = j := hΓ.2.2.2
  have hcard2 : ∀ i, (Γ.edge i).card = 2 := fun i => IsGraph.card_eq_two hΓ i
  have hpair_eq : ∀ {i : ι} {a b : ↥Γ.verts}, a ≠ b → a.val ∈ Γ.edge i →
      b.val ∈ Γ.edge i → Γ.edge i = {a.val, b.val} := by
    intro i a b hab ha hb
    have hsub : ({a.val, b.val} : Finset V) ⊆ Γ.edge i := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ha
      · rw [Finset.mem_singleton] at hz
        subst hz
        exact hb
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard2 i, Finset.card_pair (fun h => hab (Subtype.ext h))])).symm
  have hstarcard : ∀ {a b : ↥Γ.verts}, a ≠ b →
      ((Γ.star a.val) ∩ (Γ.star b.val)).card ≤ 1 := by
    intro a b hab
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hia : a.val ∈ Γ.edge i := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
    have hib : b.val ∈ Γ.edge i := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
    have hja : a.val ∈ Γ.edge j := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
    have hjb : b.val ∈ Γ.edge j := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
    have heqi := hpair_eq hab hia hib
    have heqj := hpair_eq hab hja hjb
    exact hsimple i j (by rw [heqi, heqj])
  have hedge : ∀ x : ↥Γ.verts, ∀ z,
      z ∈ (graphLinePreimage Γ).edge x ↔ z = Sum.inr x ∨
        ∃ i ∈ Γ.star x.val, Sum.inl i = z := by
    intro x z
    simp only [graphLinePreimage, Finset.mem_insert, Finset.mem_image]
  have hadjprop : ∀ a b : ↥Γ.verts, a ≠ b →
      (((graphLinePreimage Γ).edge a ∩ (graphLinePreimage Γ).edge b).Nonempty ↔
        ∃ i, Γ.edge i = {a.val, b.val}) := by
    intro a b hab
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨hza, hzb⟩ := Finset.mem_inter.mp hz
      rcases (hedge a z).mp hza with rfl | ⟨i, hi, rfl⟩
      · rcases (hedge b (Sum.inr a)).mp hzb with h2 | ⟨j, -, hj2⟩
        · exact absurd (Sum.inr.inj h2) hab
        · simp at hj2
      · rcases (hedge b (Sum.inl i)).mp hzb with h2 | ⟨j, hj, hj2⟩
        · simp at h2
        · have hij : i = j := (Sum.inl.inj hj2).symm
          subst hij
          exact ⟨i, hpair_eq hab (Finset.mem_filter.mp hi).2
            (Finset.mem_filter.mp hj).2⟩
    · rintro ⟨i, hi⟩
      have hai : a.val ∈ Γ.edge i :=
        hi.symm ▸ Finset.mem_insert_self a.val {b.val}
      have hbi : b.val ∈ Γ.edge i :=
        hi.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b.val)
      exact ⟨Sum.inl i, Finset.mem_inter.mpr
        ⟨(hedge a _).mpr (Or.inr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, hai⟩, rfl⟩),
        (hedge b _).mpr (Or.inr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, hbi⟩, rfl⟩)⟩⟩
  refine ⟨⟨?_, ?_⟩, hadjprop⟩
  · intro a b hab
    have hmem : Sum.inr a ∈ (graphLinePreimage Γ).edge b :=
      hab (Finset.mem_insert_self _ _)
    rcases (hedge b (Sum.inr a)).mp hmem with h | ⟨i, -, hi⟩
    · exact Sum.inr.inj h
    · simp at hi
  · intro a b hab
    have hsub : (graphLinePreimage Γ).edge a ∩ (graphLinePreimage Γ).edge b ⊆
        (Γ.star a.val ∩ Γ.star b.val).image Sum.inl := by
      intro z hz
      obtain ⟨hza, hzb⟩ := Finset.mem_inter.mp hz
      rcases (hedge a z).mp hza with rfl | ⟨i, hi, rfl⟩
      · rcases (hedge b (Sum.inr a)).mp hzb with h2 | ⟨j, -, hj2⟩
        · exact absurd (Sum.inr.inj h2) hab
        · simp at hj2
      · rcases (hedge b (Sum.inl i)).mp hzb with h2 | ⟨j, hj, hj2⟩
        · simp at h2
        · have hij : j = i := Sum.inl.inj hj2
          subst hij
          exact Finset.mem_image.mpr ⟨j, Finset.mem_inter.mpr ⟨hi, hj⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans (by
      rw [Finset.card_image_of_injective _ Sum.inl_injective]
      exact hstarcard hab)
/-- Two intersecting hyperedges have an edge in the line graph. -/
theorem exists_lineGraph_edge {H : MultiHypergraph V ι} [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) (hinter : (H.edge a ∩ H.edge b).Nonempty) :
    ∃ p : ↥(Finset.univ.powerset.filter fun p : Finset ι =>
      p.card = 2 ∧ ∃ i j, i ≠ j ∧ p = {i, j} ∧ (H.edge i ∩ H.edge j).Nonempty),
      a ∈ H.lineGraph.edge p ∧ b ∈ H.lineGraph.edge p := by
  obtain ⟨x, hx⟩ := hinter
  refine ⟨⟨{a, b}, ?_⟩, Finset.mem_insert_self a {b},
    Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
    Finset.card_pair hab, a, b, hab, rfl, ⟨x, hx⟩⟩

/-- Distinct vertices of a line-graph edge lie in intersecting hyperedges. -/
theorem lineGraph_edge_inter {H : MultiHypergraph V ι} [DecidableEq ι]
    {p : ↥(Finset.univ.powerset.filter fun p : Finset ι =>
      p.card = 2 ∧ ∃ i j, i ≠ j ∧ p = {i, j} ∧ (H.edge i ∩ H.edge j).Nonempty)}
    {a b : ι} (ha : a ∈ H.lineGraph.edge p) (hb : b ∈ H.lineGraph.edge p)
    (hab : a ≠ b) : (H.edge a ∩ H.edge b).Nonempty := by
  obtain ⟨i, j, -, hp, hinter⟩ := (Finset.mem_filter.mp p.property).2.2
  have ha' : a ∈ p.val := ha
  have hb' : b ∈ p.val := hb
  rw [hp] at ha' hb'
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact absurd rfl hab
  · exact hinter
  · rw [Finset.inter_comm]
    exact hinter
  · exact absurd rfl hab

/-- A walk in `H` between vertices of two hyperedges induces a walk in the
line graph between those hyperedges. -/
theorem WalkIn.toLineGraph {H : MultiHypergraph V ι} [DecidableEq ι]
    {n : ℕ} {x y : V} (h : H.WalkIn n x y) {j : ι} (hy : y ∈ H.edge j) :
    ∀ {i : ι}, x ∈ H.edge i → ∃ m, (H.lineGraph).WalkIn m i j := by
  revert hy
  induction h with
  | zero =>
      intro hy i hx
      by_cases hij : i = j
      · subst hij
        exact ⟨0, WalkIn.zero _⟩
      · obtain ⟨p, hpi, hpj⟩ := exists_lineGraph_edge hij
          ⟨_, Finset.mem_inter.mpr ⟨hx, hy⟩⟩
        exact ⟨1, WalkIn.succ ⟨p, hpi, hpj⟩ (WalkIn.zero _)⟩
  | succ hstep hrest ih =>
      intro hy i hx
      obtain ⟨k, hxk, hwk⟩ := hstep
      obtain ⟨m, hm⟩ := ih hy hwk
      by_cases hik : i = k
      · subst hik
        exact ⟨m, hm⟩
      · obtain ⟨p, hpi, hpk⟩ := exists_lineGraph_edge hik
          ⟨_, Finset.mem_inter.mpr ⟨hx, hxk⟩⟩
        exact ⟨m + 1, WalkIn.succ ⟨p, hpi, hpk⟩ hm⟩

/-- A walk in the line graph between two hyperedges induces a walk in `H`
between their vertices. -/
theorem WalkIn.ofLineGraph {H : MultiHypergraph V ι} [DecidableEq ι]
    {n : ℕ} {i j : ι} (h : (H.lineGraph).WalkIn n i j) {y : V}
    (hy : y ∈ H.edge j) : ∀ {x : V}, x ∈ H.edge i → ∃ m, H.WalkIn m x y := by
  revert hy
  induction h with
  | zero =>
      intro hy x hx
      exact ⟨1, WalkIn.succ ⟨_, hx, hy⟩ (WalkIn.zero _)⟩
  | succ hstep hrest ih =>
      rename_i a b c k
      intro hy x hx
      obtain ⟨p, hp1, hp2⟩ := hstep
      by_cases hEq : a = b
      · subst hEq
        exact ih hy hx
      · obtain ⟨w, hw⟩ := lineGraph_edge_inter hp1 hp2 hEq
        obtain ⟨hwa, hwb⟩ := Finset.mem_inter.mp hw
        obtain ⟨m, hm⟩ := ih hy hwb
        exact ⟨1 + m, (WalkIn.succ ⟨a, hx, hwa⟩ (WalkIn.zero w)).append hm⟩

/-- Lemma 2.1 (§2.1.2, p. 24): `H` is connected iff its line graph is, for
hypergraphs with no empty hyperedge and no isolated vertex (both needed;
see `docs/GAPS.md` §13). -/
@[bretto "B2.1-lemma" (page := 24) (status := proved) (fidelity := strengthenedHyp) (note := "no-empty-edge and no-isolated hypotheses made explicit")]
theorem isConnected_lineGraph_iff (H : MultiHypergraph V ι) [DecidableEq ι]
    (hne : ∀ i, (H.edge i).Nonempty) (hiso : H.IsWithoutIsolatedVertex) :
    (H.lineGraph).IsConnected ↔ H.IsConnected := by
  constructor
  · intro hL x hx y hy
    have hx' : x ∈ H.edgeUnion := by
      rw [hiso]
      exact hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx'
    have hy' : y ∈ H.edgeUnion := by
      rw [hiso]
      exact hy
    obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hy'
    obtain ⟨n, hn⟩ := hL i (Finset.mem_univ i) j (Finset.mem_univ j)
    exact WalkIn.ofLineGraph hn hyj hxi
  · intro hH i _ j _
    obtain ⟨x, hx⟩ := hne i
    obtain ⟨y, hy⟩ := hne j
    obtain ⟨n, hn⟩ := hH x (H.edge_subset_verts i hx) y (H.edge_subset_verts j hy)
    exact WalkIn.toLineGraph hn hy hx

end FinsetViews

end MultiHypergraph

end Bretto
