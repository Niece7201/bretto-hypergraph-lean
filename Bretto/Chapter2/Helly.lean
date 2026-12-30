import Bretto.Chapter2.Graphs

set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Chapter 2: intersecting families, Helly, subtree and conformal
hypergraphs (§§2.2–2.4)

Split out of the former `Bretto/Defs.lean`. Declaration names are unchanged.
-/

namespace Bretto

universe u v w

namespace MultiHypergraph

variable {V : Type u} {ι : Type v} [Fintype ι]

section FinsetViews

variable [DecidableEq V]

/-! ### §2.2 Intersecting families, Helly property -/

/-- An intersecting family (§2.2.1, p. 29): every pair of hyperedges meets. -/
def IsIntersectingFamily (H : MultiHypergraph V ι) (J : Finset ι) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, (H.edge i ∩ H.edge j).Nonempty

/-- The common intersection of a family, inside the vertex finset. -/
def commonIntersection (H : MultiHypergraph V ι) (J : Finset ι) : Finset V :=
  H.verts.filter fun x => ∀ j : ↥J, x ∈ H.edge j.val

/-- The Helly property (§2.2.2, p. 30): every intersecting family has a
nonempty common intersection. -/
def IsHelly (H : MultiHypergraph V ι) : Prop :=
  ∀ J : Finset ι, H.IsIntersectingFamily J → (H.commonIntersection J).Nonempty

/-- The strong Helly property (§2.2.2, p. 30): every induced subhypergraph
(on a nonempty vertex finset) has the Helly property. -/
def HasStrongHellyProperty (H : MultiHypergraph V ι) : Prop :=
  ∀ (V' : Finset V) (hV' : V' ⊆ H.verts) (_hV'ne : V'.Nonempty),
    (H.induced V' hV').IsHelly

/-- `Δ₀(H)` (§2.2.1, p. 30): the maximum size of an intersecting family,
as a supremum over the finite filter of intersecting families. -/
noncomputable def intersectingNumber (H : MultiHypergraph V ι) : ℕ :=
  (@Finset.filter (Finset ι) (fun J => H.IsIntersectingFamily J)
    (fun _J => Classical.propDecidable _) Finset.univ).sup Finset.card

/-- The maximum star cardinality (Bretto's `Δ(H)` in §2.2.1, p. 30; compare
`maxDegree`, which uses the loop-exception degree). -/
def maxStarCard (H : MultiHypergraph V ι) : ℕ :=
  H.verts.sup fun x => (H.star x).card

/-- The rank of the dual is the maximum star cardinality (`Δ(H) = r(H*)` in
star-cardinality form, p. 7), unconditionally (zero when `H.verts = ∅`). -/
@[bretto "B1.2-degree-dual" (page := 7) (status := proved) (fidelity := corrected)
  (note := "ERRATA E4; star-cardinality form maxStarCard = rank dual unconditionally; loop-free maxDegree form below")]
theorem maxStarCard_eq_dual_rank_getD (H : MultiHypergraph V ι) :
    H.maxStarCard = (H.dual).rank.getD 0 := by
  classical
  by_cases hv : H.verts.Nonempty
  · have hsome : (H.dual).rank = some H.maxStarCard := by
      have hne : (H.dual).edgeCardinalities.Nonempty := by
        obtain ⟨x, hx⟩ := hv
        refine ⟨(H.star x).card, Finset.mem_image.mpr ?_⟩
        refine ⟨⟨x, hx⟩, Finset.mem_univ _, ?_⟩
        rfl
      unfold rank maxStarCard
      rw [dite_eq_left hne]
      congr 1
      apply le_antisymm
      · apply Finset.max'_le
        intro c hc
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hc
        exact Finset.le_sup (f := fun y : V => (H.star y).card) x.2
      · apply Finset.sup_le
        intro x hx
        have hmem : (H.star x).card ∈ (H.dual).edgeCardinalities :=
          Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
        exact Finset.le_max' _ _ hmem
    rw [hsome]
    rfl
  · have hnone : (H.dual).rank = none := by
      unfold rank
      rw [dite_eq_right]
      intro hne
      obtain ⟨c, hc⟩ := hne
      obtain ⟨x, -, -⟩ := Finset.mem_image.mp hc
      exact hv ⟨x.val, x.property⟩
    have hempty : H.verts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hv
    rw [hnone, maxStarCard]
    simp [hempty]

/-- With nonempty vertices, the dual rank is `some maxStarCard`. -/
theorem dual_rank_eq_some_maxStarCard (H : MultiHypergraph V ι)
    (hv : H.verts.Nonempty) :
    (H.dual).rank = some H.maxStarCard := by
  classical
  have hne : (H.dual).edgeCardinalities.Nonempty := by
    obtain ⟨x, hx⟩ := hv
    refine ⟨(H.star x).card, Finset.mem_image.mpr ?_⟩
    refine ⟨⟨x, hx⟩, Finset.mem_univ _, ?_⟩
    rfl
  unfold rank maxStarCard
  rw [dite_eq_left hne]
  congr 1
  apply le_antisymm
  · apply Finset.max'_le
    intro c hc
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.le_sup (f := fun y : V => (H.star y).card) x.2
  · apply Finset.sup_le
    intro x hx
    have hmem : (H.star x).card ∈ (H.dual).edgeCardinalities :=
      Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
    exact Finset.le_max' _ _ hmem

/-- Without loops, the §1.1 degree `degree x` coincides with the star
cardinality `|star x|`, so `maxDegree = maxStarCard`. -/
theorem maxDegree_eq_maxStarCard_of_forall_not_isLoop {H : MultiHypergraph V ι}
    (hloop : ∀ i, ¬ H.IsLoop i) : H.maxDegree = H.maxStarCard := by
  unfold maxDegree maxStarCard
  apply Finset.sup_congr rfl
  intro x _
  show (H.star x).card + (H.loopIndices x).card = (H.star x).card
  have hli : H.loopIndices x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hloop i (by
      unfold IsLoop
      rw [(Finset.mem_filter.mp hi).2]
      simp)
  rw [hli, Finset.card_empty, add_zero]

/-- E4 corrected (§1.2, p. 7): for a loop-free hypergraph,
`Δ(H) = r(H*)` (with the empty vertex convention `getD 0`). -/
theorem maxDegree_eq_dual_rank_getD_of_forall_not_isLoop {H : MultiHypergraph V ι}
    (hloop : ∀ i, ¬ H.IsLoop i) :
    H.maxDegree = (H.dual).rank.getD 0 := by
  rw [maxDegree_eq_maxStarCard_of_forall_not_isLoop hloop,
    maxStarCard_eq_dual_rank_getD]

/-- E4 corrected, `Option` form: with nonempty vertices and no loops,
`(H*).rank = some Δ(H)`. -/
theorem dual_rank_eq_some_maxDegree_of_forall_not_isLoop {H : MultiHypergraph V ι}
    (hv : H.verts.Nonempty) (hloop : ∀ i, ¬ H.IsLoop i) :
    (H.dual).rank = some H.maxDegree := by
  rw [maxDegree_eq_maxStarCard_of_forall_not_isLoop hloop]
  exact dual_rank_eq_some_maxStarCard H hv

/-- A star is an intersecting family (§2.2.1, p. 30). -/
theorem star_isIntersectingFamily (H : MultiHypergraph V ι) (x : V) :
    H.IsIntersectingFamily (H.star x) := by
  intro i hi j hj
  exact ⟨x, Finset.mem_inter.mpr
    ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩⟩

/-- `Δ₀(H) ≥ Δ(H)` (§2.2.1, p. 30). -/
theorem maxStarCard_le_intersectingNumber (H : MultiHypergraph V ι) :
    H.maxStarCard ≤ H.intersectingNumber := by
  classical
  unfold maxStarCard intersectingNumber
  apply Finset.sup_le
  intro x _
  exact Finset.le_sup (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, H.star_isIntersectingFamily x⟩)

/-! ### §2.3 Subtree hypergraphs -/

/-- A subtree hypergraph (§2.3, p. 33): there is a tree on the vertex finset
(simple graph on `↥H.verts`) in which every hyperedge induces a connected
subgraph (an induced subtree, acyclicity inherited from the tree). -/
def IsSubtreeHypergraph (H : MultiHypergraph V ι) : Prop :=
  ∃ Γ : SimpleGraph ↥H.verts, Γ.IsTree ∧
    ∀ i, (H.edge i).Nonempty ∧ ∀ u v : ↥H.verts,
      u.val ∈ H.edge i → v.val ∈ H.edge i →
        ∃ p : Γ.Walk u v, ∀ w ∈ p.support, w.val ∈ H.edge i

/-- A dual subtree hypergraph (§2.3, p. 35): its dual is a subtree hypergraph. -/
def IsDualSubtreeHypergraph (H : MultiHypergraph V ι) : Prop :=
  H.dual.IsSubtreeHypergraph

/-! ### §2.4 Conformal hypergraphs -/

/-- A clique in the 2-section `[H]₂` (§2.4, p. 35). -/
def IsTwoSectionClique (H : MultiHypergraph V ι) (C : Finset V) : Prop :=
  C ⊆ H.verts ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
    ∃ i, x ∈ H.edge i ∧ y ∈ H.edge i

/-- A maximal (for inclusion) clique of the 2-section. -/
def IsMaximalTwoSectionClique (H : MultiHypergraph V ι) (C : Finset V) : Prop :=
  H.IsTwoSectionClique C ∧
    ∀ C', H.IsTwoSectionClique C' → C ⊆ C' → C' ⊆ C

/-- A conformal hypergraph (§2.4, p. 35): every maximal clique of the
2-section is a hyperedge. -/
def IsConformal (H : MultiHypergraph V ι) : Prop :=
  ∀ C, H.IsMaximalTwoSectionClique C → ∃ i, H.edge i = C

/-- A hyperedge value (as a vertex subset) that is inclusion-maximal among the
edge values of `H`. Used for the maximal-hyperedge ↔ maximal-clique form of
Proposition 2.7(ii). -/
def IsMaximalHyperedge (H : MultiHypergraph V ι) (s : Finset V) : Prop :=
  (∃ i, H.edge i = s) ∧ ∀ j, s ⊆ H.edge j → H.edge j ⊆ s

/-! ### Tree paths and medians (infrastructure for §§2.3, 2.6 and 3.2.6) -/

/-- The unique path between two vertices of a tree, chosen from Mathlib's
`SimpleGraph.IsTree.existsUnique_path`. -/
noncomputable def treePath {α : Type u} (Γ : SimpleGraph α) (hΓ : Γ.IsTree)
    (a b : α) : Γ.Walk a b :=
  (hΓ.existsUnique_path a b).exists.choose

theorem treePath_isPath {α : Type u} {Γ : SimpleGraph α} {hΓ : Γ.IsTree}
    {a b : α} : (treePath Γ hΓ a b).IsPath :=
  (hΓ.existsUnique_path a b).exists.choose_spec

theorem eq_treePath {α : Type u} {Γ : SimpleGraph α} {hΓ : Γ.IsTree} {a b : α}
    {p : Γ.Walk a b} (hp : p.IsPath) : p = treePath Γ hΓ a b :=
  (hΓ.existsUnique_path a b).unique hp treePath_isPath

/-- A vertex cannot lie in the tail of the support of a path starting there
(support is nodup and starts at that vertex). -/
theorem ne_of_mem_support_tail_of_isPath {α : Type u} {Γ : SimpleGraph α}
    {a b v : α} {p : Γ.Walk a b} (hp : p.IsPath)
    (hv : v ∈ p.support.tail) : v ≠ a := by
  intro hEq
  subst hEq
  have hnodup : p.support.Nodup := hp.support_nodup
  rw [← SimpleGraph.Walk.cons_tail_support] at hnodup
  exact (List.nodup_cons.mp hnodup).1 hv

/-- The median of three vertices in a tree: a point lying on all three
pairwise unique paths. Construction: on the `a`–`b` path, take the point
`m` minimising the distance (path length from `c`); minimality implies the
`a`–`m` initial segment and a shortest `m`–`c` path meet only at `m`, so
their concatenation is the unique `a`–`c` path, and dually for `b`–`c`. -/
theorem exists_mem_treePath_pairwise {α : Type u} {Γ : SimpleGraph α}
    (hΓ : Γ.IsTree) (a b c : α) :
    ∃ m, m ∈ (treePath Γ hΓ a b).support ∧
      m ∈ (treePath Γ hΓ a c).support ∧ m ∈ (treePath Γ hΓ b c).support := by
  classical
  set P := treePath Γ hΓ a b with hPdef
  have hP : P.IsPath := treePath_isPath
  have hsuppne : P.support.toFinset.Nonempty :=
    ⟨a, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support P)⟩
  obtain ⟨m, hmP0, hmin⟩ := Finset.exists_min_image P.support.toFinset
    (fun x => (treePath Γ hΓ c x).length) hsuppne
  have hmP : m ∈ P.support := List.mem_toFinset.mp hmP0
  -- Minimality: no other point of `P` lies on the `c`–`m` path.
  have hcontra : ∀ v : α, v ∈ P.support →
      v ∈ (treePath Γ hΓ c m).support → v ≠ m → False := by
    intro v hvP hvQ hvm
    have hlt : (treePath Γ hΓ c v).length < (treePath Γ hΓ c m).length := by
      have hpath : ((treePath Γ hΓ c m).takeUntil v hvQ).IsPath :=
        treePath_isPath.takeUntil hvQ
      have heq : (treePath Γ hΓ c m).takeUntil v hvQ = treePath Γ hΓ c v :=
        eq_treePath hpath
      rw [← heq]
      exact SimpleGraph.Walk.length_takeUntil_lt_length hvQ hvm
    have hle := hmin v (List.mem_toFinset.mpr hvP)
    omega
  have hmemQ : ∀ {v : α}, v ∈ (treePath Γ hΓ m c).support →
      v ∈ (treePath Γ hΓ c m).support := by
    intro v hv
    have heq : (treePath Γ hΓ c m).reverse = treePath Γ hΓ m c :=
      eq_treePath treePath_isPath.reverse
    rw [← heq] at hv
    simpa [SimpleGraph.Walk.support_reverse] using hv
  refine ⟨m, hmP, ?_, ?_⟩
  · -- `m` lies on the `a`–`c` path.
    set W := (P.takeUntil m hmP).append (treePath Γ hΓ m c) with hWdef
    have hWpath : W.IsPath := by
      rw [hWdef, SimpleGraph.Walk.isPath_append]
      refine ⟨hP.takeUntil hmP, treePath_isPath.tail, ?_⟩
      rw [List.disjoint_left]
      intro v hv1 hv2
      have hvP : v ∈ P.support :=
        SimpleGraph.Walk.support_takeUntil_subset_support P hmP hv1
      have hvm : v ≠ m :=
        ne_of_mem_support_tail_of_isPath treePath_isPath hv2
      exact hcontra v hvP (hmemQ (List.mem_of_mem_tail hv2)) hvm
    have hWeq : W = treePath Γ hΓ a c := eq_treePath hWpath
    rw [← hWeq, hWdef, SimpleGraph.Walk.support_append]
    exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
  · -- `m` lies on the `b`–`c` path.
    set W2 := (treePath Γ hΓ c m).append (P.dropUntil m hmP) with hW2def
    have hW2path : W2.IsPath := by
      rw [hW2def, SimpleGraph.Walk.isPath_append]
      refine ⟨treePath_isPath, (hP.dropUntil hmP).tail, ?_⟩
      rw [List.disjoint_left]
      intro v hv1 hv2
      have hvP : v ∈ P.support :=
        SimpleGraph.Walk.support_dropUntil_subset_support P hmP
          (List.mem_of_mem_tail hv2)
      have hvm : v ≠ m :=
        ne_of_mem_support_tail_of_isPath (hP.dropUntil hmP) hv2
      exact hcontra v hvP hv1 hvm
    have hW2eq : W2 = treePath Γ hΓ c b := eq_treePath hW2path
    have hmemcb : m ∈ (treePath Γ hΓ c b).support := by
      rw [← hW2eq, hW2def, SimpleGraph.Walk.support_append]
      exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
    have heqbc : (treePath Γ hΓ c b).reverse = treePath Γ hΓ b c :=
      eq_treePath treePath_isPath.reverse
    rw [← heqbc]
    simpa [SimpleGraph.Walk.support_reverse] using hmemcb

/-- Lift a walk in `Γ` whose support lies in the range of an injective map
`φ` to a walk in the comap graph `Γ.comap φ`. -/
theorem exists_walk_comap_of_support_subset {α β : Type u} {Γ : SimpleGraph β}
    {φ : α → β} (hφ : Function.Injective φ) {x y : β} (p : Γ.Walk x y)
    (h : ∀ w ∈ p.support, ∃ a, φ a = w) {a b : α} (ha : φ a = x) (hb : φ b = y) :
    ∃ q : (Γ.comap φ).Walk a b, ∀ w ∈ q.support, φ w ∈ p.support := by
  revert a b ha hb h
  induction p with
  | nil =>
      intro _ a b ha hb
      have hab : a = b := hφ (ha.trans hb.symm)
      subst hab
      refine ⟨SimpleGraph.Walk.nil, ?_⟩
      intro w hw
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw ⊢
      rw [hw, ha]
  | cons hadj p ih =>
      intro h a b ha hb
      have hzmem : (SimpleGraph.Walk.cons hadj p).snd ∈
          (SimpleGraph.Walk.cons hadj p).support := by
        rw [SimpleGraph.Walk.support_cons]
        refine List.mem_cons_of_mem _ ?_
        rw [SimpleGraph.Walk.snd_cons]
        exact SimpleGraph.Walk.start_mem_support p
      obtain ⟨a2, ha2⟩ := h _ hzmem
      rw [SimpleGraph.Walk.snd_cons] at ha2
      obtain ⟨q, hq⟩ := ih (fun w hw => h w (by
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ hw)) ha2 hb
      refine ⟨SimpleGraph.Walk.cons (by
        rw [SimpleGraph.comap_adj, ha, ha2]
        exact hadj) q, ?_⟩
      intro w hw
      rw [SimpleGraph.Walk.support_cons] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [ha]
        simp [SimpleGraph.Walk.support_cons]
      · have := hq w hw
        simp [SimpleGraph.Walk.support_cons, this]

/-- A leaf of a tree (a vertex whose only neighbour is `n`) lies on no path
between two other vertices. -/
theorem notMem_treePath_support_of_leaf {α : Type u} {Γ : SimpleGraph α}
    (hΓ : Γ.IsTree) {ℓ n a b : α}
    (hleaf : ∀ w, Γ.Adj ℓ w → w = n) (ha : a ≠ ℓ) (hb : b ≠ ℓ) :
    ℓ ∉ (treePath Γ hΓ a b).support := by
  classical
  intro hℓ
  set P := treePath Γ hΓ a b with hPdef
  have hP : P.IsPath := treePath_isPath
  set P1 := P.takeUntil ℓ hℓ with hP1def
  set P2 := P.dropUntil ℓ hℓ with hP2def
  have hP1nil : ¬ P1.Nil := SimpleGraph.Walk.not_nil_of_ne ha
  have hP2nil : ¬ P2.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hb)
  have hpen : P1.penultimate = n :=
    hleaf _ (P1.adj_penultimate hP1nil).symm
  have hsnd : P2.snd = n := hleaf _ (P2.adj_snd hP2nil)
  have hn1 : n ∈ P1.support := by
    rw [← hpen]
    exact List.mem_of_mem_dropLast (SimpleGraph.Walk.penultimate_mem_dropLast_support hP1nil)
  have hn2 : n ∈ P2.support.tail := by
    rw [← hsnd]
    exact SimpleGraph.Walk.snd_mem_tail_support hP2nil
  have happend : P1.support ++ P2.support.tail = P.support := by
    rw [← SimpleGraph.Walk.support_append, SimpleGraph.Walk.take_spec]
  have hnodup : P.support.Nodup := hP.support_nodup
  rw [← happend, List.nodup_append] at hnodup
  exact hnodup.2.2 n hn1 n hn2 rfl

/-- In a subtree hypergraph, the unique host-tree path between two points of
a hyperedge stays inside the hyperedge. -/
theorem mem_edge_of_mem_treePath_of_isSubtree {α : Type u} [DecidableEq α]
    {H : MultiHypergraph α ι}
    {Γ : SimpleGraph ↥H.verts} (hΓ : Γ.IsTree)
    (hconn : ∀ i, (H.edge i).Nonempty ∧ ∀ u v : ↥H.verts,
      u.val ∈ H.edge i → v.val ∈ H.edge i →
        ∃ p : Γ.Walk u v, ∀ w ∈ p.support, w.val ∈ H.edge i)
    (i : ι) (u v : ↥H.verts) (hu : u.val ∈ H.edge i) (hv : v.val ∈ H.edge i)
    {w : ↥H.verts} (hw : w ∈ (treePath Γ hΓ u v).support) :
    w.val ∈ H.edge i := by
  obtain ⟨W, hW⟩ := (hconn i).2 u v hu hv
  have hpathW : (W.toPath : Γ.Walk u v).IsPath := W.toPath.isPath
  have heq : (W.toPath : Γ.Walk u v) = treePath Γ hΓ u v := eq_treePath hpathW
  have hmemW : w ∈ W.support := by
    have hsub := SimpleGraph.Walk.support_toPath_subset_support W
    rw [heq] at hsub
    exact hsub hw
  exact hW w hmemW

/-- Proposition 2.4 (§2.3, p. 34): a subtree hypergraph has the Helly
property. Proof by induction on the family size, reducing to the tree
median of the three points common to the family with one member deleted
(the book's argument via Corollary 2.1, packaged directly). The
nonempty-vertex hypothesis is load-bearing for the empty family. -/
@[bretto "B2.4-prop" (page := 34) (status := proved) (fidelity := faithful)]
theorem IsSubtreeHypergraph.isHelly {H : MultiHypergraph V ι} [DecidableEq ι]
    (hH : H.IsSubtreeHypergraph) (hv : H.verts.Nonempty) : H.IsHelly := by
  classical
  obtain ⟨Γ, hΓ, hconn⟩ := hH
  -- Connectedness in unique-path form.
  have hpathmem : ∀ (i : ι) (u v : ↥H.verts), u.val ∈ H.edge i →
      v.val ∈ H.edge i →
      ∀ w ∈ (treePath Γ hΓ u v).support, w.val ∈ H.edge i := by
    intro i u v hu hv w hw
    obtain ⟨W, hW⟩ := (hconn i).2 u v hu hv
    have hpathW : (W.toPath : Γ.Walk u v).IsPath := W.toPath.isPath
    have heq : (W.toPath : Γ.Walk u v) = treePath Γ hΓ u v := eq_treePath hpathW
    have hmemW : w ∈ W.support := by
      have hsub := SimpleGraph.Walk.support_toPath_subset_support W
      rw [heq] at hsub
      exact hsub hw
    exact hW w hmemW
  have key : ∀ (k : ℕ) (J : Finset ι), J.card = k → H.IsIntersectingFamily J →
      (H.commonIntersection J).Nonempty := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro J hkJ hJ
      by_cases hk2 : k ≤ 2
      · interval_cases k
        · have hJ0 : J = ∅ := Finset.card_eq_zero.mp hkJ
          obtain ⟨v, hv_mem⟩ := hv
          refine ⟨v, Finset.mem_filter.mpr ⟨hv_mem, ?_⟩⟩
          intro j
          rw [hJ0] at j
          exact absurd j.property (Finset.notMem_empty _)
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hkJ
          obtain ⟨x, hx⟩ := hJ i (Finset.mem_singleton_self i)
            i (Finset.mem_singleton_self i)
          have hxi : x ∈ H.edge i := (Finset.mem_inter.mp hx).1
          refine ⟨x, Finset.mem_filter.mpr ⟨H.edge_subset_verts i hxi, ?_⟩⟩
          intro j
          exact (Finset.mem_singleton.mp j.property).symm ▸ hxi
        · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hkJ
          obtain ⟨x, hx⟩ := hJ i (Finset.mem_insert_self i {j})
            j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
          obtain ⟨hxi, hxj⟩ := Finset.mem_inter.mp hx
          refine ⟨x, Finset.mem_filter.mpr ⟨H.edge_subset_verts i hxi, ?_⟩⟩
          intro t
          rcases Finset.mem_insert.mp t.property with h | h
          · exact h.symm ▸ hxi
          · exact (Finset.mem_singleton.mp h).symm ▸ hxj
      · push Not at hk2
        have hcard3 : 3 ≤ Fintype.card ↥J := by
          rw [Fintype.card_coe, hkJ]
          omega
        obtain ⟨A⟩ : Nonempty ↥J := Fintype.card_pos_iff.mp (by omega)
        have hexB : ∃ B : ↥J, B ≠ A := by
          by_contra hc
          push Not at hc
          have hle := Fintype.card_le_one_iff.mpr (fun a b => (hc a).trans (hc b).symm)
          omega
        obtain ⟨B, hBA⟩ := hexB
        have hexC : ∃ C : ↥J, C ≠ A ∧ C ≠ B := by
          by_contra hc
          push Not at hc
          have hsub : (Finset.univ : Finset ↥J) ⊆ {A, B} := by
            intro x _
            by_cases hxA : x = A
            · rw [hxA]
              exact Finset.mem_insert_self _ _
            · rw [hc x hxA]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_univ] at hle
          have h2 : ({A, B} : Finset ↥J).card ≤ 2 := by
            have h := Finset.card_insert_le A ({B} : Finset ↥J)
            simpa using h
          omega
        obtain ⟨C, hCA, hCB⟩ := hexC
        have hAB : A ≠ B := Ne.symm hBA
        have hAC : A ≠ C := Ne.symm hCA
        have hBC : B ≠ C := Ne.symm hCB
        have hxf : ∀ t : ↥J, ∃ x, x ∈ H.commonIntersection (J.erase t.val) := by
          intro t
          refine ih _ ?_ _ rfl ?_
          · rw [Finset.card_erase_of_mem t.property, hkJ]
            omega
          · intro i hi j hj
            exact hJ i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
        choose xf hxf using hxf
        have hmem : ∀ (t s : ↥J), t ≠ s → xf t ∈ H.edge s.val := by
          intro t s hts
          have h := (Finset.mem_filter.mp (hxf t)).2
            ⟨s.val, Finset.mem_erase.mpr
              ⟨fun h => hts (Subtype.ext h.symm), s.property⟩⟩
          exact h
        by_cases hA : xf A ∈ H.edge A.val
        · refine ⟨xf A, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (hxf A)).1, ?_⟩⟩
          intro s
          by_cases hs : s = A
          · subst hs
            exact hA
          · exact hmem A s (Ne.symm hs)
        by_cases hB : xf B ∈ H.edge B.val
        · refine ⟨xf B, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (hxf B)).1, ?_⟩⟩
          intro s
          by_cases hs : s = B
          · subst hs
            exact hB
          · exact hmem B s (Ne.symm hs)
        by_cases hC : xf C ∈ H.edge C.val
        · refine ⟨xf C, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (hxf C)).1, ?_⟩⟩
          intro s
          by_cases hs : s = C
          · subst hs
            exact hC
          · exact hmem C s (Ne.symm hs)
        have hneAB : xf A ≠ xf B := by
          intro h
          apply hA
          rw [h]
          exact hmem B A (Ne.symm hAB)
        have hneAC : xf A ≠ xf C := by
          intro h
          apply hA
          rw [h]
          exact hmem C A (Ne.symm hAC)
        have hneBC : xf B ≠ xf C := by
          intro h
          apply hB
          rw [h]
          exact hmem C B (Ne.symm hBC)
        have hvA : xf A ∈ H.verts := (Finset.mem_filter.mp (hxf A)).1
        have hvB : xf B ∈ H.verts := (Finset.mem_filter.mp (hxf B)).1
        have hvC : xf C ∈ H.verts := (Finset.mem_filter.mp (hxf C)).1
        obtain ⟨m, hmAB, hmAC, hmBC⟩ := exists_mem_treePath_pairwise hΓ
          ⟨xf A, hvA⟩ ⟨xf B, hvB⟩ ⟨xf C, hvC⟩
        have hmverts : m.val ∈ H.verts := m.property
        refine ⟨m.val, Finset.mem_filter.mpr ⟨hmverts, ?_⟩⟩
        intro s
        have hmed : ∀ (i : ι) (u v : ↥H.verts),
            u.val ∈ H.edge i → v.val ∈ H.edge i →
            m ∈ (treePath Γ hΓ u v).support → m.val ∈ H.edge i := by
          intro i u v hu hv hm
          exact hpathmem i u v hu hv m hm
        by_cases hsA : s.val = A.val
        · rw [hsA]
          exact hmed A.val _ _ (hmem B A (Ne.symm hAB))
            (hmem C A (Ne.symm hAC)) hmBC
        by_cases hsB : s.val = B.val
        · rw [hsB]
          exact hmed B.val _ _ (hmem A B hAB) (hmem C B (Ne.symm hBC)) hmAC
        by_cases hsC : s.val = C.val
        · rw [hsC]
          exact hmed C.val _ _ (hmem A C hAC) (hmem B C hBC) hmAB
        · have hsA' : s ≠ A := fun h => hsA (congrArg Subtype.val h)
          have hsB' : s ≠ B := fun h => hsB (congrArg Subtype.val h)
          exact hmed s.val _ _ (hmem A s (Ne.symm hsA'))
            (hmem B s (Ne.symm hsB')) hmAB
  intro J hJ
  exact key J.card J rfl hJ

/-- Theorem 2.1 (§2.2.2, p. 30): the strong Helly property holds iff every
triple of hyperedges `e_{xy}, e_{xz}, e_{yz}` with the displayed incidences
has a common point among `{x, y, z}`. Forward: induce on `{x, y, z}`
(equal-vertex cases are trivial). Reverse: induction on the size of an
intersecting family, as in the book. -/
@[bretto "B2.1-thm" (page := 30) (status := proved) (fidelity := faithful) (note := "book proof, induction on family size")]
theorem hasStrongHellyProperty_iff_triple (H : MultiHypergraph V ι) :
    H.HasStrongHellyProperty ↔
      ∀ x y z : V, ∀ exy exz eyz : ι,
        x ∈ H.edge exy → x ∈ H.edge exz → y ∈ H.edge exy → y ∈ H.edge eyz →
        z ∈ H.edge exz → z ∈ H.edge eyz →
        ∃ v ∈ ({x, y, z} : Finset V), v ∈ H.edge exy ∧ v ∈ H.edge exz ∧
          v ∈ H.edge eyz := by
  classical
  constructor
  · intro hstrong x y z exy exz eyz hx1 hx2 hy1 hy2 hz1 hz2
    by_cases hxy : x = y
    · subst hxy
      exact ⟨x, Finset.mem_insert_self x _, hx1, hx2, hy2⟩
    by_cases hxz : x = z
    · subst hxz
      exact ⟨x, Finset.mem_insert_self x _, hx1, hx2, hz2⟩
    by_cases hyz : y = z
    · subst hyz
      exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_self y _), hy1, hz1, hy2⟩
    set Y : Finset V := {x, y, z} with hYdef
    have hYsub : Y ⊆ H.verts := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact H.edge_subset_verts exy hx1
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact H.edge_subset_verts exy hy1
        · rw [Finset.mem_singleton] at hw
          subst hw
          exact H.edge_subset_verts exz hz1
    have hmemIdx : ∀ {i : ι} {a b : V}, a ≠ b → a ∈ H.edge i → b ∈ H.edge i →
        a ∈ Y → b ∈ Y → i ∈ H.inducedIndices Y := by
      intro i a b hab ha hb haY hbY
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨a, ?_⟩, Or.inr ?_⟩
      · exact Finset.mem_inter.mpr ⟨ha, haY⟩
      · exact Finset.one_lt_card.mpr
          ⟨a, Finset.mem_inter.mpr ⟨ha, haY⟩, b, Finset.mem_inter.mpr ⟨hb, hbY⟩, hab⟩
    set ixy : ↥(H.inducedIndices Y) :=
      ⟨exy, hmemIdx hxy hx1 hy1 (Finset.mem_insert_self x _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self y _))⟩
    set ixz : ↥(H.inducedIndices Y) :=
      ⟨exz, hmemIdx hxz hx2 hz1 (Finset.mem_insert_self x _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self z)))⟩
    set iyz : ↥(H.inducedIndices Y) :=
      ⟨eyz, hmemIdx hyz hy2 hz2
        (Finset.mem_insert_of_mem (Finset.mem_insert_self y _))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self z)))⟩
    have hxxy : x ∈ (H.induced Y hYsub).edge ixy :=
      Finset.mem_inter.mpr ⟨hx1, Finset.mem_insert_self x _⟩
    have hyxy : y ∈ (H.induced Y hYsub).edge ixy :=
      Finset.mem_inter.mpr ⟨hy1, Finset.mem_insert_of_mem (Finset.mem_insert_self y _)⟩
    have hxxz : x ∈ (H.induced Y hYsub).edge ixz :=
      Finset.mem_inter.mpr ⟨hx2, Finset.mem_insert_self x _⟩
    have hzxz : z ∈ (H.induced Y hYsub).edge ixz :=
      Finset.mem_inter.mpr ⟨hz1, Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))⟩
    have hyyz : y ∈ (H.induced Y hYsub).edge iyz :=
      Finset.mem_inter.mpr ⟨hy2, Finset.mem_insert_of_mem (Finset.mem_insert_self y _)⟩
    have hzyz : z ∈ (H.induced Y hYsub).edge iyz :=
      Finset.mem_inter.mpr ⟨hz2, Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))⟩
    have hInt : (H.induced Y hYsub).IsIntersectingFamily {ixy, ixz, iyz} := by
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
          | exact ⟨x, Finset.mem_inter.mpr ⟨hxxy, hxxy⟩⟩
          | exact ⟨x, Finset.mem_inter.mpr ⟨hxxy, hxxz⟩⟩
          | exact ⟨y, Finset.mem_inter.mpr ⟨hyxy, hyyz⟩⟩
          | exact ⟨z, Finset.mem_inter.mpr ⟨hzxz, hzyz⟩⟩
          | exact ⟨x, Finset.mem_inter.mpr ⟨hxxz, hxxy⟩⟩
          | exact ⟨y, Finset.mem_inter.mpr ⟨hyyz, hyxy⟩⟩
          | exact ⟨z, Finset.mem_inter.mpr ⟨hzyz, hzxz⟩⟩
          | exact ⟨x, Finset.mem_inter.mpr ⟨hxxz, hxxz⟩⟩
          | exact ⟨y, Finset.mem_inter.mpr ⟨hyyz, hyyz⟩⟩
    obtain ⟨v, hv⟩ := hstrong Y hYsub ⟨x, Finset.mem_insert_self x _⟩
      {ixy, ixz, iyz} hInt
    have hvY : v ∈ Y := (Finset.mem_filter.mp hv).1
    have hvxy : v ∈ H.edge exy :=
      (Finset.mem_inter.mp ((Finset.mem_filter.mp hv).2
        ⟨ixy, Finset.mem_insert_self ixy _⟩)).1
    have hvxz : v ∈ H.edge exz :=
      (Finset.mem_inter.mp ((Finset.mem_filter.mp hv).2
        ⟨ixz, Finset.mem_insert_of_mem (Finset.mem_insert_self ixz _)⟩)).1
    have hvyz : v ∈ H.edge eyz :=
      (Finset.mem_inter.mp ((Finset.mem_filter.mp hv).2
        ⟨iyz, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self iyz))⟩)).1
    exact ⟨v, hvY, hvxy, hvxz, hvyz⟩
  · intro htriple V' hV' hV'ne
    have key : ∀ (k : ℕ) (J' : Finset ↥(H.inducedIndices V')), J'.card = k →
        (H.induced V' hV').IsIntersectingFamily J' →
        ((H.induced V' hV').commonIntersection J').Nonempty := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro J' hkJ' hJ'
        by_cases hk2 : k ≤ 2
        · interval_cases k
          · have hJ'0 : J' = ∅ := Finset.card_eq_zero.mp hkJ'
            obtain ⟨v, hv_mem⟩ := hV'ne
            refine ⟨v, Finset.mem_filter.mpr ⟨hv_mem, ?_⟩⟩
            intro j
            rw [hJ'0] at j
            exact absurd j.property (Finset.notMem_empty _)
          · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hkJ'
            obtain ⟨x, hx⟩ := hJ' i (Finset.mem_singleton_self i)
              i (Finset.mem_singleton_self i)
            have hxi : x ∈ (H.induced V' hV').edge i := (Finset.mem_inter.mp hx).1
            refine ⟨x, Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hxi).2, ?_⟩⟩
            intro j
            exact (Finset.mem_singleton.mp j.property).symm ▸ hxi
          · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hkJ'
            obtain ⟨x, hx⟩ := hJ' i (Finset.mem_insert_self i {j})
              j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
            obtain ⟨hxi, hxj⟩ := Finset.mem_inter.mp hx
            refine ⟨x, Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hxi).2, ?_⟩⟩
            intro t
            rcases Finset.mem_insert.mp t.property with h | h
            · exact h.symm ▸ hxi
            · exact (Finset.mem_singleton.mp h).symm ▸ hxj
        · push Not at hk2
          have hcard3 : 3 ≤ Fintype.card ↥J' := by
            rw [Fintype.card_coe, hkJ']; omega
          obtain ⟨A⟩ : Nonempty ↥J' := Fintype.card_pos_iff.mp (by omega)
          have hexB : ∃ B : ↥J', B ≠ A := by
            by_contra hc
            push Not at hc
            have hle := Fintype.card_le_one_iff.mpr
              (fun a b => (hc a).trans (hc b).symm)
            omega
          obtain ⟨B, hBA⟩ := hexB
          have hexC : ∃ C : ↥J', C ≠ A ∧ C ≠ B := by
            by_contra hc
            push Not at hc
            have hsub : (Finset.univ : Finset ↥J') ⊆ {A, B} := by
              intro x _
              by_cases hxA : x = A
              · rw [hxA]; exact Finset.mem_insert_self _ _
              · rw [hc x hxA]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have hle := Finset.card_le_card hsub
            rw [Finset.card_univ] at hle
            have h2 : ({A, B} : Finset ↥J').card ≤ 2 := by
              simpa using Finset.card_insert_le A ({B} : Finset ↥J')
            omega
          obtain ⟨C, hCA, hCB⟩ := hexC
          have hAB : A ≠ B := Ne.symm hBA
          have hAC : A ≠ C := Ne.symm hCA
          have hBC : B ≠ C := Ne.symm hCB
          have hxf : ∀ t : ↥J', ∃ x, x ∈ (H.induced V' hV').commonIntersection
              (J'.erase t.val) := by
            intro t
            refine ih _ ?_ _ rfl ?_
            · rw [Finset.card_erase_of_mem t.property, hkJ']; omega
            · intro i hi j hj
              exact hJ' i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
          choose xf hxf using hxf
          have hmem : ∀ (t s : ↥J'), t ≠ s → xf t ∈ (H.induced V' hV').edge s.val := by
            intro t s hts
            exact (Finset.mem_filter.mp (hxf t)).2
              ⟨s.val, Finset.mem_erase.mpr
                ⟨fun h => hts (Subtype.ext h.symm), s.property⟩⟩
          have hmemH : ∀ (t s : ↥J'), t ≠ s → xf t ∈ H.edge s.val.val :=
            fun t s hts => (Finset.mem_inter.mp (hmem t s hts)).1
          have hvtxf : ∀ t : ↥J', xf t ∈ V' :=
            fun t => (Finset.mem_filter.mp (hxf t)).1
          by_cases hA : xf A ∈ (H.induced V' hV').edge A.val
          · refine ⟨xf A, Finset.mem_filter.mpr ⟨hvtxf A, ?_⟩⟩
            intro s
            by_cases hs : s = A
            · subst hs; exact hA
            · exact hmem A s (Ne.symm hs)
          by_cases hB : xf B ∈ (H.induced V' hV').edge B.val
          · refine ⟨xf B, Finset.mem_filter.mpr ⟨hvtxf B, ?_⟩⟩
            intro s
            by_cases hs : s = B
            · subst hs; exact hB
            · exact hmem B s (Ne.symm hs)
          by_cases hC : xf C ∈ (H.induced V' hV').edge C.val
          · refine ⟨xf C, Finset.mem_filter.mpr ⟨hvtxf C, ?_⟩⟩
            intro s
            by_cases hs : s = C
            · subst hs; exact hC
            · exact hmem C s (Ne.symm hs)
          have hneAB : xf A ≠ xf B := by
            intro h
            apply hA
            rw [h]
            exact hmem B A (Ne.symm hAB)
          have hneAC : xf A ≠ xf C := by
            intro h
            apply hA
            rw [h]
            exact hmem C A (Ne.symm hAC)
          have hneBC : xf B ≠ xf C := by
            intro h
            apply hB
            rw [h]
            exact hmem C B (Ne.symm hBC)
          obtain ⟨v, hvY, hvC, hvB, hvA⟩ := htriple (xf A) (xf B) (xf C)
            C.val B.val A.val
            (hmemH A C hAC) (hmemH A B hAB)
            (hmemH B C hBC) (hmemH B A (Ne.symm hAB))
            (hmemH C B (Ne.symm hBC)) (hmemH C A (Ne.symm hAC))
          have hvV' : v ∈ V' := by
            rcases Finset.mem_insert.mp hvY with rfl | hvY
            · exact hvtxf A
            · rcases Finset.mem_insert.mp hvY with rfl | hvY
              · exact hvtxf B
              · rw [Finset.mem_singleton] at hvY
                subst hvY
                exact hvtxf C
          refine ⟨v, Finset.mem_filter.mpr ⟨hvV', ?_⟩⟩
          intro s
          have hsorig : v ∈ H.edge s.val.val := by
            by_cases hsA : s.val.val = A.val.val
            · rw [hsA]; exact hvA
            by_cases hsB : s.val.val = B.val.val
            · rw [hsB]; exact hvB
            by_cases hsC : s.val.val = C.val.val
            · rw [hsC]; exact hvC
            · have hsA' : s ≠ A := fun h => hsA (congrArg Subtype.val (congrArg Subtype.val h))
              have hsB' : s ≠ B := fun h => hsB (congrArg Subtype.val (congrArg Subtype.val h))
              have hsC' : s ≠ C := fun h => hsC (congrArg Subtype.val (congrArg Subtype.val h))
              rcases Finset.mem_insert.mp hvY with rfl | hvY
              · exact hmemH A s (Ne.symm hsA')
              · rcases Finset.mem_insert.mp hvY with rfl | hvY
                · exact hmemH B s (Ne.symm hsB')
                · rw [Finset.mem_singleton] at hvY
                  subst hvY
                  exact hmemH C s (Ne.symm hsC')
          exact Finset.mem_inter.mpr ⟨hsorig, hvV'⟩
    intro J' hJ'
    exact key J'.card J' rfl hJ'

/-- Corollary 2.1 (Gilmore, §2.2.2, p. 32): `H` is Helly iff for every triple
of vertices, the family of hyperedges containing at least two of them has
nonempty common intersection. The nonempty-vertex hypothesis is explicit:
for the empty-vertex edgeless hypergraph the triple condition is vacuous
but Helly fails on the empty family (counterexample in
`Chapter2/Examples.lean`). -/
@[bretto "B2.1-cor" (page := 32) (status := proved) (fidelity := strengthenedHyp) (note := "verts.Nonempty hypothesis added by audit; empty-vertex counterexample in Examples")]
theorem isHelly_iff_gilmore (H : MultiHypergraph V ι) (hv : H.verts.Nonempty) :
    H.IsHelly ↔ ∀ x y z : V,
      (H.commonIntersection (Finset.univ.filter
        (fun i => (x ∈ H.edge i ∧ y ∈ H.edge i) ∨
          (x ∈ H.edge i ∧ z ∈ H.edge i) ∨
          (y ∈ H.edge i ∧ z ∈ H.edge i)))).Nonempty := by
  classical
  constructor
  · intro hHelly x y z
    apply hHelly
    intro i hi j hj
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    rcases hi2 with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
      rcases hj2 with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ <;>
      first
        | exact ⟨x, Finset.mem_inter.mpr ⟨p1, q1⟩⟩
        | exact ⟨y, Finset.mem_inter.mpr ⟨p1, q1⟩⟩
        | exact ⟨y, Finset.mem_inter.mpr ⟨p1, q2⟩⟩
        | exact ⟨y, Finset.mem_inter.mpr ⟨p2, q1⟩⟩
        | exact ⟨z, Finset.mem_inter.mpr ⟨p2, q2⟩⟩
  · intro hg
    have key : ∀ (k : ℕ) (J : Finset ι), J.card = k → H.IsIntersectingFamily J →
        (H.commonIntersection J).Nonempty := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro J hkJ hJ
        by_cases hk2 : k ≤ 2
        · interval_cases k
          · have hJ0 : J = ∅ := Finset.card_eq_zero.mp hkJ
            obtain ⟨v, hv_mem⟩ := hv
            refine ⟨v, Finset.mem_filter.mpr ⟨hv_mem, ?_⟩⟩
            intro j
            rw [hJ0] at j
            exact absurd j.property (Finset.notMem_empty _)
          · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hkJ
            obtain ⟨x, hx⟩ := hJ i (Finset.mem_singleton_self i)
              i (Finset.mem_singleton_self i)
            have hxi : x ∈ H.edge i := (Finset.mem_inter.mp hx).1
            refine ⟨x, Finset.mem_filter.mpr ⟨H.edge_subset_verts i hxi, ?_⟩⟩
            intro j
            exact (Finset.mem_singleton.mp j.property).symm ▸ hxi
          · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hkJ
            obtain ⟨x, hx⟩ := hJ i (Finset.mem_insert_self i {j})
              j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
            obtain ⟨hxi, hxj⟩ := Finset.mem_inter.mp hx
            refine ⟨x, Finset.mem_filter.mpr ⟨H.edge_subset_verts i hxi, ?_⟩⟩
            intro t
            rcases Finset.mem_insert.mp t.property with h | h
            · exact h.symm ▸ hxi
            · exact (Finset.mem_singleton.mp h).symm ▸ hxj
        · push Not at hk2
          have hcard3 : 3 ≤ Fintype.card ↥J := by
            rw [Fintype.card_coe, hkJ]; omega
          obtain ⟨A⟩ : Nonempty ↥J := Fintype.card_pos_iff.mp (by omega)
          have hexB : ∃ B : ↥J, B ≠ A := by
            by_contra hc
            push Not at hc
            have hle := Fintype.card_le_one_iff.mpr
              (fun a b => (hc a).trans (hc b).symm)
            omega
          obtain ⟨B, hBA⟩ := hexB
          have hexC : ∃ C : ↥J, C ≠ A ∧ C ≠ B := by
            by_contra hc
            push Not at hc
            have hsub : (Finset.univ : Finset ↥J) ⊆ {A, B} := by
              intro x _
              by_cases hxA : x = A
              · rw [hxA]; exact Finset.mem_insert_self _ _
              · rw [hc x hxA]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have hle := Finset.card_le_card hsub
            rw [Finset.card_univ] at hle
            have h2 : ({A, B} : Finset ↥J).card ≤ 2 := by
              simpa using Finset.card_insert_le A ({B} : Finset ↥J)
            omega
          obtain ⟨C, hCA, hCB⟩ := hexC
          have hAB : A ≠ B := Ne.symm hBA
          have hAC : A ≠ C := Ne.symm hCA
          have hBC : B ≠ C := Ne.symm hCB
          have hxf : ∀ t : ↥J, ∃ x, x ∈ H.commonIntersection (J.erase t.val) := by
            intro t
            refine ih _ ?_ _ rfl ?_
            · rw [Finset.card_erase_of_mem t.property, hkJ]; omega
            · intro i hi j hj
              exact hJ i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
          choose xf hxf using hxf
          have hmem : ∀ (t s : ↥J), t ≠ s → xf t ∈ H.edge s.val := by
            intro t s hts
            exact (Finset.mem_filter.mp (hxf t)).2
              ⟨s.val, Finset.mem_erase.mpr
                ⟨fun h => hts (Subtype.ext h.symm), s.property⟩⟩
          obtain ⟨v, hv⟩ := hg (xf A) (xf B) (xf C)
          have hvverts : v ∈ H.verts := (Finset.mem_filter.mp hv).1
          refine ⟨v, Finset.mem_filter.mpr ⟨hvverts, ?_⟩⟩
          intro s
          have hsF : s.val ∈ Finset.univ.filter
              (fun i => (xf A ∈ H.edge i ∧ xf B ∈ H.edge i) ∨
                (xf A ∈ H.edge i ∧ xf C ∈ H.edge i) ∨
                (xf B ∈ H.edge i ∧ xf C ∈ H.edge i)) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_cases hsA : s.val = A.val
            · rw [hsA]
              exact Or.inr (Or.inr ⟨hmem B A (Ne.symm hAB), hmem C A (Ne.symm hAC)⟩)
            by_cases hsB : s.val = B.val
            · rw [hsB]
              exact Or.inr (Or.inl ⟨hmem A B hAB, hmem C B (Ne.symm hBC)⟩)
            by_cases hsC : s.val = C.val
            · rw [hsC]
              exact Or.inl ⟨hmem A C hAC, hmem B C hBC⟩
            · have hsA' : s ≠ A := fun h => hsA (congrArg Subtype.val h)
              have hsB' : s ≠ B := fun h => hsB (congrArg Subtype.val h)
              exact Or.inl ⟨hmem A s (Ne.symm hsA'), hmem B s (Ne.symm hsB')⟩
          exact (Finset.mem_filter.mp hv).2 ⟨s.val, hsF⟩
    intro J hJ
    exact key J.card J rfl hJ


/-! ### Chordal hypergraphs (moved from Chapter 4: Bretto's chordality is used in §§2.1.1, 2.3 and 4.5; it lives in Chapter 2 so that Chapter 2 does not import Chapter 4) -/



/-- The cyclic predecessor of a position in a cycle of length `len`:
position `0` is preceded by the last position. -/
def cyclePred {len : ℕ} (i : Fin len) : Fin len :=
  if _h : i.val = 0 then ⟨len - 1, by have hi := i.isLt; omega⟩
  else ⟨i.val - 1, by have hi := i.isLt; omega⟩

/-- Two positions on a cycle are nonconsecutive (§4.5, p. 71): neither follows
the other cyclically. Positions are the `len` vertices before closing. -/
def PathData.NonconsecutiveVertices {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (_pd : H.PathData x x len) (a b : Fin len) : Prop :=
  ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
    (a.val = 0 ∧ b.val = len - 1) ∨ (b.val = 0 ∧ a.val = len - 1))

/-- Chordality (§4.5, p. 71): every cycle of length more than `3` has two
*distinct* nonconsecutive vertices that are adjacent in `H`. For a graph
this is the usual chordal (triangulated) condition. The distinctness
`a ≠ b` is load-bearing: without it `a = b = 0` always witnesses the
existential (`0, 0` are nonconsecutive for `len > 1`, and the vertex is
adjacent to itself via any incident cycle edge), making the predicate
vacuously true for every hypergraph (independent audit F1; regression
example `¬cycle4Graph.IsChordal` in `Chapter4/Examples.lean`). -/
def IsChordal (H : MultiHypergraph V ι) : Prop :=
  ∀ {x : V} {len : ℕ} (pd : H.PathData x x len), 3 < len →
    ∃ a b : Fin len, a ≠ b ∧ pd.NonconsecutiveVertices a b ∧
      H.Adjacent (pd.vertex a.castSucc) (pd.vertex b.castSucc)

/-- A chordal hypergraph (§4.5, p. 71): a simple hypergraph that is chordal.
The book notes `[H]₂` is chordal iff `H` is; that equivalence is deferred
(`Bretto/Chapter4/Statements.lean`). -/
def IsChordalHypergraph (H : MultiHypergraph V ι) : Prop :=
  H.IsSimpleHypergraph ∧ H.IsChordal

/-- Chordality at length at least `3` (the corrected condition (d) of
Theorem 4.12, §4.5.1): every cycle of length at least `3` has two distinct
nonconsecutive vertices that are adjacent. For `len = 3` no two distinct
vertices are nonconsecutive, so this predicate in particular excludes
3-cycles. It is strictly stronger than `IsChordal` above (which only
quantifies over cycles of length `> 3`): the book's condition (d) as
printed does not characterise `α`-acyclicity — the triangle `K₃` is
chordal in the printed sense but not `α`-acyclic (`docs/ERRATA.md` E10,
counterexample in `Chapter4/Examples.lean`). -/
def IsChordalGeThree (H : MultiHypergraph V ι) : Prop :=
  ∀ {x : V} {len : ℕ} (pd : H.PathData x x len), 3 ≤ len →
    ∃ a b : Fin len, a ≠ b ∧ pd.NonconsecutiveVertices a b ∧
      H.Adjacent (pd.vertex a.castSucc) (pd.vertex b.castSucc)

/-- A chordal hypergraph in the corrected Theorem 4.12(d) sense: simple,
and `IsChordalGeThree`. -/
def IsChordalHypergraphGeThree (H : MultiHypergraph V ι) : Prop :=
  H.IsSimpleHypergraph ∧ H.IsChordalGeThree

/-- The simple graph associated to a hypergraph `Γ`: vertices are
`↥Γ.verts`, joined when some hyperedge is exactly the corresponding pair.
For a graph `Γ` (`IsGraph`) this is the usual underlying simple graph. -/
def graphOfHypergraph (Γ : MultiHypergraph V ι) : SimpleGraph ↥Γ.verts where
  Adj a b := a ≠ b ∧ ∃ i, Γ.edge i = {a.val, b.val}
  symm := ⟨fun a b h =>
    ⟨Ne.symm h.1, h.2.imp fun i hi => by rw [hi, Finset.pair_comm]⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩


set_option maxHeartbeats 1600000 in
/-- No cycle of subtrees in a tree: there is no family of `k ≥ 4` subtrees
of a tree, cyclically overlapping, with nonconsecutive pairs disjoint.
Proof by strong induction on the total size `Σ |E_t|`: take a leaf `ℓ` of
the union tree, erase it from every member, and apply the induction
hypothesis (the erased family is still a cycle of subtrees: for the two
members containing `ℓ`, the neighbour of `ℓ` in the union lies in both
erased members). -/
theorem no_cycle_of_subtrees {α : Type u} [DecidableEq α] {Γ : SimpleGraph α} (hΓ : Γ.IsTree) :
    ∀ (k : ℕ) (E : Fin k → Finset α), (hk : 4 ≤ k) →
      (∀ t, (E t).Nonempty) →
      (∀ t, ∀ u v, u ∈ E t → v ∈ E t →
        ∀ w ∈ (treePath Γ hΓ u v).support, w ∈ E t) →
      (∀ t : Fin k, ((E t) ∩
        (E ⟨(t.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hk)⟩)).Nonempty) →
      (∀ i j : Fin k, i ≠ j →
        ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
          (i.val = 0 ∧ j.val = k - 1) ∨ (j.val = 0 ∧ i.val = k - 1)) →
        Disjoint (E i) (E j)) →
      False := by
  classical
  have key : ∀ (N : ℕ) {α : Type u} [DecidableEq α] {Γ : SimpleGraph α} (hΓ : Γ.IsTree)
      (k : ℕ) (E : Fin k → Finset α), (hk : 4 ≤ k) → (∑ t, (E t).card) = N →
      (∀ t, (E t).Nonempty) →
      (∀ t, ∀ u v, u ∈ E t → v ∈ E t →
        ∀ w ∈ (treePath Γ hΓ u v).support, w ∈ E t) →
      (∀ t : Fin k, ((E t) ∩
        (E ⟨(t.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hk)⟩)).Nonempty) →
      (∀ i j : Fin k, i ≠ j →
        ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
          (i.val = 0 ∧ j.val = k - 1) ∨ (j.val = 0 ∧ i.val = k - 1)) →
        Disjoint (E i) (E j)) →
      False := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro α _ Γ hΓ k E hk hN hEne hconn hconsec hdisj
      classical
      set succ : Fin k → Fin k :=
        fun t => ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩ with hsuccdef
      set pred : Fin k → Fin k :=
        fun t => ⟨(t.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ with hpreddef
      have hsucc_val : ∀ t : Fin k, (succ t).val = (t.val + 1) % k :=
        fun t => rfl
      have hpred_val : ∀ t : Fin k, (pred t).val = (t.val + k - 1) % k :=
        fun t => rfl
      have hsucc_pred : ∀ t : Fin k, succ (pred t) = t := by
        intro t
        apply Fin.ext
        show ((t.val + k - 1) % k + 1) % k = t.val
        by_cases ht : t.val = 0
        · rw [ht]
          have h1 : (0 + k - 1) % k = k - 1 := by
            rw [Nat.mod_eq_of_lt (show 0 + k - 1 < k by omega), Nat.zero_add]
          rw [h1]
          have h2 : k - 1 + 1 = k := by omega
          rw [h2, Nat.mod_self]
        · have h1 : (t.val + k - 1) % k = t.val - 1 := by
            have e : t.val + k - 1 = k + (t.val - 1) := by
              have := t.isLt
              omega
            rw [e, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by have := t.isLt; omega)
          rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt t.isLt]
      have hpred_succ : ∀ t : Fin k, pred (succ t) = t := by
        intro t
        apply Fin.ext
        show ((t.val + 1) % k + k - 1) % k = t.val
        by_cases ht : t.val + 1 < k
        · rw [Nat.mod_eq_of_lt ht]
          have e : (t.val + 1) + k - 1 = k + t.val := by
            have := t.isLt
            omega
          rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt t.isLt]
        · have ht2 : t.val + 1 = k := by
            have := t.isLt
            omega
          rw [ht2, Nat.mod_self]
          have e : 0 + k - 1 = k - 1 := by omega
          rw [e, Nat.mod_eq_of_lt (by omega)]
          omega
      have hnonconsec_pred_succ : ∀ t : Fin k,
          ¬ ((pred t).val + 1 = (succ t).val ∨ (succ t).val + 1 = (pred t).val ∨
            ((pred t).val = 0 ∧ (succ t).val = k - 1) ∨
            ((succ t).val = 0 ∧ (pred t).val = k - 1)) := by
        intro t hcon
        have hpv : (pred t).val = if t.val = 0 then k - 1 else t.val - 1 := by
          rw [hpred_val]
          by_cases ht : t.val = 0
          · rw [ite_eq_left ht, ht, Nat.mod_eq_of_lt (show 0 + k - 1 < k by omega),
              Nat.zero_add]
          · rw [ite_eq_right ht]
            have e : t.val + k - 1 = k + (t.val - 1) := by
              have := t.isLt
              omega
            have h2 : (t.val - 1) % k = t.val - 1 :=
              Nat.mod_eq_of_lt (show t.val - 1 < k by have := t.isLt; omega)
            rw [e, Nat.add_mod_left, h2]
        have hsv : (succ t).val = if t.val + 1 = k then 0 else t.val + 1 := by
          rw [hsucc_val]
          by_cases ht : t.val + 1 = k
          · rw [ite_eq_left ht, ht, Nat.mod_self]
          · rw [ite_eq_right ht, Nat.mod_eq_of_lt (show t.val + 1 < k by have := t.isLt; omega)]
        have hpv2 : (t.val ≠ 0 ∧ (pred t).val = t.val - 1) ∨
            (t.val = 0 ∧ (pred t).val = k - 1) := by
          by_cases ht : t.val = 0
          · exact Or.inr ⟨ht, by rw [hpv, ite_eq_left ht]⟩
          · exact Or.inl ⟨ht, by rw [hpv, ite_eq_right ht]⟩
        have hsv2 : (t.val + 1 ≠ k ∧ (succ t).val = t.val + 1) ∨
            (t.val + 1 = k ∧ (succ t).val = 0) := by
          by_cases ht : t.val + 1 = k
          · exact Or.inr ⟨ht, by rw [hsv, ite_eq_left ht]⟩
          · exact Or.inl ⟨ht, by rw [hsv, ite_eq_right ht]⟩
        rcases hcon with h | h | ⟨h, h2⟩ | ⟨h, h2⟩ <;>
          rcases hpv2 with ⟨hpv2t, hpv2⟩ | ⟨hpv2t, hpv2⟩ <;>
          rcases hsv2 with ⟨hsv2t, hsv2⟩ | ⟨hsv2t, hsv2⟩ <;> omega
      have hnonconsec_t_succsucc : ∀ t : Fin k,
          ¬ (t.val + 1 = (succ (succ t)).val ∨ (succ (succ t)).val + 1 = t.val ∨
            (t.val = 0 ∧ (succ (succ t)).val = k - 1) ∨
            ((succ (succ t)).val = 0 ∧ t.val = k - 1)) := by
        intro t hcon
        have hsv2 : (succ (succ t)).val = (t.val + 2) % k := by
          show ((t.val + 1) % k + 1) % k = (t.val + 2) % k
          rw [Nat.mod_add_mod]
        rw [hsv2] at hcon
        by_cases h1 : t.val + 2 < k
        · rw [Nat.mod_eq_of_lt h1] at hcon
          rcases hcon with h | h | ⟨h, h2⟩ | ⟨h, -⟩ <;> omega
        by_cases h2 : t.val + 2 = k
        · rw [h2, Nat.mod_self] at hcon
          rcases hcon with h | h | ⟨h, h2'⟩ | ⟨-, h⟩ <;> omega
        · have h3 : t.val + 2 = k + 1 := by
            have := t.isLt
            omega
          rw [h3, Nat.add_mod_left] at hcon
          have h4 : (1 : ℕ) % k = 1 := Nat.mod_eq_of_lt (by omega)
          rw [h4] at hcon
          rcases hcon with h | h | ⟨h, h2'⟩ | ⟨h, -⟩ <;> omega
      have hsuccsucc_val : ∀ t : Fin k, (succ (succ t)).val = (t.val + 2) % k := by
        intro t
        show ((t.val + 1) % k + 1) % k = (t.val + 2) % k
        rw [Nat.mod_add_mod]
      have hne_ts : ∀ t : Fin k, t ≠ succ (succ t) := by
        intro t hEq
        have hv := congrArg Fin.val hEq
        rw [hsuccsucc_val] at hv
        by_cases h1 : t.val + 2 < k
        · rw [Nat.mod_eq_of_lt h1] at hv
          omega
        by_cases h2 : t.val + 2 = k
        · rw [h2, Nat.mod_self] at hv
          omega
        · have h3 : t.val + 2 = k + 1 := by
            have := t.isLt
            omega
          rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt (show 1 < k by omega)] at hv
          omega
      have hconsec' : ∀ t : Fin k, ((E t) ∩ (E (succ t))).Nonempty :=
        fun t => hconsec t
      set U : Finset α := Finset.univ.biUnion E with hUdef
      have hmemU : ∀ (t : Fin k) (x : α), x ∈ E t → x ∈ U :=
        fun t x hx => Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hx⟩
      have hdisj02 : Disjoint (E ⟨0, by omega⟩) (E ⟨2, by omega⟩) := by
        apply hdisj
        · intro h
          have := congrArg Fin.val h
          exact absurd this (show ¬((0 : ℕ) = 2) by omega)
        · intro h
          rcases h with h | h | ⟨h, h2⟩ | ⟨h, -⟩ <;> simp_all; omega
      have hU2 : 2 ≤ U.card := by
        have h1 : ((E ⟨0, by omega⟩) ∪ (E ⟨2, by omega⟩)).card ≤ U.card :=
          Finset.card_le_card (Finset.union_subset
            (fun x hx => hmemU _ x hx) (fun x hx => hmemU _ x hx))
        rw [Finset.card_union_of_disjoint hdisj02] at h1
        have h2 := Finset.card_pos.mpr (hEne ⟨0, by omega⟩)
        have h3 := Finset.card_pos.mpr (hEne ⟨2, by omega⟩)
        omega
      have hchain : ∀ (d : ℕ) (i j : Fin k), j.val = i.val + d →
          ∀ a ∈ E i, ∀ b ∈ E j, ∃ W : Γ.Walk a b, ∀ w ∈ W.support, w ∈ U := by
        intro d
        induction d with
        | zero =>
            intro i j hd a ha b hb
            have hij : i = j := Fin.ext (by omega)
            subst hij
            exact ⟨treePath Γ hΓ a b, fun w hw =>
              hmemU i w (hconn i a b ha hb w hw)⟩
        | succ d ih =>
            intro i j hd a ha b hb
            have hi1lt : i.val + 1 < k := by
              have := j.isLt
              omega
            set i1 : Fin k := ⟨i.val + 1, hi1lt⟩ with hi1def
            have hi1eq : succ i = i1 := by
              apply Fin.ext
              show (i.val + 1) % k = i.val + 1
              exact Nat.mod_eq_of_lt hi1lt
            obtain ⟨p, hp⟩ := hconsec' i
            rw [hi1eq] at hp
            have hi1val : i1.val = i.val + 1 := rfl
            obtain ⟨W1, hW1⟩ := ih i1 j (by omega) p (Finset.mem_inter.mp hp).2 b hb
            exact ⟨(treePath Γ hΓ a p).append W1, fun w hw => by
              rw [SimpleGraph.Walk.support_append] at hw
              rcases List.mem_append.mp hw with hw | hw
              · exact hmemU i w (hconn i a p ha (Finset.mem_inter.mp hp).1 w hw)
              · exact hW1 w (List.mem_of_mem_tail hw)⟩
      have hΓU : (Γ.induce (U : Set α)).IsTree := by
        have hnonemptyU : Nonempty ↥(U : Set α) := by
          obtain ⟨x, hx⟩ := hEne ⟨0, by omega⟩
          exact ⟨⟨x, hmemU _ x hx⟩⟩
        have : Nonempty ↥(U : Set α) := hnonemptyU
        refine ⟨SimpleGraph.Connected.mk ?_,
          SimpleGraph.IsAcyclic.of_comap ⟨Subtype.val, Subtype.val_injective⟩
            hΓ.isAcyclic⟩
        intro a b
        obtain ⟨i, ha⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp a.property)
        obtain ⟨j, hb⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp b.property)
        rcases le_total i.val j.val with hle | hle
        · obtain ⟨W, hW⟩ := hchain (j.val - i.val) i j (by omega) a.val ha.2 b.val hb.2
          obtain ⟨q, -⟩ := exists_walk_comap_of_support_subset Subtype.val_injective W
            (fun w hw => ⟨⟨w, hW w hw⟩, rfl⟩) rfl rfl
          exact ⟨q⟩
        · obtain ⟨W, hW⟩ := hchain (i.val - j.val) j i (by omega) b.val hb.2 a.val ha.2
          obtain ⟨q, -⟩ := exists_walk_comap_of_support_subset Subtype.val_injective W
            (fun w hw => ⟨⟨w, hW w hw⟩, rfl⟩) rfl rfl
          exact SimpleGraph.Reachable.symm ⟨q⟩
      have : Nontrivial ↥(U : Set α) := by
        obtain ⟨x0, hx0⟩ := hEne ⟨0, by omega⟩
        obtain ⟨x2, hx2⟩ := hEne ⟨2, by omega⟩
        refine ⟨⟨⟨x0, hmemU _ x0 hx0⟩, ⟨x2, hmemU _ x2 hx2⟩, ?_⟩⟩
        intro h
        have hval : x0 = x2 := congrArg Subtype.val h
        exact Finset.disjoint_left.mp hdisj02 hx0 (hval ▸ hx2)
      classical
      obtain ⟨ℓ, hℓdeg⟩ := hΓU.exists_vert_degree_one_of_nontrivial
      have hcardℓ : ((Γ.induce (U : Set α)).neighborFinset ℓ).card = 1 := hℓdeg
      obtain ⟨nb, hnb⟩ := Finset.card_eq_one.mp hcardℓ
      have hleafU : ∀ w ∈ U, Γ.Adj ℓ.val w → w = nb.val := by
        intro w hw hadj
        have hmem : (⟨w, hw⟩ : ↥(U : Set α)) ∈
            (Γ.induce (U : Set α)).neighborFinset ℓ :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
        rw [hnb] at hmem
        have hsub : (⟨w, hw⟩ : ↥(U : Set α)) = nb :=
          Finset.mem_singleton.mp hmem
        exact congrArg Subtype.val hsub
      obtain ⟨t0, -, ht0⟩ : ∃ t ∈ Finset.univ, ℓ.val ∈ E t :=
        Finset.mem_biUnion.mp (Finset.mem_coe.mp ℓ.property)
      set E' : Fin k → Finset α := fun t => (E t).erase ℓ.val with hE'def
      have hpathavoid : ∀ {t : Fin k} {a b : α}, a ∈ E t → b ∈ E t →
          a ≠ ℓ.val → b ≠ ℓ.val → ℓ.val ∉ (treePath Γ hΓ a b).support := by
        intro t a b ha hb hane hbne hℓmem
        set P := treePath Γ hΓ a b with hPdef
        have hP : P.IsPath := treePath_isPath
        set P1 := P.takeUntil ℓ.val hℓmem with hP1def
        set P2 := P.dropUntil ℓ.val hℓmem with hP2def
        have hP1nil : ¬ P1.Nil := SimpleGraph.Walk.not_nil_of_ne hane
        have hP2nil : ¬ P2.Nil :=
          SimpleGraph.Walk.not_nil_of_ne (Ne.symm hbne)
        have hpen : P1.penultimate = nb.val :=
          hleafU _ (hmemU t _ (hconn t a b ha hb _
            (P.support_takeUntil_subset_support hℓmem
              (List.mem_of_mem_dropLast
                (SimpleGraph.Walk.penultimate_mem_dropLast_support hP1nil)))))
            (P1.adj_penultimate hP1nil).symm
        have hsnd : P2.snd = nb.val :=
          hleafU _ (hmemU t _ (hconn t a b ha hb _
            (P.support_dropUntil_subset_support hℓmem
              (List.mem_of_mem_tail
                (SimpleGraph.Walk.snd_mem_tail_support hP2nil)))))
            (P2.adj_snd hP2nil)
        have hn1 : nb.val ∈ P1.support := by
          rw [← hpen]
          exact List.mem_of_mem_dropLast
            (SimpleGraph.Walk.penultimate_mem_dropLast_support hP1nil)
        have hn2 : nb.val ∈ P2.support.tail := by
          rw [← hsnd]
          exact SimpleGraph.Walk.snd_mem_tail_support hP2nil
        have happend : P1.support ++ P2.support.tail = P.support := by
          rw [← SimpleGraph.Walk.support_append, SimpleGraph.Walk.take_spec]
        have hnodup : P.support.Nodup := hP.support_nodup
        rw [← happend, List.nodup_append] at hnodup
        exact hnodup.2.2 nb.val hn1 nb.val hn2 rfl
      have hE'ne : ∀ t, (E' t).Nonempty := by
        intro t
        by_contra hcon
        rw [Finset.not_nonempty_iff_eq_empty] at hcon
        have hcon' : (E t).erase ℓ.val = ∅ := hcon
        have hEt : E t = {ℓ.val} := by
          apply Finset.Subset.antisymm
          · intro x hx
            refine Finset.mem_singleton.mpr ?_
            by_contra hxne
            have hxmem : x ∈ (E t).erase ℓ.val := Finset.mem_erase.mpr ⟨hxne, hx⟩
            rw [hcon'] at hxmem
            exact Finset.notMem_empty x hxmem
          · apply Finset.singleton_subset_iff.mpr
            obtain ⟨x, hx⟩ := hEne t
            have hxℓ : x = ℓ.val := by
              by_contra hxne
              have hxmem : x ∈ (E t).erase ℓ.val := Finset.mem_erase.mpr ⟨hxne, hx⟩
              rw [hcon'] at hxmem
              exact Finset.notMem_empty x hxmem
            exact hxℓ ▸ hx
        obtain ⟨p, hp⟩ := hconsec' (pred t)
        rw [hsucc_pred] at hp
        have hpℓ : p = ℓ.val := by
          have h2 : p ∈ ({ℓ.val} : Finset α) := hEt ▸ (Finset.mem_inter.mp hp).2
          exact Finset.mem_singleton.mp h2
        have hℓpred : ℓ.val ∈ E (pred t) := hpℓ ▸ (Finset.mem_inter.mp hp).1
        obtain ⟨q, hq⟩ := hconsec' t
        have hqℓ : q = ℓ.val := by
          have h2 : q ∈ ({ℓ.val} : Finset α) := hEt ▸ (Finset.mem_inter.mp hq).1
          exact Finset.mem_singleton.mp h2
        have hℓsucc : ℓ.val ∈ E (succ t) := hqℓ ▸ (Finset.mem_inter.mp hq).2
        have hne_ps : pred t ≠ succ t := by
          intro hEq
          have h1 : succ (succ t) = t :=
            (congrArg succ hEq).symm.trans (hsucc_pred t)
          exact hne_ts t h1.symm
        exact Finset.disjoint_left.mp
          (hdisj (pred t) (succ t) hne_ps (hnonconsec_pred_succ t)) hℓpred hℓsucc
      have hconn' : ∀ t, ∀ u v, u ∈ E' t → v ∈ E' t →
          ∀ w ∈ (treePath Γ hΓ u v).support, w ∈ E' t := by
        intro t u v hu hv w hw
        have huE : u ∈ E t := (Finset.mem_erase.mp hu).2
        have hvE : v ∈ E t := (Finset.mem_erase.mp hv).2
        have hwE : w ∈ E t := hconn t u v huE hvE w hw
        have hwne : w ≠ ℓ.val := fun hEq =>
          hpathavoid huE hvE (Finset.mem_erase.mp hu).1
            (Finset.mem_erase.mp hv).1 (hEq ▸ hw)
        exact Finset.mem_erase.mpr ⟨hwne, hwE⟩
      have hconsec'' : ∀ t : Fin k, ((E' t) ∩ (E' (succ t))).Nonempty := by
        intro t
        obtain ⟨p, hp⟩ := hconsec' t
        by_cases hpℓ : p = ℓ.val
        · subst hpℓ
          obtain ⟨a, ha⟩ := hconsec' (pred t)
          rw [hsucc_pred] at ha
          have haℓ : a ≠ ℓ.val := by
            intro haEq
            subst haEq
            have hne_ps : pred t ≠ succ t := by
              intro hEq
              have h1 : succ (succ t) = t :=
                (congrArg succ hEq).symm.trans (hsucc_pred t)
              exact hne_ts t h1.symm
            exact Finset.disjoint_left.mp
              (hdisj (pred t) (succ t) hne_ps (hnonconsec_pred_succ t)) (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hp).2
          obtain ⟨b, hb⟩ := hconsec' (succ t)
          have hbℓ : b ≠ ℓ.val := by
            intro hbEq
            subst hbEq
            have hne_ts' : t ≠ succ (succ t) := hne_ts t
            exact Finset.disjoint_left.mp
              (hdisj t (succ (succ t)) (hne_ts t) (hnonconsec_t_succsucc t)) (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hb).2
          set P1 := treePath Γ hΓ a ℓ.val with hP1def
          have hP1nil : ¬ P1.Nil := SimpleGraph.Walk.not_nil_of_ne haℓ
          have hpen : P1.penultimate = nb.val :=
            hleafU _ (hmemU t _ (hconn t a ℓ.val (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hp).1 _
              (List.mem_of_mem_dropLast
                (SimpleGraph.Walk.penultimate_mem_dropLast_support hP1nil))))
              (P1.adj_penultimate hP1nil).symm
          have hpenE : P1.penultimate ∈ E t :=
            hconn t a ℓ.val (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hp).1 _
              (List.mem_of_mem_dropLast
                (SimpleGraph.Walk.penultimate_mem_dropLast_support hP1nil))
          set P2 := treePath Γ hΓ ℓ.val b with hP2def
          have hP2nil : ¬ P2.Nil :=
            SimpleGraph.Walk.not_nil_of_ne (Ne.symm hbℓ)
          have hsnd : P2.snd = nb.val :=
            hleafU _ (hmemU (succ t) _ (hconn (succ t) ℓ.val b (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hb).1 _
              (List.mem_of_mem_tail
                (SimpleGraph.Walk.snd_mem_tail_support hP2nil))))
              (P2.adj_snd hP2nil)
          have hsndE : P2.snd ∈ E (succ t) :=
            hconn (succ t) ℓ.val b (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hb).1 _
              (List.mem_of_mem_tail
                (SimpleGraph.Walk.snd_mem_tail_support hP2nil))
          have hnbne : nb.val ≠ ℓ.val := by
            intro h
            exact Γ.ne_of_adj (P1.adj_penultimate hP1nil) (hpen.trans h)
          exact ⟨nb.val, Finset.mem_inter.mpr
            ⟨Finset.mem_erase.mpr ⟨hnbne, hpen ▸ hpenE⟩,
             Finset.mem_erase.mpr ⟨hnbne, hsnd ▸ hsndE⟩⟩⟩
        · exact ⟨p, Finset.mem_inter.mpr
            ⟨Finset.mem_erase.mpr ⟨hpℓ, (Finset.mem_inter.mp hp).1⟩, Finset.mem_erase.mpr ⟨hpℓ, (Finset.mem_inter.mp hp).2⟩⟩⟩
      have hdisj' : ∀ i j : Fin k, i ≠ j →
          ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
            (i.val = 0 ∧ j.val = k - 1) ∨ (j.val = 0 ∧ i.val = k - 1)) →
          Disjoint (E' i) (E' j) :=
        fun i j hij hnc => Disjoint.mono (Finset.erase_subset ℓ.val (E i))
          (Finset.erase_subset ℓ.val (E j)) (hdisj i j hij hnc)
      have hsumlt : (∑ t, (E' t).card) < N := by
        rw [← hN]
        apply Finset.sum_lt_sum
        · intro t _
          exact Finset.card_le_card (Finset.erase_subset _ _)
        · refine ⟨t0, Finset.mem_univ t0, ?_⟩
          show ((E t0).erase ℓ.val).card < (E t0).card
          rw [Finset.card_erase_of_mem ht0]
          have := Finset.card_pos.mpr (hEne t0)
          omega
      exact ih _ hsumlt hΓ k E' hk rfl hE'ne hconn' hconsec'' hdisj'
  intro k E hk hEne hconn hconsec hdisj
  exact key (∑ t, (E t).card) hΓ k E hk rfl hEne hconn hconsec hdisj


/-- Proposition 2.5 (§2.3, p. 34): the line graph of a subtree hypergraph is
chordal. A putative chordless cycle in `L(H)` would give a cycle of
subtrees of the host tree, contradicting `no_cycle_of_subtrees`. -/
@[bretto "B2.5-prop" (page := 34) (status := proved) (fidelity := faithful) (note := "minimal-counterexample subtree cycle argument")]
theorem IsSubtreeHypergraph.isChordal_lineGraph [DecidableEq ι]
    {H : MultiHypergraph V ι} (hH : H.IsSubtreeHypergraph) :
    H.lineGraph.IsChordal := by
  classical
  obtain ⟨Γ, hΓ, hconn⟩ := hH
  intro x len pd hlen
  by_contra hno
  push Not at hno
  -- The family of hyperedges along the cycle, as subsets of `↥H.verts`.
  set E : Fin len → Finset ↥H.verts :=
    fun t => (H.edge (pd.vertex t.castSucc)).subtype (· ∈ H.verts) with hEdef
  have hmemE : ∀ (t : Fin len) (w : ↥H.verts),
      w ∈ E t ↔ w.val ∈ H.edge (pd.vertex t.castSucc) := by
    intro t w
    simp only [hEdef, Finset.mem_subtype]
  have hEne : ∀ t, (E t).Nonempty := by
    intro t
    obtain ⟨x, hx⟩ := (hconn (pd.vertex t.castSucc)).1
    exact ⟨⟨x, H.edge_subset_verts _ hx⟩, (hmemE t _).mpr hx⟩
  have hconnE : ∀ t, ∀ u v, u ∈ E t → v ∈ E t →
      ∀ w ∈ (treePath Γ hΓ u v).support, w ∈ E t := by
    intro t u v hu hv w hw
    rw [hmemE] at hu hv ⊢
    exact mem_edge_of_mem_treePath_of_isSubtree hΓ hconn _ u v hu hv hw
  have hlineGraph_inter : ∀ (t : Fin len),
      ((H.edge (pd.vertex t.castSucc)) ∩
        (H.edge (pd.vertex (t.succ)))).Nonempty := by
    intro t
    have htlt : t.val < len := t.isLt
    have hmem := pd.mem_edge ⟨t.val, htlt⟩
    have hne : pd.vertex t.castSucc ≠ pd.vertex (t.succ) := by
      intro hEq
      rcases pd.vertex_distinct t.castSucc (t.succ) hEq with h | h | h
      · have hv : t.val = t.val + 1 := congrArg Fin.val h
        omega
      · have hv : t.val = 0 := congrArg Fin.val h.1
        have hv2 : t.val + 1 = len := congrArg Fin.val h.2
        omega
      · have hv : t.val = len := congrArg Fin.val h.1
        have := t.isLt
        omega
    exact lineGraph_edge_inter hmem.1 hmem.2 hne
  have hconsecE : ∀ t : Fin len, ((E t) ∩
      (E ⟨(t.val + 1) % len, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) (by omega : 4 ≤ len))⟩)).Nonempty := by
    intro t
    by_cases ht : t.val + 1 < len
    · have hsucc : (⟨(t.val + 1) % len,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) (by omega : 4 ≤ len))⟩ : Fin len) =
          ⟨t.val + 1, ht⟩ := Fin.ext (Nat.mod_eq_of_lt ht)
      rw [hsucc]
      obtain ⟨w, hw⟩ := hlineGraph_inter t
      refine ⟨⟨w, H.edge_subset_verts _ (Finset.mem_inter.mp hw).1⟩,
        Finset.mem_inter.mpr ⟨(hmemE t _).mpr (Finset.mem_inter.mp hw).1,
          (hmemE _ _).mpr (Finset.mem_inter.mp hw).2⟩⟩
    · have ht2 : t.val + 1 = len := by
        have := t.isLt
        omega
      have hmem := pd.mem_edge ⟨t.val, t.isLt⟩
      have hne : pd.vertex t.castSucc ≠ pd.vertex t.succ := by
        intro hEq
        rcases pd.vertex_distinct t.castSucc t.succ hEq with h | h | h
        · have hv : t.val = t.val + 1 := congrArg Fin.val h
          omega
        · have hv : t.val = 0 := congrArg Fin.val h.1
          have hv2 : t.val + 1 = len := congrArg Fin.val h.2
          omega
        · have hv : t.val = len := congrArg Fin.val h.1
          have := t.isLt
          omega
      obtain ⟨w, hw⟩ := lineGraph_edge_inter hmem.1 hmem.2 hne
      have hw2 : w ∈ H.edge (pd.vertex (⟨0, by omega⟩ : Fin len).castSucc) := by
        have h2 := (Finset.mem_inter.mp hw).2
        have h3 : pd.vertex t.succ =
            pd.vertex (⟨0, by omega⟩ : Fin len).castSucc := by
          have e1 : t.succ = Fin.last len := Fin.ext (by
            show t.val + 1 = len
            exact ht2)
          rw [e1]
          exact pd.vertex_last.trans pd.vertex_zero.symm
        rwa [h3] at h2
      have hidx : (⟨(t.val + 1) % len,
            Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) (by omega : 4 ≤ len))⟩ :
          Fin len).castSucc =
          (⟨0, by omega⟩ : Fin len).castSucc :=
        Fin.ext (show (t.val + 1) % len = 0 by rw [ht2, Nat.mod_self])
      have hw2' : w ∈ H.edge (pd.vertex
          (⟨(t.val + 1) % len,
            Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) (by omega : 4 ≤ len))⟩ :
            Fin len).castSucc) := by
        rw [hidx]
        exact hw2
      exact ⟨⟨w, H.edge_subset_verts _ (Finset.mem_inter.mp hw).1⟩,
        Finset.mem_inter.mpr ⟨(hmemE t _).mpr (Finset.mem_inter.mp hw).1,
          (hmemE _ _).mpr hw2'⟩⟩
  have hdisjE : ∀ i j : Fin len, i ≠ j →
      ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val = len - 1) ∨ (j.val = 0 ∧ i.val = len - 1)) →
      Disjoint (E i) (E j) := by
    intro i j hij hnc
    rw [Finset.disjoint_left]
    intro w hwi hwj
    have hwiH : w.val ∈ H.edge (pd.vertex i.castSucc) := (hmemE i w).mp hwi
    have hwjH : w.val ∈ H.edge (pd.vertex j.castSucc) := (hmemE j w).mp hwj
    have hne : pd.vertex i.castSucc ≠ pd.vertex j.castSucc := by
      intro hEq
      rcases pd.vertex_distinct i.castSucc j.castSucc hEq with h | h | h
      · have hv : i.val = j.val := by
          have h2 := congrArg Fin.val h
          exact h2
        exact hij (Fin.ext hv)
      · have hv := congrArg Fin.val h.2
        simp only [Fin.val_last, Fin.val_castSucc] at hv
        have := j.isLt
        omega
      · have hv := congrArg Fin.val h.1
        simp only [Fin.val_last, Fin.val_castSucc] at hv
        have := i.isLt
        omega
    obtain ⟨p, hpi, hpj⟩ := exists_lineGraph_edge hne
      ⟨w.val, Finset.mem_inter.mpr ⟨hwiH, hwjH⟩⟩
    exact hno i j hij hnc ⟨p, hpi, hpj⟩
  exact no_cycle_of_subtrees hΓ len E (by omega) hEne hconnE hconsecE hdisjE


end FinsetViews

end MultiHypergraph

end Bretto

/-! ## Dirac's theorems for chordal simple graphs (adapted; placed in Chapter 2
with chordality, consumed by Theorems 2.2 and 4.8)

Adapted proof text from PaperLib (`google-deepmind/formal-papers`),
`PaperLib/Combinatorics/SimpleGraph/Chordal/Defs.lean` and
`PaperLib/Combinatorics/SimpleGraph/Chordal/Elimination.lean` at commit
`73c76b4ba5589d4214cc55baeacc7d3984d29c86` (tag `v4.36.0`), Apache License
2.0 (see `research/library/formal-papers/LICENSE`). Modifications: only the
`IsChordal` definition, its hereditariness under induced subgraphs, vertex
separators, simplicial vertices, Dirac's minimal-separator-is-a-clique
theorem and Dirac's simplicial-vertex theorem are adapted (perfect
elimination orderings, disjoint sums and cycle-graph embeddings are
omitted); the vertex-type variable is renamed. The Bretto-carrier bridge
and the perfection induction that consume `exists_isSimplicial` live in
`Bretto/Chapter4/Basic.lean` and are original to this formalisation. -/

namespace SimpleGraph

variable {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}

/-! ### Chordal graphs and hereditary constructions -/

/-- A simple graph `G` is chordal (or triangulated) if no simple cycle of length at least `4` in `G`
is chordless. -/
def IsChordal (G : SimpleGraph α) : Prop :=
  ∀ ⦃u : α⦄ ⦃c : G.Walk u u⦄, c.IsCycle → 4 ≤ c.length → ¬ c.IsChordless

/-- Definitional expansion of `SimpleGraph.IsChordal`. -/
lemma isChordal_def (G : SimpleGraph α) :
    G.IsChordal = ∀ ⦃u : α⦄ ⦃c : G.Walk u u⦄, c.IsCycle → 4 ≤ c.length → ¬ c.IsChordless := rfl

-- `@[simp]` omitted on `isChordal_iff` so `isChordal_bot` and `isChordal_top` stay in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsChordal`. -/
@[grind =]
theorem isChordal_iff :
    G.IsChordal ↔ ∀ ⦃u : α⦄ ⦃c : G.Walk u u⦄, c.IsCycle → 4 ≤ c.length → ¬ c.IsChordless :=
  Iff.rfl

/-- A simple graph `G` is chordal if and only if every simple cycle of length at least `4` in `G`
possesses a chord. -/
theorem isChordal_iff_exists_isChord :
    G.IsChordal ↔ ∀ ⦃u : α⦄ ⦃c : G.Walk u u⦄, c.IsCycle → 4 ≤ c.length → ∃ e, c.IsChord e := by
  simp only [isChordal_iff, Walk.IsChordless, not_forall, Classical.not_not]

/-- A simple graph `G` is chordal if and only if every chordless simple cycle in `G` has length
`3`. -/
theorem isChordal_iff_forall_isChordless_length_eq_three :
    G.IsChordal ↔ ∀ ⦃u : α⦄ ⦃c : G.Walk u u⦄, c.IsCycle → c.IsChordless → c.length = 3 := by
  refine ⟨fun hG u c hc hcl ↦ ?_, fun h u c hc hlen hcl ↦ ?_⟩
  · have h3 : 3 ≤ c.length := hc.three_le_length
    by_contra hne
    exact hG hc (by omega) hcl
  · have h3 := h hc hcl
    omega
/-- In a simple cycle of length at least `4`, the edge between `c.getVert 0`
and `c.getVert 2` does not appear among the traversed edges of `c`, and its
endpoints are distinct. (Adapted from PaperLib `Defs.lean`.) -/
theorem isCycle_getVert_zero_two_notMem_edges {u : α} {c : G.Walk u u}
    (hc : c.IsCycle) (hlen : 4 ≤ c.length) :
    u ≠ c.getVert 2 ∧ s(u, c.getVert 2) ∉ c.edges := by
  have hne : u ≠ c.getVert 2 := by
    intro heq
    have := (hc.getVert_endpoint_iff (i := 2) (by omega)).mp heq.symm
    omega
  refine ⟨hne, fun hmem ↦ ?_⟩
  rcases hc.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hmem with hsnd | hpen
  · have : (2 : ℕ) = 1 := hc.getVert_injOn' (by simp; omega) (by simp; omega) hsnd
    omega
  · have : (2 : ℕ) = c.length - 1 := hc.getVert_injOn' (by simp; omega) (by simp) hpen
    omega

/-- Induced graph embeddings preserve and reflect chordlessness of walks. -/
private lemma Embedding.isChordless_map_iff (f : G ↪g H) {u v : α} {p : G.Walk u v} :
    (p.map f.toHom).IsChordless ↔ p.IsChordless := by
  simp only [Walk.isChordless_iff_forall_mem_edges, Walk.support_map, Walk.edges_map,
    List.mem_map]
  constructor
  · intro h x y hx hy hadj
    have hmem := h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (f.map_adj_iff.2 hadj)
    rcases hmem with ⟨e, he, heq⟩
    induction e with | h a b =>
    have hab : s(a, b) = s(x, y) := Sym2.map.injective f.injective heq
    exact hab ▸ he
  · rintro h _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hadj
    exact ⟨s(x, y), h hx hy (f.map_adj_iff.1 hadj), rfl⟩

/-- Pulling back along an induced graph embedding `G ↪g H` preserves chordality. -/
theorem Embedding.isChordal (f : G ↪g H) (hH : H.IsChordal) : G.IsChordal := by
  intro u c hc hlen hcl
  have hc' : (c.map f.toHom).IsCycle := hc.map f.injective
  have hlen' : 4 ≤ (c.map f.toHom).length := by simpa using hlen
  exact hH hc' hlen' ((f.isChordless_map_iff).2 hcl)

/-- Chordality is hereditary: every induced subgraph `G.induce S` of a chordal graph `G` is
chordal. -/
theorem IsChordal.induce (hG : G.IsChordal) (S : Set α) : (G.induce S).IsChordal :=
  (Embedding.induce S).isChordal hG

/-- A subset `S ⊆ α` is a `u`–`v` vertex separator in `G` if `u ∉ S`, `v ∉ S`, and every walk from
`u` to `v` in `G` meets `S`. -/
def IsVertexSep (G : SimpleGraph α) (u v : α) (S : Set α) : Prop :=
  u ∉ S ∧ v ∉ S ∧ ∀ p : G.Walk u v, ∃ w ∈ p.support, w ∈ S

/-- Definitional expansion of `SimpleGraph.IsVertexSep`. -/
lemma isVertexSep_def (G : SimpleGraph α) (u v : α) (S : Set α) :
    G.IsVertexSep u v S = (u ∉ S ∧ v ∉ S ∧ ∀ p : G.Walk u v, ∃ w ∈ p.support, w ∈ S) := rfl

/-- Logical characterization of `SimpleGraph.IsVertexSep`. -/
@[simp, grind =]
theorem isVertexSep_iff {u v : α} {S : Set α} :
    G.IsVertexSep u v S ↔ u ∉ S ∧ v ∉ S ∧ ∀ p : G.Walk u v, ∃ w ∈ p.support, w ∈ S :=
  Iff.rfl

/-- Separated vertices are distinct. -/
theorem IsVertexSep.ne {u v : α} {S : Set α} (h : G.IsVertexSep u v S) : u ≠ v := by
  rintro rfl
  obtain ⟨w, hw, hwS⟩ := h.2.2 .nil
  rw [Walk.support_nil, List.mem_singleton] at hw
  exact h.1 (hw ▸ hwS)

/-- Separated vertices are non-adjacent in `G`. -/
theorem IsVertexSep.not_adj {u v : α} {S : Set α} (h : G.IsVertexSep u v S) : ¬ G.Adj u v := by
  intro hadj
  obtain ⟨w, hw, hwS⟩ := h.2.2 hadj.toWalk
  simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact h.1 hwS
  · exact h.2.1 hwS

/-- Vertex separation is symmetric in `u` and `v`. -/
@[symm]
theorem IsVertexSep.symm {u v : α} {S : Set α} (h : G.IsVertexSep u v S) : G.IsVertexSep v u S := by
  refine ⟨h.2.1, h.1, fun p ↦ ?_⟩
  obtain ⟨w, hw, hwS⟩ := h.2.2 p.reverse
  exact ⟨w, by simpa using hw, hwS⟩

/-- Any super-subset `T ⊇ S` avoiding `u` and `v` of a `u`–`v` vertex separator `S` is also a
`u`–`v` vertex separator. -/
theorem IsVertexSep.mono {u v : α} {S T : Set α} (h : G.IsVertexSep u v S) (hST : S ⊆ T)
    (hu : u ∉ T) (hv : v ∉ T) : G.IsVertexSep u v T :=
  ⟨hu, hv, fun p ↦ let ⟨w, hw, hwS⟩ := h.2.2 p; ⟨w, hw, hST hwS⟩⟩

/-- For any distinct non-adjacent vertices `u, v : α`, `α \ {u, v}` is a `u`–`v` vertex separator
in `G`. -/
theorem isVertexSep_compl_pair {u v : α} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.IsVertexSep u v ({u, v}ᶜ : Set α) := by
  refine ⟨by simp, by simp, fun p ↦ ?_⟩
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ hadj q =>
    cases q with
    | nil => exact (hnadj hadj).elim
    | cons _ _ =>
      refine ⟨w, by simp, ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hadj.ne', fun hwv ↦ hnadj (hwv ▸ hadj)⟩

/-- A subset `S ⊆ α` is an inclusion-minimal `u`–`v` vertex separator in `G` if `S` is a `u`–`v`
vertex separator and no proper subset of `S` separates `u` and `v`. -/
def IsMinVertexSep (G : SimpleGraph α) (u v : α) (S : Set α) : Prop :=
  G.IsVertexSep u v S ∧ ∀ ⦃T : Set α⦄, T ⊆ S → G.IsVertexSep u v T → T = S

/-- Definitional expansion of `SimpleGraph.IsMinVertexSep`. -/
lemma isMinVertexSep_def (G : SimpleGraph α) (u v : α) (S : Set α) :
    G.IsMinVertexSep u v S =
      (G.IsVertexSep u v S ∧ ∀ ⦃T : Set α⦄, T ⊆ S → G.IsVertexSep u v T → T = S) := rfl

/-- Logical characterization of `SimpleGraph.IsMinVertexSep`. -/
@[simp, grind =]
theorem isMinVertexSep_iff {u v : α} {S : Set α} :
    G.IsMinVertexSep u v S ↔
      G.IsVertexSep u v S ∧ ∀ ⦃T : Set α⦄, T ⊆ S → G.IsVertexSep u v T → T = S :=
  Iff.rfl

/-- Inclusion-minimal vertex separation is symmetric in `u` and `v`. -/
@[symm]
theorem IsMinVertexSep.symm {u v : α} {S : Set α} (h : G.IsMinVertexSep u v S) :
    G.IsMinVertexSep v u S :=
  ⟨h.1.symm, fun _ hTS hT ↦ h.2 hTS hT.symm⟩

/-- Every finite `u`–`v` vertex separator `S₀` contains an inclusion-minimal `u`–`v` vertex
separator `S ⊆ S₀`. -/
theorem exists_subset_isMinVertexSep {u v : α} {S₀ : Set α} (hfin : S₀.Finite)
    (hsep : G.IsVertexSep u v S₀) :
    ∃ S ⊆ S₀, G.IsMinVertexSep u v S := by
  classical
  obtain ⟨F₀, rfl⟩ := hfin.exists_finset_coe
  clear hfin
  induction F₀ using Finset.strongInduction with
  | H F ih =>
    by_cases hmin : ∀ ⦃T : Set α⦄, T ⊆ (F : Set α) → G.IsVertexSep u v T → T = (F : Set α)
    · exact ⟨F, Set.Subset.rfl, hsep, hmin⟩
    · push Not at hmin
      obtain ⟨T, hTF, hTsep, hTne⟩ := hmin
      have hTfin : T.Finite := F.finite_toSet.subset hTF
      obtain ⟨F', rfl⟩ := hTfin.exists_finset_coe
      have hssub : F' ⊂ F := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.coe_subset.mp hTF, fun heq ↦ hTne (heq ▸ rfl)⟩
      obtain ⟨S, hSF', hSmin⟩ := ih F' hssub hTsep
      exact ⟨S, hSF'.trans hTF, hSmin⟩

/-- On a finite vertex type, any pair of distinct non-adjacent vertices `u, v : α` possesses an
inclusion-minimal `u`–`v` vertex separator. -/
theorem exists_isMinVertexSep_of_ne_of_not_adj [Finite α] {u v : α} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) : ∃ S : Set α, G.IsMinVertexSep u v S := by
  obtain ⟨S, -, hS⟩ := exists_subset_isMinVertexSep (Set.toFinite _)
    (G.isVertexSep_compl_pair hne hnadj)
  exact ⟨S, hS⟩

/-- A vertex `v : α` is simplicial in `G` if its open neighborhood `G.neighborSet v` is a clique in
`G`. -/
def IsSimplicial (G : SimpleGraph α) (v : α) : Prop :=
  G.IsClique (G.neighborSet v)

/-- Definitional expansion of `SimpleGraph.IsSimplicial`. -/
lemma isSimplicial_def (G : SimpleGraph α) (v : α) :
    G.IsSimplicial v = G.IsClique (G.neighborSet v) := rfl

-- `@[simp]` omitted on `isSimplicial_iff` so `isSimplicial_top` and `isSimplicial_bot` stay in
-- `simpNF`.
/-- Logical characterization of `SimpleGraph.IsSimplicial`. -/
@[grind =]
theorem isSimplicial_iff {v : α} :
    G.IsSimplicial v ↔ G.IsClique (G.neighborSet v) :=
  Iff.rfl

/-- Every vertex of the complete graph `⊤` is simplicial. -/
@[simp]
theorem isSimplicial_top (v : α) : (⊤ : SimpleGraph α).IsSimplicial v :=
  IsClique.top _

/-- Every vertex of the edgeless graph `⊥` is simplicial. -/
@[simp]
theorem isSimplicial_bot (v : α) : (⊥ : SimpleGraph α).IsSimplicial v := by
  simp [IsSimplicial]

section MinimalSeparators

/-! ### Dirac's minimal vertex separator theorem -/

private lemma sep_reach_disjoint_and_not_adj {u v : α} {S : Set α} (hsep : G.IsVertexSep u v S)
    {a b : α} (ha : a ∈ {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ w ∈ r.support, w ∉ S})
    (hb : b ∈ {z | z ∉ S ∧ ∃ r : G.Walk v z, ∀ w ∈ r.support, w ∉ S}) :
    a ≠ b ∧ ¬ G.Adj a b := by
  rcases ha with ⟨-, ra, hra⟩; rcases hb with ⟨-, rb, hrb⟩
  refine ⟨fun h ↦ ?_, fun hadj ↦ ?_⟩
  · subst h; obtain ⟨w, hw, hwS⟩ := hsep.2.2 (ra.append rb.reverse)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
    exact hw.elim (fun h ↦ hra w h hwS) (fun h ↦ hrb w h hwS)
  · obtain ⟨w, hw, hwS⟩ := hsep.2.2 (ra.append (Walk.cons hadj rb.reverse))
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
      Walk.support_reverse, List.mem_reverse] at hw
    exact hw.elim (fun h ↦ hra w h hwS) fun h ↦
      h.elim (fun h ↦ hra w (h ▸ ra.end_mem_support) hwS) (fun h ↦ hrb w h hwS)

private lemma exists_walk_internal_mem_of_isMinVertexSep {u v x y : α} {S : Set α}
    (hS : G.IsMinVertexSep u v S) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ p : G.Walk x y, ∀ z ∈ p.support,
      z = x ∨ z = y ∨ z ∈ {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ w ∈ r.support, w ∉ S} := by
  classical
  have path_to {t : α} (ht : t ∈ S) :
      ∃ p : G.Walk u t, p.IsPath ∧ ∀ z ∈ p.support, z = t ∨ z ∉ S := by
    have hwalk : ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∉ S \ {t} := by
      by_contra! hall
      exact ((Set.mem_sdiff t).mp (hS.2 Set.sdiff_subset
        ⟨fun h ↦ hS.1.1 h.1, fun h ↦ hS.1.2.1 h.1, hall⟩ ▸ ht)).2 rfl
    obtain ⟨w, hw⟩ := hwalk; obtain ⟨z, hz, hzS⟩ := hS.1.2.2 w
    have htw : t ∈ w.support := (by_contra fun hne ↦ hw z hz ⟨hzS, hne⟩) ▸ hz
    refine ⟨(w.takeUntil t htw).bypass, (w.takeUntil t htw).bypass_isPath, fun a ha ↦ ?_⟩
    have haw := w.support_takeUntil_subset_support htw
      ((w.takeUntil t htw).support_bypass_subset_support ha)
    exact em (a = t) |>.imp_right fun hat haS ↦ hw a haw ⟨haS, hat⟩
  have step {t : α} (ht : t ∈ S) {p : G.Walk u t} (hp : p.IsPath)
      (hps : ∀ z ∈ p.support, z = t ∨ z ∉ S) {z : α} (hz : z ∈ p.support) :
      z = t ∨ z ∈ {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ w ∈ r.support, w ∉ S} :=
    (hps z hz).imp_right fun hznotS ↦ ⟨hznotS, p.takeUntil z hz, fun w hw ↦
      (hps w (p.support_takeUntil_subset_support hz hw)).resolve_left fun hwt ↦
        Walk.endpoint_notMem_support_takeUntil hp hz (fun h ↦ hznotS (h ▸ ht)) (hwt ▸ hw)⟩
  obtain ⟨px, hpx_path, hpx⟩ := path_to hx; obtain ⟨py, hpy_path, hpy⟩ := path_to hy
  refine ⟨px.reverse.append py, fun z hz ↦ ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
  exact hz.elim (fun hzx ↦ (step hx hpx_path hpx hzx).imp_right .inr)
    (fun hzy ↦ .inr (step hy hpy_path hpy hzy))

private lemma exists_shortest_walk_internal_mem {C : Set α} {x y : α} (hne : x ≠ y)
    (hnadj : ¬ G.Adj x y) (hex : ∃ p : G.Walk x y, ∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ C) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.IsChordless ∧ 2 ≤ p.length ∧
      (∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ C) ∧ (∀ z ∈ p.support.tail, z = y ∨ z ∈ C) := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ p : G.Walk x y, p.length = n ∧
    ∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ C
  obtain ⟨p₀, hp₀⟩ := hex
  have hP0 : ∃ n, P n := ⟨p₀.length, p₀, rfl, hp₀⟩
  obtain ⟨p, hplen, hpsupp⟩ : P (Nat.find hP0) := Nat.find_spec hP0
  have hmin : ∀ q : G.Walk x y,
      (∀ z ∈ q.support, z = x ∨ z = y ∨ z ∈ C) → p.length ≤ q.length :=
    fun q hq ↦ hplen ▸ Nat.find_min' hP0 ⟨q, rfl, hq⟩
  have hp_path : p.IsPath := p.bypass_eq_self_iff_isPath.mp (p.length_le_bypass_length_iff.mp
    (hmin p.bypass fun z hz ↦ hpsupp z (p.support_bypass_subset_support hz)))
  have hp_len : 2 ≤ p.length := by
    rcases p with _ | ⟨hadj, _ | _⟩
    · exact (hne rfl).elim
    · exact (hnadj hadj).elim
    · simp
  have hstart_tail : x ∉ p.support.tail := by
    have hnodup : p.support.Nodup := hp_path.support_nodup
    rw [← Walk.cons_tail_support] at hnodup
    exact (List.nodup_cons.mp hnodup).1
  refine ⟨p, hp_path, ?_, hp_len, hpsupp,
    fun z hz ↦ (hpsupp z (List.mem_of_mem_tail hz)).resolve_left
      fun hzx ↦ hstart_tail (hzx ▸ hz)⟩
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro a b ha hb hadj
  by_contra hnotMem
  obtain ⟨ia, hia_eq, hia_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  obtain ⟨ib, hib_eq, hib_le⟩ := Walk.mem_support_iff_exists_getVert.mp hb
  wlog hle : ia ≤ ib generalizing a b ia ib
  · rw [Sym2.eq_swap] at hnotMem
    exact this hb ha hadj.symm hnotMem ib hib_eq hib_le ia hia_eq hia_le (by omega)
  have hlt : ia + 1 < ib := by
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · exact (hadj.ne (hia_eq.symm.trans hib_eq)).elim
    · by_cases heq : ia + 1 = ib
      · exact (hnotMem (hia_eq ▸ hib_eq ▸ heq ▸
          p.mk_mem_edges_iff_exists.mpr ⟨ia, by omega, rfl⟩)).elim
      · omega
  let q : G.Walk x y :=
    ((p.take ia).copy rfl hia_eq).append (Walk.cons hadj ((p.drop ib).copy hib_eq rfl))
  have hq_supp : ∀ z ∈ q.support, z = x ∨ z = y ∨ z ∈ C := fun z hz ↦ by
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hz
    rcases hz with hz1 | hza | hz2
    · exact hpsupp z ((p.isSubwalk_take ia).support_subset (by simpa using hz1))
    · exact hza ▸ hpsupp a ha
    · exact hpsupp z ((p.isSubwalk_drop ib).support_subset (by simpa using hz2))
  have hq_len : q.length < p.length := by
    simp only [q, Walk.length_append, Walk.length_cons, Walk.length_copy, Walk.take_length,
      Walk.drop_length]; omega
  exact absurd (hmin q hq_supp) (by omega)

/-- **Dirac's Minimal Vertex Separator Theorem (forward direction)**: in any chordal simple graph
`G` on an arbitrary (possibly infinite) vertex set `α`, every inclusion-minimal `u`–`v` vertex
separator `S` is a clique in `G`. -/
theorem IsChordal.isClique_of_isMinVertexSep (hG : G.IsChordal) {u v : α} {S : Set α}
    (hS : G.IsMinVertexSep u v S) : G.IsClique S := by
  intro x hx y hy hne
  by_contra hnadj
  let Cu : Set α := {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ w ∈ r.support, w ∉ S}
  let Cv : Set α := {z | z ∉ S ∧ ∃ r : G.Walk v z, ∀ w ∈ r.support, w ∉ S}
  have hCuCv := fun a (ha : a ∈ Cu) b (hb : b ∈ Cv) ↦ sep_reach_disjoint_and_not_adj hS.1 ha hb
  obtain ⟨p1, hp1_path, hp1_cl, hp1_len, hp1_supp, hp1_tail⟩ :=
    exists_shortest_walk_internal_mem (C := Cu) hne hnadj
      (exists_walk_internal_mem_of_isMinVertexSep hS hx hy)
  obtain ⟨p2, hp2_path, hp2_cl, hp2_len, hp2_supp, hp2_tail⟩ :=
    exists_shortest_walk_internal_mem (C := Cv) hne.symm (fun h ↦ hnadj h.symm)
      (exists_walk_internal_mem_of_isMinVertexSep hS.symm hy hx)
  have hdisj : p1.support.tail.Disjoint p2.support.tail := fun z hz1 hz2 ↦ by
    rcases hp1_tail z hz1 with rfl | hzCu <;> rcases hp2_tail z hz2 with hzx | hzCv
    · exact hne hzx.symm
    · exact hzCv.1 hy
    · exact hzCu.1 (hzx ▸ hx)
    · exact (hCuCv z hzCu z hzCv).1 rfl
  refine hG (hp1_path.isCycle_append hp2_path hdisj (.inl (by omega)))
    (by rw [Walk.length_append]; omega)
    (Walk.isChordless_iff_forall_mem_edges.mpr fun a b ha hb hadj ↦ ?_)
  rw [Walk.edges_append, List.mem_append]; rw [Walk.mem_support_append_iff] at ha hb
  have mem1 {z : α} (hz1 : z ∈ p1.support) (hz2 : z ∉ p2.support) : z ∈ Cu :=
    (hp1_supp z hz1).elim (fun h ↦ (hz2 (h ▸ p2.end_mem_support)).elim)
      (fun h ↦ h.elim (fun h' ↦ (hz2 (h' ▸ p2.start_mem_support)).elim) id)
  have mem2 {z : α} (hz2 : z ∈ p2.support) (hz1 : z ∉ p1.support) : z ∈ Cv :=
    (hp2_supp z hz2).elim (fun h ↦ (hz1 (h ▸ p1.end_mem_support)).elim)
      (fun h ↦ h.elim (fun h' ↦ (hz1 (h' ▸ p1.start_mem_support)).elim) id)
  by_cases ha1 : a ∈ p1.support <;> by_cases hb1 : b ∈ p1.support
  · exact .inl (hp1_cl.mem_edges ha1 hb1 hadj)
  · exact (em (a ∈ p2.support)).elim
      (fun ha2 ↦ .inr (hp2_cl.mem_edges ha2 (hb.resolve_left hb1) hadj))
      fun ha2 ↦ ((hCuCv a (mem1 ha1 ha2) b (mem2 (hb.resolve_left hb1) hb1)).2 hadj).elim
  · exact (em (b ∈ p2.support)).elim
      (fun hb2 ↦ .inr (hp2_cl.mem_edges (ha.resolve_left ha1) hb2 hadj))
      fun hb2 ↦ ((hCuCv b (mem1 hb1 hb2) a (mem2 (ha.resolve_left ha1) ha1)).2 hadj.symm).elim
  · exact .inr (hp2_cl.mem_edges (ha.resolve_left ha1) (hb.resolve_left hb1) hadj)

/-- **Dirac's Minimal Vertex Separator Characterization**: a simple graph `G` on a finite vertex
type `α` is chordal if and only if every inclusion-minimal `u`–`v` vertex separator in `G` is a
clique. -/
theorem isChordal_iff_forall_isMinVertexSep_isClique [Finite α] :
    G.IsChordal ↔ ∀ ⦃u v : α⦄ ⦃S : Set α⦄, G.IsMinVertexSep u v S → G.IsClique S := by
  refine ⟨fun hG u v S hS ↦ hG.isClique_of_isMinVertexSep hS, fun h u c hc hlen hcl ↦ ?_⟩
  obtain ⟨hne02, hnotMem02⟩ := isCycle_getVert_zero_two_notMem_edges hc hlen
  obtain ⟨S, hS⟩ := G.exists_isMinVertexSep_of_ne_of_not_adj hne02 fun hadj ↦
    hnotMem02 (hcl.mem_edges c.start_mem_support (c.getVert_mem_support 2) hadj)
  have hadj01 : G.Adj u (c.getVert 1) := by simpa using c.adj_getVert_succ (i := 0) (by omega)
  obtain ⟨w1, hw1, hw1S⟩ := hS.1.2.2 (.cons hadj01 (.cons (c.adj_getVert_succ (by omega)) .nil))
  have hx1S : c.getVert 1 ∈ S := by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at hw1
    rcases hw1 with rfl | rfl | rfl | hnil
    · exact (hS.1.1 hw1S).elim
    · exact hw1S
    · exact (hS.1.2.1 hw1S).elim
    · exact (List.not_mem_nil hnil).elim
  obtain ⟨w2, hw2, hw2S⟩ := (IsVertexSep.symm hS.1).2.2 (c.drop 2)
  obtain ⟨i2, hi2_eq, hi2_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw2
  have hlen2 : (c.drop 2).length = c.length - 2 := Walk.drop_length c 2
  have hw2_vert : w2 = c.getVert (2 + i2) := hi2_eq.symm.trans (c.drop_getVert 2 i2)
  have hi2_pos : 0 < i2 ∧ i2 < c.length - 2 := ⟨by
      by_contra h0; exact hS.1.2.1 (by simpa [hw2_vert, show i2 = 0 by omega] using hw2S), by
      by_contra hl; exact hS.1.1 (by simpa [hw2_vert, show 2 + i2 = c.length by omega] using hw2S)⟩
  have hne1j : c.getVert 1 ≠ c.getVert (2 + i2) := fun heq ↦ by
    have := hc.getVert_injOn' (by simp; omega) (by simp; omega) heq; omega
  obtain ⟨k, hk, heq⟩ := c.mk_mem_edges_iff_exists.mp (hcl.mem_edges (c.getVert_mem_support 1)
    (c.getVert_mem_support (2 + i2)) (h hS hx1S (hw2_vert ▸ hw2S) hne1j))
  rcases Sym2.eq_iff.mp heq with ⟨hk1, hkj⟩ | ⟨hkj, hk1⟩
  · rw [hc.getVert_injOn' (by simp; omega) (by simp; omega) hk1] at hkj
    have := hc.getVert_injOn' (by simp; omega) (by simp; omega) hkj; omega
  · rw [hc.getVert_injOn' (by simp; omega) (by simp; omega) hkj] at hk1
    by_cases hlast : 2 + i2 + 1 = c.length
    · rw [hlast, c.getVert_length] at hk1
      have := hc.getVert_injOn' (by simp) (by simp; omega) (c.getVert_zero.trans hk1); omega
    · have := hc.getVert_injOn' (by simp; omega) (by simp; omega) hk1; omega

end MinimalSeparators

section SimplicialAndPEO

variable {α : Type*} {G : SimpleGraph α}

/-! ### Simplicial vertices and perfect elimination orderings -/

private lemma exists_isSimplicial_mem_of_component {u : α} {S : Set α} (hScl : G.IsClique S)
    (Cu : Set α) (hCu_def : Cu = {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ w ∈ r.support, w ∉ S})
    (huCu : u ∈ Cu)
    (hrec : (G.induce (Cu ∪ S) = ⊤) ∨ ∃ a b : ↥(Cu ∪ S), a ≠ b ∧
      ¬ (G.induce (Cu ∪ S)).Adj a b ∧ (G.induce (Cu ∪ S)).IsSimplicial a ∧
      (G.induce (Cu ∪ S)).IsSimplicial b) : ∃ s ∈ Cu, G.IsSimplicial s := by
  have hN : ∀ x ∈ Cu, G.neighborSet x ⊆ Cu ∪ S := fun x hx y hxy ↦ by
    by_cases hyS : y ∈ S
    · exact .inr hyS
    · rw [hCu_def] at hx ⊢; obtain ⟨_, rx, hrx⟩ := hx
      have hadj : G.Adj x y := hxy
      refine .inl ⟨hyS, rx.concat hadj, fun w hw ↦ ?_⟩
      rw [rx.concat_eq_append hadj, Walk.mem_support_append_iff, Walk.support_cons,
        Walk.support_nil] at hw
      rcases hw with hwx | hwxy
      · exact hrx w hwx
      · simp only [List.mem_cons] at hwxy
        rcases hwxy with rfl | rfl | hnil
        · exact hrx w rx.end_mem_support
        · exact hyS
        · exact (List.not_mem_nil hnil).elim
  have hlift (x : ↥(Cu ∪ S)) (hxCu : x.1 ∈ Cu) (hxs : (G.induce (Cu ∪ S)).IsSimplicial x) :
      G.IsSimplicial x.1 := fun a ha b hb hne ↦
    hxs (x := ⟨a, hN x.1 hxCu ha⟩) ha (y := ⟨b, hN x.1 hxCu hb⟩) hb (Subtype.coe_ne_coe.mp hne)
  rcases hrec with htop | ⟨a, b, hne, hnadj, hsa, hsb⟩
  · refine ⟨u, huCu, fun x hx y hy hne ↦ ?_⟩
    have hadj : (G.induce (Cu ∪ S)).Adj ⟨x, hN u huCu hx⟩ ⟨y, hN u huCu hy⟩ := by
      rw [htop, top_adj]; exact Subtype.coe_ne_coe.mp hne
    exact hadj
  · by_cases haCu : a.1 ∈ Cu
    · exact ⟨a.1, haCu, hlift a haCu hsa⟩
    · by_cases hbCu : b.1 ∈ Cu
      · exact ⟨b.1, hbCu, hlift b hbCu hsb⟩
      · exact (hnadj (hScl (a.2.resolve_left haCu) (b.2.resolve_left hbCu)
          (Subtype.coe_ne_coe.mpr hne))).elim

private lemma exists_two_not_adj_isSimplicial_aux :
    ∀ n : ℕ, ∀ {β : Type*} [Finite β] (H : SimpleGraph β), Nat.card β = n → H.IsChordal → H ≠ ⊤ →
      ∃ s₁ s₂ : β, s₁ ≠ s₂ ∧ ¬ H.Adj s₁ s₂ ∧ H.IsSimplicial s₁ ∧ H.IsSimplicial s₂ := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro β _ H hn hH hne; classical
    let _ : Fintype β := Fintype.ofFinite β
    obtain ⟨u, v, huv_ne, huv_nadj⟩ := ne_top_iff_exists_not_adj.mp hne
    obtain ⟨S, hS⟩ := H.exists_isMinVertexSep_of_ne_of_not_adj huv_ne huv_nadj
    have hScl : H.IsClique S := hH.isClique_of_isMinVertexSep hS
    let Cu : Set β := {z | z ∉ S ∧ ∃ r : H.Walk u z, ∀ w ∈ r.support, w ∉ S}
    let Cv : Set β := {z | z ∉ S ∧ ∃ r : H.Walk v z, ∀ w ∈ r.support, w ∉ S}
    have huCu : u ∈ Cu := ⟨hS.1.1, .nil, by simp [hS.1.1]⟩
    have hvCv : v ∈ Cv := ⟨hS.1.2.1, .nil, by simp [hS.1.2.1]⟩
    have hCuCv := fun a (ha : a ∈ Cu) b (hb : b ∈ Cv) ↦ sep_reach_disjoint_and_not_adj hS.1 ha hb
    have card_lt {C : Set β} {w : β} (hw : w ∉ C ∪ S) : Nat.card ↥(C ∪ S) < n := by
      rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : ↥(C ∪ S) → β)
        Subtype.coe_injective (by rwa [Subtype.range_coe])
    have hcard_u := card_lt (C := Cu) (w := v) fun h ↦
      h.elim (fun hvCu ↦ (hCuCv v hvCu v hvCv).1 rfl) hS.1.2.1
    have hcard_v := card_lt (C := Cv) (w := u) fun h ↦
      h.elim (fun huCv ↦ (hCuCv u huCu u huCv).1 rfl) hS.1.1
    obtain ⟨s₁, hs₁Cu, hs₁⟩ := exists_isSimplicial_mem_of_component hScl Cu rfl huCu
      (em _ |>.imp_right fun htop ↦ ih _ hcard_u (H.induce (Cu ∪ S)) rfl (hH.induce _) htop)
    obtain ⟨s₂, hs₂Cv, hs₂⟩ := exists_isSimplicial_mem_of_component hScl Cv rfl hvCv
      (em _ |>.imp_right fun htop ↦ ih _ hcard_v (H.induce (Cv ∪ S)) rfl (hH.induce _) htop)
    exact ⟨s₁, s₂, (hCuCv s₁ hs₁Cu s₂ hs₂Cv).1, (hCuCv s₁ hs₁Cu s₂ hs₂Cv).2, hs₁, hs₂⟩

/-- **Dirac's Simplicial-Vertex Theorem**: every non-complete chordal simple graph on a finite
vertex type `α` possesses at least two distinct, non-adjacent simplicial vertices. -/
theorem IsChordal.exists_two_not_adj_isSimplicial_of_ne_top [Finite α] (hG : G.IsChordal)
    (hne : G ≠ ⊤) :
    ∃ s₁ s₂ : α, s₁ ≠ s₂ ∧ ¬ G.Adj s₁ s₂ ∧ G.IsSimplicial s₁ ∧ G.IsSimplicial s₂ :=
  exists_two_not_adj_isSimplicial_aux (Nat.card α) G rfl hG hne

/-- Every chordal simple graph on a nonempty finite vertex type possesses at least one simplicial
vertex. -/
theorem IsChordal.exists_isSimplicial [Finite α] [Nonempty α] (hG : G.IsChordal) :
    ∃ s : α, G.IsSimplicial s := by
  by_cases htop : G = ⊤
  · exact htop ▸ ⟨Classical.arbitrary α, isSimplicial_top _⟩
  · obtain ⟨s₁, -, -, -, hs₁, -⟩ := hG.exists_two_not_adj_isSimplicial_of_ne_top htop
    exact ⟨s₁, hs₁⟩

end SimplicialAndPEO

end SimpleGraph

namespace Bretto

namespace MultiHypergraph

universe u v

variable {V : Type u} {ι : Type v} [Fintype ι]

section FinsetViews

variable [DecidableEq V]

/-- Bretto chordality of a graph transfers to chordality (in the adapted
PaperLib sense) of its associated simple graph. A cycle walk in
`graphOfHypergraph Γ` is a `PathData` cycle in `Γ`; a Bretto chord between
two nonconsecutive cycle vertices is a chord of the walk. -/
theorem IsChordal.graphOfHypergraph_isChordal {Γ : MultiHypergraph V ι}
    (hΓ : Γ.IsGraph) (hch : Γ.IsChordal) :
    (graphOfHypergraph Γ).IsChordal := by
  classical
  intro u c hc hlen hcl
  -- The cycle walk as a Bretto `PathData`.
  have hex : ∀ t : Fin c.length, ∃ i, Γ.edge i =
      {(c.getVert t.val).val, (c.getVert (t.val + 1)).val} := by
    intro t
    exact (c.adj_getVert_succ (show t.val + 1 ≤ c.length by omega)).2
  choose edgeAt hedge using hex
  have hget_inj : ∀ {i j : ℕ}, i ≤ c.length - 1 → j ≤ c.length - 1 →
      c.getVert i = c.getVert j → i = j :=
    fun hi hj h => hc.getVert_injOn' hi hj h
  have hget_end : ∀ {i : ℕ}, i ≤ c.length → c.getVert i = u → i = 0 ∨ i = c.length :=
    fun hi h => (hc.getVert_endpoint_iff hi).mp h
  set pd : Γ.PathData u.val u.val c.length :=
    { vertex := fun t => (c.getVert t.val).val
      edgeAt := edgeAt
      vertex_zero := by simp
      vertex_last := by simp
      mem_edge := by
        intro t
        rw [hedge t]
        exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)⟩
      vertex_distinct := by
        intro a b hab
        have hsub : c.getVert a.val = c.getVert b.val := Subtype.ext hab
        by_cases ha : a.val = c.length
        · by_cases hb : b.val = c.length
          · exact Or.inl (Fin.ext (ha.trans hb.symm))
          · have hb0 : b.val = 0 := by
              have hbu : c.getVert b.val = u := by
                rw [← hsub, ha]
                exact SimpleGraph.Walk.getVert_length c
              have h := hget_end (show b.val ≤ c.length by omega) hbu
              rcases h with h0 | h0
              · exact h0
              · exact absurd h0 hb
            exact Or.inr (Or.inr ⟨Fin.ext ha, Fin.ext hb0⟩)
        · by_cases hb : b.val = c.length
          · have ha0 : a.val = 0 := by
              have hau : c.getVert a.val = u := by
                rw [hsub, hb]
                exact SimpleGraph.Walk.getVert_length c
              have h := hget_end (show a.val ≤ c.length by omega) hau
              rcases h with h0 | h0
              · exact h0
              · exact absurd h0 ha
            exact Or.inr (Or.inl ⟨Fin.ext ha0, Fin.ext hb⟩)
          · have ha' : a.val ≤ c.length - 1 := by omega
            have hb' : b.val ≤ c.length - 1 := by omega
            exact Or.inl (Fin.ext (hget_inj ha' hb' hsub))
      edge_injective := by
        intro a b hab
        -- The hyperedge at the two positions is the same pair of vertices.
        have hpair : ({(c.getVert a.val).val, (c.getVert (a.val + 1)).val} :
            Finset V) =
            {(c.getVert b.val).val, (c.getVert (b.val + 1)).val} := by
          rw [← hedge a, hab, hedge b]
        have hne_succ : ∀ t : Fin c.length,
            c.getVert (t.val + 1) ≠ c.getVert t.val := by
          intro t ht
          by_cases ht1 : t.val + 1 = c.length
          · have h1 : c.getVert (t.val + 1) = u := by
              rw [ht1]
              exact SimpleGraph.Walk.getVert_length c
            have h2 : c.getVert t.val = u := ht ▸ h1
            have := hget_end (by omega) h2
            omega
          · have hle1 : t.val + 1 ≤ c.length - 1 := by omega
            have hle2 : t.val ≤ c.length - 1 := by omega
            have := hget_inj hle1 hle2 ht
            omega
        have hmem : (c.getVert a.val).val ∈
            ({(c.getVert b.val).val, (c.getVert (b.val + 1)).val} : Finset V) := by
          rw [← hpair]
          exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with h | h
        · have hsub : c.getVert a.val = c.getVert b.val := Subtype.ext h
          exact Fin.ext (hget_inj (by omega) (by omega) hsub)
        · rw [Finset.mem_singleton] at h
          have hsub : c.getVert a.val = c.getVert (b.val + 1) := Subtype.ext h
          have hmem2 : (c.getVert (a.val + 1)).val ∈
              ({(c.getVert b.val).val, (c.getVert (b.val + 1)).val} : Finset V) := by
            rw [← hpair]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_insert.mp hmem2 with h2 | h2
          · -- getVert (a+1) = getVert b and getVert a = getVert (b+1)
            by_cases ha1 : a.val + 1 = c.length
            · have h1 : c.getVert (a.val + 1) = u := by
                rw [ha1]
                exact SimpleGraph.Walk.getVert_length c
              have hb0 : b.val = 0 := by
                have hsub2 : c.getVert b.val = u :=
                  (Subtype.ext h2).symm.trans h1
                rcases hget_end (by omega) hsub2 with h0 | h0
                · exact h0
                · omega
              have ea1 : a.val = 1 := by
                have hsub' : c.getVert a.val = c.getVert 1 := by
                  have hsub'' := hsub
                  simp only [hb0, zero_add] at hsub''
                  exact hsub''
                exact hget_inj (by omega) (by omega) hsub'
              have hfalse : False := by omega
              exact hfalse.elim
            · have hsub2 : c.getVert (a.val + 1) = c.getVert b.val :=
                Subtype.ext h2
              have e1 : a.val + 1 = b.val := hget_inj (by omega) (by omega) hsub2
              have e2 : a.val = b.val + 1 := by
                by_cases hb1 : b.val + 1 = c.length
                · have h1 : c.getVert (b.val + 1) = u := by
                    rw [hb1]
                    exact SimpleGraph.Walk.getVert_length c
                  have : c.getVert a.val = u := hsub.trans h1
                  rcases hget_end (by omega) this with h0 | h0
                  · omega
                  · omega
                · exact hget_inj (by omega) (by omega) hsub
              omega
          · rw [Finset.mem_singleton] at h2
            have hsub2 : c.getVert (a.val + 1) = c.getVert (b.val + 1) :=
              Subtype.ext h2
            by_cases ha1 : a.val + 1 = c.length
            · have hb1 : b.val + 1 = c.length := by
                have hgu : c.getVert (b.val + 1) = u := by
                  rw [← hsub2, ha1]
                  exact SimpleGraph.Walk.getVert_length c
                rcases hget_end (by omega) hgu with h0 | h0
                · omega
                · exact h0
              exact Fin.ext (by omega)
            · by_cases hb1 : b.val + 1 = c.length
              · have hgu : c.getVert (a.val + 1) = u := by
                  rw [hsub2, hb1]
                  exact SimpleGraph.Walk.getVert_length c
                rcases hget_end (by omega) hgu with h0 | h0
                · omega
                · omega
              · have := hget_inj (show a.val + 1 ≤ c.length - 1 by omega)
                  (show b.val + 1 ≤ c.length - 1 by omega) hsub2
                exact Fin.ext (by omega) } with hpd
  obtain ⟨a, b, hab, hnonconsec, hadjΓ⟩ := hch pd (by omega)
  -- The Bretto chord is a chord of the walk, contradicting chordlessness.
  have hadjG : (graphOfHypergraph Γ).Adj (c.getVert a.val) (c.getVert b.val) := by
    obtain ⟨i, hi1, hi2⟩ := hadjΓ
    have hne : (c.getVert a.val).val ≠ (c.getVert b.val).val := by
      apply fun h => hab (Fin.ext ?_)
      have hsub : c.getVert a.val = c.getVert b.val := Subtype.ext h
      exact hget_inj (by omega) (by omega) hsub
    have hedge_eq : Γ.edge i = {(c.getVert a.val).val, (c.getVert b.val).val} := by
      have hsub : ({(c.getVert a.val).val, (c.getVert b.val).val} : Finset V) ⊆
          Γ.edge i := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hi1
        · rw [Finset.mem_singleton] at hz
          subst hz
          exact hi2
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [IsGraph.card_eq_two hΓ i, Finset.card_pair hne])
      exact heq.symm
    exact ⟨fun h => hne (congrArg Subtype.val h), i, hedge_eq⟩
  have hmemedges := SimpleGraph.Walk.isChordless_iff_forall_mem_edges.mp hcl
    (c.getVert_mem_support a.val) (c.getVert_mem_support b.val) hadjG
  obtain ⟨t, htlen, ht⟩ := (c.mk_mem_edges_iff_exists).mp hmemedges
  rw [Sym2.eq_iff] at ht
  have hnonconsec' : ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
      (a.val = 0 ∧ b.val = c.length - 1) ∨
      (b.val = 0 ∧ a.val = c.length - 1)) := hnonconsec
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ht_eq : t = a.val := hget_inj (by omega) (by omega) h1
    by_cases ht1 : t + 1 = c.length
    · have hb0 : b.val = 0 := by
        have hgu : c.getVert b.val = u := by
          rw [← h2, ht1]
          exact SimpleGraph.Walk.getVert_length c
        rcases hget_end (by omega) hgu with h0 | h0
        · exact h0
        · omega
      exact hnonconsec' (Or.inr (Or.inr (Or.inr ⟨hb0, by omega⟩)))
    · have : a.val + 1 = b.val := by
        have h2' : c.getVert (t + 1) = c.getVert b.val := h2
        have := hget_inj (show t + 1 ≤ c.length - 1 by omega)
          (show b.val ≤ c.length - 1 by omega) h2'
        omega
      exact hnonconsec' (Or.inl this)
  · have ht_eq : t = b.val := hget_inj (by omega) (by omega) h1
    by_cases ht1 : t + 1 = c.length
    · have ha0 : a.val = 0 := by
        have hgu : c.getVert a.val = u := by
          rw [← h2, ht1]
          exact SimpleGraph.Walk.getVert_length c
        rcases hget_end (by omega) hgu with h0 | h0
        · exact h0
        · omega
      exact hnonconsec' (Or.inr (Or.inr (Or.inl ⟨ha0, by omega⟩)))
    · have : b.val + 1 = a.val := by
        have h2' : c.getVert (t + 1) = c.getVert a.val := h2
        have := hget_inj (show t + 1 ≤ c.length - 1 by omega)
          (show a.val ≤ c.length - 1 by omega) h2'
        omega
      exact hnonconsec' (Or.inr (Or.inl this))

/-! ### Infrastructure for Theorem 2.2: chordality transfer along the line graph -/

omit [DecidableEq V] in
/-- The cycle vertices `pd.vertex a.castSucc` (`a : Fin len`) are pairwise
distinct, by the distinctness axiom of `PathData` (the endpoint cases are
impossible for `castSucc` indices). -/
theorem PathData.vertex_castSucc_inj {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (pd : H.PathData x x len) {a b : Fin len}
    (h : pd.vertex a.castSucc = pd.vertex b.castSucc) : a = b := by
  rcases pd.vertex_distinct a.castSucc b.castSucc h with h1 | ⟨-, h2⟩ | ⟨h1, -⟩
  · have hv := congrArg Fin.val h1
    exact Fin.ext hv
  · have hv := congrArg Fin.val h2
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    have := b.isLt
    omega
  · have hv := congrArg Fin.val h1
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    have := a.isLt
    omega

omit [DecidableEq V] in
/-- Consecutive cycle vertices are distinct (for `len ≥ 2`). -/
theorem PathData.vertex_castSucc_ne_succ {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (hlen : 2 ≤ len) (pd : H.PathData x x len) (t : Fin len) :
    pd.vertex t.castSucc ≠ pd.vertex t.succ := by
  intro h
  rcases pd.vertex_distinct t.castSucc t.succ h with h1 | ⟨h1, h2⟩ | ⟨h1, -⟩
  · have hv := congrArg Fin.val h1
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  · have hv1 := congrArg Fin.val h1
    have hv2 := congrArg Fin.val h2
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero] at hv1 hv2
    omega
  · have hv := congrArg Fin.val h1
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    have := t.isLt
    omega

/-- Adjacency in the line graph (for distinct indices) is intersection of the
hyperedges. -/
theorem lineGraph_adjacent_iff [DecidableEq ι] {H : MultiHypergraph V ι} {i j : ι}
    (hij : i ≠ j) :
    H.lineGraph.Adjacent i j ↔ (H.edge i ∩ H.edge j).Nonempty := by
  constructor
  · rintro ⟨p, hpi, hpj⟩
    exact lineGraph_edge_inter hpi hpj hij
  · intro h
    obtain ⟨p, hpi, hpj⟩ := exists_lineGraph_edge hij h
    exact ⟨p, hpi, hpj⟩

/-- The line graph is a graph (Bretto sense): its edges are the intersecting
pairs, each of cardinality two, and distinct pairs give distinct edges. -/
theorem lineGraph_isGraph [DecidableEq ι] (H : MultiHypergraph V ι) :
    H.lineGraph.IsGraph := by
  have hcard : ∀ p : ↥(Finset.univ.powerset.filter fun p : Finset ι =>
        p.card = 2 ∧ ∃ i j, i ≠ j ∧ p = {i, j} ∧
          (H.edge i ∩ H.edge j).Nonempty),
      (H.lineGraph.edge p).card = 2 := fun p => (Finset.mem_filter.mp p.property).2.1
  refine ⟨fun p => le_of_eq (hcard p),
    fun p => Finset.card_pos.mp (by have := hcard p; omega), fun p hp => ?_, ?_⟩
  · have h1 : (H.lineGraph.edge p).card = 1 := hp
    rw [hcard p] at h1
    omega
  · intro i j hsub
    have hij : (H.lineGraph.edge i) = H.lineGraph.edge j :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard i, hcard j])
    exact Subtype.ext hij

/-- Adjacency in `graphOfHypergraph (lineGraph H)` is intersecting hyperedges. -/
theorem graphOfHypergraph_lineGraph_adj [DecidableEq ι] {H : MultiHypergraph V ι}
    {a b : ι} :
    (graphOfHypergraph H.lineGraph).Adj
      ⟨a, by show a ∈ (Finset.univ : Finset ι); exact Finset.mem_univ a⟩
      ⟨b, by show b ∈ (Finset.univ : Finset ι); exact Finset.mem_univ b⟩ ↔
      a ≠ b ∧ (H.edge a ∩ H.edge b).Nonempty := by
  constructor
  · rintro ⟨hne, p, hp⟩
    have hab : a ≠ b := fun h => hne (Subtype.ext h)
    have hpa : a ∈ H.lineGraph.edge p := by
      rw [hp]
      exact Finset.mem_insert_self _ _
    have hpb : b ∈ H.lineGraph.edge p := by
      rw [hp]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact ⟨hab, lineGraph_edge_inter hpa hpb hab⟩
  · rintro ⟨hab, hinter⟩
    obtain ⟨p, hpa, hpb⟩ := exists_lineGraph_edge hab hinter
    refine ⟨fun h => hab (congrArg Subtype.val h), p, ?_⟩
    obtain ⟨u, w, -, hp⟩ :=
      Finset.card_eq_two.mp (Finset.mem_filter.mp p.property).2.1
    have ha : a ∈ p.val := hpa
    have hb : b ∈ p.val := hpb
    rw [hp] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hp
    · show p.val = {a, b}
      rw [hp, Finset.pair_comm]
    · exact absurd rfl hab


/-- Chordality of the line graph transfers along an injective index map
`φ` when intersections are preserved forwards along `φ` and reflected
backwards for distinct indices. This covers deleting a dominated vertex
(erase a vertex from all edges, `φ = id`) and deleting a hyperedge
(`φ = Subtype.val`). -/
theorem IsChordal.lineGraph_of_map [DecidableEq ι] {ι' : Type v} [Fintype ι']
    [DecidableEq ι'] {H : MultiHypergraph V ι} {H' : MultiHypergraph V ι'}
    (φ : ι' → ι) (hφ : Function.Injective φ)
    (hmap : ∀ a b : ι', (H'.edge a ∩ H'.edge b).Nonempty →
      (H.edge (φ a) ∩ H.edge (φ b)).Nonempty)
    (hrefl : ∀ a b : ι', a ≠ b → (H.edge (φ a) ∩ H.edge (φ b)).Nonempty →
      (H'.edge a ∩ H'.edge b).Nonempty)
    (hch : H.lineGraph.IsChordal) : H'.lineGraph.IsChordal := by
  classical
  intro x len pd hlen
  have hconsec : ∀ t : Fin len, pd.vertex t.castSucc ≠ pd.vertex t.succ :=
    fun t => pd.vertex_castSucc_ne_succ (by omega) t
  have hinter : ∀ t : Fin len,
      (H.edge (φ (pd.vertex t.castSucc)) ∩ H.edge (φ (pd.vertex t.succ))).Nonempty :=
    fun t => hmap _ _ (lineGraph_edge_inter (pd.mem_edge t).1 (pd.mem_edge t).2
      (hconsec t))
  have hex : ∀ t : Fin len, ∃ p, φ (pd.vertex t.castSucc) ∈ H.lineGraph.edge p ∧
      φ (pd.vertex t.succ) ∈ H.lineGraph.edge p :=
    fun t => exists_lineGraph_edge (fun h => hconsec t (hφ h)) (hinter t)
  choose edgeAt' hedgeAt using hex
  have hval : ∀ t : Fin len,
      (edgeAt' t).val = {φ (pd.vertex t.castSucc), φ (pd.vertex t.succ)} := by
    intro t
    obtain ⟨u, w, -, hp⟩ :=
      Finset.card_eq_two.mp (Finset.mem_filter.mp (edgeAt' t).property).2.1
    have ha : φ (pd.vertex t.castSucc) ∈ (edgeAt' t).val := (hedgeAt t).1
    have hb : φ (pd.vertex t.succ) ∈ (edgeAt' t).val := (hedgeAt t).2
    rw [hp] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    have hne : φ (pd.vertex t.castSucc) ≠ φ (pd.vertex t.succ) :=
      fun h => hconsec t (hφ h)
    rcases ha with h1 | h1 <;> rcases hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [hp, h1, h2]
    · rw [hp, h1, h2, Finset.pair_comm]
    · exact absurd (h1.trans h2.symm) hne
  have hvrel : ∀ {s t : Fin (len + 1)}, pd.vertex s = pd.vertex t →
      s.val = t.val ∨ (s.val = 0 ∧ t.val = len) ∨ (s.val = len ∧ t.val = 0) := by
    intro s t hst
    rcases pd.vertex_distinct s t hst with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)
    · exact Or.inr (Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)
  set pd' : H.lineGraph.PathData (φ x) (φ x) len :=
    { vertex := fun t => φ (pd.vertex t)
      edgeAt := edgeAt'
      vertex_zero := congrArg φ pd.vertex_zero
      vertex_last := congrArg φ pd.vertex_last
      mem_edge := fun t => hedgeAt t
      vertex_distinct := by
        intro s t hst
        rcases pd.vertex_distinct s t (hφ hst) with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      edge_injective := by
        intro a b hab
        have hpair : ({φ (pd.vertex a.castSucc), φ (pd.vertex a.succ)} : Finset ι) =
            {φ (pd.vertex b.castSucc), φ (pd.vertex b.succ)} := by
          rw [← hval a, ← hval b, hab]
        have hmem1 : φ (pd.vertex a.castSucc) ∈
            ({φ (pd.vertex b.castSucc), φ (pd.vertex b.succ)} : Finset ι) := by
          rw [← hpair]
          exact Finset.mem_insert_self _ _
        have hmem2 : φ (pd.vertex a.succ) ∈
            ({φ (pd.vertex b.castSucc), φ (pd.vertex b.succ)} : Finset ι) := by
          rw [← hpair]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        have ha2 := a.isLt
        have hb2 := b.isLt
        rcases hmem1 with h1 | h1
        · exact pd.vertex_castSucc_inj (hφ h1)
        · rcases hmem2 with h2 | h2
          · have e1 := hvrel (hφ h1)
            have e2 := hvrel (hφ h2)
            simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2
            rcases e1 with e1 | ⟨e1, e11⟩ | ⟨e1, e12⟩ <;>
              rcases e2 with e2 | ⟨e2, e22⟩ | ⟨e21, e22⟩ <;>
              exfalso <;> omega
          · have e2 := hvrel (hφ h2)
            simp only [Fin.val_succ] at e2
            rcases e2 with e2 | ⟨e2, -⟩ | ⟨-, e2⟩
            · exact Fin.ext (by omega)
            · exfalso
              omega
            · exfalso
              omega } with hpd'def
  obtain ⟨a, b, hab, hnonconsec, hadj⟩ := hch pd' hlen
  refine ⟨a, b, hab, hnonconsec, ?_⟩
  have hvv : pd.vertex a.castSucc ≠ pd.vertex b.castSucc :=
    fun h => hab (pd.vertex_castSucc_inj h)
  have hinterH : (H.edge (φ (pd.vertex a.castSucc)) ∩
      H.edge (φ (pd.vertex b.castSucc))).Nonempty :=
    (lineGraph_adjacent_iff (fun h => hvv (hφ h))).mp hadj
  exact (lineGraph_adjacent_iff hvv).mpr (hrefl _ _ hvv hinterH)


/-! ### Leaf extension of a tree (for Theorem 2.2) -/

/-- The graph on `↥s` obtained from a graph `Γ` on `↥(s.erase ℓ)` by keeping
all `Γ`-edges and adding `ℓ` as a leaf attached to `x`. -/
def leafExtendGraph {α : Type*} [DecidableEq α] {s : Finset α} {ℓ x : α}
    (hxℓ : x ≠ ℓ) (Γ : SimpleGraph ↥(s.erase ℓ)) : SimpleGraph ↥s where
  Adj a b :=
    (∃ ha : a.val ≠ ℓ, ∃ hb : b.val ≠ ℓ,
      Γ.Adj ⟨a.val, Finset.mem_erase.mpr ⟨ha, a.property⟩⟩
        ⟨b.val, Finset.mem_erase.mpr ⟨hb, b.property⟩⟩) ∨
    ((a.val = ℓ ∧ b.val = x) ∨ (b.val = ℓ ∧ a.val = x))
  symm := ⟨by
    intro a b h
    rcases h with ⟨ha, hb, hadj⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hb, ha, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)⟩
  loopless := ⟨by
    intro a h
    rcases h with ⟨ha', hb', hadj⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Γ.loopless.irrefl _ hadj
    · exact hxℓ (h2.symm.trans h1)
    · exact hxℓ (h2.symm.trans h1)⟩

/-- Adjacency in the leaf extension between two old vertices is adjacency in
the original graph. -/
theorem leafExtendGraph_adj_of_ne {α : Type*} [DecidableEq α] {s : Finset α} {ℓ x : α}
    (hxℓ : x ≠ ℓ) (Γ : SimpleGraph ↥(s.erase ℓ)) {a b : ↥s} (ha : a.val ≠ ℓ) (hb : b.val ≠ ℓ) :
    (leafExtendGraph hxℓ Γ).Adj a b ↔
      Γ.Adj ⟨a.val, Finset.mem_erase.mpr ⟨ha, a.property⟩⟩
        ⟨b.val, Finset.mem_erase.mpr ⟨hb, b.property⟩⟩ := by
  constructor
  · rintro (⟨ha', hb', h⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
    · exact h
    · exact absurd h1 ha
    · exact absurd h1 hb
  · intro h
    exact Or.inl ⟨ha, hb, h⟩

/-- The new leaf is adjacent to `x`. -/
theorem leafExtendGraph_adj_leaf {α : Type*} [DecidableEq α] {s : Finset α} {ℓ x : α}
    (hxℓ : x ≠ ℓ) {Γ : SimpleGraph ↥(s.erase ℓ)} {a b : ↥s} (ha : a.val = ℓ) (hb : b.val = x) :
    (leafExtendGraph hxℓ Γ).Adj a b :=
  Or.inr (Or.inl ⟨ha, hb⟩)

/-- The new leaf is adjacent to `x` (symmetric form). -/
theorem leafExtendGraph_adj_leaf' {α : Type*} [DecidableEq α] {s : Finset α} {ℓ x : α}
    (hxℓ : x ≠ ℓ) {Γ : SimpleGraph ↥(s.erase ℓ)} {a b : ↥s} (ha : a.val = x) (hb : b.val = ℓ) :
    (leafExtendGraph hxℓ Γ).Adj a b :=
  Or.inr (Or.inr ⟨hb, ha⟩)

/-- The only neighbour of the new leaf is `x`. -/
theorem leafExtendGraph_of_adj_leaf {α : Type*} [DecidableEq α] {s : Finset α} {ℓ x : α}
    (hxℓ : x ≠ ℓ) {Γ : SimpleGraph ↥(s.erase ℓ)} {a b : ↥s}
    (h : (leafExtendGraph hxℓ Γ).Adj a b) (ha : a.val = ℓ) : b.val = x := by
  rcases h with ⟨ha', -, -⟩ | ⟨-, h2⟩ | ⟨-, h1⟩
  · exact absurd ha ha'
  · exact h2
  · exact absurd (h1.symm.trans ha) hxℓ

/-- Inclusion of the old vertices into the leaf extension, as a graph
homomorphism. -/
def leafExtendGraphHom {α : Type*} [DecidableEq α] {s : Finset α} {ℓ x : α}
    (hxℓ : x ≠ ℓ) (Γ : SimpleGraph ↥(s.erase ℓ)) : Γ →g leafExtendGraph hxℓ Γ where
  toFun a := ⟨a.val, (Finset.mem_erase.mp a.property).2⟩
  map_rel' := by
    intro a b h
    exact Or.inl ⟨(Finset.mem_erase.mp a.property).1,
      (Finset.mem_erase.mp b.property).1, h⟩

/-- Attaching a leaf to a tree gives a tree. Proof by connectedness plus
the edge-count characterisation `isTree_iff_connected_and_card`: the new
graph has exactly one more edge than the old. -/
theorem leafExtendGraph_isTree {α : Type*} [DecidableEq α] {s : Finset α} {ℓ x : α}
    (hx : x ∈ s) (hℓ : ℓ ∈ s) (hxℓ : x ≠ ℓ)
    {Γ : SimpleGraph ↥(s.erase ℓ)} (hΓ : Γ.IsTree) :
    (leafExtendGraph hxℓ Γ).IsTree := by
  classical
  have : Nonempty ↥s := ⟨⟨x, hx⟩⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.Connected.mk ?_, ?_⟩
  · intro a b
    by_cases ha : a.val = ℓ <;> by_cases hb : b.val = ℓ
    · have hab : a = b := Subtype.ext (ha.trans hb.symm)
      subst hab
      exact ⟨SimpleGraph.Walk.nil⟩
    · obtain ⟨p⟩ := hΓ.connected.preconnected
        ⟨x, Finset.mem_erase.mpr ⟨hxℓ, hx⟩⟩
        ⟨b.val, Finset.mem_erase.mpr ⟨hb, b.property⟩⟩
      exact ⟨SimpleGraph.Walk.cons (leafExtendGraph_adj_leaf hxℓ ha rfl)
        (p.map (leafExtendGraphHom hxℓ Γ))⟩
    · obtain ⟨p⟩ := hΓ.connected.preconnected
        ⟨x, Finset.mem_erase.mpr ⟨hxℓ, hx⟩⟩
        ⟨a.val, Finset.mem_erase.mpr ⟨ha, a.property⟩⟩
      exact ⟨(SimpleGraph.Walk.cons (leafExtendGraph_adj_leaf hxℓ hb rfl)
        (p.map (leafExtendGraphHom hxℓ Γ))).reverse⟩
    · obtain ⟨p⟩ := hΓ.connected.preconnected
        ⟨a.val, Finset.mem_erase.mpr ⟨ha, a.property⟩⟩
        ⟨b.val, Finset.mem_erase.mpr ⟨hb, b.property⟩⟩
      exact ⟨p.map (leafExtendGraphHom hxℓ Γ)⟩
  · have hΓcard := hΓ.ncard_edgeSet_add_one
    have hcard_s : Nat.card ↥s = s.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have hcard_erase : Nat.card ↥(s.erase ℓ) = (s.erase ℓ).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have herase : (s.erase ℓ).card + 1 = s.card := Finset.card_erase_add_one hℓ
    have hedge : (leafExtendGraph hxℓ Γ).edgeSet =
        Sym2.map (fun a : ↥(s.erase ℓ) => (⟨a.val, (Finset.mem_erase.mp a.property).2⟩ : ↥s)) ''
          Γ.edgeSet ∪ {s(⟨ℓ, hℓ⟩, ⟨x, hx⟩)} := by
      ext e
      obtain ⟨⟨a, b⟩, rfl⟩ := Sym2.mk_surjective e
      simp only [Set.mem_union, Set.mem_image,
        Set.mem_singleton_iff]
      constructor
      · intro hadj
        by_cases ha : a.val = ℓ
        · right
          have hbval : b.val = x := leafExtendGraph_of_adj_leaf hxℓ hadj ha
          have haa : a = ⟨ℓ, hℓ⟩ := Subtype.ext ha
          have hbb : b = ⟨x, hx⟩ := Subtype.ext hbval
          rw [haa, hbb]
          rfl
        · by_cases hb : b.val = ℓ
          · right
            have haval : a.val = x := leafExtendGraph_of_adj_leaf hxℓ hadj.symm hb
            have hbb : b = ⟨ℓ, hℓ⟩ := Subtype.ext hb
            have haa : a = ⟨x, hx⟩ := Subtype.ext haval
            rw [hbb, haa, Sym2.eq_swap]
            rfl
          · left
            refine ⟨s(⟨a.val, Finset.mem_erase.mpr ⟨ha, a.property⟩⟩,
                ⟨b.val, Finset.mem_erase.mpr ⟨hb, b.property⟩⟩),
              (leafExtendGraph_adj_of_ne hxℓ Γ ha hb).mp hadj, rfl⟩
      · rintro (⟨e', he', heq⟩ | heq)
        · obtain ⟨⟨a', b'⟩, rfl⟩ := Sym2.mk_surjective e'
          have hadj' : Γ.Adj a' b' := he'
          have hadjnew : (leafExtendGraph hxℓ Γ).Adj
              ⟨a'.val, (Finset.mem_erase.mp a'.property).2⟩
              ⟨b'.val, (Finset.mem_erase.mp b'.property).2⟩ :=
            (leafExtendGraph_adj_of_ne hxℓ Γ
              (Finset.mem_erase.mp a'.property).1
              (Finset.mem_erase.mp b'.property).1).mpr hadj'
          have heq2 : s(⟨a'.val, (Finset.mem_erase.mp a'.property).2⟩,
              ⟨b'.val, (Finset.mem_erase.mp b'.property).2⟩) = s(a, b) := heq
          rcases Sym2.eq_iff.mp heq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadjnew
          · exact hadjnew.symm
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact leafExtendGraph_adj_leaf hxℓ rfl rfl
          · exact leafExtendGraph_adj_leaf' hxℓ rfl rfl
    have hdisj : Disjoint
        (Sym2.map (fun a : ↥(s.erase ℓ) =>
          (⟨a.val, (Finset.mem_erase.mp a.property).2⟩ : ↥s)) '' Γ.edgeSet)
        ({s(⟨ℓ, hℓ⟩, ⟨x, hx⟩)} : Set (Sym2 ↥s)) := by
      rw [Set.disjoint_left]
      rintro e he rfl
      obtain ⟨e', -, heq⟩ := he
      obtain ⟨⟨a', b'⟩, rfl⟩ := Sym2.mk_surjective e'
      have heq2 : s((⟨a'.val, (Finset.mem_erase.mp a'.property).2⟩ : ↥s),
          (⟨b'.val, (Finset.mem_erase.mp b'.property).2⟩ : ↥s)) =
          s((⟨ℓ, hℓ⟩ : ↥s), (⟨x, hx⟩ : ↥s)) := heq
      rcases Sym2.eq_iff.mp heq2 with ⟨h, -⟩ | ⟨-, h⟩
      · have hv : a'.val = ℓ := congrArg Subtype.val h
        exact (Finset.mem_erase.mp a'.property).1 hv
      · have hv : b'.val = ℓ := congrArg Subtype.val h
        exact (Finset.mem_erase.mp b'.property).1 hv
    have hinj : Function.Injective (fun a : ↥(s.erase ℓ) =>
        (⟨a.val, (Finset.mem_erase.mp a.property).2⟩ : ↥s)) :=
      fun a b h => Subtype.ext (congrArg (fun z : ↥s => z.val) h)
    have himg : (Sym2.map (fun a : ↥(s.erase ℓ) =>
          (⟨a.val, (Finset.mem_erase.mp a.property).2⟩ : ↥s)) ''
        Γ.edgeSet).ncard = Γ.edgeSet.ncard :=
      (Sym2.map.injective hinj).injOn.ncard_image
    have hfin1 : (Sym2.map (fun a : ↥(s.erase ℓ) =>
          (⟨a.val, (Finset.mem_erase.mp a.property).2⟩ : ↥s)) ''
        Γ.edgeSet).Finite := Set.toFinite _
    have hfin2 : ({s(⟨ℓ, hℓ⟩, ⟨x, hx⟩)} : Set (Sym2 ↥s)).Finite :=
      Set.finite_singleton _
    rw [Nat.card_coe_set_eq, hedge, Set.ncard_union_eq hdisj hfin1 hfin2, himg,
      Set.ncard_singleton, hcard_s]
    omega


/-- The reverse direction of Theorem 2.2: a Helly hypergraph with chordal
line graph and no empty edge is a subtree hypergraph. Induction on
`|V| + |ι|`: the line graph (chordal) has a simplicial vertex `s` (Dirac);
Helly applied to the closed neighbourhood of `s` gives a hub vertex
`x ∈ e_s` lying in every edge meeting `e_s`. If `e_s` has a second vertex
`y`, then `y` is dominated by `x` (every edge through `y` meets `e_s`), so
delete `y` from the vertex set and reattach it as a leaf at `x`. Otherwise
`e_s = {x}` is a singleton loop edge, deleted from the index set. -/
theorem isSubtreeHypergraph_of_isHelly_and_isChordal_lineGraph [DecidableEq ι]
    {H : MultiHypergraph V ι} (hne : ∀ i, (H.edge i).Nonempty)
    (hhelly : H.IsHelly) (hchord : H.lineGraph.IsChordal) :
    H.IsSubtreeHypergraph := by
  classical
  have key : ∀ (N : ℕ) {V' : Type u} {ι' : Type v} [Fintype ι'] [DecidableEq V']
      [DecidableEq ι'] (H' : MultiHypergraph V' ι'),
      H'.verts.card + Fintype.card ι' = N →
      (∀ i, (H'.edge i).Nonempty) → H'.IsHelly → H'.lineGraph.IsChordal →
      H'.IsSubtreeHypergraph := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro V' ι' _ _ _ H' hN hne' hhelly' hchord'
      by_cases hιne : Nonempty ι'
      · have := hιne
        obtain ⟨s0⟩ := hιne
        have hgraph : (graphOfHypergraph H'.lineGraph).IsChordal :=
          hchord'.graphOfHypergraph_isChordal (lineGraph_isGraph H')
        have : Nonempty ↥H'.lineGraph.verts :=
          ⟨⟨s0, by show s0 ∈ (Finset.univ : Finset ι'); exact Finset.mem_univ s0⟩⟩
        obtain ⟨s', hs'⟩ := hgraph.exists_isSimplicial
        set s : ι' := s'.val with hsdef
        have hsimplicial : ∃ s : ι', ∀ j k : ι', j ≠ s → k ≠ s →
            (H'.edge s ∩ H'.edge j).Nonempty → (H'.edge s ∩ H'.edge k).Nonempty →
            j ≠ k → (H'.edge j ∩ H'.edge k).Nonempty := by
          refine ⟨s, fun j k hj hk hjint hkint hjk => ?_⟩
          have hadj_j : (graphOfHypergraph H'.lineGraph).Adj s'
              ⟨j, by show j ∈ (Finset.univ : Finset ι'); exact Finset.mem_univ j⟩ :=
            (graphOfHypergraph_lineGraph_adj).mpr ⟨fun h => hj h.symm, hjint⟩
          have hadj_k : (graphOfHypergraph H'.lineGraph).Adj s'
              ⟨k, by show k ∈ (Finset.univ : Finset ι'); exact Finset.mem_univ k⟩ :=
            (graphOfHypergraph_lineGraph_adj).mpr ⟨fun h => hk h.symm, hkint⟩
          have hadj_jk := (SimpleGraph.isSimplicial_iff.mp hs')
            ((SimpleGraph.mem_neighborSet _ _ _).mpr hadj_j)
            ((SimpleGraph.mem_neighborSet _ _ _).mpr hadj_k)
            (fun h => hjk (congrArg Subtype.val h))
          exact ((graphOfHypergraph_lineGraph_adj).mp hadj_jk).2
        obtain ⟨s, hsimplicial⟩ := hsimplicial
        -- The closed neighbourhood of `s` in the line graph, and its hub.
        set J : Finset ι' := Finset.univ.filter
          (fun j => j = s ∨ (H'.edge s ∩ H'.edge j).Nonempty) with hJdef
        have hJint : H'.IsIntersectingFamily J := by
          intro i hi j hj
          rw [hJdef, Finset.mem_filter] at hi hj
          rcases hi.2 with rfl | hi2 <;> rcases hj.2 with rfl | hj2
          · rw [Finset.inter_self]
            exact hne' _
          · exact hj2
          · rw [Finset.inter_comm]
            exact hi2
          · by_cases his : i = s
            · subst his
              exact hj2
            · by_cases hjs : j = s
              · subst hjs
                rw [Finset.inter_comm]
                exact hi2
              · by_cases hij : i = j
                · subst hij
                  rw [Finset.inter_self]
                  exact hne' i
                · exact hsimplicial i j his hjs hi2 hj2 hij
        obtain ⟨x, hx⟩ := hhelly' J hJint
        obtain ⟨hxverts, hxall⟩ := Finset.mem_filter.mp hx
        have hxmem : ∀ j : ι', j ∈ J → x ∈ H'.edge j := fun j hj => hxall ⟨j, hj⟩
        have hsJ : s ∈ J := by
          rw [hJdef]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, Or.inl rfl⟩
        have hxedges : x ∈ H'.edge s := hxmem s hsJ
        have hhub : ∀ j, (H'.edge s ∩ H'.edge j).Nonempty → x ∈ H'.edge j :=
          fun j hj => hxmem j (by
            rw [hJdef]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hj⟩)
        by_cases hdomcase : ∃ y ∈ H'.edge s, y ≠ x
        · obtain ⟨y, hys, hyx⟩ := hdomcase
          have hyverts : y ∈ H'.verts := H'.edge_subset_verts s hys
          have hxverts : x ∈ H'.verts := H'.edge_subset_verts s hxedges
          have hdom : ∀ i, y ∈ H'.edge i → x ∈ H'.edge i :=
            fun i hi => hhub i ⟨y, Finset.mem_inter.mpr ⟨hys, hi⟩⟩
          set Hdel : MultiHypergraph V' ι' :=
            { verts := H'.verts.erase y
              edge := fun i => (H'.edge i).erase y
              edge_subset_verts := by
                intro i v hv
                exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1,
                  H'.edge_subset_verts i (Finset.mem_erase.mp hv).2⟩ } with hHdeldef
          have hne_del : ∀ i, (Hdel.edge i).Nonempty := by
            intro i
            obtain ⟨z, hz⟩ := hne' i
            by_cases hzy : z = y
            · exact ⟨x, Finset.mem_erase.mpr ⟨Ne.symm hyx, hdom i (hzy ▸ hz)⟩⟩
            · exact ⟨z, Finset.mem_erase.mpr ⟨hzy, hz⟩⟩
          have hhelly_del : Hdel.IsHelly := by
            intro J hJ
            obtain ⟨z, hz⟩ := hhelly' J (by
              intro i hi j hj
              obtain ⟨w, hw⟩ := hJ i hi j hj
              exact ⟨w, Finset.mem_inter.mpr
                ⟨(Finset.mem_erase.mp (Finset.mem_inter.mp hw).1).2,
                  (Finset.mem_erase.mp (Finset.mem_inter.mp hw).2).2⟩⟩)
            obtain ⟨hzverts, hzall⟩ := Finset.mem_filter.mp hz
            by_cases hzy : z = y
            · refine ⟨x, ?_⟩
              show x ∈ (H'.verts.erase y).filter
                (fun x => ∀ j : ↥J, x ∈ (H'.edge j.val).erase y)
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨Ne.symm hyx, hxverts⟩,
                  fun j => Finset.mem_erase.mpr ⟨Ne.symm hyx, hdom j.val (hzy ▸ hzall j)⟩⟩
            · refine ⟨z, ?_⟩
              show z ∈ (H'.verts.erase y).filter
                (fun x => ∀ j : ↥J, x ∈ (H'.edge j.val).erase y)
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨hzy, hzverts⟩,
                  fun j => Finset.mem_erase.mpr ⟨hzy, hzall j⟩⟩
          have hchord_del : Hdel.lineGraph.IsChordal := by
            refine hchord'.lineGraph_of_map id Function.injective_id ?_ ?_
            · intro a b hab
              obtain ⟨w, hw⟩ := hab
              exact ⟨w, Finset.mem_inter.mpr
                ⟨(Finset.mem_erase.mp (Finset.mem_inter.mp hw).1).2,
                  (Finset.mem_erase.mp (Finset.mem_inter.mp hw).2).2⟩⟩
            · intro a b _ hab
              obtain ⟨w, hw⟩ := hab
              by_cases hwy : w = y
              · exact ⟨x, Finset.mem_inter.mpr
                  ⟨Finset.mem_erase.mpr ⟨Ne.symm hyx,
                    hdom a (hwy ▸ (Finset.mem_inter.mp hw).1)⟩,
                    Finset.mem_erase.mpr ⟨Ne.symm hyx,
                      hdom b (hwy ▸ (Finset.mem_inter.mp hw).2)⟩⟩⟩
              · exact ⟨w, Finset.mem_inter.mpr
                  ⟨Finset.mem_erase.mpr ⟨hwy, (Finset.mem_inter.mp hw).1⟩,
                    Finset.mem_erase.mpr ⟨hwy, (Finset.mem_inter.mp hw).2⟩⟩⟩
          have hNdel : Hdel.verts.card + Fintype.card ι' < N := by
            have hc' : Hdel.verts.card = H'.verts.card - 1 :=
              Finset.card_erase_of_mem hyverts
            have hcardpos : 0 < H'.verts.card := Finset.card_pos.mpr ⟨y, hyverts⟩
            omega
          obtain ⟨Γ', hΓ'tree, hconn'⟩ :=
            ih _ hNdel Hdel rfl hne_del hhelly_del hchord_del
          have hwalk_old : ∀ (i : ι') {a b : ↥H'.verts}, a.val ≠ y → b.val ≠ y →
              a.val ∈ H'.edge i → b.val ∈ H'.edge i →
              ∃ p : (leafExtendGraph (Ne.symm hyx) Γ').Walk a b,
                ∀ w ∈ p.support, w.val ∈ H'.edge i := by
            intro i a b ha hb hai hbi
            obtain ⟨p, hp⟩ := (hconn' i).2
              ⟨a.val, Finset.mem_erase.mpr ⟨ha, a.property⟩⟩
              ⟨b.val, Finset.mem_erase.mpr ⟨hb, b.property⟩⟩
              (Finset.mem_erase.mpr ⟨ha, hai⟩) (Finset.mem_erase.mpr ⟨hb, hbi⟩)
            refine ⟨(p.map (leafExtendGraphHom (Ne.symm hyx) Γ')).copy
              (Subtype.ext rfl) (Subtype.ext rfl), ?_⟩
            intro w hw
            rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hw
            obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
            exact (Finset.mem_erase.mp (hp w' hw')).2
          have hwalk_leaf : ∀ (i : ι') {a b : ↥H'.verts}, a.val = y → b.val ≠ y →
              a.val ∈ H'.edge i → b.val ∈ H'.edge i →
              ∃ p : (leafExtendGraph (Ne.symm hyx) Γ').Walk a b,
                ∀ w ∈ p.support, w.val ∈ H'.edge i := by
            intro i a b ha hb hai hbi
            obtain ⟨p, hp⟩ := hwalk_old i (a := ⟨x, hxverts⟩) (b := b)
              (Ne.symm hyx) hb (hdom i (ha ▸ hai)) hbi
            refine ⟨SimpleGraph.Walk.cons
              (leafExtendGraph_adj_leaf (Ne.symm hyx) ha rfl) p, ?_⟩
            intro w hw
            rw [SimpleGraph.Walk.support_cons] at hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact hai
            · exact hp w hw
          refine ⟨leafExtendGraph (Ne.symm hyx) Γ',
            leafExtendGraph_isTree hxverts hyverts (Ne.symm hyx) hΓ'tree, ?_⟩
          intro i
          refine ⟨hne' i, ?_⟩
          intro u v hu hv
          by_cases hu_y : u.val = y <;> by_cases hv_y : v.val = y
          · have huv : u = v := Subtype.ext (hu_y.trans hv_y.symm)
            subst huv
            exact ⟨SimpleGraph.Walk.nil, by
              intro w hw
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
              rw [hw]
              exact hu⟩
          · exact hwalk_leaf i hu_y hv_y hu hv
          · obtain ⟨p, hp⟩ := hwalk_leaf i hv_y hu_y hv hu
            refine ⟨p.reverse, fun w hw => ?_⟩
            rw [SimpleGraph.Walk.support_reverse] at hw
            exact hp w (List.mem_reverse.mp hw)
          · exact hwalk_old i hu_y hv_y hu hv
        · push Not at hdomcase
          set Hminus : MultiHypergraph V' {i : ι' // i ≠ s} :=
            { verts := H'.verts
              edge := fun i => H'.edge i.val
              edge_subset_verts := fun i => H'.edge_subset_verts i.val } with hHminusdef
          have hne_minus : ∀ i, (Hminus.edge i).Nonempty := fun i => hne' i.val
          have hhelly_minus : Hminus.IsHelly := by
            intro J hJ
            obtain ⟨z, hz⟩ := hhelly' (J.map ⟨Subtype.val, Subtype.val_injective⟩) (by
              intro i hi j hj
              obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
              obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
              exact hJ i' hi' j' hj')
            obtain ⟨hzverts, hzall⟩ := Finset.mem_filter.mp hz
            exact ⟨z, Finset.mem_filter.mpr ⟨hzverts,
              fun j => hzall ⟨j.val.val,
                Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩⟩⟩
          have hchord_minus : Hminus.lineGraph.IsChordal := by
            refine hchord'.lineGraph_of_map Subtype.val Subtype.val_injective ?_ ?_
            · intro a b hab
              exact hab
            · intro a b _ hab
              exact hab
          have hcardlt : Fintype.card {i : ι' // i ≠ s} < Fintype.card ι' := by
            have h1 : Fintype.card {i : ι' // i ≠ s} = (Finset.univ.erase s).card := by
              rw [Fintype.card_subtype]
              congr 1
              ext i
              simp
            have hpos : 0 < Fintype.card ι' := Fintype.card_pos_iff.mpr ⟨s0⟩
            rw [h1, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
            omega
          have hNminus : Hminus.verts.card + Fintype.card {i : ι' // i ≠ s} < N := by
            have hverts : Hminus.verts.card = H'.verts.card := rfl
            omega
          obtain ⟨Γ', hΓ'tree, hconn'⟩ :=
            ih _ hNminus Hminus rfl hne_minus hhelly_minus hchord_minus
          refine ⟨Γ', hΓ'tree, ?_⟩
          intro i
          refine ⟨hne' i, ?_⟩
          by_cases his : i = s
          · subst his
            intro u v hu hv
            have huval : u.val = x := hdomcase u.val hu
            have hvval : v.val = x := hdomcase v.val hv
            have huv : u = v := Subtype.ext (huval.trans hvval.symm)
            subst huv
            exact ⟨SimpleGraph.Walk.nil, by
              intro w hw
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
              rw [hw]
              exact hu⟩
          · intro u v hu hv
            exact (hconn' ⟨i, his⟩).2 u v hu hv
      · -- No edge indices: Helly for the empty family gives a vertex, and any
        -- tree (a star) on the vertex set works.
        obtain ⟨z, hz⟩ := hhelly' ∅ (by
          intro i hi
          exact (Finset.notMem_empty i hi).elim)
        obtain ⟨hzverts, -⟩ := Finset.mem_filter.mp hz
        refine ⟨SimpleGraph.starGraph ⟨z, hzverts⟩,
          SimpleGraph.isTree_starGraph _, fun i => (hιne ⟨i⟩).elim⟩
  exact key _ H rfl hne hhelly hchord

/-- Theorem 2.2 (§2.3, p. 35): a hypergraph with no empty edge is a subtree
hypergraph iff it has the Helly property and its line graph is chordal.
Forward: Propositions 2.4 and 2.5. Reverse:
`isSubtreeHypergraph_of_isHelly_and_isChordal_lineGraph`. -/
@[bretto "B2.2-thm" (page := 35) (status := proved) (fidelity := strengthenedHyp) (note := "nonempty-edge hypothesis added by audit; empty-edge counterexample in Examples; chordality requires a != b (F1); reverse via Dirac simplicial edge and dominated-vertex deletion")]
theorem isSubtreeHypergraph_iff_isHelly_and_isChordal_lineGraph [DecidableEq ι]
    (H : MultiHypergraph V ι) (hne : ∀ i, (H.edge i).Nonempty) :
    H.IsSubtreeHypergraph ↔ H.IsHelly ∧ H.lineGraph.IsChordal := by
  classical
  constructor
  · intro hH
    have hHsub := hH
    obtain ⟨Γ, hΓ, -⟩ := hH
    have hne_v := hΓ.connected.nonempty
    obtain ⟨⟨z, hz⟩⟩ := hne_v
    exact ⟨hHsub.isHelly ⟨z, hz⟩, hHsub.isChordal_lineGraph⟩
  · rintro ⟨hhelly, hchord⟩
    exact isSubtreeHypergraph_of_isHelly_and_isChordal_lineGraph hne hhelly hchord


end FinsetViews

end MultiHypergraph

end Bretto
