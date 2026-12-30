import Bretto.Chapter1.Examples
import Bretto.Chapter2.Transversal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000

/-!
# Chapter 2 examples (§§2.1–2.2)

Examples for graphs versus hypergraphs (line graphs, 2-sections, Prop. 2.2,
Lemma 2.1) and intersecting families/Helly. Definitions live in `Bretto/Core.lean`,
`Bretto/Chapter1/Algebra.lean` and `Bretto/Chapter2/*.lean`.
-/

namespace Bretto.Examples

open MultiHypergraph

-- The Fig. 1.4 hypergraph has rank 3, so it is not a multigraph (§2.1.1).

example : ¬figHypergraph.IsMultigraph := by
  unfold MultiHypergraph.IsMultigraph
  decide

-- `K²₃` is a (complete) graph (§2.1.1).

example : (completeUniform (V := Fin 3) 2).IsGraph := by
  unfold MultiHypergraph.IsGraph MultiHypergraph.IsMultigraph
    MultiHypergraph.IsLoop MultiHypergraph.IsSimpleHypergraph
  decide

example : (completeUniform (V := Fin 3) 2).IsCompleteGraph := by
  unfold MultiHypergraph.IsCompleteGraph
  decide

-- The single-edge hypergraph is bipartite (§2.1.1).

example : singleEdge2.IsBipartite := by
  unfold MultiHypergraph.IsBipartite
  decide

-- 2-sections and line graph of the Fig. 1.4 hypergraph (§2.1.2).

#guard figHypergraph.twoSection.size = 6
#guard figHypergraph.genTwoSection.size = 7
#guard figHypergraph.lineGraph.order = 3
#guard figHypergraph.lineGraph.size = 2

example : figHypergraph.genTwoSection.size = 7 := by
  rw [figHypergraph.genTwoSection_size]
  decide

-- Incidence graph of Fig. 1.4: order |V| + |I| = 8, size ∑|eᵢ| = 8 (§2.1.2).

#guard figHypergraph.incidenceGraph.order = 8
#guard figHypergraph.incidenceGraph.size = 8

-- Proposition 2.3 fails for Bretto-simplicity: the dual of the single edge
-- {0,1} has two equal hyperedges (true twins), so it is not linear in
-- Bretto's sense, although the intersection bound of
-- `dual_star_inter_card_le_one` does hold (see `docs/GAPS.md` §13).

example : ¬singleEdge2.dual.IsLinear := by
  unfold MultiHypergraph.IsLinear MultiHypergraph.IsSimpleHypergraph
  decide

-- Lemma 2.1 instance: the Fig. 1.4 hypergraph and its line graph are
-- connected (§2.1.2).

theorem fig_isConnected : figHypergraph.IsConnected := by
  have hub : ∀ z ∈ figHypergraph.verts, ∃ n, figHypergraph.WalkIn n z 0 := by
    intro z _
    fin_cases z
    · exact ⟨0, WalkIn.zero _⟩
    · exact ⟨1, WalkIn.succ ⟨0, by decide, by decide⟩ (WalkIn.zero _)⟩
    · exact ⟨1, WalkIn.succ ⟨0, by decide, by decide⟩ (WalkIn.zero _)⟩
    · exact ⟨2, WalkIn.succ ⟨1, by decide, by decide⟩
        (show figHypergraph.WalkIn 1 2 0 from
          WalkIn.succ ⟨0, by decide, by decide⟩ (WalkIn.zero _))⟩
    · exact ⟨1, WalkIn.succ ⟨2, by decide, by decide⟩ (WalkIn.zero _)⟩
  intro x hx y hy
  obtain ⟨n, hn⟩ := hub x hx
  obtain ⟨m, hm⟩ := hub y hy
  exact ⟨n + m, hn.append hm.symm⟩

example : figHypergraph.lineGraph.IsConnected :=
  (figHypergraph.isConnected_lineGraph_iff (by decide)
    (by unfold MultiHypergraph.IsWithoutIsolatedVertex; decide)).mpr
    fig_isConnected

-- Neighborhood hypergraph of K²₃: every generated edge is the whole vertex
-- set (§2.1.2).

example (x : ↥(completeUniform (V := Fin 3) 2).verts) :
    (completeUniform (V := Fin 3) 2).neighborhoodHypergraph.edge x =
      Finset.univ := by
  fin_cases x <;> decide

-- The Fano hypergraph is not Helly: lines {0,1,3}, {0,4,5}, {1,2,4} are
-- pairwise intersecting with empty total intersection (§2.2). This is the
-- Fig. 2.8 phenomenon.

example : ¬fanoHypergraph.IsHelly := by
  unfold MultiHypergraph.IsHelly MultiHypergraph.IsIntersectingFamily
    MultiHypergraph.commonIntersection
  decide

/-! ## §2.3: subtree hypergraphs -/

/-- Intervals of the path `0–1–2` as hyperedges. -/
def pathExample : MultiHypergraph (Fin 3) (Fin 3) where
  verts := Finset.univ
  edge := ![{0, 1}, {1, 2}, {0, 1, 2}]
  edge_subset_verts := fun _i => Finset.subset_univ _

-- The interval hypergraph is a subtree hypergraph for the path tree.

example : pathExample.IsSubtreeHypergraph := by
  have hpath : (SimpleGraph.pathGraph 3).IsTree :=
    SimpleGraph.isTree_pathGraph.mpr (by norm_num)
  have hlift : ∀ {a b : Fin 3} (p : (SimpleGraph.pathGraph 3).Walk a b)
      (u v : ↥(Finset.univ : Finset (Fin 3))), u.val = a → v.val = b →
      ((SimpleGraph.pathGraph 3).comap Subtype.val).Reachable u v := by
    intro a b p
    induction p with
    | nil =>
        intro u v hu hv
        have huv : u = v := Subtype.ext (hu.trans hv.symm)
        subst huv
        exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih =>
        rename_i s t e
        intro u v hu hv
        obtain ⟨mw⟩ := ih ⟨_, Finset.mem_univ _⟩ v rfl hv
        exact ⟨SimpleGraph.Walk.cons
          (SimpleGraph.comap_adj.mpr (hu.symm ▸ hadj)) mw⟩
  have hΓtree : ((SimpleGraph.pathGraph 3).comap
      (Subtype.val : ↥(Finset.univ : Finset (Fin 3)) → Fin 3)).IsTree := by
    have : Nonempty ↥(Finset.univ : Finset (Fin 3)) :=
      ⟨⟨0, Finset.mem_univ 0⟩⟩
    refine ⟨⟨fun u v => ?_⟩, ?_⟩
    · obtain ⟨p⟩ := hpath.connected.preconnected u.val v.val
      exact hlift p u v rfl rfl
    · exact SimpleGraph.IsAcyclic.of_comap
        ⟨Subtype.val, Subtype.val_injective⟩ hpath.isAcyclic
  refine ⟨(SimpleGraph.pathGraph 3).comap Subtype.val, hΓtree, ?_⟩
  intro i
  constructor
  · fin_cases i <;> decide
  · intro u v hu hv
    fin_cases i <;> fin_cases u <;> fin_cases v <;>
      first
        | exact absurd hu (by decide)
        | exact absurd hv (by decide)
        | exact ⟨SimpleGraph.Walk.nil, by decide⟩
        | exact ⟨SimpleGraph.Walk.cons
            (SimpleGraph.comap_adj.mpr (by decide))
            SimpleGraph.Walk.nil, by decide⟩
        | exact ⟨SimpleGraph.Walk.cons (show
              ((SimpleGraph.pathGraph 3).comap Subtype.val).Adj _
                ⟨1, Finset.mem_univ 1⟩ from
              SimpleGraph.comap_adj.mpr (by decide))
            (SimpleGraph.Walk.cons
              (SimpleGraph.comap_adj.mpr (by decide))
              SimpleGraph.Walk.nil), by decide⟩

/-! ## §2.4: conformal hypergraphs -/

-- The Fig. 1.4 hypergraph is conformal (maximal cliques of its 2-section are
-- exactly its three hyperedges).

example : figHypergraph.IsConformal := by
  intro C hC
  by_cases h3 : (3 : Fin 5) ∈ C
  · have hCsub : C ⊆ figHypergraph.edge 1 := by
      intro x hx
      by_cases hx3 : x = 3
      · subst hx3
        decide
      · obtain ⟨i, hxi, h3i⟩ := hC.1.2 x hx 3 h3 hx3
        fin_cases i
        · exact absurd h3i (by decide)
        · exact hxi
        · exact absurd h3i (by decide)
    have hclique1 : figHypergraph.IsTwoSectionClique (figHypergraph.edge 1) := by
      unfold MultiHypergraph.IsTwoSectionClique
      decide
    exact ⟨1, Finset.Subset.antisymm (hC.2 _ hclique1 hCsub) hCsub⟩
  · by_cases h4 : (4 : Fin 5) ∈ C
    · have hCsub : C ⊆ figHypergraph.edge 2 := by
        intro x hx
        by_cases hx4 : x = 4
        · subst hx4
          decide
        · obtain ⟨i, hxi, h4i⟩ := hC.1.2 x hx 4 h4 hx4
          fin_cases i
          · exact absurd h4i (by decide)
          · exact absurd h4i (by decide)
          · exact hxi
      have hclique2 : figHypergraph.IsTwoSectionClique (figHypergraph.edge 2) := by
        unfold MultiHypergraph.IsTwoSectionClique
        decide
      exact ⟨2, Finset.Subset.antisymm (hC.2 _ hclique2 hCsub) hCsub⟩
    · have hCsub : C ⊆ figHypergraph.edge 0 := by
        intro x hx
        fin_cases x
        · decide
        · decide
        · decide
        · exact absurd hx h3
        · exact absurd hx h4
      have hclique0 : figHypergraph.IsTwoSectionClique (figHypergraph.edge 0) := by
        unfold MultiHypergraph.IsTwoSectionClique
        decide
      exact ⟨0, Finset.Subset.antisymm (hC.2 _ hclique0 hCsub) hCsub⟩

-- The Fano hypergraph is not conformal: the whole vertex set is a maximal
-- clique of `[Fano]₂ = K₇` but is not a hyperedge.

example : ¬fanoHypergraph.IsConformal := by
  intro hconf
  have hclique : fanoHypergraph.IsTwoSectionClique Finset.univ := by
    refine ⟨Finset.subset_univ _, ?_⟩
    intro x _ y _ hxy
    fin_cases x <;> fin_cases y <;>
      first
        | exact absurd rfl hxy
        | decide
  have hmax : fanoHypergraph.IsMaximalTwoSectionClique Finset.univ :=
    ⟨hclique, fun C' _ _ => Finset.subset_univ C'⟩
  obtain ⟨i, hi⟩ := hconf _ hmax
  fin_cases i <;> revert hi <;> decide

/-! ## §2.5: stable, transversal, matching predicates on Fig. 1.4 -/

example : figHypergraph.IsStrongStableSet {0, 3} := by
  unfold MultiHypergraph.IsStrongStableSet
  decide

example : figHypergraph.IsTransversal {0, 2} := by
  unfold MultiHypergraph.IsTransversal
  decide

example : figHypergraph.IsMatching {1, 2} := by
  unfold MultiHypergraph.IsMatching
  decide

/-! ## §2.5–2.6: matching/transversal numbers, König properties -/

theorem fig_matchingNumber : figHypergraph.matchingNumber = 2 := by
  classical
  apply le_antisymm
  · unfold matchingNumber
    apply Finset.sup_le
    intro M hM
    have hmatch := (Finset.mem_filter.mp hM).2
    by_contra hgt
    push Not at hgt
    have hMcard : M.card = 3 := by
      have hle := Finset.card_le_univ M
      simp only [Fintype.card_fin] at hle
      omega
    have hMuniv : M = Finset.univ :=
      Finset.eq_univ_of_card M (by rw [hMcard, Fintype.card_fin])
    have h01 := hmatch 0 (by rw [hMuniv]; exact Finset.mem_univ 0)
      1 (by rw [hMuniv]; exact Finset.mem_univ 1) (by norm_num)
    exact Finset.disjoint_left.mp h01
      (show (2 : Fin 5) ∈ figHypergraph.edge 0 by decide)
      (show (2 : Fin 5) ∈ figHypergraph.edge 1 by decide)
  · unfold matchingNumber
    have hmem : ({1, 2} : Finset (Fin 3)) ∈
        Finset.univ.filter (fun M => figHypergraph.IsMatching M) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        unfold MultiHypergraph.IsMatching; decide⟩
    have h := Finset.le_sup (f := Finset.card) hmem
    rwa [show ({1, 2} : Finset (Fin 3)).card = 2 from by decide] at h

theorem fig_transversalNumber : figHypergraph.transversalNumber = 2 := by
  apply le_antisymm
  · have h := transversalNumber_le_of_isTransversal (H := figHypergraph)
      (T := {0, 2}) (Finset.subset_univ _)
      (by unfold MultiHypergraph.IsTransversal; decide)
    rwa [show ({0, 2} : Finset (Fin 5)).card = 2 from by decide] at h
  · have h2 := matchingNumber_le_transversalNumber (H := figHypergraph) (by decide)
    rwa [fig_matchingNumber] at h2

example : figHypergraph.HasKonigProperty := by
  unfold MultiHypergraph.HasKonigProperty
  rw [fig_matchingNumber, fig_transversalNumber]

theorem fano_matchingNumber : fanoHypergraph.matchingNumber = 1 := by
  classical
  have hinter : ∀ i j : Fin 7, i ≠ j →
      (fanoHypergraph.edge i ∩ fanoHypergraph.edge j).Nonempty := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | decide
  apply le_antisymm
  · unfold matchingNumber
    apply Finset.sup_le
    intro M hM
    have hmatch := (Finset.mem_filter.mp hM).2
    by_contra hgt
    push Not at hgt
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨x, hx⟩ := hinter i j hij
    exact Finset.disjoint_left.mp (hmatch i hi j hj hij)
      (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
  · unfold matchingNumber
    have hmem : ({0} : Finset (Fin 7)) ∈
        Finset.univ.filter (fun M => fanoHypergraph.IsMatching M) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro a ha b hb hab
      obtain rfl := Finset.mem_singleton.mp ha
      obtain rfl := Finset.mem_singleton.mp hb
      exact absurd rfl hab
    have h := Finset.le_sup (f := Finset.card) hmem
    rwa [show ({0} : Finset (Fin 7)).card = 1 from by decide] at h

theorem fano_transversalNumber : fanoHypergraph.transversalNumber = 3 := by
  apply le_antisymm
  · have h := transversalNumber_le_of_isTransversal (H := fanoHypergraph)
      (T := {0, 1, 3}) (Finset.subset_univ _)
      (by unfold MultiHypergraph.IsTransversal; decide)
    rwa [show ({0, 1, 3} : Finset (Fin 7)).card = 3 from by decide] at h
  · obtain ⟨T, hT, -, hTcard⟩ :=
      exists_transversal_card_eq (H := fanoHypergraph) (by decide)
    by_contra hlt
    push Not at hlt
    have hT2 : T.card ≤ 2 := by omega
    have hnot : ¬fanoHypergraph.IsTransversal T := by
      have hall : ∀ S : Finset (Fin 7), S.card ≤ 2 →
          ¬∀ i, (S ∩ fanoHypergraph.edge i).Nonempty := by decide
      exact hall T hT2
    exact hnot hT

example : ¬fanoHypergraph.HasKonigProperty := by
  unfold MultiHypergraph.HasKonigProperty
  rw [fano_matchingNumber, fano_transversalNumber]
  norm_num

theorem fig_strongStabilityNumber : figHypergraph.strongStabilityNumber = 2 := by
  classical
  apply le_antisymm
  · unfold strongStabilityNumber
    apply Finset.sup_le
    intro S hS
    have hstrong := (Finset.mem_filter.mp hS).2.2
    have hall : ∀ S : Finset (Fin 5),
        (∀ i, (S ∩ figHypergraph.edge i).card ≤ 1) → S.card ≤ 2 := by decide
    exact hall S hstrong
  · unfold strongStabilityNumber
    have hmem : ({0, 3} : Finset (Fin 5)) ∈
        figHypergraph.verts.powerset.filter
          (fun A => figHypergraph.IsStrongStableSet A) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by
        unfold MultiHypergraph.IsStrongStableSet; decide⟩
    have h := Finset.le_sup (f := Finset.card) hmem
    rwa [show ({0, 3} : Finset (Fin 5)).card = 2 from by decide] at h

theorem fig_coveringNumber : figHypergraph.coveringNumber = 2 := by
  apply le_antisymm
  · have h := coveringNumber_le_of_isHyperedgeCover (H := figHypergraph)
      (J := {1, 2}) (by unfold MultiHypergraph.IsHyperedgeCover; decide)
    rwa [show ({1, 2} : Finset (Fin 3)).card = 2 from by decide] at h
  · have h := strongStability_le_coveringNumber figHypergraph
      (by unfold MultiHypergraph.IsWithoutIsolatedVertex; decide)
    rwa [fig_strongStabilityNumber] at h

example : figHypergraph.HasDualKonigProperty := by
  unfold MultiHypergraph.HasDualKonigProperty
  rw [fig_strongStabilityNumber, fig_coveringNumber]

/-- Gilmore's condition without the nonempty-vertex hypothesis is vacuous
for the empty hypergraph (no vertices to quantify over) while Helly fails
on the empty family — hence the `verts.Nonempty` hypothesis in
`isHelly_iff_gilmore`. -/
example : (∀ x y z : Fin 0,
      (emptyHypergraph.commonIntersection (Finset.univ.filter
        (fun i => (x ∈ emptyHypergraph.edge i ∧ y ∈ emptyHypergraph.edge i) ∨
          (x ∈ emptyHypergraph.edge i ∧ z ∈ emptyHypergraph.edge i) ∨
          (y ∈ emptyHypergraph.edge i ∧ z ∈ emptyHypergraph.edge i)))).Nonempty) ∧
    ¬ emptyHypergraph.IsHelly := by
  constructor
  · intro x
    exact Fin.elim0 x
  · intro h
    obtain ⟨x, -⟩ := h ∅ (fun i hi => absurd hi (Finset.notMem_empty i))
    exact Fin.elim0 x

end Bretto.Examples
