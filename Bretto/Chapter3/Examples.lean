import Bretto.Chapter1.Examples
import Bretto.Chapter3.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000

/-!
# Chapter 3 executable examples

Examples validating the coloring definitions of `Bretto/Chapter3/Basic.lean`
against the book's examples (Fano plane, Fig. 1.4) and small edge cases.
-/

namespace Bretto.Examples

open MultiHypergraph

/-! ## §3.1: coloring and chromatic number -/

/-- A 2-coloring of the Fig. 1.4 hypergraph. -/
def figTwoColoring : Fin 5 → Fin 2 := ![0, 0, 1, 0, 1]

example : figHypergraph.HasKColoring 2 := ⟨figTwoColoring, by decide⟩

example : ¬figHypergraph.HasKColoring 1 := by decide

theorem figHypergraph_chromaticNumber : figHypergraph.chromaticNumber = 2 := by
  apply le_antisymm
  · exact chromaticNumber_min _ ⟨figTwoColoring, by decide⟩
  · by_contra hlt
    rw [not_le] at hlt
    exact (by decide : ¬figHypergraph.HasKColoring 1)
      (HasKColoring.mono (by omega) (chromaticNumber_spec _ ⟨0, Finset.mem_univ 0⟩))

/-- A single pair edge, for the `Δ = 1` counterexample to Theorem 3.2 as
printed (p. 45): exceptions (i) `Δ = 2` and (ii) `Δ > 2` do not apply, yet
`χ = 2 > Δ = 1`. -/
def pairEdgeHypergraph : MultiHypergraph (Fin 2) (Fin 1) where
  verts := Finset.univ
  edge := fun _ => Finset.univ
  edge_subset_verts := fun _ => Finset.Subset.rfl

theorem pairEdgeHypergraph_isLinear : pairEdgeHypergraph.IsLinear :=
  ⟨fun i j _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm,
    fun i j hij => (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim⟩

theorem pairEdgeHypergraph_not_isLoop : ∀ i, ¬ pairEdgeHypergraph.IsLoop i := by
  intro i
  show ¬ ((Finset.univ : Finset (Fin 2)).card = 1)
  decide

example : pairEdgeHypergraph.maxStarCard = 1 := by decide

theorem pairEdgeHypergraph_chromaticNumber :
    pairEdgeHypergraph.chromaticNumber = 2 := by
  apply le_antisymm
  · exact chromaticNumber_min _ ⟨fun x => x, by decide⟩
  · by_contra hlt
    rw [not_le] at hlt
    exact (by decide : ¬ pairEdgeHypergraph.HasKColoring 1)
      (HasKColoring.mono (by omega)
        (chromaticNumber_spec _ ⟨0, Finset.mem_univ 0⟩))

/-- Counterexample to Theorem 3.2 as printed: linear, loop-free, `Δ = 1`,
`χ = 2` (see `docs/ERRATA.md` E11). -/
example : pairEdgeHypergraph.IsLinear ∧ (∀ i, ¬ pairEdgeHypergraph.IsLoop i) ∧
    pairEdgeHypergraph.maxStarCard = 1 ∧ pairEdgeHypergraph.chromaticNumber = 2 ∧
    ¬ pairEdgeHypergraph.chromaticNumber ≤ pairEdgeHypergraph.maxStarCard :=
  ⟨pairEdgeHypergraph_isLinear, pairEdgeHypergraph_not_isLoop, by decide,
    pairEdgeHypergraph_chromaticNumber, by
    rw [pairEdgeHypergraph_chromaticNumber]
    decide⟩

/-- A 3-coloring of the Fano plane. -/
def fanoThreeColoring : Fin 7 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0]

example : fanoHypergraph.HasKColoring 3 := ⟨fanoThreeColoring, by decide⟩

/-- The Fano plane is not bicolorable (§3.2.6, p. 49). -/
example : ¬fanoHypergraph.IsBicolorable := by decide

theorem fanoHypergraph_chromaticNumber : fanoHypergraph.chromaticNumber = 3 := by
  apply le_antisymm
  · exact chromaticNumber_min _ ⟨fanoThreeColoring, by decide⟩
  · by_contra hlt
    rw [not_le] at hlt
    exact (by decide : ¬fanoHypergraph.IsBicolorable)
      (HasKColoring.mono (by omega) (chromaticNumber_spec _ ⟨0, Finset.mem_univ 0⟩))

-- Edge cases of the `χ = 0` convention (`docs/GAPS.md` §17).

example : emptyHypergraph.chromaticNumber = 0 := by
  apply le_antisymm
  · exact chromaticNumber_min _ ⟨fun x => Fin.elim0 x, fun i => Fin.elim0 i⟩
  · exact Nat.zero_le _

/-- Empty vertex finset inside a nonempty ambient type: `χ = χ̄ = 0` by the
convention of `docs/GAPS.md` §17 (a plain `Nat.find` over colorings would
give `1`, since no function `Fin 1 → Fin 0` exists). -/
def emptyVertsHypergraph : MultiHypergraph (Fin 1) (Fin 0) where
  verts := ∅
  edge := Fin.elim0
  edge_subset_verts := by
    intro i
    exact Fin.elim0 i

example : emptyVertsHypergraph.chromaticNumber = 0 :=
  chromaticNumber_eq_zero_of_verts_empty _ rfl

example : emptyVertsHypergraph.strongChromaticNumber = 0 :=
  strongChromaticNumber_eq_zero_of_verts_empty _ rfl

example : trivialHypergraph.chromaticNumber = 1 := by
  apply le_antisymm
  · exact chromaticNumber_min _ ⟨fun _ => 0, fun i => Fin.elim0 i⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨c, -⟩ : trivialHypergraph.HasKColoring 0 :=
      HasKColoring.mono (by omega) (chromaticNumber_spec _ ⟨0, Finset.mem_univ 0⟩)
    exact Fin.elim0 (c 0)

/-! ## §3.2.1: strong colorings -/

example : singleEdge2.HasStrongKColoring 2 := ⟨id, by decide⟩

example : ¬singleEdge2.HasStrongKColoring 1 := by decide

theorem singleEdge2_strongChromaticNumber : singleEdge2.strongChromaticNumber = 2 := by
  apply le_antisymm
  · exact strongChromaticNumber_min _ ⟨id, by decide⟩
  · by_contra hlt
    rw [not_le] at hlt
    exact (by decide : ¬singleEdge2.HasStrongKColoring 1)
      (HasStrongKColoring.mono (by omega) (strongChromaticNumber_spec _ ⟨0, by decide⟩))

/-! ## §3.2.2: equitable colorings -/

example : singleEdge2.IsEquitableKColoring (by norm_num : 0 < 2) ![0, 1] := by
  intro i t
  fin_cases i; fin_cases t
  all_goals decide

/-! ## §3.2.3: good colorings and Lemma 3.2 -/

/-- A good 3-coloring of Fig. 1.4. -/
def figGoodColoring : Fin 5 → Fin 3 := ![0, 1, 2, 0, 2]

example : figHypergraph.IsGoodKColoring figGoodColoring := by
  intro i
  fin_cases i <;> decide

-- Lemma 3.2(ii) applied: `k = 3 ≥ r(H) = 3`, so the good coloring is strong.

example : figHypergraph.IsStrongKColoring figGoodColoring := by
  have hgood : figHypergraph.IsGoodKColoring figGoodColoring := by
    intro i
    fin_cases i <;> decide
  have hrank : ∀ i, (figHypergraph.edge i).card ≤ 3 := by
    intro i
    fin_cases i <;> decide
  exact hgood.isStrongKColoring hrank

/-- A good 2-coloring of Fig. 1.4. -/
def figGoodTwoColoring : Fin 5 → Fin 2 := ![0, 0, 1, 0, 1]

-- Lemma 3.2(i) applied: `k = 2 ≤ cr(H) = 2`, so both color classes are
-- transversals.

example : ∀ t : Fin 2,
    figHypergraph.IsTransversal (figHypergraph.verts.filter
      fun x => figGoodTwoColoring x = t) := by
  have hgood : figHypergraph.IsGoodKColoring figGoodTwoColoring := by
    intro i
    fin_cases i <;> decide
  have hcr : ∀ i, 2 ≤ (figHypergraph.edge i).card := by
    intro i
    fin_cases i <;> decide
  exact fun t => hgood.isTransversal hcr t

/-! ## §3.2.4: uniform colorings -/

example : singleEdge2.IsUniformKColoring (by norm_num : 0 < 2) ![0, 1] := by
  intro t
  fin_cases t <;> decide

/-! ## §3.2.5: hyperedge colorings and the chromatic index -/

/-- A hyperedge 2-coloring of Fig. 1.4: `e₀` red, `e₁` and `e₂` blue. -/
def figEdgeColoring : Fin 3 → Fin 2 := ![0, 1, 1]

example : figHypergraph.HasHyperedgeKColoring 2 := ⟨figEdgeColoring, by decide⟩

example : ¬figHypergraph.HasHyperedgeKColoring 1 := by decide

theorem figHypergraph_chromaticIndex : figHypergraph.chromaticIndex = 2 := by
  apply le_antisymm
  · exact chromaticIndex_min _ ⟨figEdgeColoring, by decide⟩
  · by_contra hlt
    rw [not_le] at hlt
    exact (by decide : ¬figHypergraph.HasHyperedgeKColoring 1)
      (HasHyperedgeKColoring.mono (by omega) (chromaticIndex_spec _))

-- Fig. 1.4 has `q(H) = Δ(H) = 2`: the hyperedge coloring property holds.

example : figHypergraph.HasHyperedgeColoringProperty := by
  unfold MultiHypergraph.HasHyperedgeColoringProperty
  rw [figHypergraph_chromaticIndex]
  decide

/-! ## §3.2.6: Sterboul cycles have length at least `3` -/

/-- Regression pin for audit F6: the single edge has no Sterboul cycle.
With the previous length-`≥ 1` definition, the length-1 cycle
`PathData ![x, x]` with the unique edge would have been one. -/
example : ∀ (x : Fin 2) (len : ℕ) (hlen : 3 ≤ len)
    (pd : singleEdge2.PathData x x len), ¬ singleEdge2.IsSterboulCycle hlen pd := by
  intro x len hlen pd _
  exfalso
  have hle := Fintype.card_le_of_injective pd.edgeAt pd.edge_injective
  simp at hle
  omega

end Bretto.Examples
