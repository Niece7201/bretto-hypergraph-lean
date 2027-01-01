import Bretto.Chapter4.Basic
import Bretto.Meta.Tag

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chapter 4, §4.5.2: Fagin's acyclicity hierarchy (Berge ⊊ γ ⊊ β ⊊ α)

Fagin (1983, *J. ACM* 30(3), 514–550) and Brault-Baron (2014) organize
hypergraph acyclicity into the strict hierarchy:

  `Berge-acyclic ⟹ γ-acyclic ⟹ β-acyclic ⟹ α-acyclic`.

Bretto §4.5.1–4.5.2 defines `α`-, `β`-, and `γ`-acyclicity (pp. 72–75) and
proves `β`-acyclicity equivalences (Theorem 4.13), while leaving `γ`-acyclicity
and Berge-acyclicity undeveloped. This module formalizes:

1. `IsBergeAcyclic` (no cycle of length `≥ 2`, equivalently incidence graph
   acyclic) and hereditary closure under partial hypergraphs for both
   Berge- and `γ`-acyclicity.
2. The full implication chain `Berge ⟹ γ ⟹ β ⟹ α` (`IsBergeAcyclic.isGammaAcyclic`,
   `IsGammaAcyclic.isBetaAcyclic`, `IsBetaAcyclic.isAlphaAcyclic`).
3. Concrete kernel-checked separation witnesses showing every inclusion is
   strict: `gammaNotBerge` (`γ`-acyclic, not Berge-acyclic) and `betaNotGamma`
   (`β`-acyclic, not `γ`-acyclic); `cH` in `Chapter4/Examples.lean` witnesses
   `α`-acyclic, not `β`-acyclic.
-/

namespace Bretto

universe u v

namespace MultiHypergraph

variable {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]

/-- **Berge-acyclicity** (Fagin 1983 §2): `H` has no cycle of length `≥ 2`
(equivalently, its incidence graph is a forest). -/
def IsBergeAcyclic (H : MultiHypergraph V ι) : Prop :=
  ∀ {x : V} {len : ℕ}, H.PathData x x len → ¬ (2 ≤ len)

omit [DecidableEq V] in
/-- Berge-acyclicity implies `γ`-acyclicity (Fagin 1983). -/
@[bretto "B4.5-berge-implies-gamma" (page := 75) (status := proved) (fidelity := convention)
  (note := "Fagin (1983) acyclicity hierarchy: Berge-acyclic ⇒ γ-acyclic")]
theorem IsBergeAcyclic.isGammaAcyclic {H : MultiHypergraph V ι}
    (h : H.IsBergeAcyclic) : H.IsGammaAcyclic :=
  fun pd hgamma => h pd (le_trans (by decide : 2 ≤ 3) hgamma.1)

/-- For a simple hypergraph with nonempty edges, `β`-acyclicity implies
`α`-acyclicity (via Theorem 4.13(a⇔c) applied to `J = Finset.univ`). -/
@[bretto "B4.5-beta-implies-alpha" (page := 73) (status := proved) (fidelity := faithful)
  (note := "Fagin (1983) acyclicity hierarchy: β-acyclic ⇒ α-acyclic for simple hypergraphs")]
theorem IsBetaAcyclic.isAlphaAcyclic [DecidableEq ι] {H : MultiHypergraph V ι}
    (hsimple : H.IsSimpleHypergraph) (hbeta : H.IsBetaAcyclic) :
    H.IsAlphaAcyclic := by
  have hall := (isBetaAcyclic_iff_forall_subhypergraph_isAlphaAcyclic H hsimple).mp hbeta
  have huniv := hall Finset.univ
  refine ⟨hsimple, ?_⟩
  intro V' hV' hconn hne
  have hV'sub : V' ⊆ (H.partialHypergraph Finset.univ).verts := by
    intro v hv
    obtain ⟨u⟩ := hne
    have hu_ne : u.1.Nonempty := by
      have hu := u.2
      rw [mem_maximalInducedTraces_iff, mem_inducedTraceSet_iff] at hu
      obtain ⟨i, hi, heq⟩ := hu.1
      simp only [inducedIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [← heq]
      exact hi.1
    obtain ⟨u0, hu0⟩ := hu_ne
    have hu0_V' : u0 ∈ V' := (H.reducedInduced V' hV').edge_subset_verts u hu0
    obtain ⟨n, hw⟩ := hconn v hv u0 hu0_V'
    cases hw with
    | zero =>
        have hu := u.2
        rw [mem_maximalInducedTraces_iff, mem_inducedTraceSet_iff] at hu
        obtain ⟨i, -, heq⟩ := hu.1
        rw [← heq] at hu0
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Finset.mem_inter.mp hu0).1⟩
    | succ hadj _ =>
        obtain ⟨e', hv_e', -⟩ := hadj
        have he' := e'.2
        rw [mem_maximalInducedTraces_iff, mem_inducedTraceSet_iff] at he'
        obtain ⟨i, -, heq⟩ := he'.1
        change v ∈ e'.1 at hv_e'
        rw [← heq] at hv_e'
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Finset.mem_inter.mp hv_e').1⟩
  have htrace_eq : (H.partialHypergraph Finset.univ).maximalInducedTraces V' =
      H.maximalInducedTraces V' := by
    have hset : (H.partialHypergraph Finset.univ).inducedTraceSet V' = H.inducedTraceSet V' := by
      ext s
      simp only [mem_inducedTraceSet_iff]
      constructor
      · rintro ⟨⟨i, _⟩, hi, rfl⟩
        refine ⟨i, ?_, rfl⟩
        dsimp only [inducedIndices] at hi ⊢
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ i, hi.2⟩
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨i, Finset.mem_univ i⟩, ?_, rfl⟩
        dsimp only [inducedIndices] at hi ⊢
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, hi.2⟩
    ext s
    simp only [mem_maximalInducedTraces_iff, hset]
  -- Transfer `IsConnected` and `Nonempty` to `(H.partialHypergraph Finset.univ).reducedInduced V' hV'sub`.
  have hred_eq : ∀ s, s ∈ (H.partialHypergraph Finset.univ).maximalInducedTraces V' ↔
      s ∈ H.maximalInducedTraces V' := fun s => by rw [htrace_eq]
  have hne' : Nonempty {s : Finset V // s ∈ (H.partialHypergraph Finset.univ).maximalInducedTraces V'} := by
    obtain ⟨u⟩ := hne
    exact ⟨⟨u.1, (hred_eq u.1).mpr u.2⟩⟩
  have hwalk_transfer : ∀ {n : ℕ} {a b : V},
      (H.reducedInduced V' hV').WalkIn n a b ↔
      ((H.partialHypergraph Finset.univ).reducedInduced V' hV'sub).WalkIn n a b := by
    intro n a b
    constructor <;> intro hw
    · induction hw with
      | zero x => exact WalkIn.zero x
      | succ hadj _ ih =>
          obtain ⟨e, ha, hb⟩ := hadj
          exact WalkIn.succ ⟨⟨e.1, (hred_eq e.1).mpr e.2⟩, ha, hb⟩ ih
    · induction hw with
      | zero x => exact WalkIn.zero x
      | succ hadj _ ih =>
          obtain ⟨e, ha, hb⟩ := hadj
          exact WalkIn.succ ⟨⟨e.1, (hred_eq e.1).mp e.2⟩, ha, hb⟩ ih
  have hconn' : ((H.partialHypergraph Finset.univ).reducedInduced V' hV'sub).IsConnected := by
    intro a ha b hb
    obtain ⟨n, hw⟩ := hconn a ha b hb
    exact ⟨n, (hwalk_transfer).mp hw⟩
  obtain ⟨A, hAsub, ⟨e₁, e₂, hAeq⟩, hA⟩ := huniv.2 V' hV'sub hconn' hne'
  refine ⟨A, hAsub, ⟨⟨e₁.1, (hred_eq e₁.1).mp e₁.2⟩, ⟨e₂.1, (hred_eq e₂.1).mp e₂.2⟩, hAeq⟩, ?_⟩
  have hind_eq : ∀ {n : ℕ} {a b : V},
      (((H.partialHypergraph Finset.univ).reducedInduced V' hV'sub).induced (V' \ A) Finset.sdiff_subset).WalkIn n a b ↔
      ((H.reducedInduced V' hV').induced (V' \ A) Finset.sdiff_subset).WalkIn n a b := by
    intro n a b
    constructor <;> intro hw
    · induction hw with
      | zero x => exact WalkIn.zero x
      | succ hadj _ ih =>
          obtain ⟨⟨e, he⟩, ha, hb⟩ := hadj
          refine WalkIn.succ ⟨⟨⟨e.1, (hred_eq e.1).mp e.2⟩, ?_⟩, ha, hb⟩ ih
          rw [inducedIndices, Finset.mem_filter] at he ⊢
          exact ⟨Finset.mem_univ _, he.2⟩
    · induction hw with
      | zero x => exact WalkIn.zero x
      | succ hadj _ ih =>
          obtain ⟨⟨e, he⟩, ha, hb⟩ := hadj
          refine WalkIn.succ ⟨⟨⟨e.1, (hred_eq e.1).mpr e.2⟩, ?_⟩, ha, hb⟩ ih
          rw [inducedIndices, Finset.mem_filter] at he ⊢
          exact ⟨Finset.mem_univ _, he.2⟩
  rcases hA with hemp | hcomp
  · exact Or.inl hemp
  · right
    -- Compare component counts using the walk equivalence.
    have hcomp_eq : ∀ (H₁ : MultiHypergraph V {s : Finset V // s ∈ (H.partialHypergraph Finset.univ).maximalInducedTraces V'})
        (H₂ : MultiHypergraph V {s : Finset V // s ∈ H.maximalInducedTraces V'}),
        H₁.verts = H₂.verts →
        (∀ a b, H₁.SameComponent a b ↔ H₂.SameComponent a b) →
        H₁.components.card = H₂.components.card := by
      intro H₁ H₂ hv hsc
      classical
      let f : Quotient H₁.sameComponentSetoid → Quotient H₂.sameComponentSetoid :=
        Quotient.map' id (fun a b hab => (hsc a b).mp hab)
      have hf_inj : Function.Injective f := by
        intro q₁ q₂ heq
        induction q₁ using Quotient.ind with | _ a =>
        induction q₂ using Quotient.ind with | _ b =>
        exact Quotient.sound ((hsc a b).mpr (Quotient.exact heq))
      have himg : H₂.components = H₁.components.image f := by
        ext q
        simp only [components, Finset.mem_image, hv]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨Quotient.mk H₁.sameComponentSetoid x, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨q₁, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
      rw [himg, Finset.card_image_of_injective _ hf_inj]
    have h1 := hcomp_eq
      ((H.partialHypergraph Finset.univ).reducedInduced V' hV'sub)
      (H.reducedInduced V' hV') rfl
      (fun a b => ⟨fun ⟨n, hw⟩ => ⟨n, hwalk_transfer.mpr hw⟩,
        fun ⟨n, hw⟩ => ⟨n, hwalk_transfer.mp hw⟩⟩)
    -- Same for the induced subhypergraphs on `V' \ A`.
    have h2 : (((H.partialHypergraph Finset.univ).reducedInduced V' hV'sub).induced (V' \ A) Finset.sdiff_subset).components.card =
        ((H.reducedInduced V' hV').induced (V' \ A) Finset.sdiff_subset).components.card := by
      classical
      let K₁ := ((H.partialHypergraph Finset.univ).reducedInduced V' hV'sub).induced (V' \ A) Finset.sdiff_subset
      let K₂ := (H.reducedInduced V' hV').induced (V' \ A) Finset.sdiff_subset
      have hsc : ∀ a b, K₁.SameComponent a b ↔ K₂.SameComponent a b := fun a b =>
        ⟨fun ⟨n, hw⟩ => ⟨n, hind_eq.mp hw⟩, fun ⟨n, hw⟩ => ⟨n, hind_eq.mpr hw⟩⟩
      let f : Quotient K₁.sameComponentSetoid → Quotient K₂.sameComponentSetoid :=
        Quotient.map' id (fun a b hab => (hsc a b).mp hab)
      have hf_inj : Function.Injective f := by
        intro q₁ q₂ heq
        induction q₁ using Quotient.ind with | _ a =>
        induction q₂ using Quotient.ind with | _ b =>
        exact Quotient.sound ((hsc a b).mpr (Quotient.exact heq))
      have himg : K₂.components = K₁.components.image f := by
        ext q
        simp only [components, Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨Quotient.mk K₁.sameComponentSetoid x, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨q₁, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
      rw [himg, Finset.card_image_of_injective _ hf_inj]
    change (H.reducedInduced V' hV').components.card <
      ((H.reducedInduced V' hV').induced (V' \ A) Finset.sdiff_subset).components.card
    rw [← h1, ← h2]
    exact hcomp

/-- Hereditary closure of Berge-acyclicity under partial hypergraphs. -/
theorem IsBergeAcyclic.partialHypergraph {H : MultiHypergraph V ι}
    (h : H.IsBergeAcyclic) (J : Finset ι) :
    (H.partialHypergraph J).IsBergeAcyclic := by
  intro x len pd hlen
  let pd' : H.PathData x x len :=
    { vertex := pd.vertex
      edgeAt := fun t => (pd.edgeAt t).val
      vertex_zero := pd.vertex_zero
      vertex_last := pd.vertex_last
      mem_edge := pd.mem_edge
      vertex_distinct := pd.vertex_distinct
      edge_injective := fun a b hab => pd.edge_injective (Subtype.ext hab) }
  exact h pd' hlen

/-- Hereditary closure of `γ`-acyclicity under partial hypergraphs. -/
theorem IsGammaAcyclic.partialHypergraph {H : MultiHypergraph V ι}
    (h : H.IsGammaAcyclic) (J : Finset ι) :
    (H.partialHypergraph J).IsGammaAcyclic := by
  intro x len pd hgamma
  let pd' : H.PathData x x len :=
    { vertex := pd.vertex
      edgeAt := fun t => (pd.edgeAt t).val
      vertex_zero := pd.vertex_zero
      vertex_last := pd.vertex_last
      mem_edge := pd.mem_edge
      vertex_distinct := pd.vertex_distinct
      edge_injective := fun a b hab => pd.edge_injective (Subtype.ext hab) }
  exact h pd' hgamma

/-! ## Strict separation witnesses: Berge ⊊ γ ⊊ β -/

/-- Witness that `γ`-acyclicity does NOT imply Berge-acyclicity:
two edges `{0, 1, 2}` and `{0, 1, 3}` on `Fin 4` share two vertices, giving a
Berge 2-cycle, yet with only 2 edges there can be no `γ`-cycle (length `≥ 3`). -/
def gammaNotBerge : MultiHypergraph (Fin 4) (Fin 2) where
  verts := Finset.univ
  edge := ![{0, 1, 2}, {0, 1, 3}]
  edge_subset_verts := fun _ => Finset.subset_univ _

theorem gammaNotBerge_isGammaAcyclic : gammaNotBerge.IsGammaAcyclic := by
  intro x len pd hgamma
  have hle : len ≤ 2 := by
    have hinj := pd.edge_injective
    have hcard := Fintype.card_le_of_injective pd.edgeAt hinj
    simpa using hcard
  have := hgamma.1
  omega

theorem gammaNotBerge_not_isBergeAcyclic : ¬ gammaNotBerge.IsBergeAcyclic := by
  intro hberge
  let pd : gammaNotBerge.PathData 0 0 2 :=
    { vertex := ![0, 1, 0]
      edgeAt := ![0, 1]
      vertex_zero := rfl
      vertex_last := rfl
      mem_edge := fun k => by fin_cases k <;> decide
      vertex_distinct := fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all
      edge_injective := fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all }
  exact hberge pd le_rfl

/-- Witness that `β`-acyclicity does NOT imply `γ`-acyclicity (Fagin 1983):
edges `{0, 1, 2}`, `{0, 1, 3}`, `{0, 2, 4}` on `Fin 5`. Vertex `0` belongs to
all three edges, so every 3-cycle contains `0` (hence no `β`-cycle), while
`(0, e₁, 1, e₀, 2, e₂, 0)` is a `γ`-cycle. -/
def betaNotGamma : MultiHypergraph (Fin 5) (Fin 3) where
  verts := Finset.univ
  edge := ![{0, 1, 2}, {0, 1, 3}, {0, 2, 4}]
  edge_subset_verts := fun _ => Finset.subset_univ _

theorem betaNotGamma_not_isGammaAcyclic : ¬ betaNotGamma.IsGammaAcyclic := by
  intro hgamma
  let pd : betaNotGamma.PathData 0 0 3 :=
    { vertex := ![0, 1, 2, 0]
      edgeAt := ![1, 0, 2]
      vertex_zero := rfl
      vertex_last := rfl
      mem_edge := fun k => by fin_cases k <;> decide
      vertex_distinct := fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all
      edge_injective := fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all }
  apply hgamma pd
  refine ⟨le_rfl, ?_⟩
  intro i j hi hmem
  fin_cases i <;> fin_cases j <;> simp_all [pd, betaNotGamma, cyclePred]

theorem betaNotGamma_isBetaAcyclic : betaNotGamma.IsBetaAcyclic := by
  intro x len pd hbeta
  have hle : len ≤ 3 := by
    have hcard := Fintype.card_le_of_injective pd.edgeAt pd.edge_injective
    simpa using hcard
  have hlen3 : len = 3 := by have := hbeta.1; omega
  subst hlen3
  -- `pd.edgeAt : Fin 3 → Fin 3` is injective, hence surjective, so all 3 edges appear.
  have hsurj : Function.Surjective pd.edgeAt := Finite.surjective_of_injective pd.edge_injective
  -- Vertex `0` belongs to all 3 edges; show `0` must be one of the 3 cycle vertices!
  have h0_mem_all : ∀ j : Fin 3, (0 : Fin 5) ∈ betaNotGamma.edge (pd.edgeAt j) := fun j => by
    generalize pd.edgeAt j = e
    fin_cases e <;> decide
  -- For each step `t : Fin 3`, `pd.vertex t.castSucc ∈ edge (edgeAt t) ∩ edge (edgeAt (cyclePred t))`.
  -- Check that the pairwise intersections of the 3 edges of `betaNotGamma` are `{0, 1}`, `{0, 2}`, `{0}`!
  have hex0 : ∃ i : Fin 3, pd.vertex i.castSucc = 0 := by
    -- Find `j1` with `edgeAt j1 = 1` and `j2` with `edgeAt j2 = 2`.
    obtain ⟨j1, hj1⟩ := hsurj 1
    obtain ⟨j2, hj2⟩ := hsurj 2
    have hne : j1 ≠ j2 := fun h => by rw [h] at hj1; rw [hj1] at hj2; exact absurd hj2 (by decide)
    -- In `Fin 3`, two distinct indices are adjacent in cyclic order (`cyclePred j1 = j2 ∨ cyclePred j2 = j1`).
    have hadj : cyclePred j1 = j2 ∨ cyclePred j2 = j1 := by
      fin_cases j1 <;> fin_cases j2 <;> simp_all [cyclePred]
    rcases hadj with h12 | h21
    · refine ⟨j1, ?_⟩
      have hm1 : pd.vertex j1.castSucc ∈ betaNotGamma.edge (pd.edgeAt j1) := (pd.mem_edge j1).1
      have hm2 : pd.vertex j1.castSucc ∈ betaNotGamma.edge (pd.edgeAt j2) := by
        rw [← h12]
        have hsucc : (cyclePred j1).succ = j1.castSucc ∨
            ((cyclePred j1).succ = Fin.last 3 ∧ j1.castSucc = 0) := by
          fin_cases j1 <;> simp [cyclePred]
        rcases hsucc with h | ⟨h1, h2⟩
        · rw [← h]; exact (pd.mem_edge (cyclePred j1)).2
        · have hm := (pd.mem_edge (cyclePred j1)).2
          rw [h1, pd.vertex_last] at hm
          rw [h2, pd.vertex_zero]
          exact hm
      rw [hj1] at hm1; rw [hj2] at hm2
      revert hm1 hm2
      generalize pd.vertex j1.castSucc = v
      fin_cases v <;> decide
    · refine ⟨j2, ?_⟩
      have hm2 : pd.vertex j2.castSucc ∈ betaNotGamma.edge (pd.edgeAt j2) := (pd.mem_edge j2).1
      have hm1 : pd.vertex j2.castSucc ∈ betaNotGamma.edge (pd.edgeAt j1) := by
        rw [← h21]
        have hsucc : (cyclePred j2).succ = j2.castSucc ∨
            ((cyclePred j2).succ = Fin.last 3 ∧ j2.castSucc = 0) := by
          fin_cases j2 <;> simp [cyclePred]
        rcases hsucc with h | ⟨h1, h2⟩
        · rw [← h]; exact (pd.mem_edge (cyclePred j2)).2
        · have hm := (pd.mem_edge (cyclePred j2)).2
          rw [h1, pd.vertex_last] at hm
          rw [h2, pd.vertex_zero]
          exact hm
      rw [hj1] at hm1; rw [hj2] at hm2
      revert hm1 hm2
      generalize pd.vertex j2.castSucc = v
      fin_cases v <;> decide
  obtain ⟨i, hi⟩ := hex0
  -- There is a third index `j : Fin 3` with `j ≠ i` and `j ≠ cyclePred i`.
  have hthird : ∃ j : Fin 3, j ≠ i ∧ j ≠ cyclePred i := by
    fin_cases i
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  obtain ⟨j, hj1, hj2⟩ := hthird
  have hmem : pd.vertex i.castSucc ∈ betaNotGamma.edge (pd.edgeAt j) := by
    rw [hi]; exact h0_mem_all j
  rcases hbeta.2 i j hmem with rfl | rfl
  · exact hj1 rfl
  · exact hj2 rfl

end MultiHypergraph

end Bretto
