import Bretto.Chapter6.Basic
import Bretto.Meta.Tag

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chapter 6 extensions: directed hypergraph acyclicity, B-connectivity, and cutset duality

This module fills the Chapter 6 gaps exposed by `docs/ERRATA.md` E9 (Corollary
6.1 is false in both directions as printed) with canonical theorems from the
directed-hypergraph literature:

1. **Directed hypergraph acyclicity characterizations** (repairing Corollary 6.1):
   - `hasNoHypercycle_iff_exists_topologicalOrder`: `H` is acyclic iff its
     hyperarcs admit a topological ordering `ord : ι → ℕ` such that
     `(H.head i ∩ H.tail j).Nonempty → ord i < ord j`.
   - `hasNoHypercycle_iff_forall_nonempty_exists_sourceArc`: `H` is acyclic iff
     every nonempty subset of hyperarcs has a source hyperarc (and dually a
     sink hyperarc).
   - `HasNoHypercycle.exists_sourceArc_and_sinkArc`: every nonempty acyclic
     dirhypergraph has a source hyperarc and a sink hyperarc (the true form of
     the forward direction of Corollary 6.1).
2. **Gallo–Longo–Pallottino–Nguyen (1993) B-connectivity & Cutset Duality**
   (*Discrete Applied Mathematics* 42, 177–201, §§2–4; Ausiello & Laura 2017):
   - `IsBHypergraph`, `IsFHypergraph`, and `isFHypergraph_iff_reverseDir_isBHypergraph`.
   - `IsBConnected` (forward-chaining / B-reachability), `cutset`, `bReduction`,
     `IsSuperConnected`.
   - **Theorem 4.1 (`not_isBConnected_iff_exists_empty_cutset`):** in a
     B-hypergraph, `t` is not B-connected from `s` iff there exists an `s`-`t`
     cut with empty cutset.
   - **Theorem 4.2 (`not_isSuperConnected_iff_exists_empty_cutset`):** in any
     dirhypergraph with nonempty heads, `t` is not super-connected from `s` iff
     there exists an `s`-`t` cut with empty cutset.
-/

namespace Bretto

universe u v

namespace DirHypergraph

variable {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V] [DecidableEq ι]

/-! ## Part 1: Acyclicity, topological ordering, and source/sink hyperarcs -/

/-- A hyperarc `i` is a *source hyperarc* within a subset `J ⊆ Finset.univ` if
no hyperarc `j ∈ J` has head intersecting `tail i` (equivalently, `i` has
in-degree `0` in the induced subdigraph of `L(H)` on `J`). -/
def IsSourceArcIn (H : DirHypergraph V ι) (J : Finset ι) (i : ι) : Prop :=
  i ∈ J ∧ ∀ j ∈ J, Disjoint (H.head j) (H.tail i)

/-- A hyperarc `i` is a *sink hyperarc* within a subset `J ⊆ Finset.univ` if
`head i` intersects no `tail j` for `j ∈ J` (out-degree `0` in `L(H)[J]`). -/
def IsSinkArcIn (H : DirHypergraph V ι) (J : Finset ι) (i : ι) : Prop :=
  i ∈ J ∧ ∀ j ∈ J, Disjoint (H.head i) (H.tail j)

/-- A topological ordering of the hyperarcs of `H`: whenever `head i` meets
`tail j`, `ord i < ord j`. -/
def IsTopologicalOrder (H : DirHypergraph V ι) (ord : ι → ℕ) : Prop :=
  ∀ i j : ι, (H.head i ∩ H.tail j).Nonempty → ord i < ord j

/-- Helper: along any directed walk starting with arc `i₀` and ending with arc `i₁`,
a topological ordering strictly increases `ord` if the walk has length `≥ 1` and
ends at a vertex in `tail i₀`. -/
private lemma walk_topological_lt (H : DirHypergraph V ι) {ord : ι → ℕ}
    (hord : H.IsTopologicalOrder ord) :
    ∀ {n : ℕ} {x y : V}, H.DirWalkIn n x y →
      ∀ i₀ : ι, x ∈ H.head i₀ →
        ∀ j : ι, y ∈ H.tail j → ord i₀ < ord j := by
  intro n x y hw
  induction hw with
  | zero x =>
      intro i₀ hx j hj
      exact hord i₀ j ⟨x, Finset.mem_inter.mpr ⟨hx, hj⟩⟩
  | succ hxy _ ih =>
      intro i₀ hx j hj
      obtain ⟨i, hxi, hyi⟩ := hxy
      have h1 : ord i₀ < ord i := hord i₀ i ⟨_, Finset.mem_inter.mpr ⟨hx, hxi⟩⟩
      have h2 : ord i < ord j := ih i hyi j hj
      exact lt_trans h1 h2

/-- If `H` admits a topological ordering of its hyperarcs, then `H` has no
directed hypercycle. -/
private lemma hasNoHypercycle_of_isTopologicalOrder (H : DirHypergraph V ι)
    {ord : ι → ℕ} (hord : H.IsTopologicalOrder ord) : H.HasNoHypercycle := by
  rintro ⟨x, n, hn, hw⟩
  cases hw with
  | zero => omega
  | succ hxy hw' =>
      obtain ⟨i, hxi, hyi⟩ := hxy
      exact lt_irrefl (ord i) (walk_topological_lt H hord hw' i hyi i hxi)

/-- Helper: if `H` is acyclic, every nonempty subset `J` of hyperarcs contains
a source hyperarc. -/
private lemma exists_sourceArcIn_of_hasNoHypercycle (H : DirHypergraph V ι)
    (hacyc : H.HasNoHypercycle) {J : Finset ι} (hJ : J.Nonempty) :
    ∃ s, H.IsSourceArcIn J s := by
  classical
  by_contra hno
  have hpred : ∀ i : ι, i ∈ J → ∃ j ∈ J, (H.head j ∩ H.tail i).Nonempty := by
    intro i hi
    by_contra hnone
    apply hno
    refine ⟨i, hi, fun j hj => ?_⟩
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
    intro hne
    exact hnone ⟨j, hj, hne⟩
  obtain ⟨i0, hi0⟩ := hJ
  let step : ↥J → ↥J := fun a =>
    ⟨Classical.choose (hpred a.1 a.2), (Classical.choose_spec (hpred a.1 a.2)).1⟩
  have hstep_inter : ∀ a : ↥J, (H.head (step a).1 ∩ H.tail a.1).Nonempty := fun a =>
    (Classical.choose_spec (hpred a.1 a.2)).2
  let seq : ℕ → ↥J := fun n => (step^[n]) ⟨i0, hi0⟩
  have hcard : Fintype.card ↥J < Fintype.card (Fin (J.card + 1)) := by simp
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (J.card + 1) => seq k.val) hcard
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hab.symm heq.symm (by omega)
  let len := b.val - a.val
  have hlen : 1 ≤ len := by omega
  have hseq_eq : seq (a.val + len) = seq a.val := by
    have : a.val + len = b.val := by omega
    rw [this]; exact heq.symm
  have hpair : ∀ k : ℕ, (H.head (seq (k + 1)).1 ∩ H.tail (seq k).1).Nonempty := fun k => by
    have : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k ⟨i0, hi0⟩
    rw [this]
    exact hstep_inter (seq k)
  let pickV : ∀ k : ℕ, V := fun k => Classical.choose (hpair k)
  have hpickV : ∀ k : ℕ, pickV k ∈ H.head (seq (k + 1)).1 ∧ pickV k ∈ H.tail (seq k).1 :=
    fun k => Finset.mem_inter.mp (Classical.choose_spec (hpair k))
  -- Build a directed walk of length `m` from `pickV (a + m)` to `pickV a` (going backwards along `seq`).
  have hwalk : ∀ m : ℕ, H.DirWalkIn m (pickV (a.val + m)) (pickV a.val) := by
    intro m
    induction m with
    | zero => exact DirWalkIn.zero _
    | succ m ih =>
        have hstep : ∃ i, pickV (a.val + (m + 1)) ∈ H.tail i ∧ pickV (a.val + m) ∈ H.head i := by
          refine ⟨(seq (a.val + m + 1)).1, ?_, (hpickV (a.val + m)).1⟩
          have heq' : a.val + (m + 1) = a.val + m + 1 := by omega
          rw [heq']
          exact (hpickV (a.val + m + 1)).2
        exact DirWalkIn.succ hstep ih
  -- For `m = len - 1`, we have a walk from `pickV (a + len - 1)` to `pickV a`;
  -- and one more step via `seq a = seq (a + len)` closes the cycle back to `pickV (a + len - 1)`!
  have hclose : ∃ i, pickV a.val ∈ H.tail i ∧ pickV (a.val + (len - 1)) ∈ H.head i := by
    refine ⟨(seq a.val).1, (hpickV a.val).2, ?_⟩
    rw [← hseq_eq]
    have hidx : a.val + (len - 1) + 1 = a.val + len := by omega
    rw [← hidx]
    exact (hpickV (a.val + (len - 1))).1
  have hcycle : H.DirWalkIn len (pickV (a.val + (len - 1))) (pickV (a.val + (len - 1))) := by
    have hw1 := hwalk (len - 1)
    have hw2 : H.DirWalkIn 1 (pickV a.val) (pickV (a.val + (len - 1))) :=
      DirWalkIn.succ hclose (DirWalkIn.zero _)
    have hlen' : (len - 1) + 1 = len := by omega
    rw [← hlen']
    exact hw1.append hw2
  exact hacyc ⟨pickV (a.val + (len - 1)), len, hlen, hcycle⟩

/-- Helper: if every nonempty subset `J ⊆ Finset.univ` of hyperarcs has a source
hyperarc, then `H` admits a topological ordering of its hyperarcs. -/
private lemma exists_topologicalOrder_of_forall_sourceArc (H : DirHypergraph V ι)
    (hsrc : ∀ J : Finset ι, J.Nonempty → ∃ s, H.IsSourceArcIn J s) :
    ∃ ord : ι → ℕ, H.IsTopologicalOrder ord := by
  classical
  suffices h : ∀ n : ℕ, ∀ J : Finset ι, J.card = n →
      ∃ ord : ι → ℕ, ∀ i ∈ J, ∀ j ∈ J, (H.head i ∩ H.tail j).Nonempty → ord i < ord j by
    obtain ⟨ord, hord⟩ := h (Finset.univ : Finset ι).card Finset.univ rfl
    exact ⟨ord, fun i j hij => hord i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩
  intro n
  induction n with
  | zero =>
      intro J hJ
      have hemp : J = ∅ := Finset.card_eq_zero.mp hJ
      subst hemp
      exact ⟨fun _ => 0, fun _ hi => absurd hi (Finset.notMem_empty _)⟩
  | succ n ih =>
      intro J hJ
      have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨s, hsJ, hs_disj⟩ := hsrc J hJne
      have hcard' : (J.erase s).card = n := by
        rw [Finset.card_erase_of_mem hsJ, hJ]; omega
      obtain ⟨ord', hord'⟩ := ih (J.erase s) hcard'
      refine ⟨fun x => if x = s then 0 else ord' x + 1, ?_⟩
      intro i hi j hj hij
      by_cases his : i = s
      · by_cases hjs : j = s
        · have hdisj := hs_disj s hsJ
          rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
          rw [his, hjs, hdisj] at hij
          exact absurd hij Finset.not_nonempty_empty
        · simp only [his, ite_true, hjs, ite_false]
          exact Nat.zero_lt_succ _
      · by_cases hjs : j = s
        · subst hjs
          have hdisj := hs_disj i hi
          rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
          rw [hdisj] at hij
          exact absurd hij Finset.not_nonempty_empty
        · simp only [his, hjs, ite_false]
          have hlt := hord' i (Finset.mem_erase.mpr ⟨his, hi⟩)
            j (Finset.mem_erase.mpr ⟨hjs, hj⟩) hij
          omega

/-- **Directed Hypergraph Acyclicity ↔ Topological Ordering** (replaces Bretto's
false Corollary 6.1, `docs/ERRATA.md` E9): a finite dirhypergraph has no
directed hypercycle iff its hyperarcs admit a topological ordering. -/
@[bretto "B6.1-cor-topological" (page := 106) (status := proved) (fidelity := corrected)
  (note := "exact acyclicity characterization via topological ordering of hyperarcs, replacing the refuted Corollary 6.1 (ERRATA E9)")]
theorem hasNoHypercycle_iff_exists_topologicalOrder (H : DirHypergraph V ι) :
    H.HasNoHypercycle ↔ ∃ ord : ι → ℕ, H.IsTopologicalOrder ord := by
  constructor
  · intro hacyc
    exact exists_topologicalOrder_of_forall_sourceArc H
      (fun _ hJ => exists_sourceArcIn_of_hasNoHypercycle H hacyc hJ)
  · rintro ⟨ord, hord⟩
    exact hasNoHypercycle_of_isTopologicalOrder H hord

/-- **Directed Hypergraph Acyclicity ↔ Hereditary Source Hyperarc**:
`H` has no directed hypercycle iff every nonempty subset of hyperarcs has a
source hyperarc (in-degree `0` in the induced line subdigraph). -/
@[bretto "B6.1-cor-hereditary-source" (page := 106) (status := proved) (fidelity := corrected)
  (note := "exact acyclicity characterization via hereditary source hyperarcs, replacing the refuted Corollary 6.1 (ERRATA E9)")]
theorem hasNoHypercycle_iff_forall_nonempty_exists_sourceArc (H : DirHypergraph V ι) :
    H.HasNoHypercycle ↔ ∀ J : Finset ι, J.Nonempty → ∃ s, H.IsSourceArcIn J s :=
  ⟨fun h _ hJ => exists_sourceArcIn_of_hasNoHypercycle H h hJ,
   fun h => (hasNoHypercycle_iff_exists_topologicalOrder H).mpr
     (exists_topologicalOrder_of_forall_sourceArc H h)⟩

/-- **Corrected Forward Direction of Corollary 6.1**: every acyclic dirhypergraph
with at least one hyperarc has both a source hyperarc and a sink hyperarc. -/
theorem HasNoHypercycle.exists_sourceArc_and_sinkArc (H : DirHypergraph V ι)
    [Nonempty ι] (hacyc : H.HasNoHypercycle) :
    (∃ s, H.IsSourceArcIn Finset.univ s) ∧ (∃ t, H.IsSinkArcIn Finset.univ t) := by
  obtain ⟨ord, hord⟩ := (hasNoHypercycle_iff_exists_topologicalOrder H).mp hacyc
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  obtain ⟨s, hs, hsmin⟩ := Finset.exists_min_image Finset.univ ord hne
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image Finset.univ ord hne
  refine ⟨⟨s, hs, fun j hj => ?_⟩, ⟨t, ht, fun j hj => ?_⟩⟩
  · rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
    intro hne'
    have hlt := hord j s hne'
    have hle := hsmin j hj
    omega
  · rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
    intro hne'
    have hlt := hord t j hne'
    have hle := htmax j hj
    omega

/-! ## Part 2: Gallo–Longo–Pallottino–Nguyen (1993) B-connectivity & Cutset Duality -/

/-- A *B-hypergraph* (backward hypergraph, Gallo et al. 1993 §2, p. 179;
Ausiello & Laura 2017 §1): every hyperarc has a singleton head `|head i| = 1`. -/
def IsBHypergraph (H : DirHypergraph V ι) : Prop :=
  ∀ i : ι, (H.head i).card = 1

/-- An *F-hypergraph* (forward hypergraph, Gallo et al. 1993 §2, p. 179):
every hyperarc has a singleton tail `|tail i| = 1`. -/
def IsFHypergraph (H : DirHypergraph V ι) : Prop :=
  ∀ i : ι, (H.tail i).card = 1

omit [DecidableEq V] [DecidableEq ι] in
/-- Symmetric-image duality between B-hypergraphs and F-hypergraphs
(Gallo et al. 1993 §2, p. 179). -/
theorem isFHypergraph_iff_reverseDir_isBHypergraph (H : DirHypergraph V ι) :
    H.IsFHypergraph ↔ H.reverseDir.IsBHypergraph := Iff.rfl

/-- **B-connectivity** (Gallo et al. 1993 §3; Ausiello & Laura 2017 §3):
`t` is B-connected from `s` in `H` if `t` is reachable from `s` by inductively
firing hyperarcs whose entire tail has already been reached (forward chaining /
Horn-clause derivation). -/
inductive IsBConnected (H : DirHypergraph V ι) (s : V) : V → Prop
  | refl : IsBConnected H s s
  | step (i : ι) {u : V} :
      (∀ x ∈ H.tail i, IsBConnected H s x) →
      u ∈ H.head i →
      IsBConnected H s u

/-- The *cutset* of a vertex subset `X` (representing the `s`-`t` cut
`(X, H.verts \ X)`, Gallo et al. 1993 §4, p. 182): the set of hyperarcs `i`
with `tail i ⊆ X` and `head i ⊆ H.verts \ X` (equivalently, `Disjoint (head i) X`). -/
def cutset (H : DirHypergraph V ι) (X : Finset V) : Finset ι :=
  Finset.univ.filter (fun i => H.tail i ⊆ X ∧ Disjoint (H.head i) X)

omit [DecidableEq V] [DecidableEq ι] in
/-- Every vertex B-connected from `s` (when `s ∈ H.verts`) lies in `H.verts`. -/
lemma IsBConnected.mem_verts {H : DirHypergraph V ι} {s u : V}
    (hs : s ∈ H.verts) (h : H.IsBConnected s u) : u ∈ H.verts := by
  induction h with
  | refl => exact hs
  | step i _ hu _ => exact H.head_subset_verts i hu

/-- **Gallo–Longo–Pallottino–Nguyen (1993) Theorem 4.1** (*Discrete Appl. Math.*
42, p. 182): in a B-hypergraph `H`, a vertex `t ∈ H.verts` is NOT B-connected
from `s ∈ H.verts` iff there exists an `s`-`t` cut `(X, H.verts \ X)` whose
cutset is empty. -/
@[bretto "B6.GLPN-thm4.1" (page := 105) (status := proved) (fidelity := convention)
  (note := "Gallo-Longo-Pallottino-Nguyen (1993) Theorem 4.1: B-connectivity vs empty s-t cutset duality in B-hypergraphs")]
theorem not_isBConnected_iff_exists_empty_cutset (H : DirHypergraph V ι)
    (hB : H.IsBHypergraph) {s t : V} (hs : s ∈ H.verts) :
    ¬ H.IsBConnected s t ↔
      ∃ X : Finset V, X ⊆ H.verts ∧ s ∈ X ∧ t ∉ X ∧ H.cutset X = ∅ := by
  classical
  constructor
  · intro hnot
    let X : Finset V := H.verts.filter (fun v => H.IsBConnected s v)
    refine ⟨X, Finset.filter_subset _ _, Finset.mem_filter.mpr ⟨hs, IsBConnected.refl⟩,
      fun htX => hnot (Finset.mem_filter.mp htX).2, ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    simp only [cutset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hB i)
    have hu_mem : u ∈ H.head i := by rw [hu]; exact Finset.mem_singleton_self u
    have htail_conn : ∀ x ∈ H.tail i, H.IsBConnected s x := fun x hx =>
      (Finset.mem_filter.mp (hi.1 hx)).2
    have hu_conn : H.IsBConnected s u := IsBConnected.step i htail_conn hu_mem
    have hu_X : u ∈ X := Finset.mem_filter.mpr ⟨H.head_subset_verts i hu_mem, hu_conn⟩
    exact Finset.disjoint_left.mp hi.2 hu_mem hu_X
  · rintro ⟨X, -, hsX, htX, hcut⟩ hconn
    have hmem : ∀ u, H.IsBConnected s u → u ∈ X := by
      intro u hu
      induction hu with
      | refl => exact hsX
      | @step i v _ hv_head ih =>
          have htailX : H.tail i ⊆ X := fun x hx => ih x hx
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hB i)
          have hvw : v = w := Finset.mem_singleton.mp (hw ▸ hv_head)
          by_contra hv_notX
          have hdisj : Disjoint (H.head i) X := by
            rw [hw, Finset.disjoint_singleton_left, ← hvw]
            exact hv_notX
          have hi_cut : i ∈ H.cutset X := by
            simp only [cutset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨htailX, hdisj⟩
          rw [hcut] at hi_cut
          exact Finset.notMem_empty i hi_cut
    exact htX (hmem t hconn)

/-- A *B-reduction* of a dirhypergraph `H` (Gallo et al. 1993 §3, p. 181):
given a choice `f : ∀ i : ι, ↥(H.head i)` of one head vertex per hyperarc,
replace each `head i` by `{(f i).1}`. -/
def bReduction (H : DirHypergraph V ι) (f : ∀ i : ι, ↥(H.head i)) : DirHypergraph V ι where
  verts := H.verts
  tail := H.tail
  head := fun i => {(f i).1}
  tail_subset_verts := H.tail_subset_verts
  head_subset_verts := fun i =>
    Finset.singleton_subset_iff.mpr (H.head_subset_verts i (f i).2)

omit [DecidableEq V] [DecidableEq ι] in
lemma bReduction_isBHypergraph (H : DirHypergraph V ι) (f : ∀ i : ι, ↥(H.head i)) :
    (H.bReduction f).IsBHypergraph := fun _ => Finset.card_singleton _

/-- *Super-connectivity* (Gallo et al. 1993 §3, p. 181): `t` is super-connected
from `s` in `H` iff `t` is B-connected from `s` in *every* B-reduction of `H`. -/
def IsSuperConnected (H : DirHypergraph V ι) (s t : V) : Prop :=
  ∀ f : ∀ i : ι, ↥(H.head i), (H.bReduction f).IsBConnected s t

/-- **Gallo–Longo–Pallottino–Nguyen (1993) Theorem 4.2** (*Discrete Appl. Math.*
42, p. 183): in any dirhypergraph `H` with nonempty heads, `t` is NOT
super-connected from `s` (`s ∈ H.verts`) iff there exists an `s`-`t` cut
`(X, H.verts \ X)` with empty cutset. -/
@[bretto "B6.GLPN-thm4.2" (page := 105) (status := proved) (fidelity := convention)
  (note := "Gallo-Longo-Pallottino-Nguyen (1993) Theorem 4.2: super-connectivity vs empty s-t cutset duality in general dirhypergraphs")]
theorem not_isSuperConnected_iff_exists_empty_cutset (H : DirHypergraph V ι)
    (hhead : ∀ i, (H.head i).Nonempty) {s t : V} (hs : s ∈ H.verts) :
    ¬ H.IsSuperConnected s t ↔
      ∃ X : Finset V, X ⊆ H.verts ∧ s ∈ X ∧ t ∉ X ∧ H.cutset X = ∅ := by
  classical
  constructor
  · intro hnot
    have hex : ∃ f : ∀ i : ι, ↥(H.head i), ¬ (H.bReduction f).IsBConnected s t := by
      by_contra hall
      apply hnot
      intro f
      by_contra hf
      exact hall ⟨f, hf⟩
    obtain ⟨f, hf⟩ := hex
    obtain ⟨X, hXsub, hsX, htX, hcutB⟩ :=
      (not_isBConnected_iff_exists_empty_cutset (H.bReduction f) (H.bReduction_isBHypergraph f) hs).mp hf
    refine ⟨X, hXsub, hsX, htX, ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    simp only [cutset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hiB : i ∈ (H.bReduction f).cutset X := by
      rw [cutset, Finset.mem_filter]
      refine ⟨Finset.mem_univ i, hi.1, ?_⟩
      change Disjoint {(f i).1} X
      rw [Finset.disjoint_singleton_left]
      exact Finset.disjoint_left.mp hi.2 (f i).2
    rw [hcutB] at hiB
    exact Finset.notMem_empty i hiB
  · rintro ⟨X, hXsub, hsX, htX, hcut⟩ hsup
    have hex_choice : ∀ i : ι, ∃ u : ↥(H.head i), H.tail i ⊆ X → u.1 ∈ X := by
      intro i
      by_cases htail : H.tail i ⊆ X
      · have hnotdisj : ¬ Disjoint (H.head i) X := by
          intro hdisj
          have hi : i ∈ H.cutset X := by
            rw [cutset, Finset.mem_filter]
            exact ⟨Finset.mem_univ i, htail, hdisj⟩
          rw [hcut] at hi
          exact Finset.notMem_empty i hi
        rw [Finset.not_disjoint_iff] at hnotdisj
        obtain ⟨u, hu_head, huX⟩ := hnotdisj
        exact ⟨⟨u, hu_head⟩, fun _ => huX⟩
      · obtain ⟨u, hu_head⟩ := hhead i
        exact ⟨⟨u, hu_head⟩, fun h => absurd h htail⟩
    choose f hf using hex_choice
    have hcutB : (H.bReduction f).cutset X = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [cutset, Finset.mem_filter] at hi
      have hfx : (f i).1 ∈ X := hf i hi.2.1
      have hdisj : Disjoint {(f i).1} X := hi.2.2
      exact Finset.disjoint_singleton_left.mp hdisj hfx
    have hnotB := (not_isBConnected_iff_exists_empty_cutset
      (H.bReduction f) (H.bReduction_isBHypergraph f) hs).mpr ⟨X, hXsub, hsX, htX, hcutB⟩
    exact hnotB (hsup f)

end DirHypergraph

end Bretto
