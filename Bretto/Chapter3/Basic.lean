import Bretto.Chapter2.Transversal

import Bretto.Meta.Tag
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chapter 3: hypergraph colorings (§§3.1–3.2)

Definitions and proofs for the coloring notions of Chapter 3 of Bretto.
Props. 3.1–3.2, Cors. 3.1–3.2, Lemmas 3.1–3.4, §3.2.2 remark, and
Thms. 3.3–3.7 are proved here (see `docs/audit/ch3.md` on Thm. 3.4's
weakened form; Thm. 3.3 follows Défossez's recolouring proof); only
Thms. 3.1–3.2 remain in `Bretto/Chapter3/Statements.lean`.

Bretto says at the start of the chapter (p. 43) that "in the sequel the
hypergraphs considered are without loop and isolated vertex". Following the
project convention (`docs/GAPS.md` §5), such assumptions are explicit hypotheses
of the results that need them, never fields of the structure.

Coloring conventions (`docs/GAPS.md` §17):

* a `k`-coloring is a color map `V → Fin k` (so at most `k` colors are used);
  the book's partition formulation is the family of fibers;
* `χ(H)` is the least `k` admitting a coloring, so `χ(H) = 0` exactly when the
  vertex finset is empty;
* no hypothesis `k ≥ 2` is imposed on the definitions.
-/

namespace Bretto

universe u v

namespace MultiHypergraph

variable {V : Type u} {ι : Type v} [Fintype ι]

/-- A `k`-partition of the vertices (§3.2, p. 47): parts are subsets of the
vertex finset and every vertex lies in exactly one part. Empty parts are
allowed ("at most `k` colors", `docs/GAPS.md` §17). -/
def IsKPartition (H : MultiHypergraph V ι) {k : ℕ} (C : Fin k → Finset V) : Prop :=
  (∀ t, C t ⊆ H.verts) ∧ ∀ x ∈ H.verts, ∃! t, x ∈ C t

section Colorings

variable [DecidableEq V]

/-- A `k`-coloring of the vertices (§3.1, p. 43): a color map `c : V → Fin k`
such that no hyperedge of cardinality at least two is monochromatic. The fibers
of `c` form the induced `k`-partition. -/
def IsKColoring (H : MultiHypergraph V ι) {k : ℕ} (c : V → Fin k) : Prop :=
  ∀ i, 1 < (H.edge i).card → ∃ x ∈ H.edge i, ∃ y ∈ H.edge i, c x ≠ c y

/-- `H` has a `k`-coloring (§3.1, p. 43). -/
def HasKColoring (H : MultiHypergraph V ι) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsKColoring c

/-- The injective coloring with `|V| + 1` colors: every vertex of `H.verts` gets
a distinct color and every element outside `H.verts` shares the last color.
Used to prove that colorings exist. -/
noncomputable def injectiveColoring (H : MultiHypergraph V ι) :
    V → Fin (H.verts.card + 1) :=
  fun x =>
    if h : x ∈ H.verts then (H.verts.equivFin ⟨x, h⟩).castSucc
    else Fin.last H.verts.card

theorem injectiveColoring_apply {H : MultiHypergraph V ι} {x : V}
    (hx : x ∈ H.verts) :
    H.injectiveColoring x = (H.verts.equivFin ⟨x, hx⟩).castSucc := by
  simp [injectiveColoring, hx]

theorem injectiveColoring_injOn (H : MultiHypergraph V ι) :
    Set.InjOn H.injectiveColoring ↑H.verts := by
  intro x hx y hy hxy
  rw [injectiveColoring_apply hx, injectiveColoring_apply hy] at hxy
  exact Subtype.ext_iff.mp (H.verts.equivFin.injective (Fin.castSucc_inj.mp hxy))

theorem exists_hasKColoring (H : MultiHypergraph V ι) : ∃ k, H.HasKColoring k := by
  refine ⟨H.verts.card + 1, H.injectiveColoring, ?_⟩
  intro i hcard
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  exact ⟨x, hx, y, hy, fun h =>
    hxy (H.injectiveColoring_injOn (H.edge_subset_verts i hx)
      (H.edge_subset_verts i hy) h)⟩

/-- The chromatic number `χ(H)` (§3.1, p. 44): the smallest `k` such that `H`
has a `k`-coloring. It is `0` exactly when the vertex finset is empty
(`docs/GAPS.md` §17). The `if` is load-bearing: a plain `Nat.find` over
`HasKColoring` would give `1` when `verts` is empty but the ambient type `V`
is nonempty (no function `V → Fin 0` exists), contradicting the convention
and breaking `IsPerfectGraph` on the empty induced subgraph. -/
noncomputable def chromaticNumber (H : MultiHypergraph V ι) : ℕ :=
  if H.verts = ∅ then 0 else
    @Nat.find H.HasKColoring (fun _k => Classical.propDecidable _) (exists_hasKColoring H)

theorem chromaticNumber_eq_zero_of_verts_empty (H : MultiHypergraph V ι)
    (h : H.verts = ∅) : H.chromaticNumber = 0 := by
  unfold chromaticNumber
  rw [ite_eq_left h]

theorem chromaticNumber_spec (H : MultiHypergraph V ι) (hv : H.verts.Nonempty) :
    H.HasKColoring H.chromaticNumber := by
  classical
  unfold chromaticNumber
  rw [ite_eq_right (Finset.nonempty_iff_ne_empty.mp hv)]
  exact Nat.find_spec (exists_hasKColoring H)

theorem chromaticNumber_min (H : MultiHypergraph V ι) {k : ℕ}
    (h : H.HasKColoring k) : H.chromaticNumber ≤ k := by
  classical
  by_cases hv : H.verts.Nonempty
  · unfold chromaticNumber
    rw [ite_eq_right (Finset.nonempty_iff_ne_empty.mp hv)]
    exact Nat.find_min' (exists_hasKColoring H) h
  · rw [chromaticNumber_eq_zero_of_verts_empty H
      (Finset.not_nonempty_iff_eq_empty.mp hv)]
    exact Nat.zero_le _

omit [DecidableEq V] in
/-- A `k`-coloring is also an `l`-coloring for `l ≥ k`. -/
theorem HasKColoring.mono {H : MultiHypergraph V ι} {k l : ℕ} (hkl : k ≤ l)
    (h : H.HasKColoring k) : H.HasKColoring l := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun x => Fin.castLE hkl (c x), ?_⟩
  intro i hi
  obtain ⟨x, hx, y, hy, hxy⟩ := hc i hi
  exact ⟨x, hx, y, hy, fun h' => hxy (Fin.castLE_inj.mp h')⟩

/-- A strong `k`-coloring (§3.2.1, p. 45): the color map is injective on every
hyperedge, i.e. `|e ∩ Cᵢ| ≤ 1` for every hyperedge and color class. -/
def IsStrongKColoring (H : MultiHypergraph V ι) {k : ℕ} (c : V → Fin k) : Prop :=
  ∀ i, ∀ x ∈ H.edge i, ∀ y ∈ H.edge i, c x = c y → x = y

/-- `H` has a strong `k`-coloring (§3.2.1, p. 45). -/
def HasStrongKColoring (H : MultiHypergraph V ι) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsStrongKColoring c

theorem exists_hasStrongKColoring (H : MultiHypergraph V ι) :
    ∃ k, H.HasStrongKColoring k := by
  refine ⟨H.verts.card + 1, H.injectiveColoring, ?_⟩
  intro i x hx y hy hxy
  exact H.injectiveColoring_injOn (H.edge_subset_verts i hx)
    (H.edge_subset_verts i hy) hxy

/-- The strong chromatic number `χ̄(H)` (§3.2.1, p. 46): the smallest `k` such
that `H` has a strong `k`-coloring. Like `chromaticNumber`, it is `0` when
the vertex finset is empty, regardless of the ambient type. -/
noncomputable def strongChromaticNumber (H : MultiHypergraph V ι) : ℕ :=
  if H.verts = ∅ then 0 else
    @Nat.find H.HasStrongKColoring (fun _k => Classical.propDecidable _) (exists_hasStrongKColoring H)

theorem strongChromaticNumber_eq_zero_of_verts_empty (H : MultiHypergraph V ι)
    (h : H.verts = ∅) : H.strongChromaticNumber = 0 := by
  unfold strongChromaticNumber
  rw [ite_eq_left h]

theorem strongChromaticNumber_spec (H : MultiHypergraph V ι)
    (hv : H.verts.Nonempty) : H.HasStrongKColoring H.strongChromaticNumber := by
  classical
  unfold strongChromaticNumber
  rw [ite_eq_right (Finset.nonempty_iff_ne_empty.mp hv)]
  exact Nat.find_spec (exists_hasStrongKColoring H)

theorem strongChromaticNumber_min (H : MultiHypergraph V ι) {k : ℕ}
    (h : H.HasStrongKColoring k) : H.strongChromaticNumber ≤ k := by
  classical
  by_cases hv : H.verts.Nonempty
  · unfold strongChromaticNumber
    rw [ite_eq_right (Finset.nonempty_iff_ne_empty.mp hv)]
    exact Nat.find_min' (exists_hasStrongKColoring H) h
  · rw [strongChromaticNumber_eq_zero_of_verts_empty H
      (Finset.not_nonempty_iff_eq_empty.mp hv)]
    exact Nat.zero_le _

omit [DecidableEq V] in
/-- A strong `k`-coloring is also a strong `l`-coloring for `l ≥ k`. -/
theorem HasStrongKColoring.mono {H : MultiHypergraph V ι} {k l : ℕ} (hkl : k ≤ l)
    (h : H.HasStrongKColoring k) : H.HasStrongKColoring l := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun x => Fin.castLE hkl (c x), ?_⟩
  intro i x hx y hy hxy
  exact hc i x hx y hy (Fin.castLE_inj.mp hxy)

/-- An equitable `k`-coloring (§3.2.2, p. 47): in every hyperedge each color
appears `⌊|e|/k⌋` or `⌈|e|/k⌉` times. The proof `_hk : 0 < k` makes the
integer ceilings well defined. -/
def IsEquitableKColoring (H : MultiHypergraph V ι) {k : ℕ} (_hk : 0 < k)
    (c : V → Fin k) : Prop :=
  ∀ i (t : Fin k),
    (H.edge i).card / k ≤ ((H.edge i).filter fun x => c x = t).card ∧
      ((H.edge i).filter fun x => c x = t).card ≤ ((H.edge i).card + k - 1) / k

/-- A good `k`-coloring (§3.2.3, p. 47): every hyperedge contains the largest
possible number of distinct colors, namely `min {|e|, k}`. -/
def IsGoodKColoring (H : MultiHypergraph V ι) {k : ℕ} (c : V → Fin k) : Prop :=
  ∀ i, ((H.edge i).image c).card = min (H.edge i).card k

/-- A uniform `k`-coloring (§3.2.4, p. 48): the color classes have sizes
`⌊n/k⌋` or `⌈n/k⌉`, where `n = |V|`. The proof `_hk : 0 < k` makes the integer
ceilings well defined. -/
def IsUniformKColoring (H : MultiHypergraph V ι) {k : ℕ} (_hk : 0 < k)
    (c : V → Fin k) : Prop :=
  ∀ t : Fin k,
    H.order / k ≤ (H.verts.filter fun x => c x = t).card ∧
      (H.verts.filter fun x => c x = t).card ≤ (H.order + k - 1) / k

/-- A hyperedge `k`-coloring (§3.2.5, p. 48): a color map on edge indices such
that two distinct intersecting hyperedges receive different colors. -/
def IsHyperedgeKColoring (H : MultiHypergraph V ι) {k : ℕ} (c : ι → Fin k) : Prop :=
  ∀ i j, i ≠ j → (H.edge i ∩ H.edge j).Nonempty → c i ≠ c j

/-- `H` has a hyperedge `k`-coloring (§3.2.5, p. 48). -/
def HasHyperedgeKColoring (H : MultiHypergraph V ι) (k : ℕ) : Prop :=
  ∃ c : ι → Fin k, H.IsHyperedgeKColoring c

theorem exists_hasHyperedgeKColoring (H : MultiHypergraph V ι) :
    ∃ k, H.HasHyperedgeKColoring k := by
  refine ⟨Fintype.card ι, Fintype.equivFin ι, ?_⟩
  intro i j hij _ hc
  exact hij ((Fintype.equivFin ι).injective hc)

/-- The chromatic index `q(H)` (§3.2.5, p. 49): the smallest `k` such that `H`
has a hyperedge `k`-coloring. -/
noncomputable def chromaticIndex (H : MultiHypergraph V ι) : ℕ := by
  classical
  exact Nat.find (exists_hasHyperedgeKColoring H)

theorem chromaticIndex_spec (H : MultiHypergraph V ι) :
    H.HasHyperedgeKColoring H.chromaticIndex := by
  classical
  exact Nat.find_spec (exists_hasHyperedgeKColoring H)

theorem chromaticIndex_min (H : MultiHypergraph V ι) {k : ℕ}
    (h : H.HasHyperedgeKColoring k) : H.chromaticIndex ≤ k := by
  classical
  exact Nat.find_min' (exists_hasHyperedgeKColoring H) h

/-- A hyperedge `k`-coloring is also a hyperedge `l`-coloring for `l ≥ k`. -/
theorem HasHyperedgeKColoring.mono {H : MultiHypergraph V ι} {k l : ℕ} (hkl : k ≤ l)
    (h : H.HasHyperedgeKColoring k) : H.HasHyperedgeKColoring l := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun i => Fin.castLE hkl (c i), ?_⟩
  intro i j hij hinter h'
  exact hc i j hij hinter (Fin.castLE_inj.mp h')

/-- The hyperedge coloring property (§3.2.5, p. 49): `q(H) = Δ(H)`, where
`Δ(H)` is the maximum star cardinality (`maxStarCard`, §2.2.1). -/
def HasHyperedgeColoringProperty (H : MultiHypergraph V ι) : Prop :=
  H.chromaticIndex = H.maxStarCard

/-- A bicolorable hypergraph (§3.2.6, p. 49): it has a 2-coloring. -/
def IsBicolorable (H : MultiHypergraph V ι) : Prop :=
  H.HasKColoring 2

/-! Decidability instances, so that concrete colorings can be checked by
`decide` (the wrapped definitions are not unfolded by instance search). -/

instance decidableIsKColoring (H : MultiHypergraph V ι) {k : ℕ} (c : V → Fin k) :
    Decidable (H.IsKColoring c) := by
  unfold IsKColoring
  infer_instance

instance decidableHasKColoring [Fintype V] (H : MultiHypergraph V ι) (k : ℕ) :
    Decidable (H.HasKColoring k) := by
  unfold HasKColoring
  infer_instance

instance decidableIsStrongKColoring (H : MultiHypergraph V ι) {k : ℕ}
    (c : V → Fin k) : Decidable (H.IsStrongKColoring c) := by
  unfold IsStrongKColoring
  infer_instance

instance decidableHasStrongKColoring [Fintype V] (H : MultiHypergraph V ι) (k : ℕ) :
    Decidable (H.HasStrongKColoring k) := by
  unfold HasStrongKColoring
  infer_instance

instance decidableIsHyperedgeKColoring [DecidableEq ι] (H : MultiHypergraph V ι)
    {k : ℕ} (c : ι → Fin k) : Decidable (H.IsHyperedgeKColoring c) := by
  unfold IsHyperedgeKColoring
  infer_instance

instance decidableHasHyperedgeKColoring [DecidableEq ι] (H : MultiHypergraph V ι)
    (k : ℕ) : Decidable (H.HasHyperedgeKColoring k) := by
  unfold HasHyperedgeKColoring
  infer_instance

instance decidableIsBicolorable [Fintype V] (H : MultiHypergraph V ι) :
    Decidable H.IsBicolorable := by
  unfold IsBicolorable
  infer_instance

/-- An odd cycle (§3.2.6, p. 50): a closed path of positive odd length. -/
def IsOddCyclePath {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (pd : H.PathData x x len) : Prop :=
  H.IsCyclePath pd ∧ Odd len

/-- Two edge positions of a closed path are consecutive (§3.2.6, p. 50):
consecutive in the linear order, or the first and last edges, which meet at the
base vertex. -/
def PathData.ConsecutiveEdges {H : MultiHypergraph V ι} {x : V} {len : ℕ}
    (_pd : H.PathData x x len) (_hlen : 1 ≤ len) (a b : Fin len) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
    (a.val = 0 ∧ b.val = len - 1) ∨ (b.val = 0 ∧ a.val = len - 1)

/-- A Sterboul cycle (§3.2.6, p. 50): an odd closed path with distinct vertices
and edges, based at `x ∈ e₁ ∩ e_k`, such that consecutive hyperedges meet in
exactly one vertex and nonconsecutive hyperedges are disjoint. Cycles have
length at least `3`: with only `1 ≤ len`, *any* nonempty edge would yield a
length-1 Sterboul cycle (`PathData ![x, x]`, edge `![i]`), so Theorem 3.3's
hypothesis would vacuously force every edge empty (independent audit F6). -/
def IsSterboulCycle {H : MultiHypergraph V ι} {x : V} {len : ℕ} (hlen : 3 ≤ len)
    (pd : H.PathData x x len) : Prop :=
  H.IsOddCyclePath pd ∧
    x ∈ H.edge (pd.edgeAt ⟨0, by omega⟩) ∩
      H.edge (pd.edgeAt ⟨len - 1, by omega⟩) ∧
    (∀ a b : Fin len, a.val + 1 = b.val →
      ((H.edge (pd.edgeAt a)) ∩ H.edge (pd.edgeAt b)).card = 1) ∧
    (∀ a b : Fin len, a ≠ b → ¬ pd.ConsecutiveEdges (by omega) a b →
      Disjoint (H.edge (pd.edgeAt a)) (H.edge (pd.edgeAt b)))

section Critical

variable [DecidableEq ι]

/-- A critical hypergraph (§3.2.6, p. 53): not bicolorable, but every proper
subhypergraph is bicolorable. Convention (`docs/GAPS.md` §17): "proper
subhypergraph" means a vertex-induced subhypergraph on a proper vertex subset,
or the partial hypergraph obtained by deleting one edge index. -/
def IsCritical (H : MultiHypergraph V ι) : Prop :=
  ¬ H.IsBicolorable ∧
    (∀ (V' : Finset V) (hV' : V' ⊆ H.verts), V' ≠ H.verts →
      (H.induced V' hV').IsBicolorable) ∧
    (∀ i : ι, (H.partialHypergraph (Finset.univ.erase i)).IsBicolorable)

end Critical

/-! ### Elementary lemmas -/

omit [DecidableEq V] in
/-- A strong coloring is a coloring (§3.2.1, Lemma 3.1, p. 46). -/
theorem IsStrongKColoring.isKColoring {H : MultiHypergraph V ι} {k : ℕ}
    {c : V → Fin k} (h : H.IsStrongKColoring c) : H.IsKColoring c := by
  intro i hcard
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  exact ⟨x, hx, y, hy, fun hc => hxy (h i x hx y hy hc)⟩

/-- `χ(H) ≤ χ̄(H)` (§3.2.1, Lemma 3.1, p. 46). -/
theorem chromaticNumber_le_strongChromaticNumber (H : MultiHypergraph V ι) :
    H.chromaticNumber ≤ H.strongChromaticNumber := by
  by_cases hv : H.verts.Nonempty
  · obtain ⟨c, hc⟩ := strongChromaticNumber_spec H hv
    exact chromaticNumber_min H ⟨c, hc.isKColoring⟩
  · rw [chromaticNumber_eq_zero_of_verts_empty H
      (Finset.not_nonempty_iff_eq_empty.mp hv)]
    exact Nat.zero_le _

/-- Lemma 3.1, last part (§3.2.1, p. 46): the strong chromatic number is the
chromatic number of the 2-section `[H]₂`. A strong coloring is injective on
every hyperedge, hence proper on every pair inside a hyperedge, and conversely
a proper coloring of `[H]₂` assigns distinct colors to any two distinct
vertices of a hyperedge. -/
@[bretto "B3.1-lemma" (page := 46) (status := proved) (fidelity := faithful)]
theorem strongChromaticNumber_eq_chromaticNumber_twoSection
    (H : MultiHypergraph V ι) :
    H.strongChromaticNumber = H.twoSection.chromaticNumber := by
  by_cases hv : H.verts.Nonempty
  · apply le_antisymm
    · obtain ⟨c, hc⟩ := chromaticNumber_spec H.twoSection hv
      apply strongChromaticNumber_min
      refine ⟨c, ?_⟩
      intro i x hx y hy hxy
      by_contra hne
      have hpair : ({x, y} : Finset V) ∈ H.verts.powerset.filter
          (fun p : Finset V => p.card = 2 ∧ ∃ i, p ⊆ H.edge i) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
          Finset.card_pair hne, ⟨i, ?_⟩⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact H.edge_subset_verts i hx
          · rw [Finset.mem_singleton] at hz
            subst hz
            exact H.edge_subset_verts i hy
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hx
          · rw [Finset.mem_singleton] at hz
            subst hz
            exact hy
      obtain ⟨u, hu, v, hv', huv⟩ := hc ⟨{x, y}, hpair⟩
        (show 1 < ({x, y} : Finset V).card by simp [Finset.card_pair hne])
      rcases Finset.mem_insert.mp hu with rfl | hu
      · rcases Finset.mem_insert.mp hv' with rfl | hv'
        · exact huv rfl
        · rw [Finset.mem_singleton] at hv'
          subst hv'
          exact huv hxy
      · rw [Finset.mem_singleton] at hu
        subst hu
        rcases Finset.mem_insert.mp hv' with rfl | hv'
        · exact huv hxy.symm
        · rw [Finset.mem_singleton] at hv'
          subst hv'
          exact huv rfl
    · obtain ⟨c, hc⟩ := strongChromaticNumber_spec H hv
      apply chromaticNumber_min
      refine ⟨c, ?_⟩
      intro p hp
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp p.property).2.2
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hp
      exact ⟨x, hx, y, hy, fun h => hxy (hc i x (hi hx) y (hi hy) h)⟩
  · rw [strongChromaticNumber_eq_zero_of_verts_empty H
        (Finset.not_nonempty_iff_eq_empty.mp hv),
      chromaticNumber_eq_zero_of_verts_empty H.twoSection
        (Finset.not_nonempty_iff_eq_empty.mp hv)]

omit [DecidableEq V] in
/-- §3.2.2 (p. 47): a strong `k`-coloring is an equitable `k`-coloring.
Injectivity on an edge bounds every color count by `1`, and also bounds the
edge cardinality by `k`, so the floor/ceiling bounds are `0`/`1` (or `1`/`1`
when the edge has exactly `k` vertices, in which case every color occurs). -/
@[bretto "B3.2.2-strong-equitable" (page := 47) (status := proved) (fidelity := faithful)]
theorem IsStrongKColoring.isEquitableKColoring {H : MultiHypergraph V ι} {k : ℕ}
    {c : V → Fin k} (h : H.IsStrongKColoring c) (hk : 0 < k) :
    H.IsEquitableKColoring hk c := by
  intro i t
  have hinj : Set.InjOn c ↑(H.edge i) :=
    fun x hx y hy hxy => h i x hx y hy hxy
  have himage : ((H.edge i).image c).card = (H.edge i).card :=
    Finset.card_image_of_injOn hinj
  have hcardk : (H.edge i).card ≤ k := by
    calc (H.edge i).card = ((H.edge i).image c).card := himage.symm
      _ ≤ (Finset.univ : Finset (Fin k)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = k := by simp
  have hcount1 : ((H.edge i).filter fun x => c x = t).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨hae, hat⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbe, hbt⟩ := Finset.mem_filter.mp hb
    exact hinj (Finset.mem_coe.mpr hae) (Finset.mem_coe.mpr hbe) (by rw [hat, hbt])
  constructor
  · by_cases hlt : (H.edge i).card < k
    · rw [Nat.div_eq_of_lt hlt]
      exact Nat.zero_le _
    · have hEq : (H.edge i).card = k :=
        le_antisymm hcardk (Nat.le_of_not_lt hlt)
      rw [hEq, Nat.div_self hk]
      have himg : (H.edge i).image c = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [himage, hEq, Fintype.card_fin]
      have ht : t ∈ (H.edge i).image c := by
        rw [himg]
        exact Finset.mem_univ t
      obtain ⟨x, hx, htx⟩ := Finset.mem_image.mp ht
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, htx⟩⟩
  · by_cases h0 : (H.edge i).card = 0
    · have hcount0 : ((H.edge i).filter fun x => c x = t).card = 0 := by
        rw [Finset.card_eq_zero]
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        have hxedge := (Finset.mem_filter.mp hx).1
        rw [Finset.card_eq_zero.mp h0] at hxedge
        exact absurd hxedge (Finset.notMem_empty x)
      rw [hcount0, h0]
      exact Nat.zero_le _
    · have h1 : 1 ≤ ((H.edge i).card + k - 1) / k := by
        rw [Nat.one_le_div_iff hk]
        omega
      exact hcount1.trans h1

/-- Lemma 3.4, first part (§3.2.5, p. 49): `q(H)` is the chromatic number of
the line graph `L(H)`. A hyperedge coloring is a coloring of `L(H)` on the
same index type, and both conditions say exactly that intersecting distinct
hyperedges receive distinct colors. -/
@[bretto "B3.4-lemma-a" (page := 49) (status := proved) (fidelity := faithful)]
theorem chromaticIndex_eq_chromaticNumber_lineGraph (H : MultiHypergraph V ι)
    [DecidableEq ι] : H.chromaticIndex = H.lineGraph.chromaticNumber := by
  by_cases hι : Nonempty ι
  · obtain ⟨x0⟩ := hι
    apply le_antisymm
    · obtain ⟨c, hc⟩ := chromaticNumber_spec H.lineGraph ⟨x0, Finset.mem_univ x0⟩
      apply chromaticIndex_min
      refine ⟨c, ?_⟩
      intro i j hij hinter hcij
      obtain ⟨x, hx, y, hy, hxy⟩ := hc (⟨{i, j}, by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.card_pair hij, ⟨i, j, hij, rfl, hinter⟩⟩⟩)
        (show 1 < ({i, j} : Finset ι).card by simp [Finset.card_pair hij])
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hxy rfl
        · rw [Finset.mem_singleton] at hy
          subst hy
          exact hxy hcij
      · rw [Finset.mem_singleton] at hx
        subst hx
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hxy hcij.symm
        · rw [Finset.mem_singleton] at hy
          subst hy
          exact hxy rfl
    · obtain ⟨c, hc⟩ := chromaticIndex_spec H
      apply chromaticNumber_min
      refine ⟨c, ?_⟩
      intro p hp
      obtain ⟨i, j, hij, hpij, hinter⟩ := (Finset.mem_filter.mp p.property).2.2
      refine ⟨i, ?_, j, ?_, hc i j hij hinter⟩
      · show i ∈ p.val
        rw [hpij]
        exact Finset.mem_insert_self i {j}
      · show j ∈ p.val
        rw [hpij]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  · have hι0 : IsEmpty ι := ⟨fun x => hι ⟨x⟩⟩
    have hq : H.chromaticIndex = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      apply chromaticIndex_min
      exact ⟨fun i => (hι ⟨i⟩).elim, fun i => (hι ⟨i⟩).elim⟩
    have hχ : H.lineGraph.chromaticNumber = 0 :=
      chromaticNumber_eq_zero_of_verts_empty _
        (Finset.eq_empty_of_forall_notMem (fun x _ => hι ⟨x⟩))
    rw [hq, hχ]

/-- Lemma 3.4, second part (§3.2.5, p. 49): `q(H) = χ([H*]₂)`. A pair of
indices lies in a common star `H(x)` exactly when the hyperedges intersect
(at `x`), so `[H*]₂` has the same edges as `L(H)` and the same colorings. -/
@[bretto "B3.4-lemma-b" (page := 49) (status := proved) (fidelity := faithful)]
theorem chromaticIndex_eq_chromaticNumber_twoSection_dual
    (H : MultiHypergraph V ι) [DecidableEq ι] :
    H.chromaticIndex = (H.dual).twoSection.chromaticNumber := by
  by_cases hι : Nonempty ι
  · obtain ⟨x0⟩ := hι
    apply le_antisymm
    · obtain ⟨c, hc⟩ := chromaticNumber_spec (H.dual).twoSection
        ⟨x0, Finset.mem_univ x0⟩
      apply chromaticIndex_min
      refine ⟨c, ?_⟩
      intro i j hij hinter hcij
      obtain ⟨x, hx⟩ := hinter
      have hpair : ({i, j} : Finset ι) ∈ H.dual.verts.powerset.filter
          (fun p : Finset ι => p.card = 2 ∧
            ∃ i', p ⊆ H.dual.edge i') := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.card_pair hij,
          ⟨⟨x, H.edge_subset_verts i (Finset.mem_inter.mp hx).1⟩, ?_⟩⟩
        intro z hz
        show z ∈ H.star x
        rw [MultiHypergraph.star]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (Finset.mem_inter.mp hx).1
        · rw [Finset.mem_singleton] at hz
          subst hz
          exact (Finset.mem_inter.mp hx).2
      obtain ⟨u, hu, v, hv, huv⟩ := hc ⟨{i, j}, hpair⟩
        (show 1 < ({i, j} : Finset ι).card by simp [Finset.card_pair hij])
      rcases Finset.mem_insert.mp hu with rfl | hu
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · exact huv rfl
        · rw [Finset.mem_singleton] at hv
          subst hv
          exact huv hcij
      · rw [Finset.mem_singleton] at hu
        subst hu
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact huv hcij.symm
        · rw [Finset.mem_singleton] at hv
          subst hv
          exact huv rfl
    · obtain ⟨c, hc⟩ := chromaticIndex_spec H
      apply chromaticNumber_min
      refine ⟨c, ?_⟩
      intro p hp
      obtain ⟨⟨x, hx⟩, hstar⟩ := (Finset.mem_filter.mp p.property).2.2
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hp
      have hi' : i ∈ H.star x := hstar hi
      have hj' : j ∈ H.star x := hstar hj
      rw [MultiHypergraph.star] at hi' hj'
      exact ⟨i, hi, j, hj,
        hc i j hij ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi').2, (Finset.mem_filter.mp hj').2⟩⟩⟩
  · have hq : H.chromaticIndex = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      apply chromaticIndex_min
      exact ⟨fun i => (hι ⟨i⟩).elim, fun i => (hι ⟨i⟩).elim⟩
    have hχ : (H.dual).twoSection.chromaticNumber = 0 :=
      chromaticNumber_eq_zero_of_verts_empty _
        (Finset.eq_empty_of_forall_notMem (fun x _ => hι ⟨x⟩))
    rw [hq, hχ]

/-- `q(H) ≥ Δ₀(H)` (§3.2.5, Lemma 3.3, p. 49): an intersecting family has at
most as many members as colors used by any hyperedge coloring, since intersecting
distinct hyperedges have distinct colors. -/
@[bretto "B3.3-lemma" (page := 49) (status := proved) (fidelity := faithful)
  (note := "first inequality q >= Delta_0; second is maxStarCard_le_intersectingNumber")]
theorem intersectingNumber_le_chromaticIndex (H : MultiHypergraph V ι) :
    H.intersectingNumber ≤ H.chromaticIndex := by
  classical
  obtain ⟨c, hc⟩ := chromaticIndex_spec H
  unfold intersectingNumber
  apply Finset.sup_le
  intro J hJ
  have hJint : H.IsIntersectingFamily J := (Finset.mem_filter.mp hJ).2
  have hinj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → c i ≠ c j := fun i hi j hj hij =>
    hc i j hij (hJint i hi j hj)
  have hcard : J.card ≤ (Finset.univ : Finset (Fin H.chromaticIndex)).card :=
    Finset.card_le_card_of_injOn c (fun i _ => Finset.mem_univ _) (by
      intro a ha b hb hab
      by_contra hne
      exact hinj a ha b hb hne hab)
  simpa using hcard

/-- Lemma 3.3 (§3.2.5, p. 49), combined form: `Δ(H) ≤ Δ₀(H) ≤ q(H)`. -/
@[bretto "B3.3-lemma-full" (page := 49) (status := proved) (fidelity := faithful)
  (note := "combined chain maxStarCard <= intersectingNumber <= chromaticIndex")]
theorem maxStarCard_le_intersectingNumber_le_chromaticIndex
    (H : MultiHypergraph V ι) :
    H.maxStarCard ≤ H.intersectingNumber ∧
      H.intersectingNumber ≤ H.chromaticIndex :=
  ⟨maxStarCard_le_intersectingNumber H, intersectingNumber_le_chromaticIndex H⟩

omit [DecidableEq V] in
/-- Lemma 3.2(ii) (§3.2.3, p. 47): a good `k`-coloring with `k` at least the
rank is strong. The hypothesis `hr : ∀ i, |eᵢ| ≤ k` is `k ≥ r(H)` without
unwrapping the `Option`-valued rank. -/
@[bretto "B3.2-lemma-ii" (page := 47) (status := proved) (fidelity := faithful)
  (note := "uses pointwise card <= k instead of Option rank")]
theorem IsGoodKColoring.isStrongKColoring {H : MultiHypergraph V ι} {k : ℕ}
    {c : V → Fin k} (h : H.IsGoodKColoring c) (hr : ∀ i, (H.edge i).card ≤ k) :
    H.IsStrongKColoring c := by
  intro i x hx y hy hxy
  have himage : ((H.edge i).image c).card = (H.edge i).card := by
    rw [h i, min_eq_left (hr i)]
  have hinj : Set.InjOn c ↑(H.edge i) := Finset.card_image_iff.mp himage
  exact hinj hx hy hxy

/-- Lemma 3.2(i) (§3.2.3, p. 47): in a good `k`-coloring with `k` at most the
co-rank, every color class is a transversal. The hypothesis
`hcr : ∀ i, k ≤ |eᵢ|` is `k ≤ cr(H)` without unwrapping the `Option`-valued
co-rank. -/
@[bretto "B3.2-lemma-i" (page := 47) (status := proved) (fidelity := faithful)
  (note := "uses pointwise k <= card instead of Option co-rank")]
theorem IsGoodKColoring.isTransversal {H : MultiHypergraph V ι} {k : ℕ}
    {c : V → Fin k} (h : H.IsGoodKColoring c) (hcr : ∀ i, k ≤ (H.edge i).card)
    (t : Fin k) : H.IsTransversal (H.verts.filter fun x => c x = t) := by
  intro i
  have himage : ((H.edge i).image c).card = k := by
    rw [h i, min_eq_right (hcr i)]
  have huniv : (H.edge i).image c = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [himage, Fintype.card_fin])
  have ht : t ∈ (H.edge i).image c := by
    rw [huniv]
    exact Finset.mem_univ t
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨x, Finset.mem_inter.mpr
    ⟨Finset.mem_filter.mpr ⟨H.edge_subset_verts i hx, rfl⟩, hx⟩⟩

/-! ### Elementary counting bounds and the bicolorable cluster (§§3.1, 3.2.6) -/

/-- Proposition 3.1 (§3.1, p. 44): `χ(H)·α(H) ≥ n`. The fibres of an optimal
colouring are stable sets (loop-freeness is what forces a fibre-meeting edge to
have at least two vertices; nonemptiness excludes stable-set vacuity issues),
and there are `χ(H)` of them. -/
@[bretto "B3.1-prop" (page := 44) (status := proved) (fidelity := faithful)]
theorem chromaticNumber_mul_stabilityNumber_ge_order (H : MultiHypergraph V ι)
    (hne : ∀ i, (H.edge i).Nonempty) (hloop : ∀ i, ¬ H.IsLoop i) :
    H.order ≤ H.chromaticNumber * H.stabilityNumber := by
  classical
  by_cases hv : H.verts.Nonempty
  · obtain ⟨c, hc⟩ := chromaticNumber_spec H hv
    have hstable : ∀ t : Fin H.chromaticNumber,
        H.IsStableSet (H.verts.filter fun x => c x = t) := by
      intro t
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro i hi
      have hcard1 : (H.edge i).card ≠ 1 := hloop i
      have hcardpos : 0 < (H.edge i).card := Finset.card_pos.mpr (hne i)
      have hcard : 1 < (H.edge i).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := hc i hcard
      have hcx : c x = t := (Finset.mem_filter.mp (hi hx)).2
      have hcy : c y = t := (Finset.mem_filter.mp (hi hy)).2
      exact hxy (hcx.trans hcy.symm)
    have hle : ∀ t : Fin H.chromaticNumber,
        (H.verts.filter fun x => c x = t).card ≤ H.stabilityNumber := by
      intro t
      unfold stabilityNumber
      exact Finset.le_sup (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hstable t).1, hstable t⟩)
    have hsum : H.order =
        ∑ t : Fin H.chromaticNumber, (H.verts.filter fun x => c x = t).card := by
      have hdisj : ((Finset.univ : Finset (Fin H.chromaticNumber)) :
          Set (Fin H.chromaticNumber)).PairwiseDisjoint
          (fun t => H.verts.filter fun x => c x = t) := by
        intro t _ s _ hts
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        exact hts ((Finset.mem_filter.mp hx1).2.symm.trans
          (Finset.mem_filter.mp hx2).2)
      have hunion : Finset.univ.biUnion (fun t => H.verts.filter fun x => c x = t) =
          H.verts := by
        ext x
        constructor
        · intro hx
          obtain ⟨t, -, htx⟩ := Finset.mem_biUnion.mp hx
          exact (Finset.mem_filter.mp htx).1
        · intro hx
          exact Finset.mem_biUnion.mpr ⟨c x, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      calc H.verts.card =
            (Finset.univ.biUnion (fun t => H.verts.filter fun x => c x = t)).card := by
              rw [hunion]
        _ = ∑ t : Fin H.chromaticNumber, (H.verts.filter fun x => c x = t).card :=
            Finset.card_biUnion hdisj
    rw [hsum]
    calc (∑ t : Fin H.chromaticNumber, (H.verts.filter fun x => c x = t).card)
        ≤ ∑ _t : Fin H.chromaticNumber, H.stabilityNumber :=
          Finset.sum_le_sum fun t _ => hle t
      _ = H.chromaticNumber * H.stabilityNumber := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_id]
  · have h0 : H.verts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hv
    show H.order ≤ _
    unfold MultiHypergraph.order
    rw [h0]
    simp

/-- Proposition 3.2 (§3.1, p. 44): `χ(H) + α(H) ≤ n + 1`, for every hypergraph
in the §17 conventions. Colour a maximum stable set with one colour and every
other vertex distinctly; when an empty hyperedge exists there is no stable
set, `α(H) = 0`, and the bound comes from the injective colouring instead. -/
@[bretto "B3.2-prop" (page := 44) (status := proved) (fidelity := faithful)]
theorem chromaticNumber_add_stabilityNumber_le_order_add_one
    (H : MultiHypergraph V ι) :
    H.chromaticNumber + H.stabilityNumber ≤ H.order + 1 := by
  classical
  by_cases hempty : ∃ i, H.edge i = ∅
  · obtain ⟨i0, hi0⟩ := hempty
    have hα : H.stabilityNumber = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      unfold stabilityNumber
      apply Finset.sup_le
      intro A hA
      exfalso
      exact (Finset.mem_filter.mp hA).2.2 i0 (by rw [hi0]; exact Finset.empty_subset A)
    have hχ : H.chromaticNumber ≤ H.verts.card + 1 := by
      refine chromaticNumber_min H ⟨H.injectiveColoring, ?_⟩
      intro i hi
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hi
      exact ⟨x, hx, y, hy, fun h =>
        hxy (H.injectiveColoring_injOn (H.edge_subset_verts i hx)
          (H.edge_subset_verts i hy) h)⟩
    rw [hα]
    show H.chromaticNumber + 0 ≤ H.order + 1
    rw [Nat.add_zero]
    exact hχ.trans (by simp [MultiHypergraph.order])
  · push Not at hempty
    have hne : ∀ i, (H.edge i).Nonempty := hempty
    -- A maximum stable set, attained.
    have hfilter : (H.verts.powerset.filter (fun A => H.IsStableSet A)).Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
      refine ⟨Finset.empty_subset _, fun i hi => ?_⟩
      obtain ⟨x, hx⟩ := hne i
      exact Finset.notMem_empty x (hi hx)
    obtain ⟨S, hS, hSmax⟩ := Finset.exists_max_image _ Finset.card hfilter
    have hSstable : H.IsStableSet S := (Finset.mem_filter.mp hS).2
    have hScard : S.card = H.stabilityNumber := by
      unfold stabilityNumber
      apply le_antisymm
      · exact Finset.le_sup hS
      · exact Finset.sup_le fun A hA => hSmax A hA
    have hαle : H.stabilityNumber ≤ H.order := by
      rw [← hScard]
      exact Finset.card_le_card hSstable.1
    have hmdiff : (H.verts \ S).card = H.order - H.stabilityNumber := by
      show (H.verts \ S).card = H.verts.card - H.stabilityNumber
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSstable.1, hScard]
    -- The colouring: `S` gets colour `0`, the other vertices distinct colours.
    set m := (H.verts \ S).card with hm_def
    set e := (H.verts \ S).equivFin with he_def
    set c : V → Fin (m + 1) := fun x =>
      if h : x ∈ S then ⟨0, Nat.succ_pos m⟩
      else if h2 : x ∈ H.verts \ S then
        ⟨(e ⟨x, h2⟩).val + 1, Nat.succ_lt_succ (e ⟨x, h2⟩).isLt⟩
      else ⟨0, Nat.succ_pos m⟩ with hc_def
    have hc_apply : ∀ {x : V} {hx : x ∈ H.verts \ S},
        c x = ⟨(e ⟨x, hx⟩).val + 1, Nat.succ_lt_succ (e ⟨x, hx⟩).isLt⟩ := by
      intro x hx
      have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
      simp only [hc_def]
      rw [dite_eq_right hxS, dite_eq_left hx]
    have hproper : H.IsKColoring c := by
      intro i hi
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hi
      have hnotsub : ¬ H.edge i ⊆ S := hSstable.2 i
      obtain ⟨z, hz, hzS⟩ : ∃ z ∈ H.edge i, z ∉ S := by
        by_contra hc
        push Not at hc
        exact hnotsub hc
      have hzvertsmem : z ∈ H.verts \ S :=
        Finset.mem_sdiff.mpr ⟨H.edge_subset_verts i hz, hzS⟩
      -- A second point `w ≠ z` of the edge.
      obtain ⟨w, hw, hwz⟩ : ∃ w ∈ H.edge i, w ≠ z := by
        by_cases haz : a = z
        · exact ⟨b, hb, fun h => hab (haz.trans h.symm)⟩
        · exact ⟨a, ha, haz⟩
      have hwvertsmem : w ∈ H.verts \ S ∨ w ∈ S := by
        by_cases hwS : w ∈ S
        · exact Or.inr hwS
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨H.edge_subset_verts i hw, hwS⟩)
      refine ⟨z, hz, w, hw, ?_⟩
      rcases hwvertsmem with hwmem | hwS
      · rw [hc_apply (hx := hzvertsmem), hc_apply (hx := hwmem)]
        intro hEq
        have hvals : (e ⟨z, hzvertsmem⟩).val = (e ⟨w, hwmem⟩).val := by
          have h1 : (e ⟨z, hzvertsmem⟩).val + 1 = (e ⟨w, hwmem⟩).val + 1 :=
            congrArg Fin.val hEq
          omega
        have hsub : (⟨z, hzvertsmem⟩ : ↥(H.verts \ S)) = ⟨w, hwmem⟩ :=
          e.injective (Fin.ext hvals)
        exact hwz (congrArg Subtype.val hsub).symm
      · have hcw : c w = ⟨0, Nat.succ_pos m⟩ := by simp only [hc_def]; rw [dite_eq_left hwS]
        rw [hc_apply (hx := hzvertsmem), hcw]
        intro hEq
        have hvals : (e ⟨z, hzvertsmem⟩).val + 1 = 0 := congrArg Fin.val hEq
        omega
    have hχ : H.chromaticNumber ≤ m + 1 :=
      chromaticNumber_min H ⟨c, hproper⟩
    have hle : m + 1 ≤ H.order - H.stabilityNumber + 1 := by omega
    have hχ2 : H.chromaticNumber ≤ H.order - H.stabilityNumber + 1 :=
      hχ.trans hle
    omega

/-- Corollary 3.1 (§3.1, p. 45): `χ(H) ≤ Δ(H) + 1` for `Δ` the maximum star
cardinality. The book derives this from the refined Brooks theorem 3.2, but
the `+1` bound itself is elementary greedy colouring: colouring the vertices
one at a time (induction on the coloured finset), a new vertex `x` forbids at
most one colour per hyperedge through `x` whose other points are already
coloured monochromatically — distinct forbidden colours give distinct such
hyperedges, so at most `|star x| ≤ Δ` colours are forbidden. Linearity and
loop-freeness are not needed. -/
@[bretto "B3.1-cor" (page := 45) (status := proved) (fidelity := faithful)
  (note := "proved directly by greedy colouring; independent of refined Thm 3.2")]
theorem chromaticNumber_le_maxStarCard_add_one (H : MultiHypergraph V ι)
    (_hlin : H.IsLinear) (_hloop : ∀ i, ¬ H.IsLoop i) :
    H.chromaticNumber ≤ H.maxStarCard + 1 := by
  classical
  have key : ∀ S : Finset V, S ⊆ H.verts →
      ∃ c : V → Fin (H.maxStarCard + 1),
        ∀ i, H.edge i ⊆ S → 1 < (H.edge i).card →
          ∃ x ∈ H.edge i, ∃ y ∈ H.edge i, c x ≠ c y := by
    intro S
    induction S using Finset.induction with
    | empty =>
        intro _
        refine ⟨fun _ => ⟨0, Nat.succ_pos _⟩, ?_⟩
        intro i hisub hi
        have hcard0 : (H.edge i).card = 0 := by
          rw [Finset.subset_empty.mp hisub]
          simp
        omega
    | insert x S hxS ih =>
        intro hSsub
        obtain ⟨c, hc⟩ := ih (fun y hy => hSsub (Finset.mem_insert_of_mem hy))
        have hxverts : x ∈ H.verts := hSsub (Finset.mem_insert_self x S)
        -- Colours forbidden at `x`: colours of already monochromatic
        -- remainders of hyperedges through `x`.
        set Dcol : Finset (Fin (H.maxStarCard + 1)) := Finset.univ.filter
          fun t => ∃ i, x ∈ H.edge i ∧ (H.edge i).erase x ⊆ S ∧
            ((H.edge i).erase x).Nonempty ∧
            ∀ y ∈ (H.edge i).erase x, c y = t with hDdef
        have hDcard : Dcol.card ≤ H.maxStarCard := by
          have hex : ∀ t : ↥Dcol, ∃ i, x ∈ H.edge i ∧ (H.edge i).erase x ⊆ S ∧
              ((H.edge i).erase x).Nonempty ∧
              ∀ y ∈ (H.edge i).erase x, c y = t.val :=
            fun t => (Finset.mem_filter.mp t.property).2
          choose f hf using hex
          have hle := Finset.card_le_card_of_injOn
            (s := (Finset.univ : Finset ↥Dcol)) (t := H.star x) f
            (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf t).1⟩) (by
              intro a _ b _ hab
              by_contra hne
              have hvalne : a.val ≠ b.val := fun h => hne (Subtype.ext h)
              obtain ⟨y, hy⟩ := (hf a).2.2.1
              have h1 : c y = a.val := (hf a).2.2.2 y hy
              have h2 : c y = b.val := by
                have := (hf b).2.2.2 y (hab ▸ hy)
                exact this
              exact hvalne (h1.symm.trans h2))
          rw [Finset.card_univ, Fintype.card_coe] at hle
          refine hle.trans ?_
          unfold maxStarCard
          exact Finset.le_sup (f := fun x : V => (H.star x).card) hxverts
        obtain ⟨t, htD⟩ : ∃ t : Fin (H.maxStarCard + 1), t ∉ Dcol := by
          by_contra hall
          push Not at hall
          have hsub : (Finset.univ : Finset (Fin (H.maxStarCard + 1))) ⊆ Dcol :=
            fun _ _ => hall _
          have hcardle := Finset.card_le_card hsub
          rw [Finset.card_univ, Fintype.card_fin] at hcardle
          omega
        refine ⟨Function.update c x t, ?_⟩
        intro i hisub hi
        by_cases hxei : x ∈ H.edge i
        · have heraseS : (H.edge i).erase x ⊆ S := by
            intro y hy
            have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
            have hyi : y ∈ H.edge i := (Finset.mem_erase.mp hy).2
            rcases Finset.mem_insert.mp (hisub hyi) with h | h
            · exact absurd h hyne
            · exact h
          have herasene : ((H.edge i).erase x).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hxei]
            omega
          by_cases hmono : ∀ y ∈ (H.edge i).erase x, ∀ z ∈ (H.edge i).erase x,
              c y = c z
          · obtain ⟨y, hy⟩ := herasene
            have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
            have hyedge : y ∈ H.edge i := (Finset.mem_erase.mp hy).2
            refine ⟨x, hxei, y, hyedge, ?_⟩
            rw [Function.update_self, Function.update_of_ne hyne]
            intro hEq
            apply htD
            rw [hEq]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hxei, heraseS,
              ⟨y, hy⟩, fun z hz => hmono z hz y hy⟩
          · push Not at hmono
            obtain ⟨y, hy, z, hz, hyz⟩ := hmono
            have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
            have hzne : z ≠ x := (Finset.mem_erase.mp hz).1
            refine ⟨y, (Finset.mem_erase.mp hy).2, z, (Finset.mem_erase.mp hz).2, ?_⟩
            rw [Function.update_of_ne hyne, Function.update_of_ne hzne]
            exact hyz
        · have hSsubi : H.edge i ⊆ S := by
            intro y hy
            rcases Finset.mem_insert.mp (hisub hy) with h | h
            · exact absurd (h ▸ hy) hxei
            · exact h
          obtain ⟨a, ha, b, hb, hab⟩ := hc i hSsubi hi
          have hane : a ≠ x := by
            intro h
            subst h
            exact hxei ha
          have hbne : b ≠ x := by
            intro h
            subst h
            exact hxei hb
          refine ⟨a, ha, b, hb, ?_⟩
          rw [Function.update_of_ne hane, Function.update_of_ne hbne]
          exact hab
  obtain ⟨c, hc⟩ := key H.verts Finset.Subset.rfl
  exact chromaticNumber_min H ⟨c, fun i hi => hc i (H.edge_subset_verts i) hi⟩

/-- Theorem 3.5 (§3.2.6, p. 53): a subtree hypergraph is bicolorable. The
host tree is 2-colourable (`SimpleGraph.IsTree.colorable_two`); a hyperedge
with two distinct points contains the second vertex of a host-tree walk
between them (that walk stays in the hyperedge), and that vertex has the
opposite colour. -/
@[bretto "B3.5-thm" (page := 53) (status := proved) (fidelity := faithful)]
theorem isBicolorable_of_isSubtreeHypergraph (H : MultiHypergraph V ι)
    (h : H.IsSubtreeHypergraph) : H.IsBicolorable := by
  classical
  obtain ⟨Γ, hΓtree, hconn⟩ := h
  obtain ⟨col⟩ := hΓtree.colorable_two
  refine ⟨fun x => if hx : x ∈ H.verts then col ⟨x, hx⟩ else 0, ?_⟩
  intro i hi
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hi
  have hav : a ∈ H.verts := H.edge_subset_verts i ha
  have hbv : b ∈ H.verts := H.edge_subset_verts i hb
  obtain ⟨p, hp⟩ := (hconn i).2 ⟨a, hav⟩ ⟨b, hbv⟩ ha hb
  have hsubne : (⟨a, hav⟩ : ↥H.verts) ≠ ⟨b, hbv⟩ :=
    fun h => hab (congrArg Subtype.val h)
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hsubne
  have hwmem : p.snd.val ∈ H.edge i :=
    hp p.snd (List.mem_of_mem_tail (SimpleGraph.Walk.snd_mem_tail_support hnil))
  have hcol : col ⟨a, hav⟩ ≠ col p.snd := col.valid (p.adj_snd hnil)
  refine ⟨a, ha, p.snd.val, hwmem, ?_⟩
  simp only [dite_eq_left hav, dite_eq_left (H.edge_subset_verts i hwmem)]
  exact hcol

/-- Corollary 3.2 (§3.2.6, p. 52): a hyperedge-transitive hypergraph without
isolated vertex that is not vertex-transitive is bicolorable. Colour one
automorphism orbit `B` of a point of a fixed hyperedge blue and the rest
red. Every hyperedge is an automorphic image of the fixed one; it meets
`B` (image of the chosen point) and it meets the complement of `B` (image
of a point of the fixed hyperedge outside `B`, which exists: otherwise
every hyperedge lies in `B`, no-isolatedness makes `B` everything, and
`H` is vertex-transitive). Automorphisms preserve `B`. The book's proof
routes through Theorem 3.4's auxiliary orbit hypergraph (p. 52); this is
the same orbit idea without the auxiliary components. -/
@[bretto "B3.2-cor" (page := 52) (status := proved) (fidelity := faithful)
  (note := "direct orbit colouring; avoids Thm 3.4 auxiliary hypergraph")]
theorem isBicolorable_of_isEdgeTransitive_of_not_isVertexTransitive
    (H : MultiHypergraph V ι) (hiso : H.IsWithoutIsolatedVertex)
    (hedge : H.IsEdgeTransitive) (hnot : ¬ H.IsVertexTransitive) :
    H.IsBicolorable := by
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨i0⟩ := hι
    have hcard_eq : ∀ i, (H.edge i).card = (H.edge i0).card := by
      intro i
      obtain ⟨p, hp, hp2⟩ := hedge i0 i
      have hpauto : ∀ k, H.edge (p.2 k) = (H.edge k).image p.1 := hp
      rw [← hp2, hpauto i0, Finset.card_image_of_injective _ p.1.injective]
    by_cases hsmall : ∀ i, (H.edge i).card ≤ 1
    · refine ⟨fun _ => 0, ?_⟩
      intro i hi
      exfalso
      have := hsmall i
      omega
    · push Not at hsmall
      obtain ⟨i1, hi1⟩ := hsmall
      have hcard2 : ∀ i, 2 ≤ (H.edge i).card := by
        intro i
        rw [hcard_eq i, ← hcard_eq i1]
        exact hi1
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (show 0 < (H.edge i0).card by
        have := hcard2 i0; omega)
      -- The orbit `B` of `x0` inside the vertex finset.
      set B : Finset V := H.verts.filter
        (fun y => ∃ p ∈ H.autSubgroup, p.1 x0 = y) with hBdef
      have hmemB : ∀ {y : V}, y ∈ H.verts →
          (y ∈ B ↔ ∃ p ∈ H.autSubgroup, p.1 x0 = y) := by
        intro y hy
        simp only [hBdef, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
      -- Some point of the fixed hyperedge lies outside `B`.
      have hexz : ∃ z ∈ H.edge i0, z ∉ B := by
        by_contra hall
        push Not at hall
        apply hnot
        have horbit : ∀ a ∈ H.verts, ∃ p ∈ H.autSubgroup, p.1 x0 = a := by
          intro a ha
          have haunion : a ∈ H.edgeUnion := hiso.symm ▸ ha
          obtain ⟨i, _, hai⟩ := Finset.mem_biUnion.mp haunion
          obtain ⟨p, hp, hp2⟩ := hedge i0 i
          have hpauto : ∀ k, H.edge (p.2 k) = (H.edge k).image p.1 := hp
          have hmemimg : a ∈ (H.edge i0).image p.1 := by
            rw [← hpauto i0, hp2]
            exact hai
          obtain ⟨z, hz, hpa⟩ := Finset.mem_image.mp hmemimg
          have hzB : z ∈ B := hall z hz
          obtain ⟨q, hq, hqx⟩ := (hmemB (H.edge_subset_verts i0 hz)).mp hzB
          refine ⟨p * q, mul_mem hp hq, ?_⟩
          simp only [Prod.fst_mul, Equiv.Perm.mul_apply]
          rw [hqx, hpa]
        intro a ha b hb
        obtain ⟨pa, hpa, hpaeq⟩ := horbit a ha
        obtain ⟨pb, hpb, hpbeq⟩ := horbit b hb
        refine ⟨pb * pa⁻¹, mul_mem hpb (inv_mem hpa), ?_⟩
        simp only [Prod.fst_mul, Prod.fst_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        rw [← hpaeq, Equiv.symm_apply_apply, hpbeq]
      obtain ⟨z, hz, hzB⟩ := hexz
      have hzverts : z ∈ H.verts := H.edge_subset_verts i0 hz
      refine ⟨fun y => if y ∈ B then (0 : Fin 2) else 1, ?_⟩
      intro i hi
      obtain ⟨p, hp, hp2⟩ := hedge i0 i
      have hpauto : ∀ k, H.edge (p.2 k) = (H.edge k).image p.1 := hp
      have hpx0mem : p.1 x0 ∈ H.edge i := by
        rw [← hp2, hpauto i0]
        exact Finset.mem_image.mpr ⟨x0, hx0, rfl⟩
      have hpzmem : p.1 z ∈ H.edge i := by
        rw [← hp2, hpauto i0]
        exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
      have hpx0B : p.1 x0 ∈ B := by
        refine (hmemB (H.edge_subset_verts i hpx0mem)).mpr ⟨p, hp, rfl⟩
      have hpzB : p.1 z ∉ B := by
        intro hmem
        obtain ⟨q, hq, hqx⟩ :=
          (hmemB (H.edge_subset_verts i hpzmem)).mp hmem
        have hzim : z ∈ B := by
          refine (hmemB hzverts).mpr ⟨p⁻¹ * q, mul_mem (inv_mem hp) hq, ?_⟩
          simp only [Prod.fst_mul, Prod.fst_inv, Equiv.Perm.mul_apply,
            Equiv.Perm.inv_def]
          rw [hqx, Equiv.symm_apply_apply]
        exact hzB hzim
      refine ⟨p.1 x0, hpx0mem, p.1 z, hpzmem, ?_⟩
      simp only [hpx0B, hpzB, ite_true, ite_false]
      decide
  · refine ⟨fun _ => 0, ?_⟩
    intro i _
    exact (hι ⟨i⟩).elim

/-- The trace of an edge on the full vertex finset is the edge itself. -/
theorem induced_verts_edge {H : MultiHypergraph V ι}
    (i : {i // i ∈ H.inducedIndices H.verts}) :
    (H.induced H.verts (Finset.Subset.refl _)).edge i = H.edge i.val :=
  Finset.inter_eq_left.mpr (H.edge_subset_verts i.val)

/-- An index is retained by induction on the full vertex finset iff its
edge is nonempty. -/
theorem mem_inducedIndices_verts_iff {H : MultiHypergraph V ι} {i : ι} :
    i ∈ H.inducedIndices H.verts ↔ (H.edge i).Nonempty := by
  constructor
  · intro h
    have h2 := (Finset.mem_filter.mp h).2
    exact (Finset.inter_eq_left.mpr (H.edge_subset_verts i)) ▸ h2.1
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ i, ?_, ?_⟩
    · show ((H.edge i) ∩ H.verts).Nonempty
      rwa [Finset.inter_eq_left.mpr (H.edge_subset_verts i)]
    · show (H.edge i).card = 1 ∨ 2 ≤ ((H.edge i) ∩ H.verts).card
      rw [Finset.inter_eq_left.mpr (H.edge_subset_verts i)]
      have hc : 1 ≤ (H.edge i).card := Finset.card_pos.mpr h
      omega

/-- Induction on the full vertex finset does not change the rank (when some
edge is nonempty: empty edges do not affect the maximum). -/
theorem induced_verts_rank {H : MultiHypergraph V ι}
    (hne : ∃ i, (H.edge i).Nonempty) :
    (H.induced H.verts (Finset.Subset.refl _)).rank = H.rank := by
  classical
  have hHne : H.edgeCardinalities.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨(H.edge i).card, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hIne : (H.induced H.verts (Finset.Subset.refl _)).edgeCardinalities.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    have hiI : i ∈ H.inducedIndices H.verts := mem_inducedIndices_verts_iff.mpr hi
    exact ⟨(H.edge i).card, Finset.mem_image.mpr
      ⟨⟨i, hiI⟩, Finset.mem_univ _, congrArg Finset.card (induced_verts_edge _)⟩⟩
  have hmaxeq : (H.induced H.verts (Finset.Subset.refl _)).edgeCardinalities.max' hIne =
      H.edgeCardinalities.max' hHne := by
    apply le_antisymm
    · apply Finset.max'_le
      intro c hc
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
      rw [induced_verts_edge]
      have hmem : (H.edge i.val).card ∈ H.edgeCardinalities :=
        Finset.mem_image.mpr ⟨i.val, Finset.mem_univ i.val, rfl⟩
      exact Finset.le_max' _ _ hmem
    · apply Finset.max'_le
      intro c hc
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
      by_cases hi : (H.edge i).Nonempty
      · have hmem : (H.edge i).card ∈
            (H.induced H.verts (Finset.Subset.refl _)).edgeCardinalities :=
          Finset.mem_image.mpr
            ⟨⟨i, mem_inducedIndices_verts_iff.mpr hi⟩, Finset.mem_univ _,
              congrArg Finset.card (induced_verts_edge _)⟩
        exact Finset.le_max' _ _ hmem
      · rw [Finset.not_nonempty_iff_eq_empty.mp hi]
        simp
  unfold rank
  rw [dite_eq_left hIne, dite_eq_left hHne, hmaxeq]

/-- Induction on the full vertex finset preserves hyperedge-transitivity. -/
theorem induced_verts_isEdgeTransitive {H : MultiHypergraph V ι}
    (hedge : H.IsEdgeTransitive) :
    (H.induced H.verts (Finset.Subset.refl _)).IsEdgeTransitive := by
  classical
  intro i j
  obtain ⟨p, hp, hpeq⟩ := hedge i.val j.val
  have hpres : ∀ a : ι, a ∈ H.inducedIndices H.verts ↔
      p.2 a ∈ H.inducedIndices H.verts := by
    intro a
    rw [mem_inducedIndices_verts_iff, mem_inducedIndices_verts_iff]
    have himg : H.edge (p.2 a) = (H.edge a).image p.1 := hp a
    constructor
    · intro h
      rw [himg]
      obtain ⟨x, hx⟩ := h
      exact ⟨p.1 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
    · intro h
      rw [himg] at h
      obtain ⟨y, hy⟩ := h
      obtain ⟨x, hx, -⟩ := Finset.mem_image.mp hy
      exact ⟨x, hx⟩
  refine ⟨(p.1, Equiv.subtypeEquiv p.2 (fun a => hpres a)), ?_, ?_⟩
  · intro k
    rw [induced_verts_edge, induced_verts_edge]
    exact hp k.val
  · apply Subtype.ext
    exact hpeq

/-- Theorem 3.4 (§3.2.6, p. 50): a hyperedge-transitive hypergraph without
isolated vertex admits a partition `(V_t)` with `Σ_t r(H(V_t)) = r(H)` and
each `H(V_t)` transitive. Formalised here only for the trivial one-part
partition `V₁ = V`, reading "transitive" as hyperedge-transitive (the
property proved first in the book's argument): the book's proof partitions
along the connected components of an auxiliary hypergraph and proves the
pieces are vertex-transitive, which is stronger and is not captured here
(see `docs/GAPS.md` §17). -/
@[bretto "B3.4-thm-one-part" (page := 50) (status := proved) (fidelity := strengthenedHyp) (note := "trivial one-part partition corollary; superseded by B3.4-thm (vertex-orbit decomposition)")]
theorem exists_isKPartition_rank_sum_of_isEdgeTransitive {H : MultiHypergraph V ι}
    (hv : H.verts.Nonempty) (hiso : H.IsWithoutIsolatedVertex)
    (hedge : H.IsEdgeTransitive) :
    ∃ C : Fin 1 → Finset V, ∃ hC : H.IsKPartition C,
      (∑ t, ((H.induced (C t) (hC.1 t)).rank.getD 0) = H.rank.getD 0) ∧
      ∀ t, (H.induced (C t) (hC.1 t)).IsEdgeTransitive := by
  classical
  have hne : ∃ i, (H.edge i).Nonempty := by
    obtain ⟨v, hv⟩ := hv
    have hvv : v ∈ H.edgeUnion := by
      rw [hiso]
      exact hv
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hvv
    exact ⟨i, ⟨v, hi⟩⟩
  refine ⟨fun _ => H.verts,
    ⟨fun _ => Finset.Subset.rfl, fun x hx => ⟨0, hx, fun t _ => Fin.eq_zero t⟩⟩, ?_, ?_⟩
  · rw [Finset.sum_fin_eq_sum_range, Finset.sum_range_one]
    exact congrArg (fun o : Option ℕ => o.getD 0) (induced_verts_rank hne)
  · intro t
    exact induced_verts_isEdgeTransitive hedge

/-! ### Theorem 3.4: real vertex-orbit decomposition -/

/-- Same `Aut(H)`-orbit relation on vertices. -/
def SameOrbit (H : MultiHypergraph V ι) (x y : V) : Prop :=
  ∃ p ∈ H.autSubgroup, p.1 x = y

lemma sameOrbit_refl (H : MultiHypergraph V ι) (x : V) : H.SameOrbit x x :=
  ⟨(1, 1), H.autSubgroup.one_mem, rfl⟩

lemma sameOrbit_symm {H : MultiHypergraph V ι} {x y : V}
    (h : H.SameOrbit x y) : H.SameOrbit y x := by
  obtain ⟨p, hp, hxy⟩ := h
  refine ⟨p⁻¹, H.autSubgroup.inv_mem hp, ?_⟩
  change p.1.symm y = x
  have := congrArg p.1.symm hxy
  simpa using this.symm

lemma sameOrbit_trans {H : MultiHypergraph V ι} {x y z : V}
    (h1 : H.SameOrbit x y) (h2 : H.SameOrbit y z) : H.SameOrbit x z := by
  obtain ⟨p, hp, hxy⟩ := h1
  obtain ⟨q, hq, hyz⟩ := h2
  refine ⟨q * p, H.autSubgroup.mul_mem hq hp, ?_⟩
  simp only [Prod.fst_mul, Equiv.Perm.mul_apply, hxy, hyz]

/-- The vertex orbit of `x` inside `H.verts`. -/
noncomputable def vertexOrbit (H : MultiHypergraph V ι) (x : V) : Finset V := by
  classical
  exact H.verts.filter fun y => H.SameOrbit x y

lemma vertexOrbit_subset_verts (H : MultiHypergraph V ι) (x : V) :
    H.vertexOrbit x ⊆ H.verts := by
  classical
  exact Finset.filter_subset _ _

lemma self_mem_vertexOrbit (H : MultiHypergraph V ι) {x : V} (hx : x ∈ H.verts) :
    x ∈ H.vertexOrbit x := by
  classical
  simp [vertexOrbit, hx, sameOrbit_refl]

omit [DecidableEq V] in
lemma mem_vertexOrbit_iff (H : MultiHypergraph V ι) {x y : V}
    [DecidableEq V] (hy : y ∈ H.verts) :
    y ∈ H.vertexOrbit x ↔ H.SameOrbit x y := by
  classical
  simp [vertexOrbit, hy]

omit [DecidableEq V] in
lemma vertexOrbit_eq_of_sameOrbit (H : MultiHypergraph V ι) {x y : V}
    [DecidableEq V] (_hx : x ∈ H.verts) (_hy : y ∈ H.verts) (hxy : H.SameOrbit x y) :
    H.vertexOrbit x = H.vertexOrbit y := by
  classical
  ext z
  by_cases hz : z ∈ H.verts
  · simp only [mem_vertexOrbit_iff H hz]
    constructor
    · intro hxz
      exact sameOrbit_trans (sameOrbit_symm hxy) hxz
    · intro hyz
      exact sameOrbit_trans hxy hyz
  · have hzx : z ∉ H.vertexOrbit x := fun h => hz (vertexOrbit_subset_verts H x h)
    have hzy : z ∉ H.vertexOrbit y := fun h => hz (vertexOrbit_subset_verts H y h)
    simp [hzx, hzy]

lemma autSubgroup_maps_verts {H : MultiHypergraph V ι}
    (hiso : H.IsWithoutIsolatedVertex)
    {p : Equiv.Perm V × Equiv.Perm ι} (hp : p ∈ H.autSubgroup) :
    ∀ x ∈ H.verts, p.1 x ∈ H.verts := by
  intro x hx
  have hxu : x ∈ H.edgeUnion := hiso.symm ▸ hx
  obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hxu
  have hmem : p.1 x ∈ H.edge (p.2 i) := by
    rw [hp i]
    exact Finset.mem_image.mpr ⟨x, hxi, rfl⟩
  exact H.edge_subset_verts (p.2 i) hmem

lemma image_vertexOrbit_of_mem_autSubgroup {H : MultiHypergraph V ι}
    (hiso : H.IsWithoutIsolatedVertex)
    {p : Equiv.Perm V × Equiv.Perm ι} (hp : p ∈ H.autSubgroup) (x : V) :
    (H.vertexOrbit x).image p.1 = H.vertexOrbit x := by
  classical
  ext z
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyv : y ∈ H.verts := vertexOrbit_subset_verts H x hy
    have hyx : H.SameOrbit x y := (mem_vertexOrbit_iff H hyv).mp hy
    obtain ⟨q, hq, hqy⟩ := hyx
    have hzv : p.1 y ∈ H.verts := autSubgroup_maps_verts hiso hp y hyv
    refine (mem_vertexOrbit_iff H hzv).mpr ⟨p * q, H.autSubgroup.mul_mem hp hq, ?_⟩
    simp only [Prod.fst_mul, Equiv.Perm.mul_apply, hqy]
  · intro hz
    have hzv : z ∈ H.verts := vertexOrbit_subset_verts H x hz
    have hzx : H.SameOrbit x z := (mem_vertexOrbit_iff H hzv).mp hz
    refine ⟨p.1.symm z, ?_, by simp⟩
    have hzv' : p.1.symm z ∈ H.verts :=
      autSubgroup_maps_verts hiso (H.autSubgroup.inv_mem hp) z hzv
    refine (mem_vertexOrbit_iff H hzv').mpr ?_
    obtain ⟨q, hq, hqz⟩ := hzx
    refine ⟨p⁻¹ * q, H.autSubgroup.mul_mem (H.autSubgroup.inv_mem hp) hq, ?_⟩
    simp only [Prod.fst_mul, Prod.fst_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    rw [hqz]

/-- The set of distinct vertex orbits of `H`. -/
noncomputable def orbitSet (H : MultiHypergraph V ι) :
    Finset (Finset V) := by
  classical
  exact H.verts.image (H.vertexOrbit)

/-- The trace hypergraph on a vertex subset `O`: every hyperedge is traced on
`O`, with empty traces *not* deleted. This is the edge family `e_i ∩ V_t` used
in Theorem 3.4's proof (the generic induced subhypergraph of §1.1 would drop
singleton traces of non-loop edges). -/
def traceHypergraph (H : MultiHypergraph V ι) (O : Finset V)
    (_hO : O ⊆ H.verts) : MultiHypergraph V ι where
  verts := O
  edge := fun i => H.edge i ∩ O
  edge_subset_verts := fun _ => Finset.inter_subset_right

omit [DecidableEq V] in
lemma rank_eq_some_of_card_eq {H : MultiHypergraph V ι} {r : ℕ}
    (hne : Nonempty ι) (hcard : ∀ i, (H.edge i).card = r) :
    H.rank = some r ∧ H.coRank = some r := by
  classical
  have hEne : H.edgeCardinalities.Nonempty := by
    obtain ⟨i⟩ := hne
    exact ⟨r, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hcard i⟩⟩
  have hmax : H.edgeCardinalities.max' hEne = r := by
    apply le_antisymm
    · apply Finset.max'_le
      intro c hc
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
      rw [hcard i]
    · exact Finset.le_max' _ _ (Finset.mem_image.mpr
        ⟨hne.some, Finset.mem_univ _, hcard hne.some⟩)
  have hmin : H.edgeCardinalities.min' hEne = r := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr
        ⟨hne.some, Finset.mem_univ _, hcard hne.some⟩)
    · apply Finset.le_min'
      intro c hc
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
      rw [hcard i]
  unfold rank coRank
  rw [dite_eq_left hEne, dite_eq_left hEne, hmax, hmin]
  exact ⟨rfl, rfl⟩

lemma edge_card_eq_of_isEdgeTransitive {H : MultiHypergraph V ι}
    (hedge : H.IsEdgeTransitive) (i j : ι) :
    (H.edge i).card = (H.edge j).card := by
  obtain ⟨p, hp, hpi⟩ := hedge i j
  have himg : H.edge j = (H.edge i).image p.1 := by
    rw [← hpi]
    exact hp i
  rw [himg, Finset.card_image_of_injective _ p.1.injective]

/-- Theorem 3.4 (§3.2.6, pp. 50–52), full form: a hyperedge-transitive
hypergraph without isolated vertex admits a partition `(V_t)` into nonempty
vertex orbits such that every trace hypergraph `H(V_t)` (edge traces
`e_i ∩ V_t`) is uniform of rank `|e₁ ∩ V_t|`, the ranks sum to `r(H)`, the
trace pieces have no isolated vertices and are both hyperedge- and
vertex-transitive. The book's auxiliary-hypergraph proof contains two gaps:
the intermediate map `φ_jφ_i^{-1}` need not preserve `V_t` (ERRATA E23), and
the §1.1 induced-subhypergraph filter would drop singleton traces; the
statement itself holds via the automorphism-orbit partition below. -/
@[bretto "B3.4-thm" (page := 50) (status := proved) (fidelity := corrected)
  (note := "vertex-orbit partition; trace hypergraph e_i ∩ V_t; both edge- and vertex-transitive; rank sum; ERRATA E23")]
theorem exists_vertexOrbitPartition_rank_sum_and_transitive
    [DecidableEq ι] {H : MultiHypergraph V ι}
    (hv : H.verts.Nonempty) (hiso : H.IsWithoutIsolatedVertex)
    (hedge : H.IsEdgeTransitive) :
    ∃ (k : ℕ) (C : Fin k → Finset V) (hC : H.IsKPartition C),
      (∀ t, (C t).Nonempty) ∧
      (∀ t, ∀ i j,
        ((H.traceHypergraph (C t) (hC.1 t)).edge i).card =
          ((H.traceHypergraph (C t) (hC.1 t)).edge j).card) ∧
      (∀ t, ∃ i : ι,
        (H.traceHypergraph (C t) (hC.1 t)).rank = some ((H.edge i ∩ C t).card)) ∧
      (∑ t, ((H.traceHypergraph (C t) (hC.1 t)).rank.getD 0) = H.rank.getD 0) ∧
      (∀ t, (H.traceHypergraph (C t) (hC.1 t)).IsWithoutIsolatedVertex) ∧
      (∀ t, (H.traceHypergraph (C t) (hC.1 t)).IsEdgeTransitive ∧
        (H.traceHypergraph (C t) (hC.1 t)).IsVertexTransitive) := by
  classical
  -- nonempty edge index from a vertex and no isolated vertices
  obtain ⟨x_base, hx_base⟩ := hv
  have hx_baseu : x_base ∈ H.edgeUnion := hiso.symm ▸ hx_base
  obtain ⟨i0, -, hx_base_i0⟩ := Finset.mem_biUnion.mp hx_baseu
  have hι : Nonempty ι := ⟨i0⟩
  have hedge_card : ∀ i, (H.edge i).card = (H.edge i0).card :=
    fun i => (edge_card_eq_of_isEdgeTransitive hedge i0 i).symm
  have hrankH := (rank_eq_some_of_card_eq hι hedge_card).1
  let k := H.orbitSet.card
  let C : Fin k → Finset V := fun t => (H.orbitSet.equivFin.symm t).val
  have hC_mem : ∀ t, ∃ x ∈ H.verts, C t = H.vertexOrbit x := by
    intro t
    have hmem := (H.orbitSet.equivFin.symm t).property
    obtain ⟨x, hx, horb⟩ := Finset.mem_image.mp hmem
    exact ⟨x, hx, horb.symm⟩
  have hC : H.IsKPartition C := by
    constructor
    · intro t
      obtain ⟨x, -, hCt⟩ := hC_mem t
      rw [hCt]
      exact vertexOrbit_subset_verts H x
    · intro x hx
      have hox_mem : H.vertexOrbit x ∈ H.orbitSet := by
        refine Finset.mem_image.mpr ⟨x, hx, rfl⟩
      let ox : ↥H.orbitSet := ⟨H.vertexOrbit x, hox_mem⟩
      let t : Fin k := H.orbitSet.equivFin ox
      have hCt : C t = H.vertexOrbit x := by
        simp [C, t, ox]
      refine ⟨t, ?_, ?_⟩
      · change x ∈ C t
        rw [hCt]
        exact self_mem_vertexOrbit H hx
      · intro s hs
        obtain ⟨y, hyv, hys⟩ := hC_mem s
        have hxy : H.SameOrbit y x :=
          (mem_vertexOrbit_iff H hx).mp (by simpa [hys] using hs)
        have horb_eq : H.vertexOrbit y = H.vertexOrbit x :=
          vertexOrbit_eq_of_sameOrbit H hyv hx hxy
        have hs_eq_t : H.orbitSet.equivFin.symm s = H.orbitSet.equivFin.symm t := by
          apply Subtype.ext
          show C s = C t
          rw [hys, hCt, horb_eq]
        exact H.orbitSet.equivFin.symm.injective hs_eq_t
  -- piece properties for each orbit part
  have hpiece : ∀ t, ∃ x0 ∈ H.verts, C t = H.vertexOrbit x0 ∧
      (C t).Nonempty ∧
      (∀ i j, ((H.traceHypergraph (C t) (hC.1 t)).edge i).card =
        ((H.traceHypergraph (C t) (hC.1 t)).edge j).card) ∧
      (H.traceHypergraph (C t) (hC.1 t)).IsWithoutIsolatedVertex ∧
      (H.traceHypergraph (C t) (hC.1 t)).IsEdgeTransitive ∧
      (H.traceHypergraph (C t) (hC.1 t)).IsVertexTransitive := by
    intro t
    obtain ⟨x0, hx0, hCt⟩ := hC_mem t
    have hOne : C t ⊆ H.verts := hC.1 t
    have hOimage : ∀ p ∈ H.autSubgroup, ((C t).image p.1 = C t) := by
      intro p hp
      rw [hCt]
      exact image_vertexOrbit_of_mem_autSubgroup hiso hp x0
    have hnonempty : (C t).Nonempty := by
      rw [hCt]
      exact ⟨x0, self_mem_vertexOrbit H hx0⟩
    have hcard_uniform : ∀ i j,
        ((H.traceHypergraph (C t) hOne).edge i).card =
          ((H.traceHypergraph (C t) hOne).edge j).card := by
      intro i j
      show (H.edge i ∩ C t).card = (H.edge j ∩ C t).card
      obtain ⟨p, hp, hpi⟩ := hedge i j
      have himg : H.edge j = (H.edge i).image p.1 := by
        rw [← hpi]; exact hp i
      have himgO : ((H.edge i).image p.1 ∩ C t) =
          (H.edge i ∩ C t).image p.1 := by
        calc
          (H.edge i).image p.1 ∩ C t =
              (H.edge i).image p.1 ∩ (C t).image p.1 := by
            rw [hOimage p hp]
          _ = (H.edge i ∩ C t).image p.1 :=
            (Finset.image_inter (s₁ := H.edge i) (s₂ := C t)
              (f := p.1) p.1.injective).symm
      rw [himg, himgO, Finset.card_image_of_injective _ p.1.injective]
    have hnoiso : (H.traceHypergraph (C t) hOne).IsWithoutIsolatedVertex := by
      show (H.traceHypergraph (C t) hOne).edgeUnion = (H.traceHypergraph (C t) hOne).verts
      apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_inter.mp hxi).2
      · intro x hx
        have hxv : x ∈ H.verts := hOne hx
        have hxu : x ∈ H.edgeUnion := hiso.symm ▸ hxv
        obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hxu
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_inter.mpr ⟨hxi, hx⟩⟩
    have haut : ∀ p ∈ H.autSubgroup,
        p ∈ (H.traceHypergraph (C t) hOne).autSubgroup := by
      intro p hp
      show ∀ k, (H.traceHypergraph (C t) hOne).edge (p.2 k) =
        ((H.traceHypergraph (C t) hOne).edge k).image p.1
      intro k
      show H.edge (p.2 k) ∩ C t = (H.edge k ∩ C t).image p.1
      rw [hp k, Finset.image_inter (H.edge k) (C t) p.1.injective, hOimage p hp]
    have hedgeT : (H.traceHypergraph (C t) hOne).IsEdgeTransitive := by
      intro i j
      obtain ⟨p, hp, hpi⟩ := hedge i j
      exact ⟨p, haut p hp, hpi⟩
    have hvertT : (H.traceHypergraph (C t) hOne).IsVertexTransitive := by
      intro x hx y hy
      have hxO : x ∈ H.vertexOrbit x0 := by rw [← hCt]; exact hx
      have hyO : y ∈ H.vertexOrbit x0 := by rw [← hCt]; exact hy
      have hx_same : H.SameOrbit x0 x :=
        (mem_vertexOrbit_iff H ((vertexOrbit_subset_verts H x0) hxO)).mp hxO
      have hy_same : H.SameOrbit x0 y :=
        (mem_vertexOrbit_iff H ((vertexOrbit_subset_verts H x0) hyO)).mp hyO
      have hxy : H.SameOrbit x y :=
        sameOrbit_trans (sameOrbit_symm hx_same) hy_same
      obtain ⟨p, hp, hpxy⟩ := hxy
      exact ⟨p, haut p hp, hpxy⟩
    exact ⟨x0, hx0, hCt, hnonempty, hcard_uniform, hnoiso, hedgeT, hvertT⟩
  refine ⟨k, C, hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨_, _, _, hne, _⟩ := hpiece t
    exact hne
  · intro t
    obtain ⟨_, _, _, _, hunif, _⟩ := hpiece t
    exact hunif
  · intro t
    obtain ⟨_, _, _, _, hunif, _⟩ := hpiece t
    have hcard2 : ∀ i, ((H.traceHypergraph (C t) (hC.1 t)).edge i).card =
        ((H.traceHypergraph (C t) (hC.1 t)).edge i0).card := fun i =>
      hunif i i0
    have hrankT := (rank_eq_some_of_card_eq hι hcard2).1
    refine ⟨i0, ?_⟩
    rw [hrankT]
    rfl
  · -- sum of ranks = rank H
    have hsum_parts : ∑ t : Fin k,
        ((H.traceHypergraph (C t) (hC.1 t)).rank.getD 0) =
        ∑ t : Fin k, (H.edge i0 ∩ C t).card := by
      apply Finset.sum_congr rfl
      intro t _
      obtain ⟨_, _, _, _, hunif, _⟩ := hpiece t
      have hcard2 : ∀ i, ((H.traceHypergraph (C t) (hC.1 t)).edge i).card =
          ((H.traceHypergraph (C t) (hC.1 t)).edge i0).card := fun i =>
        hunif i i0
      have hrankT := (rank_eq_some_of_card_eq hι hcard2).1
      rw [hrankT]
      rfl
    rw [hsum_parts, hrankH]
    simp only [Option.getD_some]
    have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
        (fun t => H.edge i0 ∩ C t) := by
      intro t _ s _ hts
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxt hxs
      have hxt' : x ∈ C t := (Finset.mem_inter.mp hxt).2
      have hxs' : x ∈ C s := (Finset.mem_inter.mp hxs).2
      have hxv : x ∈ H.verts := hC.1 t hxt'
      obtain ⟨u, hu, huniq⟩ := hC.2 x hxv
      exact hts ((huniq t hxt').trans (huniq s hxs').symm)
    have hunion : Finset.univ.biUnion (fun t => H.edge i0 ∩ C t) = H.edge i0 := by
      ext x
      constructor
      · intro hx
        obtain ⟨t, -, hxt⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_inter.mp hxt).1
      · intro hx
        have hxv : x ∈ H.verts := H.edge_subset_verts i0 hx
        obtain ⟨t, ht, -⟩ := hC.2 x hxv
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
          Finset.mem_inter.mpr ⟨hx, ht⟩⟩
    have hsumcard : ∑ t : Fin k, (H.edge i0 ∩ C t).card =
        (Finset.univ.biUnion (fun t => H.edge i0 ∩ C t)).card :=
      (Finset.card_biUnion hdisj).symm
    rw [hsumcard, hunion]
  · intro t
    obtain ⟨_, _, _, _, _, hnoiso, _⟩ := hpiece t
    exact hnoiso
  · intro t
    obtain ⟨_, _, _, _, _, _, hedgeT, hvertT⟩ := hpiece t
    exact ⟨hedgeT, hvertT⟩

/-- Theorem 3.6 (§3.2.6, p. 53): a critical hypergraph has at least as many
hyperedges as vertices. The book's linear-algebra argument: if `m < n`, the
incidence map `(↥V → ℝ) → (ι → ℝ)` has a nonzero kernel vector `y`; colour
positively-signed vertices blue, negatively-signed red, and zero-signed
vertices by a bicolouring of the (proper, by criticality) induced
subhypergraph on the zero set. Every hyperedge of size `> 1` either lies in
the zero set (handled by the induced colouring) or meets both signs (its
signed sum is `0`). Criticality also excludes isolated vertices, which is
used to find both signs. Singleton and empty hyperedges are invisible to
2-colourings and do not disturb the argument. -/
@[bretto "B3.6-thm" (page := 53) (status := proved) (fidelity := faithful)]
theorem order_le_size_of_isCritical [DecidableEq ι] {H : MultiHypergraph V ι}
    (h : H.IsCritical) : H.order ≤ H.size := by
  classical
  obtain ⟨hnot, hind, _hpart⟩ := h
  -- Criticality excludes isolated vertices.
  have hnoiso : ∀ x ∈ H.verts, x ∈ H.edgeUnion := by
    intro x hx
    by_contra hxnot
    obtain ⟨c, hc⟩ := hind (H.verts.erase x) (Finset.erase_subset x H.verts) (by
      intro heq
      have hxmem : x ∈ H.verts.erase x := heq.symm ▸ hx
      exact (Finset.mem_erase.mp hxmem).1 rfl)
    apply hnot
    refine ⟨c, ?_⟩
    intro i hi
    have hxedge : x ∉ H.edge i :=
      fun hm => hxnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩)
    have hsub : H.edge i ⊆ H.verts.erase x := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨fun hyx => hxedge (hyx ▸ hy),
        H.edge_subset_verts i hy⟩
    have htrace : H.trace (H.verts.erase x) i = H.edge i :=
      Finset.inter_eq_left.mpr hsub
    have hmem : i ∈ H.inducedIndices (H.verts.erase x) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, Or.inr ?_⟩
      · rw [htrace]
        exact Finset.card_pos.mp (by omega)
      · rw [htrace]
        exact hi
    obtain ⟨u, hu, v, hv, huv⟩ := hc ⟨i, hmem⟩ (by
      show 1 < (H.trace (H.verts.erase x) i).card
      rw [htrace]
      exact hi)
    exact ⟨u, (Finset.mem_inter.mp hu).1, v, (Finset.mem_inter.mp hv).1, huv⟩
  -- Suppose `size < order` and produce a nonzero kernel vector.
  by_contra hlt
  push Not at hlt
  set Φ : (↥H.verts → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun y i => ∑ x ∈ (H.edge i).attach,
        y ⟨x.val, H.edge_subset_verts i x.property⟩
      map_add' := by
        intro y z
        funext i
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro r y
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rfl } with hΦdef
  have hnotinj : ¬ Function.Injective Φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe] at hle
    have hsize : H.size = Fintype.card ι := rfl
    have horder : H.order = H.verts.card := rfl
    omega
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hnotinj
  set y : ↥H.verts → ℝ := a - b with hydef
  have hy0 : y ≠ 0 := sub_ne_zero.mpr hne
  have hΦy : Φ y = 0 := by
    rw [hydef, map_sub, hab, sub_self]
  -- Extend `y` by zero outside the vertex finset.
  set yy : V → ℝ := fun x => if hx : x ∈ H.verts then y ⟨x, hx⟩ else 0 with hyydef
  have hyy : ∀ (x : V) (hx : x ∈ H.verts), yy x = y ⟨x, hx⟩ :=
    fun x hx => dite_eq_left hx
  have hsum0 : ∀ i, ∑ x ∈ H.edge i, yy x = 0 := by
    intro i
    have h1 : (∑ x ∈ (H.edge i).attach, yy x.val) = ∑ x ∈ H.edge i, yy x :=
      Finset.sum_attach (H.edge i) yy
    have h2 : (∑ x ∈ (H.edge i).attach, yy x.val) = 0 := by
      have hΦi : Φ y i = 0 := by rw [hΦy]; rfl
      calc (∑ x ∈ (H.edge i).attach, yy x.val)
          = ∑ x ∈ (H.edge i).attach,
              y ⟨x.val, H.edge_subset_verts i x.property⟩ :=
            Finset.sum_congr rfl (fun x _ =>
              hyy x.val (H.edge_subset_verts i x.property))
        _ = Φ y i := rfl
        _ = 0 := hΦi
    rw [← h1]
    exact h2
  obtain ⟨x0, hx0verts, hx0ne⟩ : ∃ x ∈ H.verts, yy x ≠ 0 := by
    obtain ⟨xsub, hxsub⟩ := Function.ne_iff.mp hy0
    exact ⟨xsub.val, xsub.property, by
      simp only [hyy _ xsub.property]
      simpa using hxsub⟩
  -- An edge containing a positive point contains a negative point, and dually.
  have hsigns : ∀ (i : ι) (p : V), p ∈ H.edge i → 0 < yy p →
      ∃ q ∈ H.edge i, yy q < 0 := by
    intro i p hp hppos
    by_contra hcon
    push Not at hcon
    have hle := Finset.single_le_sum (f := yy) hcon hp
    rw [hsum0 i] at hle
    linarith
  have hsigns_neg : ∀ (i : ι) (p : V), p ∈ H.edge i → yy p < 0 →
      ∃ q ∈ H.edge i, 0 < yy q := by
    intro i p hp hpneg
    by_contra hcon
    push Not at hcon
    have hle := Finset.single_le_sum (f := fun x => -yy x)
      (fun q hq => neg_nonneg.mpr (hcon q hq)) hp
    have hsumneg : ∑ x ∈ H.edge i, -yy x = 0 := by
      rw [Finset.sum_neg_distrib, hsum0 i, neg_zero]
    rw [hsumneg] at hle
    linarith
  set Vp : Finset V := H.verts.filter (fun x => 0 < yy x) with hVpdef
  set Vm : Finset V := H.verts.filter (fun x => yy x < 0) with hVmdef
  set V0 : Finset V := H.verts.filter (fun x => yy x = 0) with hV0def
  have hmemVp : ∀ {x : V}, x ∈ Vp ↔ x ∈ H.verts ∧ 0 < yy x := by
    intro x
    simp [hVpdef]
  have hmemVm : ∀ {x : V}, x ∈ Vm ↔ x ∈ H.verts ∧ yy x < 0 := by
    intro x
    simp [hVmdef]
  have hmemV0 : ∀ {x : V}, x ∈ V0 ↔ x ∈ H.verts ∧ yy x = 0 := by
    intro x
    simp [hV0def]
  have hVpne : Vp.Nonempty := by
    rcases lt_trichotomy (yy x0) 0 with hneg | hzero | hpos
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hnoiso x0 hx0verts)
      obtain ⟨q, hq, hqpos⟩ := hsigns_neg i x0 hi hneg
      exact ⟨q, hmemVp.mpr ⟨H.edge_subset_verts i hq, hqpos⟩⟩
    · exact absurd hzero hx0ne
    · exact ⟨x0, hmemVp.mpr ⟨hx0verts, hpos⟩⟩
  have hVmne : Vm.Nonempty := by
    rcases lt_trichotomy (yy x0) 0 with hneg | hzero | hpos
    · exact ⟨x0, hmemVm.mpr ⟨hx0verts, hneg⟩⟩
    · exact absurd hzero hx0ne
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hnoiso x0 hx0verts)
      obtain ⟨q, hq, hqneg⟩ := hsigns i x0 hi hpos
      exact ⟨q, hmemVm.mpr ⟨H.edge_subset_verts i hq, hqneg⟩⟩
  have hV0ne : V0 ≠ H.verts := by
    obtain ⟨p, hp⟩ := hVpne
    intro heq
    have hpverts : p ∈ H.verts := (hmemVp.mp hp).1
    have hp0 : p ∈ V0 := heq.symm ▸ hpverts
    have hpos : 0 < yy p := (hmemVp.mp hp).2
    have hzero : yy p = 0 := (hmemV0.mp hp0).2
    linarith
  have hV0sub : V0 ⊆ H.verts := Finset.filter_subset _ _
  obtain ⟨c0, hc0⟩ := hind V0 hV0sub hV0ne
  -- The assembled bicolouring contradicts criticality.
  apply hnot
  refine ⟨fun x => if x ∈ Vp then (0 : Fin 2) else if x ∈ Vm then 1 else c0 x, ?_⟩
  intro i hi
  by_cases hsub0 : H.edge i ⊆ V0
  · have htrace : H.trace V0 i = H.edge i := Finset.inter_eq_left.mpr hsub0
    have hmem : i ∈ H.inducedIndices V0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, Or.inr ?_⟩
      · rw [htrace]
        exact Finset.card_pos.mp (by omega)
      · rw [htrace]
        exact hi
    obtain ⟨u, hu, v, hv, huv⟩ := hc0 ⟨i, hmem⟩ (by
      show 1 < (H.trace V0 i).card
      rw [htrace]
      exact hi)
    have hu' : u ∈ H.trace V0 i := hu
    have hv' : v ∈ H.trace V0 i := hv
    rw [htrace] at hu' hv'
    have hu0 : u ∈ V0 := hsub0 hu'
    have hv0 : v ∈ V0 := hsub0 hv'
    have hu0yy : yy u = 0 := (hmemV0.mp hu0).2
    have hv0yy : yy v = 0 := (hmemV0.mp hv0).2
    have hu_notVp : u ∉ Vp := by
      intro hmem
      have := (hmemVp.mp hmem).2
      linarith
    have hv_notVp : v ∉ Vp := by
      intro hmem
      have := (hmemVp.mp hmem).2
      linarith
    have hu_notVm : u ∉ Vm := by
      intro hmem
      have := (hmemVm.mp hmem).2
      linarith
    have hv_notVm : v ∉ Vm := by
      intro hmem
      have := (hmemVm.mp hmem).2
      linarith
    refine ⟨u, hu', v, hv', ?_⟩
    simp only [hu_notVp, hv_notVp, hu_notVm, hv_notVm, ite_false]
    exact huv
  · obtain ⟨p, hp, hpV0⟩ : ∃ p ∈ H.edge i, p ∉ V0 := by
      by_contra hcon
      push Not at hcon
      exact hsub0 hcon
    have hpverts : p ∈ H.verts := H.edge_subset_verts i hp
    have hpne : yy p ≠ 0 := by
      intro hzero
      exact hpV0 (hmemV0.mpr ⟨hpverts, hzero⟩)
    rcases lt_trichotomy (yy p) 0 with hneg | hzero | hpos
    · obtain ⟨q, hq, hqpos⟩ := hsigns_neg i p hp hneg
      have hpVm : p ∈ Vm := hmemVm.mpr ⟨hpverts, hneg⟩
      have hqVp : q ∈ Vp := hmemVp.mpr ⟨H.edge_subset_verts i hq, hqpos⟩
      have hpnotVp : p ∉ Vp := by
        intro hmem
        have := (hmemVp.mp hmem).2
        linarith
      refine ⟨p, hp, q, hq, ?_⟩
      simp only [hpnotVp, ite_false, hpVm, hqVp, ite_true]
      decide
    · exact absurd hzero hpne
    · obtain ⟨q, hq, hqneg⟩ := hsigns i p hp hpos
      have hpVp : p ∈ Vp := hmemVp.mpr ⟨hpverts, hpos⟩
      have hqVm : q ∈ Vm := hmemVm.mpr ⟨H.edge_subset_verts i hq, hqneg⟩
      have hqnotVp : q ∉ Vp := by
        intro hmem
        have := (hmemVp.mp hmem).2
        linarith
      refine ⟨p, hp, q, hq, ?_⟩
      simp only [hpVp, hqnotVp, ite_true, ite_false, hqVm]
      decide

/-! ### Défossez's recolouring argument for Theorem 3.3 (`B3.3-thm`)

The auxiliary development below formalises Défossez's proof of Sterboul's
conjecture [Défossez 2005, *A sufficient condition for bicolorable
hypergraphs*].  The two editions of the paper (DMTCS 4-page and HAL 5-page)
contain the same text.  Défossez's hypergraphs are pairs `(V, E)` with `E` a
set of subsets (so edge sets are distinct); a cycle is a sequence
`(x₁, e₁, x₂, …, e_k, x₁)` with distinct vertices `xᵢ`, distinct edges `eᵢ`,
`k ≥ 3`, `xᵢ ∈ e_{i-1} ∩ e_i` and `x₁ ∈ e₁ ∩ e_k`; it is odd when `k` is
odd, and *Sterboul* when non-consecutive edges are disjoint and
`|e_i ∩ e_{i+1}| = 1` for `i = 1, …, k-1` (no wrap cardinality condition
on `e_k ∩ e_1`, only `x₁ ∈ e_k ∩ e_1`).  This matches our
`PathData`/`IsSterboulCycle`: `PathData.vertex k` is Défossez's `x_{k+1}`
for `k < len`, `PathData.edgeAt i` is `e_{i+1}`, `PathData.vertex_distinct`
gives distinct cycle vertices (allowing only `vertex 0 = vertex len`),
`PathData.edge_injective` gives distinct edge indices, and
`ConsecutiveEdges`/the `a.val + 1 = b.val` clause encode exactly the two
Sterboul intersection conditions.  In an indexed `MultiHypergraph`, a
repeated underlying edge set cannot occur in an `IsSterboulCycle` (cycle
edges contain two distinct path vertices, consecutive intersections have
cardinality one, non-consecutive edges are disjoint, and equality of the
first and last edge would force two distinct path vertices to coincide), so
the indexed formulation agrees with Défossez's set-of-edges one.

The argument is the induction of the paper on the number of edge indices,
with the LIFO DFS recolouring algorithm and its invariant (Claim 1). -/

/-- Flip a two-colouring value. -/
private def sterboulFlip (a : Fin 2) : Fin 2 :=
  if a = (0 : Fin 2) then 1 else 0

@[simp] private lemma sterboulFlip_zero : sterboulFlip 0 = 1 := by decide

@[simp] private lemma sterboulFlip_one : sterboulFlip 1 = 0 := by decide

private lemma sterboulFlip_injective : Function.Injective sterboulFlip := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [sterboulFlip] at h ⊢

private lemma sterboulFlip_ne (a : Fin 2) : sterboulFlip a ≠ a := by
  fin_cases a <;> decide

private lemma sterboulFlip_inj {a b : Fin 2} (h : sterboulFlip a = sterboulFlip b) :
    a = b :=
  sterboulFlip_injective h

private lemma eq_sterboulFlip_of_ne {a b : Fin 2} (h : a ≠ b) :
    b = sterboulFlip a := by
  fin_cases a <;> fin_cases b <;> simp [sterboulFlip] at h ⊢

/-- Colour obtained from `c0` by flipping the colours of the vertices in `S`. -/
private def sterboulColor (c0 : V → Fin 2) (S : Finset V) (v : V) : Fin 2 :=
  if v ∈ S then sterboulFlip (c0 v) else c0 v

@[simp] private lemma sterboulColor_of_mem (c0 : V → Fin 2) {S : Finset V} {v : V}
    (h : v ∈ S) : sterboulColor c0 S v = sterboulFlip (c0 v) := by
  simp [sterboulColor, h]

@[simp] private lemma sterboulColor_of_notMem (c0 : V → Fin 2) {S : Finset V} {v : V}
    (h : v ∉ S) : sterboulColor c0 S v = c0 v := by
  simp [sterboulColor, h]

private lemma sterboulColor_insert_self (c0 : V → Fin 2) {S : Finset V} {w : V}
    (hw : w ∉ S) :
    sterboulColor c0 (insert w S) w = sterboulFlip (sterboulColor c0 S w) := by
  simp [sterboulColor, hw]

private lemma sterboulColor_insert_of_ne (c0 : V → Fin 2) {S : Finset V} {w v : V}
    (hv : v ≠ w) :
    sterboulColor c0 (insert w S) v = sterboulColor c0 S v := by
  by_cases h : v ∈ S <;> simp [sterboulColor, h, hv]

/-- An edge is monochromatic for a given colouring. -/
private def sterboulMono (H : MultiHypergraph V ι) (c : V → Fin 2) (i : ι) : Prop :=
  ∀ x ∈ H.edge i, ∀ y ∈ H.edge i, c x = c y

/-- A finite list of vertices/edges together with the set `S` of switched
vertices (Défossez's `V₀`).  The stack entries are indexed bottom-to-top by
`Fin n` (index `0` is `(x₀, e₀)`; the top of the stack is `Fin.last` when
`n > 0`). -/
private structure SterboulState (V : Type u) (ι : Type v) where
  n : ℕ
  xs : Fin n → V
  es : Fin n → ι
  S : Finset V

private abbrev SterboulState.push (st : SterboulState V ι) (w : V) (i : ι) :
    SterboulState V ι :=
  { n := st.n + 1
    xs := Fin.snoc st.xs w
    es := Fin.snoc st.es i
    S := insert w st.S }

private def SterboulState.pop (st : SterboulState V ι) : SterboulState V ι where
  n := st.n - 1
  xs := fun j => st.xs ⟨j.val, by have := j.isLt; omega⟩
  es := fun j => st.es ⟨j.val, by have := j.isLt; omega⟩
  S := st.S

omit [Fintype ι] in
@[simp] private lemma sterboulPush_n (st : SterboulState V ι) (w : V) (i : ι) :
    (st.push w i).n = st.n + 1 := rfl

omit [Fintype ι] in
@[simp] private lemma sterboulPush_xs_castSucc (st : SterboulState V ι) (w : V) (i : ι)
    (j : Fin st.n) : (st.push w i).xs j.castSucc = st.xs j := by
  simp

omit [Fintype ι] in
@[simp] private lemma sterboulPush_xs_last (st : SterboulState V ι) (w : V) (i : ι) :
    (st.push w i).xs (Fin.last st.n) = w := by
  simp

omit [Fintype ι] in
@[simp] private lemma sterboulPush_es_castSucc (st : SterboulState V ι) (w : V) (i : ι)
    (j : Fin st.n) : (st.push w i).es j.castSucc = st.es j := by
  simp

omit [Fintype ι] in
@[simp] private lemma sterboulPush_es_last (st : SterboulState V ι) (w : V) (i : ι) :
    (st.push w i).es (Fin.last st.n) = i := by
  simp

omit [Fintype ι] in
@[simp] private lemma sterboulPush_S (st : SterboulState V ι) (w : V) (i : ι) :
    (st.push w i).S = insert w st.S := rfl

omit [Fintype ι] [DecidableEq V] in
@[simp] private lemma sterboulPop_n (st : SterboulState V ι) :
    st.pop.n = st.n - 1 := rfl

omit [Fintype ι] [DecidableEq V] in
@[simp] private lemma sterboulPop_S (st : SterboulState V ι) :
    st.pop.S = st.S := rfl

omit [Fintype ι] [DecidableEq V] in
private lemma sterboulPop_xs (st : SterboulState V ι) (j : Fin st.pop.n) :
    st.pop.xs j = st.xs ⟨j.val, by
      have := j.isLt
      simp [SterboulState.pop] at this
      omega⟩ := by
  simp [SterboulState.pop]

omit [Fintype ι] [DecidableEq V] in
private lemma sterboulPop_es (st : SterboulState V ι) (j : Fin st.pop.n) :
    st.pop.es j = st.es ⟨j.val, by
      have := j.isLt
      simp [SterboulState.pop] at this
      omega⟩ := by
  simp [SterboulState.pop]

private lemma exists_mem_ne_of_two_le_card (s : Finset V) {x : V} (_hx : x ∈ s)
    (hcard : 2 ≤ s.card) : ∃ y ∈ s, y ≠ x := by
  by_contra h
  push Not at h
  have hs : s ⊆ {x} := by
    intro y hy
    exact Finset.mem_singleton.mpr (h y hy)
  have hc := Finset.card_le_card hs
  simp at hc
  omega

private lemma fin_val_lt_or_last {n : ℕ} (j : Fin (n + 1)) :
    j.val < n ∨ j = Fin.last n := by
  by_cases h : j.val < n
  · exact Or.inl h
  · right
    apply Fin.ext
    rw [Fin.val_last]
    have := j.isLt
    omega

private lemma fin_eq_castSucc_of_val_lt {n : ℕ} (j : Fin (n + 1)) (h : j.val < n) :
    j = (⟨j.val, h⟩ : Fin n).castSucc := by
  ext
  simp

private lemma fin_eq_last_of_not_lt {n : ℕ} (j : Fin (n + 1)) (h : ¬ j.val < n) :
    j = Fin.last n := by
  ext
  rw [Fin.val_last]
  have := j.isLt
  omega

/-- The invariant of Défossez's Claim 1 (a)–(c), together with the
bookkeeping needed for termination and the final colouring. -/
private structure SterboulInv (H : MultiHypergraph V ι) (J : Finset ι) (i0 : ι)
    (c0 : V → Fin 2) (x0 : V) (st : SterboulState V ι) : Prop where
  S_sub : st.S ⊆ H.verts
  bottom_x : ∀ (hn : 0 < st.n), st.xs ⟨0, hn⟩ = x0
  bottom_e : ∀ (hn : 0 < st.n), st.es ⟨0, hn⟩ = i0
  xs_inj : Function.Injective st.xs
  es_inj : Function.Injective st.es
  inS : ∀ j : Fin st.n, st.xs j ∈ st.S
  inJ : ∀ j : Fin st.n, st.es j ∈ J
  edgeSize : ∀ j : Fin st.n, 2 ≤ (H.edge (st.es j)).card
  inc : ∀ j : Fin st.n, st.xs j ∈ H.edge (st.es j)
  unique : ∀ j : Fin st.n, ∀ y ∈ H.edge (st.es j),
    sterboulColor c0 st.S y = sterboulColor c0 st.S (st.xs j) → y = st.xs j
  adj : ∀ a b : Fin st.n, a.val + 1 = b.val →
    H.edge (st.es a) ∩ H.edge (st.es b) = {st.xs a}
  nonadj : ∀ a b : Fin st.n, a.val + 1 < b.val →
    Disjoint (H.edge (st.es a)) (H.edge (st.es b))
  e0S : H.edge i0 ∩ st.S = {x0}
  monoStack : ∀ i ∈ J, 2 ≤ (H.edge i).card →
    sterboulMono H (sterboulColor c0 st.S) i →
      ∃ j : Fin st.n, st.xs j ∈ H.edge i

private lemma SterboulInv.nonmono {H : MultiHypergraph V ι} {J : Finset ι} {i0 : ι}
    {c0 : V → Fin 2} {x0 : V} {st : SterboulState V ι}
    (hinv : SterboulInv H J i0 c0 x0 st) (j : Fin st.n) :
    ¬ sterboulMono H (sterboulColor c0 st.S) (st.es j) := by
  intro hmono
  obtain ⟨y, hy, hyne⟩ := exists_mem_ne_of_two_le_card (H.edge (st.es j))
    (hinv.inc j) (hinv.edgeSize j)
  have hcol : sterboulColor c0 st.S y = sterboulColor c0 st.S (st.xs j) :=
    hmono y hy (st.xs j) (hinv.inc j)
  exact hyne (hinv.unique j y hy hcol)

private lemma SterboulInv.es_ne_of_mono {H : MultiHypergraph V ι} {J : Finset ι} {i0 : ι}
    {c0 : V → Fin 2} {x0 : V} {st : SterboulState V ι}
    (hinv : SterboulInv H J i0 c0 x0 st) {i : ι}
    (hmono : sterboulMono H (sterboulColor c0 st.S) i) (j : Fin st.n) :
    st.es j ≠ i := by
  intro h
  exact hinv.nonmono j (h ▸ hmono)

/-- Top index of a nonempty stack. -/
private def SterboulTop (st : SterboulState V ι) (hn : 0 < st.n) : Fin st.n :=
  ⟨st.n - 1, by omega⟩

omit [Fintype ι] [DecidableEq V] in
private lemma SterboulTop_val (st : SterboulState V ι) (hn : 0 < st.n) :
    (SterboulTop st hn).val = st.n - 1 := rfl

private lemma sterboulInv_pop {H : MultiHypergraph V ι} {J : Finset ι} {i0 : ι}
    {c0 : V → Fin 2} {x0 : V} {st : SterboulState V ι}
    (hinv : SterboulInv H J i0 c0 x0 st) (hn : 0 < st.n)
    (hnoTop : ∀ i ∈ J, 2 ≤ (H.edge i).card →
      sterboulMono H (sterboulColor c0 st.S) i →
        st.xs (SterboulTop st hn) ∉ H.edge i) :
    SterboulInv H J i0 c0 x0 st.pop := by
  refine
    { S_sub := hinv.S_sub
      bottom_x := ?_
      bottom_e := ?_
      xs_inj := ?_
      es_inj := ?_
      inS := ?_
      inJ := ?_
      edgeSize := ?_
      inc := ?_
      unique := ?_
      adj := ?_
      nonadj := ?_
      e0S := hinv.e0S
      monoStack := ?_ }
  · intro hn'
    rw [sterboulPop_xs]
    exact hinv.bottom_x (by omega)
  · intro hn'
    rw [sterboulPop_es]
    exact hinv.bottom_e (by omega)
  · intro j k hjk
    rw [sterboulPop_xs, sterboulPop_xs] at hjk
    have h := hinv.xs_inj hjk
    apply Fin.ext
    simpa using congrArg Fin.val h
  · intro j k hjk
    rw [sterboulPop_es, sterboulPop_es] at hjk
    have h := hinv.es_inj hjk
    apply Fin.ext
    simpa using congrArg Fin.val h
  · intro j
    rw [sterboulPop_xs]
    exact hinv.inS _
  · intro j
    rw [sterboulPop_es]
    exact hinv.inJ _
  · intro j
    rw [sterboulPop_es]
    exact hinv.edgeSize _
  · intro j
    rw [sterboulPop_xs, sterboulPop_es]
    exact hinv.inc _
  · intro j y hy hcol
    simp only [sterboulPop_S] at hy hcol
    rw [sterboulPop_es] at hy
    rw [sterboulPop_xs] at hcol
    rw [sterboulPop_xs]
    exact hinv.unique _ y hy hcol
  · intro a b hab
    rw [sterboulPop_xs, sterboulPop_es, sterboulPop_es]
    exact hinv.adj _ _ hab
  · intro a b hab
    rw [sterboulPop_es, sterboulPop_es]
    exact hinv.nonadj _ _ hab
  · intro i hiJ hcard hmono
    obtain ⟨j, hjmem⟩ := hinv.monoStack i hiJ hcard hmono
    by_cases hlast : j.val = st.n - 1
    · have hjtop : j = SterboulTop st hn := by
        apply Fin.ext
        rw [SterboulTop_val]
        exact hlast
      rw [hjtop] at hjmem
      exact absurd hjmem (hnoTop i hiJ hcard hmono)
    · have hjlt : j.val < st.n - 1 := by
        have := j.isLt
        omega
      refine ⟨⟨j.val, hjlt⟩, ?_⟩
      rw [sterboulPop_xs]
      have hidx : (⟨j.val, by
          have := j.isLt
          omega⟩ : Fin st.n) = j := Fin.ext rfl
      rw [hidx]
      exact hjmem

/-- Initial state of the recolouring algorithm: one stack entry `(x₀, e₀)`
and `V₀ = {x₀}` (the colour of `x₀` has been switched). -/
private def sterboulInitState (x0 : V) (i0 : ι) : SterboulState V ι where
  n := 1
  xs := fun _ => x0
  es := fun _ => i0
  S := {x0}

omit [Fintype ι] [DecidableEq V] in
@[simp] private lemma sterboulInitState_n (x0 : V) (i0 : ι) :
    (sterboulInitState x0 i0).n = 1 := rfl

omit [Fintype ι] [DecidableEq V] in
@[simp] private lemma sterboulInitState_xs (x0 : V) (i0 : ι) (j : Fin 1) :
    (sterboulInitState x0 i0).xs j = x0 := rfl

omit [Fintype ι] [DecidableEq V] in
@[simp] private lemma sterboulInitState_es (x0 : V) (i0 : ι) (j : Fin 1) :
    (sterboulInitState x0 i0).es j = i0 := rfl

omit [Fintype ι] [DecidableEq V] in
@[simp] private lemma sterboulInitState_S (x0 : V) (i0 : ι) :
    (sterboulInitState x0 i0).S = {x0} := rfl

private lemma sterboulInv_initial [DecidableEq ι] {H : MultiHypergraph V ι} {J : Finset ι}
    {i0 : ι} {c0 : V → Fin 2} {x0 : V}
    (hc0 : ∀ i ∈ J, i ≠ i0 → 1 < (H.edge i).card →
      ∃ x ∈ H.edge i, ∃ y ∈ H.edge i, c0 x ≠ c0 y)
    (hx0 : x0 ∈ H.edge i0)
    (hcard0 : 2 ≤ (H.edge i0).card)
    (hconst0 : ∀ x ∈ H.edge i0, ∀ y ∈ H.edge i0, c0 x = c0 y) :
    SterboulInv H (insert i0 J) i0 c0 x0 (sterboulInitState x0 i0) := by
  refine
    { S_sub := ?_
      bottom_x := ?_
      bottom_e := ?_
      xs_inj := ?_
      es_inj := ?_
      inS := ?_
      inJ := ?_
      edgeSize := ?_
      inc := ?_
      unique := ?_
      adj := ?_
      nonadj := ?_
      e0S := ?_
      monoStack := ?_ }
  · intro y hy
    simp only [sterboulInitState_S, Finset.mem_singleton] at hy
    rw [hy]
    exact H.edge_subset_verts i0 hx0
  · intro hn
    rfl
  · intro hn
    rfl
  · intro a b _hab
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    simp only [sterboulInitState_n] at ha hb
    omega
  · intro a b _hab
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    simp only [sterboulInitState_n] at ha hb
    omega
  · intro j
    simp [sterboulInitState]
  · intro j
    simp [sterboulInitState]
  · intro j
    simpa [sterboulInitState] using hcard0
  · intro j
    simpa [sterboulInitState] using hx0
  · intro j y hy hcol
    have hjlt := j.isLt
    simp only [sterboulInitState_n] at hjlt
    have hjval : j.val = 0 := by omega
    have hj0 : j = (⟨0, by simp [sterboulInitState]⟩ : Fin (sterboulInitState x0 i0).n) :=
      Fin.ext hjval
    rw [hj0] at hcol ⊢
    change sterboulColor c0 ({x0} : Finset V) y =
      sterboulColor c0 ({x0} : Finset V) x0 at hcol
    change y = x0
    by_contra hyx
    have hynot : y ∉ ({x0} : Finset V) := by simpa using hyx
    have hycol : sterboulColor c0 ({x0} : Finset V) y = c0 y := by
      rw [sterboulColor_of_notMem c0 hynot]
    have hxcol : sterboulColor c0 ({x0} : Finset V) x0 = sterboulFlip (c0 x0) := by
      rw [sterboulColor_of_mem c0 (Finset.mem_singleton_self x0)]
    rw [hycol, hxcol] at hcol
    have hyeq := hconst0 y hy x0 hx0
    rw [hyeq] at hcol
    exact (sterboulFlip_ne (c0 x0)) hcol.symm
  · intro a b hab
    exfalso
    have ha := a.isLt
    have hb := b.isLt
    simp only [sterboulInitState_n] at ha hb
    omega
  · intro a b hab
    exfalso
    have ha := a.isLt
    have hb := b.isLt
    simp only [sterboulInitState_n] at ha hb
    omega
  · ext y
    simp [hx0]
  · intro i hiJ hcard hmono
    refine ⟨⟨0, by simp [sterboulInitState]⟩, ?_⟩
    by_contra hxnot
    rw [Finset.mem_insert] at hiJ
    rcases hiJ with rfl | hiJ
    · exact hxnot hx0
    · have hne : i ≠ i0 := by
        intro h
        exact hxnot (by rw [h]; exact hx0)
      obtain ⟨x, hx, y, hy, hxy⟩ := hc0 i hiJ hne (by omega)
      have hxnotx0 : x ≠ x0 := by
        intro h; exact hxnot (by rw [← h]; exact hx)
      have hynotx0 : y ≠ x0 := by
        intro h; exact hxnot (by rw [← h]; exact hy)
      have hxcol : sterboulColor c0 ({x0} : Finset V) x = c0 x := by
        rw [sterboulColor_of_notMem c0 (by simp [hxnotx0])]
      have hycol : sterboulColor c0 ({x0} : Finset V) y = c0 y := by
        rw [sterboulColor_of_notMem c0 (by simp [hynotx0])]
      exact hxy (by rw [← hxcol, ← hycol]; exact hmono x hx y hy)

private lemma SterboulInv.color_ne_succ {H : MultiHypergraph V ι} {J : Finset ι} {i0 : ι}
    {c0 : V → Fin 2} {x0 : V} {st : SterboulState V ι}
    (hinv : SterboulInv H J i0 c0 x0 st) {a b : Fin st.n} (hab : a.val + 1 = b.val) :
    sterboulColor c0 st.S (st.xs a) ≠ sterboulColor c0 st.S (st.xs b) := by
  intro hcol
  have hx_in : st.xs a ∈ H.edge (st.es b) := by
    have hint : st.xs a ∈ H.edge (st.es a) ∩ H.edge (st.es b) := by
      rw [hinv.adj a b hab]
      simp
    exact (Finset.mem_inter.mp hint).2
  have heq := hinv.unique b (st.xs a) hx_in hcol
  have habfin : a = b := hinv.xs_inj heq
  have := congrArg Fin.val habfin
  omega

private lemma fin2_eq_of_ne_ne {a b c : Fin 2} (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hbc ⊢

private lemma color_eq_of_even_chain_aux {α : Type*} (c : α → Fin 2) (x : ℕ → α)
    (a k : ℕ)
    (hstep : ∀ t, a ≤ t → t < a + (k + k) → c (x t) ≠ c (x (t + 1))) :
    c (x a) = c (x (a + (k + k))) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hstep' : ∀ t, a ≤ t → t < a + (k + k) → c (x t) ≠ c (x (t + 1)) := by
        intro t ht1 ht2
        exact hstep t ht1 (by omega)
      have h1 := ih hstep'
      have h2 : c (x (a + (k + k))) ≠ c (x (a + (k + k) + 1)) :=
        hstep (a + (k + k)) (by omega) (by omega)
      have h3 : c (x (a + (k + k) + 1)) ≠ c (x (a + (k + k) + 1 + 1)) :=
        hstep (a + (k + k) + 1) (by omega) (by omega)
      have h4 := fin2_eq_of_ne_ne h2 h3
      have harith : a + (k + 1 + (k + 1)) = a + (k + k) + 1 + 1 := by omega
      rw [harith, ← h4, h1]

private lemma color_eq_of_even_chain {α : Type*} (c : α → Fin 2) (x : ℕ → α)
    {a b : ℕ} (hab : a ≤ b) (heven : Even (b - a))
    (hstep : ∀ t, a ≤ t → t < b → c (x t) ≠ c (x (t + 1))) :
    c (x a) = c (x b) := by
  obtain ⟨k, hk⟩ := heven
  have hb : b = a + (k + k) := by omega
  subst hb
  exact color_eq_of_even_chain_aux c x a k hstep

private lemma SterboulInv.xs_mem_edge_of_adj {H : MultiHypergraph V ι} {J : Finset ι}
    {i0 : ι} {c0 : V → Fin 2} {x0 : V} {st : SterboulState V ι}
    (hinv : SterboulInv H J i0 c0 x0 st) {a b : Fin st.n} (hab : a.val + 1 = b.val) :
    st.xs a ∈ H.edge (st.es b) := by
  have hint : st.xs a ∈ H.edge (st.es a) ∩ H.edge (st.es b) := by
    rw [hinv.adj a b hab]
    simp
  exact (Finset.mem_inter.mp hint).2

/-- Claim 1(c) of Défossez: an odd path constructed from the suffix of the
stack ending at the new monochromatic edge yields a Sterboul cycle. -/
private lemma sterboulCycle_of_chain
    {H : MultiHypergraph V ι} {J : Finset ι} {i0 : ι} {c0 : V → Fin 2} {x0 : V}
    {st : SterboulState V ι} {i : ι} {q0 : Fin st.n} {y : V}
    (hinv : SterboulInv H J i0 c0 x0 st) (hiJ : i ∈ J)
    (hmono : sterboulMono H (sterboulColor c0 st.S) i)
    (hn : 0 < st.n)
    (htopmem : st.xs (SterboulTop st hn) ∈ H.edge i)
    (hq0 : q0.val + 1 < st.n)
    (hy : y ∈ H.edge (st.es q0) ∩ H.edge i)
    (hy_not : ∀ q : Fin st.n, q0.val ≤ q.val → y ≠ st.xs q)
    (hmax : ∀ q : Fin st.n, q0.val < q.val → q.val + 1 < st.n →
      ¬ (H.edge (st.es q) ∩ H.edge i).Nonempty)
    (hodd : Odd (st.n - 1 - q0.val)) :
    ∃ (len : ℕ) (hlen : 3 ≤ len) (pd : H.PathData y y len),
      H.IsSterboulCycle hlen pd ∧ ∀ t : Fin len, pd.edgeAt t ∈ J := by
  classical
  set len : ℕ := st.n - q0.val + 1 with hlen_eq
  have hlen3 : 3 ≤ len := by omega
  have hlen_ne0 : len ≠ 0 := by omega
  have hlen_pred1 : len - 1 = st.n - q0.val := by omega
  have hlen_pred2 : len - 2 = st.n - 1 - q0.val := by omega
  let vertex : Fin (len + 1) → V := fun r =>
    if hr0 : r.val = 0 then y
    else if hrlen : r.val = len then y
    else st.xs ⟨q0.val + (r.val - 1), by
      have hlt := r.isLt
      omega⟩
  let edgeAt : Fin len → ι := fun q =>
    if hq : q.val < len - 1 then
      st.es ⟨q0.val + q.val, by
        have hqlt := q.isLt
        omega⟩
    else i
  have hvertex_zero : vertex ⟨0, by omega⟩ = y := by
    simp [vertex]
  have hvertex_last : vertex (Fin.last len) = y := by
    simp [vertex, Fin.val_last, hlen_ne0]
  have hvertex_mid : ∀ (r : Fin (len + 1)) (hr0 : 0 < r.val) (hrlen : r.val < len),
      vertex r = st.xs ⟨q0.val + (r.val - 1), by
        have hlt := r.isLt
        omega⟩ := by
    intro r hr0 hrlen
    simp only [vertex]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hedgeAt_old : ∀ (q : Fin len) (hq : q.val < len - 1),
      edgeAt q = st.es ⟨q0.val + q.val, by
        have hqlt := q.isLt
        omega⟩ := by
    intro q hq
    simp only [edgeAt]
    rw [dite_eq_left hq]
  have hedgeAt_last : ∀ (q : Fin len) (hq : q.val = len - 1), edgeAt q = i := by
    intro q hq
    simp only [edgeAt]
    rw [dite_eq_right (by omega)]
  have htop_eq : st.xs (SterboulTop st hn) =
      st.xs ⟨q0.val + (len - 2), by
        have hlt := (SterboulTop st hn).isLt
        omega⟩ := by
    congr 1
    apply Fin.ext
    simp only [SterboulTop_val]
    omega
  have htop_inter : H.edge (st.es (SterboulTop st hn)) ∩ H.edge i =
      {st.xs (SterboulTop st hn)} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzOld, hzNew⟩ := Finset.mem_inter.mp hz
      have hcol : sterboulColor c0 st.S z =
          sterboulColor c0 st.S (st.xs (SterboulTop st hn)) :=
        hmono z hzNew _ htopmem
      have hzEq := hinv.unique (SterboulTop st hn) z hzOld hcol
      simp [hzEq]
    · intro hz
      rw [Finset.mem_singleton] at hz
      subst hz
      exact Finset.mem_inter.mpr ⟨hinv.inc _, htopmem⟩
  let pd : H.PathData y y len :=
    { vertex := vertex
      edgeAt := edgeAt
      vertex_zero := hvertex_zero
      vertex_last := hvertex_last
      mem_edge := by
        intro k
        by_cases hkold : k.val < len - 1
        · have hkedge : edgeAt k = st.es ⟨q0.val + k.val, by
              have hklt := k.isLt
              omega⟩ := hedgeAt_old k hkold
          have hkedge' : H.edge (edgeAt k) =
              H.edge (st.es ⟨q0.val + k.val, by
                have hklt := k.isLt
                omega⟩) := congrArg H.edge hkedge
          constructor
          · -- vertex k.castSucc
            rw [hkedge']
            by_cases hk0 : k.val = 0
            · have hkval : (k.castSucc : Fin (len + 1)).val = 0 := by
                simp [hk0]
              have hkcast : k.castSucc = ⟨0, by omega⟩ := Fin.ext hkval
              rw [hkcast, hvertex_zero]
              have hidx : (⟨q0.val + k.val, by
                  have hklt := k.isLt
                  omega⟩ : Fin st.n) = q0 := by
                apply Fin.ext
                simp [hk0]
              rw [hidx]
              exact (Finset.mem_inter.mp hy).1
            · have hkpos : 0 < k.val := by omega
              have hkltlen : k.val < len := by omega
              have hkcast_lt : (k.castSucc : Fin (len + 1)).val < len := by
                simp
              have hkcast_pos : 0 < (k.castSucc : Fin (len + 1)).val := by
                simp [hkpos]
              rw [hvertex_mid k.castSucc hkcast_pos hkcast_lt]
              have hidx : (⟨q0.val + ((k.castSucc : Fin (len + 1)).val - 1), by
                  have hklt := k.isLt
                  omega⟩ : Fin st.n) = ⟨q0.val + (k.val - 1), by
                    have hklt := k.isLt
                    omega⟩ := by
                apply Fin.ext
                simp
              rw [hidx]
              apply hinv.xs_mem_edge_of_adj
              simp
              omega
          · -- vertex k.succ
            rw [hkedge']
            have hks_pos : 0 < (k.succ : Fin (len + 1)).val := by
              simp
            have hks_lt : (k.succ : Fin (len + 1)).val < len := by
              simp
              omega
            rw [hvertex_mid k.succ hks_pos hks_lt]
            have hidx : (⟨q0.val + ((k.succ : Fin (len + 1)).val - 1), by
                have hklt := k.isLt
                omega⟩ : Fin st.n) = ⟨q0.val + k.val, by
                  have hklt := k.isLt
                  omega⟩ := by
              apply Fin.ext
              simp
            rw [hidx]
            exact hinv.inc _
        · have hklast : k.val = len - 1 := by
            have hklt := k.isLt
            omega
          have hkedge : edgeAt k = i := hedgeAt_last k hklast
          have hkedge' : H.edge (edgeAt k) = H.edge i := congrArg H.edge hkedge
          constructor
          · -- vertex k.castSucc = top vertex
            rw [hkedge']
            have hkcast_pos : 0 < (k.castSucc : Fin (len + 1)).val := by
              simp [hklast]
              omega
            have hkcast_lt : (k.castSucc : Fin (len + 1)).val < len := by
              simp [hklast]
              omega
            rw [hvertex_mid k.castSucc hkcast_pos hkcast_lt]
            have hidx : (⟨q0.val + ((k.castSucc : Fin (len + 1)).val - 1), by
                have hklt := k.isLt
                omega⟩ : Fin st.n) =
                ⟨q0.val + (len - 2), by
                  have hklt := k.isLt
                  omega⟩ := by
              apply Fin.ext
              simp [hklast]
              omega
            rw [hidx, ← htop_eq]
            exact htopmem
          · -- vertex k.succ = y
            rw [hkedge']
            have hks_eq : k.succ = Fin.last len := by
              apply Fin.ext
              simp [Fin.val_last]
              omega
            rw [hks_eq, hvertex_last]
            exact (Finset.mem_inter.mp hy).2
      vertex_distinct := by
        intro a b hab
        have ha_lt := a.isLt
        have hb_lt := b.isLt
        by_cases ha0 : a.val = 0
        · by_cases hb0 : b.val = 0
          · left
            apply Fin.ext
            omega
          · by_cases hbl : b.val = len
            · right; left
              constructor
              · apply Fin.ext
                simpa using ha0
              · apply Fin.ext
                simpa [Fin.val_last] using hbl
            · exfalso
              have hbpos : 0 < b.val := by omega
              have hblt : b.val < len := by omega
              let qB : Fin st.n := ⟨q0.val + (b.val - 1), by
                have := b.isLt
                omega⟩
              have hva : vertex a = y := by
                have haz : a = ⟨0, by omega⟩ := Fin.ext ha0
                rw [haz, hvertex_zero]
              have hvb : vertex b = st.xs qB := by
                simpa [qB] using hvertex_mid b hbpos hblt
              rw [hva, hvb] at hab
              exact (hy_not qB (by simp [qB])) hab
        · have hapos : 0 < a.val := by omega
          by_cases hal : a.val = len
          · by_cases hb0 : b.val = 0
            · right; right
              constructor
              · apply Fin.ext
                simpa [Fin.val_last] using hal
              · apply Fin.ext
                simpa using hb0
            · by_cases hbl : b.val = len
              · left
                apply Fin.ext
                omega
              · exfalso
                have hbpos : 0 < b.val := by omega
                have hblt : b.val < len := by omega
                let qB : Fin st.n := ⟨q0.val + (b.val - 1), by
                  have := b.isLt
                  omega⟩
                have hva : vertex a = y := by
                  have haz : a = Fin.last len := Fin.ext (by
                    simpa [Fin.val_last] using hal)
                  rw [haz, hvertex_last]
                have hvb : vertex b = st.xs qB := by
                  simpa [qB] using hvertex_mid b hbpos hblt
                rw [hva, hvb] at hab
                exact (hy_not qB (by simp [qB])) hab
          · have halt : a.val < len := by omega
            let qA : Fin st.n := ⟨q0.val + (a.val - 1), by
              have := a.isLt
              omega⟩
            have hva : vertex a = st.xs qA := by
              simpa [qA] using hvertex_mid a hapos halt
            by_cases hb0 : b.val = 0
            · exfalso
              have hvb : vertex b = y := by
                have hbz : b = ⟨0, by omega⟩ := Fin.ext hb0
                rw [hbz, hvertex_zero]
              rw [hva, hvb] at hab
              exact (hy_not qA (by simp [qA])) hab.symm
            · by_cases hbl : b.val = len
              · exfalso
                have hvb : vertex b = y := by
                  have hbz : b = Fin.last len := Fin.ext (by
                    simpa [Fin.val_last] using hbl)
                  rw [hbz, hvertex_last]
                rw [hva, hvb] at hab
                exact (hy_not qA (by simp [qA])) hab.symm
              · have hbpos : 0 < b.val := by omega
                have hblt : b.val < len := by omega
                let qB : Fin st.n := ⟨q0.val + (b.val - 1), by
                  have := b.isLt
                  omega⟩
                have hvb : vertex b = st.xs qB := by
                  simpa [qB] using hvertex_mid b hbpos hblt
                left
                rw [hva, hvb] at hab
                have hidx := hinv.xs_inj hab
                have hval := congrArg Fin.val hidx
                simp only [qA, qB] at hval
                apply Fin.ext
                omega
      edge_injective := by
        intro a b hab
        by_cases ha : a.val < len - 1 <;> by_cases hb : b.val < len - 1
        · rw [hedgeAt_old a ha, hedgeAt_old b hb] at hab
          have hidx := hinv.es_inj hab
          have hval := congrArg Fin.val hidx
          simp only at hval
          apply Fin.ext
          omega
        · have hbl : b.val = len - 1 := by
            have hblt := b.isLt
            omega
          rw [hedgeAt_old a ha, hedgeAt_last b hbl] at hab
          exact absurd hab (hinv.es_ne_of_mono hmono ⟨q0.val + a.val, by
            have halt := a.isLt
            omega⟩)
        · have hal : a.val = len - 1 := by
            have halt := a.isLt
            omega
          rw [hedgeAt_last a hal, hedgeAt_old b hb] at hab
          exact absurd hab.symm (hinv.es_ne_of_mono hmono ⟨q0.val + b.val, by
            have hblt := b.isLt
            omega⟩)
        · have hal : a.val = len - 1 := by
            have halt := a.isLt
            omega
          have hbl : b.val = len - 1 := by
            have hblt := b.isLt
            omega
          apply Fin.ext
          omega }
  have hodd_len : Odd len := by
    obtain ⟨r, hr⟩ := hodd
    refine ⟨r + 1, ?_⟩
    omega
  have hcyc : H.IsSterboulCycle hlen3 pd := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨?_, hodd_len⟩
      show 1 ≤ len
      omega
    · -- base vertex belongs to first/last edges
      dsimp only [pd]
      have h0 : edgeAt ⟨0, by omega⟩ = st.es q0 := by
        have hq : (⟨0, by omega⟩ : Fin len).val < len - 1 := by simp; omega
        rw [hedgeAt_old ⟨0, by omega⟩ hq]
        congr 1
      have hlast : edgeAt ⟨len - 1, by omega⟩ = i := by
        exact hedgeAt_last _ (by simp)
      rw [h0, hlast]
      exact hy
    · -- consecutive edges intersect in exactly one vertex
      intro a b hab
      dsimp only [pd]
      by_cases hb : b.val < len - 1
      · have ha : a.val < len - 1 := by omega
        let idxA : Fin st.n := ⟨q0.val + a.val, by
          have := a.isLt
          omega⟩
        let idxB : Fin st.n := ⟨q0.val + b.val, by
          have := b.isLt
          omega⟩
        have haeq : edgeAt a = st.es idxA := by
          simpa [idxA] using hedgeAt_old a ha
        have hbeq : edgeAt b = st.es idxB := by
          simpa [idxB] using hedgeAt_old b hb
        have habidx : idxA.val + 1 = idxB.val := by
          simp [idxA, idxB]
          omega
        rw [haeq, hbeq, hinv.adj idxA idxB habidx]
        simp
      · have hbl : b.val = len - 1 := by
          have := b.isLt
          omega
        have haold : a.val < len - 1 := by omega
        let idxA : Fin st.n := ⟨q0.val + a.val, by
          have := a.isLt
          omega⟩
        have haeq : edgeAt a = st.es idxA := by
          simpa [idxA] using hedgeAt_old a haold
        have hbeq : edgeAt b = i := hedgeAt_last b hbl
        have htopIdx : idxA = SterboulTop st hn := by
          apply Fin.ext
          simp only [idxA, SterboulTop_val]
          omega
        rw [haeq, hbeq, htopIdx, htop_inter]
        simp
    · -- non-consecutive edges are disjoint
      intro a b hne hnotconsec
      dsimp only [pd]
      have hnot' : ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
          (a.val = 0 ∧ b.val = len - 1) ∨ (b.val = 0 ∧ a.val = len - 1)) := by
        simpa [PathData.ConsecutiveEdges] using hnotconsec
      have hn_ab : a.val + 1 ≠ b.val := fun h => hnot' (Or.inl h)
      have hn_ba : b.val + 1 ≠ a.val := fun h => hnot' (Or.inr (Or.inl h))
      have hn_wrap_ab : ¬ (a.val = 0 ∧ b.val = len - 1) :=
        fun h => hnot' (Or.inr (Or.inr (Or.inl h)))
      have hn_wrap_ba : ¬ (b.val = 0 ∧ a.val = len - 1) :=
        fun h => hnot' (Or.inr (Or.inr (Or.inr h)))
      have hdisj_last : ∀ (q : Fin len), q.val < len - 1 → q.val + 1 ≠ len - 1 →
          q.val ≠ 0 → Disjoint (H.edge (edgeAt q)) (H.edge i) := by
        intro q hqold hnadj hq0
        let idx : Fin st.n := ⟨q0.val + q.val, by
          have := q.isLt
          omega⟩
        have hqold' : q.val < len - 2 := by omega
        have hqeq : edgeAt q = st.es idx := by
          simpa [idx] using hedgeAt_old q hqold
        have hqpos : 0 < q.val := Nat.pos_of_ne_zero hq0
        have hqgt : q0.val < idx.val := by
          dsimp [idx]
          omega
        have hqbound : idx.val + 1 < st.n := by
          simp [idx]
          omega
        have hempty : H.edge (st.es idx) ∩ H.edge i = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp (hmax idx hqgt hqbound)
        rw [hqeq, Finset.disjoint_iff_inter_eq_empty, hempty]
      by_cases ha_last : a.val = len - 1
      · by_cases hb_last : b.val = len - 1
        · exfalso
          apply hne
          apply Fin.ext
          omega
        · have hbold : b.val < len - 1 := by
            have := b.isLt
            omega
          have hb0 : b.val ≠ 0 := by
            intro h
            exact hn_wrap_ba ⟨h, ha_last⟩
          have hnadj : b.val + 1 ≠ len - 1 := by
            intro h
            exact hn_ba (by omega)
          have hdisj := hdisj_last b hbold hnadj hb0
          have haeq : edgeAt a = i := hedgeAt_last a ha_last
          rw [haeq]
          exact hdisj.symm
      · by_cases hb_last : b.val = len - 1
        · have haold : a.val < len - 1 := by
            have := a.isLt
            omega
          have ha0 : a.val ≠ 0 := by
            intro h
            exact hn_wrap_ab ⟨h, hb_last⟩
          have hnadj : a.val + 1 ≠ len - 1 := by
            intro h
            exact hn_ab (by omega)
          have hdisj := hdisj_last a haold hnadj ha0
          have hbeq : edgeAt b = i := hedgeAt_last b hb_last
          rw [hbeq]
          exact hdisj
        · have haold : a.val < len - 1 := by
            have := a.isLt
            omega
          have hbold : b.val < len - 1 := by
            have := b.isLt
            omega
          let idxA : Fin st.n := ⟨q0.val + a.val, by
            have := a.isLt
            omega⟩
          let idxB : Fin st.n := ⟨q0.val + b.val, by
            have := b.isLt
            omega⟩
          have haeq : edgeAt a = st.es idxA := by
            simpa [idxA] using hedgeAt_old a haold
          have hbeq : edgeAt b = st.es idxB := by
            simpa [idxB] using hedgeAt_old b hbold
          rw [haeq, hbeq]
          have hvalne : a.val ≠ b.val := by
            intro h
            exact hne (Fin.ext h)
          by_cases hlt : a.val + 1 < b.val
          · have hlt' : idxA.val + 1 < idxB.val := by
              simp [idxA, idxB]
              omega
            exact hinv.nonadj idxA idxB hlt'
          · have hgt : b.val + 1 < a.val := by omega
            have hgt' : idxB.val + 1 < idxA.val := by
              simp [idxA, idxB]
              omega
            exact (hinv.nonadj idxB idxA hgt').symm
  have hmemJ : ∀ t : Fin len, pd.edgeAt t ∈ J := by
    intro t
    dsimp only [pd]
    by_cases ht : t.val < len - 1
    · rw [hedgeAt_old t ht]
      exact hinv.inJ _
    · have htlast : t.val = len - 1 := by
        have := t.isLt
        omega
      rw [hedgeAt_last t htlast]
      exact hiJ
  exact ⟨len, hlen3, pd, hcyc, hmemJ⟩

/-- Claim 1(c) of Défossez: under the no-Sterboul-cycle hypothesis, a new
monochromatic edge `i` containing the top of the stack is disjoint from all
stack edges strictly below the top (indices `j` with `j + 1 < st.n`).  The
proof follows the paper: if some such intersection is nonempty, take the
largest index `q₀`; parity of the suffix length either yields a Sterboul
cycle or a colour contradiction. -/
private lemma sterboul_disjoint_new
    {H : MultiHypergraph V ι} {J : Finset ι} {i0 : ι} {c0 : V → Fin 2} {x0 : V}
    {st : SterboulState V ι} {i : ι} {j : Fin st.n}
    (hinv : SterboulInv H J i0 c0 x0 st)
    (hno : ∀ (x : V) (len : ℕ) (hlen : 3 ≤ len) (pd : H.PathData x x len),
      (∀ t : Fin len, pd.edgeAt t ∈ J) → ¬ H.IsSterboulCycle hlen pd)
    (hiJ : i ∈ J) (hmono : sterboulMono H (sterboulColor c0 st.S) i)
    (hn : 0 < st.n)
    (htopmem : st.xs (SterboulTop st hn) ∈ H.edge i)
    (hj : j.val + 1 < st.n) :
    Disjoint (H.edge (st.es j)) (H.edge i) := by
  classical
  by_contra hdisj
  have hnonempty : (H.edge (st.es j) ∩ H.edge i).Nonempty := by
    by_contra hempty
    apply hdisj
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.not_nonempty_iff_eq_empty.mp hempty
  let A : Finset (Fin st.n) := Finset.univ.filter fun q =>
    q.val + 1 < st.n ∧ (H.edge (st.es q) ∩ H.edge i).Nonempty
  have hAne : A.Nonempty := by
    refine ⟨j, ?_⟩
    simp [A, hj, hnonempty]
  obtain ⟨q0, hq0A, hq0max⟩ :=
    Finset.exists_max_image A (fun q : Fin st.n => q.val) hAne
  obtain ⟨hq0bound, hq0nonempty⟩ : q0.val + 1 < st.n ∧
      (H.edge (st.es q0) ∩ H.edge i).Nonempty := by
    simpa [A] using hq0A
  obtain ⟨y, hyinter⟩ := hq0nonempty
  have hyq : y ∈ H.edge (st.es q0) := (Finset.mem_inter.mp hyinter).1
  have hyi : y ∈ H.edge i := (Finset.mem_inter.mp hyinter).2
  have hmax : ∀ q : Fin st.n, q0.val < q.val → q.val + 1 < st.n →
      ¬ (H.edge (st.es q) ∩ H.edge i).Nonempty := by
    intro q hgt hbound hne
    have hmemA : q ∈ A := by
      simp [A, hbound, hne]
    have hle := hq0max q hmemA
    omega
  have hy_ne_q0 : y ≠ st.xs q0 := by
    intro hyeq
    let q1 : Fin st.n := ⟨q0.val + 1, by omega⟩
    have hq1rel : q0.val + 1 = q1.val := by simp [q1]
    have hxq0_in_q1 : st.xs q0 ∈ H.edge (st.es q1) := by
      have hint : st.xs q0 ∈ H.edge (st.es q0) ∩ H.edge (st.es q1) := by
        rw [hinv.adj q0 q1 hq1rel]
        simp
      exact (Finset.mem_inter.mp hint).2
    have hxq0_in_i : st.xs q0 ∈ H.edge i := by
      rw [← hyeq]
      exact hyi
    have hq1_inter : (H.edge (st.es q1) ∩ H.edge i).Nonempty :=
      ⟨st.xs q0, Finset.mem_inter.mpr ⟨hxq0_in_q1, hxq0_in_i⟩⟩
    by_cases hq1bound : q1.val + 1 < st.n
    · have hmemA : q1 ∈ A := by
        simp [A, hq1bound, hq1_inter]
      have hle := hq0max q1 hmemA
      simp [q1] at hle
    · have hq1top_val : q1.val = st.n - 1 := by
        have := q1.isLt
        omega
      have hq1top : q1 = SterboulTop st hn := by
        apply Fin.ext
        rw [SterboulTop_val]
        exact hq1top_val
      have hxsq0_top : st.xs q0 ∈ H.edge (st.es (SterboulTop st hn)) := by
        rw [← hq1top]
        exact hxq0_in_q1
      have hcol : sterboulColor c0 st.S (st.xs q0) =
          sterboulColor c0 st.S (st.xs (SterboulTop st hn)) :=
        hmono (st.xs q0) hxq0_in_i (st.xs (SterboulTop st hn)) htopmem
      have hxsEq := hinv.unique (SterboulTop st hn) (st.xs q0) hxsq0_top hcol
      have hidx := hinv.xs_inj hxsEq
      have hv := congrArg Fin.val hidx
      rw [SterboulTop_val] at hv
      omega
  have hy_not : ∀ q : Fin st.n, q0.val ≤ q.val → y ≠ st.xs q := by
    intro q hle
    by_cases hsame : q.val = q0.val
    · have hqeq : q = q0 := Fin.ext hsame
      rw [hqeq]
      exact hy_ne_q0
    · have hgt : q0.val < q.val := by omega
      by_cases hadj : q.val = q0.val + 1
      · intro hyeq
        have hxsq_in_Eq0 : st.xs q ∈ H.edge (st.es q0) := by
          rw [← hyeq]
          exact hyq
        have hxsq_in_Eq : st.xs q ∈ H.edge (st.es q) := hinv.inc q
        have hint : st.xs q ∈ H.edge (st.es q0) ∩ H.edge (st.es q) :=
          Finset.mem_inter.mpr ⟨hxsq_in_Eq0, hxsq_in_Eq⟩
        have hadjeq : q0.val + 1 = q.val := by omega
        rw [hinv.adj q0 q hadjeq] at hint
        rw [Finset.mem_singleton] at hint
        have hidx := hinv.xs_inj hint
        have hv := congrArg Fin.val hidx
        omega
      · have hdiff : q0.val + 1 < q.val := by omega
        intro hyeq
        have hxsq_in_Eq0 : st.xs q ∈ H.edge (st.es q0) := by
          rw [← hyeq]
          exact hyq
        have hxsq_in_Eq : st.xs q ∈ H.edge (st.es q) := hinv.inc q
        have hdisjOld := hinv.nonadj q0 q hdiff
        rw [Finset.disjoint_iff_inter_eq_empty] at hdisjOld
        have hmem : st.xs q ∈ H.edge (st.es q0) ∩ H.edge (st.es q) :=
          Finset.mem_inter.mpr ⟨hxsq_in_Eq0, hxsq_in_Eq⟩
        rw [hdisjOld] at hmem
        simp at hmem
  by_cases hodd : Odd (st.n - 1 - q0.val)
  · obtain ⟨len, hlen, pd, hcyc, hmemJ⟩ :=
      sterboulCycle_of_chain hinv hiJ hmono hn htopmem hq0bound hyinter
        hy_not hmax hodd
    exact hno y len hlen pd hmemJ hcyc
  · have heven : Even (st.n - 1 - q0.val) := Nat.not_odd_iff_even.mp hodd
    let xf : ℕ → V := fun t => if h : t < st.n then st.xs ⟨t, h⟩ else x0
    have hstep : ∀ t, q0.val ≤ t → t < st.n - 1 →
        sterboulColor c0 st.S (xf t) ≠
          sterboulColor c0 st.S (xf (t + 1)) := by
      intro t ht1 ht2
      have ht_lt : t < st.n := by omega
      have hts_lt : t + 1 < st.n := by omega
      have hx1 : xf t = st.xs ⟨t, ht_lt⟩ := by simp [xf, ht_lt]
      have hx2 : xf (t + 1) = st.xs ⟨t + 1, hts_lt⟩ := by simp [xf, hts_lt]
      rw [hx1, hx2]
      apply hinv.color_ne_succ
      simp
    have hchain := color_eq_of_even_chain (sterboulColor c0 st.S) xf
      (by omega) heven hstep
    have hxf_q0 : xf q0.val = st.xs q0 := by
      have hlt : q0.val < st.n := by omega
      simp [xf, hlt]
    have hxf_top : xf (st.n - 1) = st.xs (SterboulTop st hn) := by
      simp [xf, SterboulTop, hn]
    rw [hxf_q0, hxf_top] at hchain
    have hy_ne_color : sterboulColor c0 st.S y ≠
        sterboulColor c0 st.S (st.xs q0) := by
      intro hcol
      exact hy_ne_q0 (hinv.unique q0 y hyq hcol)
    have hy_top : sterboulColor c0 st.S y =
        sterboulColor c0 st.S (st.xs (SterboulTop st hn)) :=
      hmono y hyi (st.xs (SterboulTop st hn)) htopmem
    rw [hchain] at hy_ne_color
    exact hy_ne_color hy_top

/-- Claim 1 of Défossez: pushing a new vertex `w` from a monochromatic edge
`i` containing the top of the stack preserves all invariants. -/
private lemma sterboulInv_push
    {H : MultiHypergraph V ι} {J : Finset ι} {i0 : ι} {c0 : V → Fin 2} {x0 : V}
    {st : SterboulState V ι} {i : ι} {w : V}
    (hinv : SterboulInv H J i0 c0 x0 st)
    (hno : ∀ (x : V) (len : ℕ) (hlen : 3 ≤ len) (pd : H.PathData x x len),
      (∀ t : Fin len, pd.edgeAt t ∈ J) → ¬ H.IsSterboulCycle hlen pd)
    (hn : 0 < st.n) (hiJ : i ∈ J) (hicard : 2 ≤ (H.edge i).card)
    (hmono : sterboulMono H (sterboulColor c0 st.S) i)
    (htopv : st.xs (SterboulTop st hn) ∈ H.edge i)
    (hw : w ∈ H.edge i) (hwS : w ∉ st.S) :
    SterboulInv H J i0 c0 x0 (st.push w i) := by
  classical
  have htop_inter_new : H.edge (st.es (SterboulTop st hn)) ∩ H.edge i =
      {st.xs (SterboulTop st hn)} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzOld, hzNew⟩ := Finset.mem_inter.mp hz
      have hcol : sterboulColor c0 st.S z =
          sterboulColor c0 st.S (st.xs (SterboulTop st hn)) :=
        hmono z hzNew _ htopv
      have hzEq := hinv.unique (SterboulTop st hn) z hzOld hcol
      simp [hzEq]
    · intro hz
      rw [Finset.mem_singleton] at hz
      subst hz
      exact Finset.mem_inter.mpr ⟨hinv.inc _, htopv⟩
  have hdisj_below : ∀ j : Fin st.n, j.val + 1 < st.n →
      Disjoint (H.edge (st.es j)) (H.edge i) := by
    intro j hj
    exact sterboul_disjoint_new hinv hno hiJ hmono hn htopv hj
  have hw_not_xs : ∀ j : Fin st.n, st.xs j ≠ w := by
    intro j h
    apply hwS
    rw [← h]
    exact hinv.inS j
  have hw_not_old : ∀ j : Fin st.n, w ∉ H.edge (st.es j) := by
    intro j hjw
    by_cases hjtop : j.val = st.n - 1
    · have hjEq : j = SterboulTop st hn := by
        apply Fin.ext
        rw [SterboulTop_val]
        exact hjtop
      rw [hjEq] at hjw
      have hmem : w ∈ ({st.xs (SterboulTop st hn)} : Finset V) := by
        rw [← htop_inter_new]
        exact Finset.mem_inter.mpr ⟨hjw, hw⟩
      rw [Finset.mem_singleton] at hmem
      apply hwS
      rw [hmem]
      exact hinv.inS (SterboulTop st hn)
    · have hjbound : j.val + 1 < st.n := by
        have := j.isLt
        omega
      have hdisj := hdisj_below j hjbound
      rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
      have hmem : w ∈ H.edge (st.es j) ∩ H.edge i :=
        Finset.mem_inter.mpr ⟨hjw, hw⟩
      rw [hdisj] at hmem
      simp at hmem
  have hx0_edge : x0 ∈ H.edge i0 := by
    have hinc := hinv.inc ⟨0, hn⟩
    have hbx := hinv.bottom_x hn
    have hbe := hinv.bottom_e hn
    rw [hbe, hbx] at hinc
    exact hinc
  have hx0S : x0 ∈ st.S := by
    have hmem := hinv.inS ⟨0, hn⟩
    have hbx := hinv.bottom_x hn
    rwa [hbx] at hmem
  refine
    { S_sub := ?_
      bottom_x := ?_
      bottom_e := ?_
      xs_inj := ?_
      es_inj := ?_
      inS := ?_
      inJ := ?_
      edgeSize := ?_
      inc := ?_
      unique := ?_
      adj := ?_
      nonadj := ?_
      e0S := ?_
      monoStack := ?_ }
  · intro y hy
    rw [Finset.mem_insert] at hy
    rcases hy with rfl | hyS
    · exact H.edge_subset_verts i hw
    · exact hinv.S_sub hyS
  · intro hn'
    have hidx : (⟨0, hn'⟩ : Fin (st.push w i).n) =
        (⟨0, hn⟩ : Fin st.n).castSucc := by
      apply Fin.ext
      rfl
    rw [hidx, sterboulPush_xs_castSucc]
    exact hinv.bottom_x hn
  · intro hn'
    have hidx : (⟨0, hn'⟩ : Fin (st.push w i).n) =
        (⟨0, hn⟩ : Fin st.n).castSucc := by
      apply Fin.ext
      rfl
    rw [hidx, sterboulPush_es_castSucc]
    exact hinv.bottom_e hn
  · intro a b hab
    by_cases ha : a.val < st.n
    · have haEq : a = (⟨a.val, ha⟩ : Fin st.n).castSucc :=
        fin_eq_castSucc_of_val_lt a ha
      by_cases hb : b.val < st.n
      · have hbEq : b = (⟨b.val, hb⟩ : Fin st.n).castSucc :=
          fin_eq_castSucc_of_val_lt b hb
        rw [haEq, hbEq, sterboulPush_xs_castSucc, sterboulPush_xs_castSucc] at hab
        have hidx := hinv.xs_inj hab
        apply Fin.ext
        simpa using congrArg Fin.val hidx
      · have hbLast : b = Fin.last st.n := fin_eq_last_of_not_lt b hb
        rw [haEq, hbLast, sterboulPush_xs_castSucc, sterboulPush_xs_last] at hab
        exact absurd hab (hw_not_xs ⟨a.val, ha⟩)
    · have haLast : a = Fin.last st.n := fin_eq_last_of_not_lt a ha
      by_cases hb : b.val < st.n
      · have hbEq : b = (⟨b.val, hb⟩ : Fin st.n).castSucc :=
          fin_eq_castSucc_of_val_lt b hb
        rw [haLast, hbEq, sterboulPush_xs_last, sterboulPush_xs_castSucc] at hab
        exact absurd hab.symm (hw_not_xs ⟨b.val, hb⟩)
      · have hbLast : b = Fin.last st.n := fin_eq_last_of_not_lt b hb
        rw [haLast, hbLast]
  · intro a b hab
    by_cases ha : a.val < st.n
    · have haEq : a = (⟨a.val, ha⟩ : Fin st.n).castSucc :=
        fin_eq_castSucc_of_val_lt a ha
      by_cases hb : b.val < st.n
      · have hbEq : b = (⟨b.val, hb⟩ : Fin st.n).castSucc :=
          fin_eq_castSucc_of_val_lt b hb
        rw [haEq, hbEq, sterboulPush_es_castSucc, sterboulPush_es_castSucc] at hab
        have hidx := hinv.es_inj hab
        apply Fin.ext
        simpa using congrArg Fin.val hidx
      · have hbLast : b = Fin.last st.n := fin_eq_last_of_not_lt b hb
        rw [haEq, hbLast, sterboulPush_es_castSucc, sterboulPush_es_last] at hab
        exact absurd hab (hinv.es_ne_of_mono hmono ⟨a.val, ha⟩)
    · have haLast : a = Fin.last st.n := fin_eq_last_of_not_lt a ha
      by_cases hb : b.val < st.n
      · have hbEq : b = (⟨b.val, hb⟩ : Fin st.n).castSucc :=
          fin_eq_castSucc_of_val_lt b hb
        rw [haLast, hbEq, sterboulPush_es_last, sterboulPush_es_castSucc] at hab
        exact absurd hab.symm (hinv.es_ne_of_mono hmono ⟨b.val, hb⟩)
      · have hbLast : b = Fin.last st.n := fin_eq_last_of_not_lt b hb
        rw [haLast, hbLast]
  · intro j
    by_cases hj : j.val < st.n
    · have hjEq : j = (⟨j.val, hj⟩ : Fin st.n).castSucc :=
        fin_eq_castSucc_of_val_lt j hj
      rw [hjEq, sterboulPush_xs_castSucc]
      exact Finset.mem_insert_of_mem (hinv.inS ⟨j.val, hj⟩)
    · have hjLast : j = Fin.last st.n := fin_eq_last_of_not_lt j hj
      rw [hjLast, sterboulPush_xs_last]
      exact Finset.mem_insert_self w st.S
  · intro j
    by_cases hj : j.val < st.n
    · have hjEq : j = (⟨j.val, hj⟩ : Fin st.n).castSucc :=
        fin_eq_castSucc_of_val_lt j hj
      rw [hjEq, sterboulPush_es_castSucc]
      exact hinv.inJ ⟨j.val, hj⟩
    · have hjLast : j = Fin.last st.n := fin_eq_last_of_not_lt j hj
      rw [hjLast, sterboulPush_es_last]
      exact hiJ
  · intro j
    by_cases hj : j.val < st.n
    · have hjEq : j = (⟨j.val, hj⟩ : Fin st.n).castSucc :=
        fin_eq_castSucc_of_val_lt j hj
      rw [hjEq, sterboulPush_es_castSucc]
      exact hinv.edgeSize ⟨j.val, hj⟩
    · have hjLast : j = Fin.last st.n := fin_eq_last_of_not_lt j hj
      rw [hjLast, sterboulPush_es_last]
      exact hicard
  · intro j
    by_cases hj : j.val < st.n
    · have hjEq : j = (⟨j.val, hj⟩ : Fin st.n).castSucc :=
        fin_eq_castSucc_of_val_lt j hj
      rw [hjEq, sterboulPush_xs_castSucc, sterboulPush_es_castSucc]
      exact hinv.inc ⟨j.val, hj⟩
    · have hjLast : j = Fin.last st.n := fin_eq_last_of_not_lt j hj
      rw [hjLast, sterboulPush_xs_last, sterboulPush_es_last]
      exact hw
  · intro j y hy hcol
    by_cases hj : j.val < st.n
    · let jold : Fin st.n := ⟨j.val, hj⟩
      have hjEq : j = jold.castSucc := fin_eq_castSucc_of_val_lt j hj
      have hyold : y ∈ H.edge (st.es jold) := by
        have hy' := hy
        rw [hjEq, sterboulPush_es_castSucc] at hy'
        exact hy'
      have hyw : y ≠ w := by
        intro h
        apply hw_not_old jold
        rwa [h] at hyold
      have hcol' : sterboulColor c0 (insert w st.S) y =
          sterboulColor c0 (insert w st.S) (st.xs jold) := by
        have hc := hcol
        rw [hjEq, sterboulPush_xs_castSucc, sterboulPush_S] at hc
        exact hc
      rw [sterboulColor_insert_of_ne c0 hyw,
        sterboulColor_insert_of_ne c0 (hw_not_xs jold)] at hcol'
      have hEqY := hinv.unique jold y hyold hcol'
      rw [hjEq, sterboulPush_xs_castSucc]
      exact hEqY
    · have hjLast : j = Fin.last st.n := fin_eq_last_of_not_lt j hj
      rw [hjLast, sterboulPush_es_last] at hy
      rw [hjLast, sterboulPush_xs_last, sterboulPush_S] at hcol
      rw [hjLast, sterboulPush_xs_last]
      by_cases hyw : y = w
      · exact hyw
      · exfalso
        have hycol := sterboulColor_insert_of_ne c0 (S := st.S) hyw
        have hwcol := sterboulColor_insert_self c0 (S := st.S) hwS
        rw [hycol, hwcol] at hcol
        have hmonoyw : sterboulColor c0 st.S y =
            sterboulColor c0 st.S w := hmono y hy w hw
        rw [hmonoyw] at hcol
        exact (sterboulFlip_ne (sterboulColor c0 st.S w)) hcol.symm
  · intro a b hab
    by_cases hb : b.val < st.n
    · have ha : a.val < st.n := by omega
      let aOld : Fin st.n := ⟨a.val, ha⟩
      let bOld : Fin st.n := ⟨b.val, hb⟩
      have haEq : a = aOld.castSucc := fin_eq_castSucc_of_val_lt a ha
      have hbEq : b = bOld.castSucc := fin_eq_castSucc_of_val_lt b hb
      rw [haEq, hbEq, sterboulPush_es_castSucc, sterboulPush_es_castSucc,
        sterboulPush_xs_castSucc]
      apply hinv.adj aOld bOld
      simpa [aOld, bOld] using hab
    · have hbLast : b = Fin.last st.n := fin_eq_last_of_not_lt b hb
      have haVal : a.val = st.n - 1 := by
        have hbVal : b.val = st.n := by
          rw [hbLast]
          simp [Fin.val_last]
        omega
      have haEq : a = (SterboulTop st hn).castSucc := by
        apply Fin.ext
        simp [SterboulTop_val, haVal]
      rw [haEq, hbLast, sterboulPush_es_castSucc, sterboulPush_es_last,
        sterboulPush_xs_castSucc]
      exact htop_inter_new
  · intro a b hab
    by_cases hb : b.val < st.n
    · have ha : a.val < st.n := by omega
      let aOld : Fin st.n := ⟨a.val, ha⟩
      let bOld : Fin st.n := ⟨b.val, hb⟩
      have haEq : a = aOld.castSucc := fin_eq_castSucc_of_val_lt a ha
      have hbEq : b = bOld.castSucc := fin_eq_castSucc_of_val_lt b hb
      rw [haEq, hbEq, sterboulPush_es_castSucc, sterboulPush_es_castSucc]
      apply hinv.nonadj aOld bOld
      simpa [aOld, bOld] using hab
    · have hbLast : b = Fin.last st.n := fin_eq_last_of_not_lt b hb
      have hbVal : b.val = st.n := by
        rw [hbLast]
        simp [Fin.val_last]
      have ha : a.val < st.n := by omega
      have haEq : a = (⟨a.val, ha⟩ : Fin st.n).castSucc :=
        fin_eq_castSucc_of_val_lt a ha
      rw [haEq, hbLast, sterboulPush_es_castSucc, sterboulPush_es_last]
      apply sterboul_disjoint_new hinv hno hiJ hmono hn htopv
      show a.val + 1 < st.n
      omega
  · ext y
    constructor
    · intro hy
      obtain ⟨hyE0, hyIns⟩ := Finset.mem_inter.mp hy
      simp only at hyIns
      rw [Finset.mem_insert] at hyIns
      rcases hyIns with hyw | hyS
      · exfalso
        apply hw_not_old ⟨0, hn⟩
        have hbe := hinv.bottom_e hn
        rw [hbe]
        rwa [hyw] at hyE0
      · have hmem : y ∈ H.edge i0 ∩ st.S :=
          Finset.mem_inter.mpr ⟨hyE0, hyS⟩
        rw [hinv.e0S] at hmem
        simpa using hmem
    · intro hy
      rw [Finset.mem_singleton] at hy
      rw [hy]
      exact Finset.mem_inter.mpr ⟨hx0_edge, by simp [hx0S]⟩
  · intro i' hi'J hcard' hmono'
    by_cases hw_in : w ∈ H.edge i'
    · refine ⟨Fin.last st.n, ?_⟩
      rw [sterboulPush_xs_last]
      exact hw_in
    · have hmonoOld : sterboulMono H (sterboulColor c0 st.S) i' := by
        intro x hx y hy
        have hxw : x ≠ w := by
          intro h; exact hw_in (h ▸ hx)
        have hyw : y ≠ w := by
          intro h; exact hw_in (h ▸ hy)
        have h := hmono' x hx y hy
        rw [sterboulColor_insert_of_ne c0 hxw,
          sterboulColor_insert_of_ne c0 hyw] at h
        exact h
      obtain ⟨j, hjmem⟩ := hinv.monoStack i' hi'J hcard' hmonoOld
      refine ⟨j.castSucc, ?_⟩
      rw [sterboulPush_xs_castSucc]
      exact hjmem

private lemma sterboul_measure_push_lt (K u n : ℕ) (hK : 2 ≤ K) (hu : 1 ≤ u) :
    K * (u - 1) + (n + 1) < K * u + n := by
  have hu1 : u = (u - 1) + 1 := by omega
  have hmul : K * u = K * (u - 1) + K := by
    calc K * u = K * ((u - 1) + 1) := congrArg (fun t => K * t) hu1
      _ = K * (u - 1) + K := by rw [Nat.mul_add, Nat.mul_one]
  rw [hmul]
  omega

private def sterboulMeasure (H : MultiHypergraph V ι) (st : SterboulState V ι) : ℕ :=
  (H.verts.card + 1) * (H.verts \ st.S).card + st.n

private lemma sterboul_exists_coloring_of_inv [DecidableEq ι]
    {H : MultiHypergraph V ι} {J : Finset ι} {i0 : ι} {c0 : V → Fin 2} {x0 : V}
    (hcard0 : 2 ≤ (H.edge i0).card)
    (hmono_init : ∀ i ∈ J, 2 ≤ (H.edge i).card →
      sterboulMono H c0 i → i = i0)
    (hno : ∀ (x : V) (len : ℕ) (hlen : 3 ≤ len) (pd : H.PathData x x len),
      (∀ t : Fin len, pd.edgeAt t ∈ J) → ¬ H.IsSterboulCycle hlen pd)
    (st : SterboulState V ι)
    (hinv : SterboulInv H J i0 c0 x0 st) :
    ∃ c : V → Fin 2, ∀ i ∈ J, 1 < (H.edge i).card →
      ∃ x ∈ H.edge i, ∃ y ∈ H.edge i, c x ≠ c y := by
  classical
  have main : ∀ m, ∀ st : SterboulState V ι,
      sterboulMeasure H st = m → SterboulInv H J i0 c0 x0 st →
      ∃ c : V → Fin 2, ∀ i ∈ J, 1 < (H.edge i).card →
        ∃ x ∈ H.edge i, ∃ y ∈ H.edge i, c x ≠ c y := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro st hμ hinv
      by_cases hn : st.n = 0
      · refine ⟨sterboulColor c0 st.S, ?_⟩
        intro i hiJ hcard
        by_contra hcon
        have hmono : sterboulMono H (sterboulColor c0 st.S) i := by
          intro x hx y hy
          by_contra hxy
          exact hcon ⟨x, hx, y, hy, hxy⟩
        obtain ⟨j, _⟩ := hinv.monoStack i hiJ (by omega) hmono
        have hjlt := j.isLt
        simp [hn] at hjlt
      · have hpos : 0 < st.n := Nat.pos_of_ne_zero hn
        by_cases hsel : ∃ i ∈ J, 2 ≤ (H.edge i).card ∧
            sterboulMono H (sterboulColor c0 st.S) i ∧
              st.xs (SterboulTop st hpos) ∈ H.edge i
        · obtain ⟨i, hiJ, hicard, hmono, htopv⟩ := hsel
          by_cases hsub : H.edge i ⊆ st.S
          · exfalso
            have hmono0 : sterboulMono H c0 i := by
              intro x hx y hy
              have h := hmono x hx y hy
              have hxS := hsub hx
              have hyS := hsub hy
              rw [sterboulColor_of_mem c0 hxS,
                sterboulColor_of_mem c0 hyS] at h
              exact sterboulFlip_inj h
            have hiEq : i = i0 := hmono_init i hiJ hicard hmono0
            have hsub0 : H.edge i0 ⊆ st.S := by
              rwa [hiEq] at hsub
            have hEq : H.edge i0 = {x0} := by
              rw [← hinv.e0S]
              exact (Finset.inter_eq_left.mpr hsub0).symm
            have hc := congrArg Finset.card hEq
            simp at hc
            omega
          · obtain ⟨w, hw, hwS⟩ : ∃ w ∈ H.edge i, w ∉ st.S := by
              by_contra h
              apply hsub
              intro x hx
              by_contra hxS
              exact h ⟨x, hx, hxS⟩
            let st' : SterboulState V ι := st.push w i
            have hinv' : SterboulInv H J i0 c0 x0 st' :=
              sterboulInv_push hinv hno hpos hiJ hicard hmono htopv hw hwS
            have hμlt : sterboulMeasure H st' < sterboulMeasure H st := by
              have hset : H.verts \ st'.S = (H.verts \ st.S).erase w := by
                change H.verts \ insert w st.S = (H.verts \ st.S).erase w
                ext x
                by_cases hxw : x = w
                · subst x
                  simp
                · simp [hxw]
              have hw_diff : w ∈ H.verts \ st.S :=
                Finset.mem_sdiff.mpr ⟨H.edge_subset_verts i hw, hwS⟩
              have hu_pos : 1 ≤ (H.verts \ st.S).card :=
                Finset.card_pos.mpr ⟨w, hw_diff⟩
              have hK : 2 ≤ H.verts.card + 1 := by
                have hvpos : 1 ≤ H.verts.card :=
                  Finset.card_pos.mpr ⟨w, H.edge_subset_verts i hw⟩
                omega
              simp only [sterboulMeasure, st',
                hset, Finset.card_erase_of_mem hw_diff]
              have htmp := sterboul_measure_push_lt (H.verts.card + 1)
                (H.verts \ st.S).card st.n hK hu_pos
              omega
            have hlt_m : sterboulMeasure H st' < m := by omega
            exact ih (sterboulMeasure H st') hlt_m st' rfl hinv'
        · let st' : SterboulState V ι := st.pop
          have hnoTop : ∀ i ∈ J, 2 ≤ (H.edge i).card →
              sterboulMono H (sterboulColor c0 st.S) i →
                st.xs (SterboulTop st hpos) ∉ H.edge i := by
            intro i hi hicard hmono hmem
            exact hsel ⟨i, hi, hicard, hmono, hmem⟩
          have hinv' : SterboulInv H J i0 c0 x0 st' :=
            sterboulInv_pop hinv hpos hnoTop
          have hμlt : sterboulMeasure H st' < sterboulMeasure H st := by
            dsimp [st']
            simp only [sterboulMeasure, sterboulPop_n, sterboulPop_S]
            omega
          have hlt_m : sterboulMeasure H st' < m := by omega
          exact ih (sterboulMeasure H st') hlt_m st' rfl hinv'
  exact main (sterboulMeasure H st) st rfl hinv

private lemma sterboul_exists_coloring_finset [DecidableEq ι]
    (H : MultiHypergraph V ι) (J : Finset ι) :
    (∀ (x : V) (len : ℕ) (hlen : 3 ≤ len) (pd : H.PathData x x len),
      (∀ t : Fin len, pd.edgeAt t ∈ J) → ¬ H.IsSterboulCycle hlen pd) →
    ∃ c : V → Fin 2, ∀ i ∈ J, 1 < (H.edge i).card →
      ∃ x ∈ H.edge i, ∃ y ∈ H.edge i, c x ≠ c y := by
  classical
  induction J using Finset.induction_on with
  | empty =>
      intro _hno
      refine ⟨fun _ => (0 : Fin 2), ?_⟩
      intro i hi
      simp at hi
  | @insert i0 J hi0 ih =>
      intro hno
      have hnoJ : ∀ (x : V) (len : ℕ) (hlen : 3 ≤ len) (pd : H.PathData x x len),
          (∀ t : Fin len, pd.edgeAt t ∈ J) → ¬ H.IsSterboulCycle hlen pd := by
        intro x len hlen pd hJ
        exact hno x len hlen pd (fun t => Finset.mem_insert_of_mem (hJ t))
      obtain ⟨c0, hc0⟩ := ih hnoJ
      by_cases hbad : 2 ≤ (H.edge i0).card ∧ sterboulMono H c0 i0
      · obtain ⟨x0, hx0⟩ : ∃ x, x ∈ H.edge i0 := by
          have : 0 < (H.edge i0).card := by omega
          exact Finset.card_pos.mp this
        have hmono_init : ∀ i ∈ insert i0 J, 2 ≤ (H.edge i).card →
            sterboulMono H c0 i → i = i0 := by
          intro i hi hicard hmono
          by_contra hne
          have hiJ : i ∈ J := by
            rcases Finset.mem_insert.mp hi with rfl | h
            · exact absurd rfl hne
            · exact h
          obtain ⟨xv, hxv, yv, hyv, hxyv⟩ := hc0 i hiJ (by omega)
          exact hxyv (hmono xv hxv yv hyv)
        have hinit : SterboulInv H (insert i0 J) i0 c0 x0
            (sterboulInitState x0 i0) :=
          sterboulInv_initial (H := H) (J := J)
            (fun i hi hne hcard => hc0 i hi hcard)
            hx0 hbad.1 hbad.2
        have hno_all : ∀ (x : V) (len : ℕ) (hlen : 3 ≤ len) (pd : H.PathData x x len),
            (∀ t : Fin len, pd.edgeAt t ∈ insert i0 J) → ¬ H.IsSterboulCycle hlen pd := hno
        obtain ⟨c, hc⟩ := sterboul_exists_coloring_of_inv
          (H := H) (J := insert i0 J) (i0 := i0) (c0 := c0) (x0 := x0)
          hbad.1 hmono_init hno_all (sterboulInitState x0 i0) hinit
        exact ⟨c, hc⟩
      · refine ⟨c0, ?_⟩
        intro i hi hi1
        rcases Finset.mem_insert.mp hi with hii0 | hiJ
        · rw [hii0] at hi1 ⊢
          by_contra hcon
          have hcard2 : 2 ≤ (H.edge i0).card := by omega
          have hmono : sterboulMono H c0 i0 := by
            intro x hx y hy
            by_contra hxy
            exact hcon ⟨x, hx, y, hy, hxy⟩
          exact hbad ⟨hcard2, hmono⟩
        · exact hc0 i hiJ hi1

/-- Theorem 3.3 (§3.2.6, p. 50): a hypergraph without a Sterboul cycle is
bicolorable (Sterboul's conjecture, proved by Défossez, *A sufficient
condition for bicolorable hypergraphs*, EuroComb 2005 / DMTCS proc. AE
21–24). The proof formalised here follows Défossez's induction on the number
of edges with the LIFO DFS recolouring algorithm and its Claim 1 invariant.
As recorded above, our `PathData`/`IsSterboulCycle` correspond exactly to
Défossez's cycle and Sterboul-cycle definitions (in particular Défossez also
requires only `|e_i ∩ e_{i+1}| = 1` for `i = 1, …, k-1` and disjointness of
non-consecutive edges, with no cardinality condition on the wrap
intersection `e_k ∩ e_1` beyond containing `x_1`). -/
@[bretto "B3.3-thm" (page := 50) (status := proved) (fidelity := faithful) (note := "follows Défossez 2005 DFS arborescence recolouring proof; IsSterboulCycle matches paper definition")]
theorem isBicolorable_of_forall_not_isSterboulCycle (H : MultiHypergraph V ι)
    (h : ∀ (x : V) (len : ℕ) (hlen : 3 ≤ len) (pd : H.PathData x x len),
      ¬ H.IsSterboulCycle hlen pd) :
    H.IsBicolorable := by
  classical
  have hno : ∀ (x : V) (len : ℕ) (hlen : 3 ≤ len) (pd : H.PathData x x len),
      (∀ t : Fin len, pd.edgeAt t ∈ (Finset.univ : Finset ι)) →
        ¬ H.IsSterboulCycle hlen pd :=
    fun x len hlen pd _ => h x len hlen pd
  obtain ⟨c, hc⟩ := sterboul_exists_coloring_finset H (Finset.univ) hno
  refine ⟨c, ?_⟩
  intro i hi
  exact hc i (Finset.mem_univ i) hi

end Colorings

end MultiHypergraph

section OddCycleHypergraph

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A simple graph is an odd cycle graph: connected, 2-regular, of odd
order. -/
def IsOddCycleGraph (Γ : SimpleGraph V) [DecidableRel Γ.Adj] : Prop :=
  Γ.Connected ∧ (∀ v, Γ.degree v = 2) ∧ Odd (Fintype.card V)

/-- The vertex set of an odd cycle of a simple graph: the support of a closed
cycle walk of odd length (§3.2.6, p. 53). -/
def IsOddCycleSet (Γ : SimpleGraph V) (s : Finset V) : Prop :=
  ∃ (v : V) (p : Γ.Walk v v), p.IsCycle ∧ Odd p.length ∧ p.support.toFinset = s

/-- A minimal odd cycle of a simple graph: an odd cycle whose vertex set
contains no odd cycle on a proper subset (§3.2.6, p. 53). -/
def IsMinimalOddCycleSet (Γ : SimpleGraph V) (s : Finset V) : Prop :=
  IsOddCycleSet Γ s ∧ ∀ t : Finset V, t ⊆ s → t ≠ s → ¬ IsOddCycleSet Γ t

/-- The index type of `H(Γ)` is finite; a classical instance since the predicate
is not decidable constructively. -/
noncomputable instance oddCycleIndexFintype (Γ : SimpleGraph V) :
    Fintype {s : Finset V // IsMinimalOddCycleSet Γ s} := by
  classical
  exact inferInstance

/-- The hypergraph `H(Γ)` associated with a simple graph (§3.2.6, p. 53):
vertices are the vertices of `Γ` and hyperedges are its minimal odd cycles. -/
noncomputable def oddCycleHypergraph (Γ : SimpleGraph V) :
    MultiHypergraph V {s : Finset V // IsMinimalOddCycleSet Γ s} :=
  { verts := Finset.univ
    edge := fun s => s.val
    edge_subset_verts := fun _ => Finset.subset_univ _ }


omit [Fintype V] in
/-- An odd closed walk contains an odd cycle: strong induction on the
length, splitting at a repeated vertex of the tail into two shorter closed
walks, one of which is odd. -/
theorem exists_isCycle_odd_of_odd_length {Γ : SimpleGraph V} :
    ∀ (n : ℕ) (v : V) (p : Γ.Walk v v), p.length = n → Odd p.length →
      ∃ u, ∃ q : Γ.Walk u u, q.IsCycle ∧ Odd q.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v p hlen hodd
    subst hlen
    by_cases hcyc : p.IsCycle
    · exact ⟨v, p, hcyc, hodd⟩
    · have hlen3 : 3 ≤ p.length := by
        rcases Nat.lt_trichotomy p.length 3 with h | h | h
        · exfalso
          obtain ⟨k, hk⟩ := hodd
          have h1 : p.length = 1 := by omega
          cases p with
          | nil => simp at h1
          | cons hadj q =>
            cases q with
            | nil => exact Γ.loopless.irrefl _ hadj
            | cons _ q =>
              simp only [SimpleGraph.Walk.length_cons] at h1
              omega
        · omega
        · omega
      have htail : ¬ (p.drop 1).IsPath := by
        intro ht
        exact hcyc (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
          ⟨ht, hlen3⟩)
      have hnotinj : ¬ Set.InjOn (p.drop 1).getVert {i | i ≤ (p.drop 1).length} :=
        fun h => htail ((SimpleGraph.Walk.IsPath.getVert_injOn_iff _).mp h)
      obtain ⟨i, hi, j, hj, hij_eq, hij_ne⟩ :
          ∃ i ≤ (p.drop 1).length, ∃ j ≤ (p.drop 1).length,
            (p.drop 1).getVert i = (p.drop 1).getVert j ∧ i ≠ j := by
        by_contra hcon
        push Not at hcon
        apply hnotinj
        intro a ha b hb heq
        exact hcon a ha b hb heq
      rw [SimpleGraph.Walk.drop_length] at hi hj
      rw [SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.drop_getVert] at hij_eq
      have key : ∀ {a b : ℕ}, 1 ≤ a → a < b → b ≤ p.length →
          p.getVert a = p.getVert b →
          ∃ u, ∃ q : Γ.Walk u u, q.IsCycle ∧ Odd q.length := by
        intro a b ha1 hab hb hrep
        set S1 := ((p.drop a).take (b - a)).copy hrep (by
          rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' (le_of_lt hab)]) with hS1def
        set S2 := (p.take a).append ((p.drop b).copy hrep.symm rfl) with hS2def
        have hS1len : S1.length = b - a := by
          rw [hS1def, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
            SimpleGraph.Walk.drop_length]
          exact min_eq_left (by omega)
        have hS2len : S2.length = a + (p.length - b) := by
          rw [hS2def, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
            SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length,
            min_eq_left (by omega : a ≤ p.length)]
        have hsum : S1.length + S2.length = p.length := by
          rw [hS1len, hS2len]
          omega
        have hlt1 : S1.length < p.length := by
          rw [hS1len]
          omega
        have hlt2 : S2.length < p.length := by
          rw [hS2len]
          omega
        have hoddsum : Odd (S1.length + S2.length) := hsum.symm ▸ hodd
        rcases Nat.even_or_odd S1.length with h1 | h1
        · have hnotodd : ¬ Odd S1.length := Nat.not_odd_iff_even.mpr h1
          have hnoteven : ¬ Even S2.length := by
            intro hev
            exact hnotodd ((Nat.odd_add.mp hoddsum).mpr hev)
          exact ih _ hlt2 _ _ rfl (Nat.not_even_iff_odd.mp hnoteven)
        · exact ih _ hlt1 _ _ rfl h1
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact key (by omega) (by omega) (by omega) hij_eq
      · exact absurd heq hij_ne
      · exact key (by omega) (by omega) (by omega) hij_eq.symm

omit [Fintype V] in
/-- A graph with no odd cycle is bipartite (2-colorable): colour by parity
of a chosen walk length from a representative of each connected component;
an odd closed walk would contain an odd cycle. -/
theorem colorable_two_of_forall_isCycle_not_odd {Γ : SimpleGraph V}
    (h : ∀ v (p : Γ.Walk v v), p.IsCycle → ¬ Odd p.length) : Γ.Colorable 2 := by
  classical
  have heven : ∀ {u : V} (p : Γ.Walk u u), Even p.length := by
    intro u pw
    by_contra hne
    obtain ⟨w, q, hq, hqodd⟩ := exists_isCycle_odd_of_odd_length pw.length u pw rfl
      (Nat.not_even_iff_odd.mp hne)
    exact h w q hq hqodd
  set rep : V → V := fun v => (Γ.connectedComponentMk v).out with hrepdef
  have hrep : ∀ v, Γ.Reachable (rep v) v := by
    intro v
    apply SimpleGraph.ConnectedComponent.exact
    exact Quot.out_eq _
  have hwalk : ∀ v, ∃ p : Γ.Walk (rep v) v, True :=
    fun v => ⟨Classical.choice (hrep v), trivial⟩
  choose walkOf _ using hwalk
  refine ⟨⟨fun v => ⟨if Even (walkOf v).length then 0 else 1, by split_ifs <;> omega⟩, ?_⟩⟩
  intro u v hadj hEq
  have hmk : Γ.connectedComponentMk u = Γ.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
  have hrepeq : rep u = rep v := congrArg Quot.out hmk
  have hpar : Even (walkOf u).length ↔ Even (walkOf v).length := by
    by_cases hu : Even (walkOf u).length <;> by_cases hv : Even (walkOf v).length
    · exact ⟨fun _ => hv, fun _ => hu⟩
    · exfalso
      have hv0 := congrArg Fin.val hEq
      simp [hu, hv] at hv0
    · exfalso
      have hv0 := congrArg Fin.val hEq
      simp [hu, hv] at hv0
    · exact ⟨fun hh => (hu hh).elim, fun hh => (hv hh).elim⟩
  set W := (walkOf u).append
    ((SimpleGraph.Walk.cons hadj (walkOf v).reverse).copy rfl hrepeq.symm) with hWdef
  have hWlen : W.length = (walkOf u).length + ((walkOf v).length + 1) := by
    rw [hWdef, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
      SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
  have hWeven := heven W
  obtain ⟨c, hc⟩ := hWeven
  rw [hWlen] at hc
  rcases Nat.even_or_odd (walkOf u).length with hu | hu <;>
    rcases Nat.even_or_odd (walkOf v).length with hv | hv
  · obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    omega
  · obtain ⟨b, hb⟩ := hpar.mp hu
    obtain ⟨d, hd⟩ := hv
    omega
  · obtain ⟨a, ha⟩ := hpar.mpr hv
    obtain ⟨d, hd⟩ := hu
    omega
  · obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    omega

omit [Fintype V] [DecidableEq V] in
/-- Parity flips along a walk for a proper 4-coloring whose colors on the
walk all lie in one pair `{2t, 2t+1}`. -/
theorem eq_mod_two_add_length_of_walk_forall_div_two_eq {Γ : SimpleGraph V}
    (col : Γ.Coloring (Fin 4)) {u v : V} (p : Γ.Walk u v) (t : ℕ)
    (h : ∀ w ∈ p.support, (col w).val / 2 = t) :
    (col v).val % 2 = ((col u).val + p.length) % 2 := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    rename_i a b c
    have htail := ih (fun w hw => h w (by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ hw))
    have hhead := h _ (by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_self)
    have hnext := h _ (by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p))
    have hne := col.valid hadj
    have hvne : (col a).val ≠ (col b).val :=
      fun hh => hne (Fin.ext hh)
    have hmodne : (col a).val % 2 ≠ (col b).val % 2 := by
      have h1 := (col a).isLt
      have h2 := (col b).isLt
      omega
    rw [SimpleGraph.Walk.length_cons, htail]
    omega

/-- Theorem 3.7 (§3.2.6, p. 53): a graph `Γ` is 4-colorable iff the
hypergraph `H(Γ)` of its minimal odd cycles is bicolorable. -/
@[bretto "B3.7-thm" (page := 53) (status := proved) (fidelity := faithful) (note := "uses IsMinimalOddCycleSet convention (GAPS 17)")]
theorem colorable_four_iff_isBicolorable_oddCycleHypergraph (Γ : SimpleGraph V) :
    Γ.Colorable 4 ↔ (oddCycleHypergraph Γ).IsBicolorable := by
  classical
  have hfin2 : ∀ w : Fin 2, w = 0 ∨ w = 1 := by
    intro w
    obtain ⟨n, hn⟩ := w
    interval_cases n
    · exact Or.inl (Fin.ext rfl)
    · exact Or.inr (Fin.ext rfl)
  constructor
  · rintro ⟨col4⟩
    refine ⟨fun v => ⟨(col4 v).val / 2, by
      have := (col4 v).isLt
      omega⟩, ?_⟩
    intro s hs
    by_contra hcon
    push Not at hcon
    obtain ⟨v, p, hpcyc, hodd, hpsupp⟩ := s.property.1
    have hdiv : ∀ w ∈ p.support, (col4 w).val / 2 = (col4 v).val / 2 := by
      intro w hw
      have hw2 : w ∈ s.val := by
        rw [← hpsupp]
        exact List.mem_toFinset.mpr hw
      have hv2 : v ∈ s.val := by
        rw [← hpsupp]
        exact List.mem_toFinset.mpr p.start_mem_support
      exact congrArg Fin.val (hcon w hw2 v hv2)
    have hpar := eq_mod_two_add_length_of_walk_forall_div_two_eq col4 p
      ((col4 v).val / 2) hdiv
    obtain ⟨k, hk⟩ := hodd
    omega
  · rintro ⟨c2, hc2⟩
    have hcolorable_induce : ∀ a : Fin 2, (Γ.induce {v | c2 v = a}).Colorable 2 := by
      intro a
      apply colorable_two_of_forall_isCycle_not_odd
      intro v p hpcyc hodd
      set q := p.map (⟨Subtype.val, fun hadj => hadj⟩ :
        (Γ.induce {v | c2 v = a}) →g Γ) with hqdef
      have hqcyc : q.IsCycle := hpcyc.map Subtype.val_injective
      have hqodd : Odd q.length := by
        rw [hqdef, SimpleGraph.Walk.length_map]
        exact hodd
      have hqsupp : ∀ w ∈ q.support, c2 w = a := by
        intro w hw
        rw [hqdef, SimpleGraph.Walk.support_map] at hw
        obtain ⟨w', -, rfl⟩ := List.mem_map.mp hw
        exact w'.property
      set s := q.support.toFinset with hsdef
      have hsodd : IsOddCycleSet Γ s := ⟨v.val, q, hqcyc, hqodd, rfl⟩
      obtain ⟨t, htmem, htmin⟩ := Finset.exists_min_image
        ((Finset.powerset s).filter (IsOddCycleSet Γ)) Finset.card
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hsodd⟩⟩
      obtain ⟨htsub, htodd⟩ := Finset.mem_filter.mp htmem
      have htsub' : t ⊆ s := Finset.mem_powerset.mp htsub
      have htmin' : IsMinimalOddCycleSet Γ t := ⟨htodd, fun t' ht'sub ht'ne ht'odd =>
        ht'ne (Finset.eq_of_subset_of_card_le ht'sub (htmin t' (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (ht'sub.trans htsub'), ht'odd⟩)))⟩
      have hcard1 : 1 < t.card := by
        obtain ⟨x, qx, hqx, -, hqs⟩ := htodd
        have hmem1 : x ∈ t := by
          rw [← hqs]
          exact List.mem_toFinset.mpr qx.start_mem_support
        have hmem2 : qx.getVert 1 ∈ t := by
          rw [← hqs]
          exact List.mem_toFinset.mpr (qx.getVert_mem_support 1)
        have hne : qx.getVert 0 ≠ qx.getVert 1 := by
          intro heq
          have h01 := hqx.getVert_injOn' (show (0 : ℕ) ≤ qx.length - 1 by
            have := hqx.three_le_length
            omega) (show (1 : ℕ) ≤ qx.length - 1 by
            have := hqx.three_le_length
            omega) heq
          omega
        exact Finset.one_lt_card.mpr ⟨x, hmem1, qx.getVert 1, hmem2, fun hh => hne (by
          rw [SimpleGraph.Walk.getVert_zero]
          exact hh)⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := hc2 ⟨t, htmin'⟩ hcard1
      have hcx : c2 x = a := hqsupp x (List.mem_toFinset.mp (htsub' hx))
      have hcy : c2 y = a := hqsupp y (List.mem_toFinset.mp (htsub' hy))
      exact hxy (hcx.trans hcy.symm)
    obtain ⟨colA⟩ := hcolorable_induce 0
    obtain ⟨colB⟩ := hcolorable_induce 1
    refine ⟨⟨fun v => if h : c2 v = 0 then Fin.castAdd 2 (colA ⟨v, h⟩)
      else Fin.natAdd 2 (colB ⟨v, (hfin2 (c2 v)).resolve_left h⟩), ?_⟩⟩
    intro u v hadj hEq
    have hvaleq := congrArg Fin.val hEq
    by_cases hu0 : c2 u = 0 <;> by_cases hv0 : c2 v = 0
    · simp [hu0, hv0] at hvaleq
      exact colA.valid (show (Γ.induce {v | c2 v = 0}).Adj ⟨u, hu0⟩ ⟨v, hv0⟩ from hadj)
        (Fin.ext hvaleq)
    · simp [hu0, hv0] at hvaleq
      have := (colA ⟨u, hu0⟩).isLt
      omega
    · simp [hu0, hv0] at hvaleq
      have := (colA ⟨v, hv0⟩).isLt
      omega
    · have hu1 : c2 u = 1 := (hfin2 (c2 u)).resolve_left hu0
      have hv1 : c2 v = 1 := (hfin2 (c2 v)).resolve_left hv0
      simp [hu0, hv0] at hvaleq
      have hcol : (colB ⟨u, hu1⟩).val = (colB ⟨v, hv1⟩).val := by omega
      exact colB.valid (show (Γ.induce {v | c2 v = 1}).Adj ⟨u, hu1⟩ ⟨v, hv1⟩ from hadj)
        (Fin.ext hcol)
end OddCycleHypergraph

section BrooksAux

/-- If fewer than `k` colours are forbidden, some colour of `Fin k` is available. -/
private lemma exists_color_notMem_image {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (_hk : 0 < k) {c : V → Fin k} (S : Finset V)
    (hcard : (S.image c).card < k) : ∃ t : Fin k, t ∉ S.image c := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset (Fin k)) ⊆ S.image c := fun t _ => hcon t
  have hle := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Greedy colouring criterion: if every nonempty set of vertices contains a
vertex with at most `k - 1` neighbours inside it, the graph is `k`-colourable. -/
private lemma exists_coloring_of_lowDegree_vertex
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 0 < k)
    (h : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S,
      (S.filter fun w => G.Adj v w).card ≤ k - 1) :
    G.Colorable k := by
  classical
  have key : ∀ n, ∀ S : Finset V, S.card = n →
      ∃ c : V → Fin k, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hS
      by_cases hne : S.Nonempty
      · obtain ⟨v, hvS, hvdeg⟩ := h S hne
        obtain ⟨c, hc⟩ := ih (S.erase v).card
          (hS ▸ Finset.card_erase_lt_of_mem hvS) (S.erase v) rfl
        let F : Finset (Fin k) :=
          ((S.erase v).filter fun w => G.Adj v w).image c
        have hFcard : F.card < k := by
          have h1 : F.card ≤ ((S.erase v).filter fun w => G.Adj v w).card :=
            Finset.card_image_le
          have h2 : ((S.erase v).filter fun w => G.Adj v w).card ≤
              (S.filter fun w => G.Adj v w).card := by
            apply Finset.card_le_card
            intro w hw
            obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hw1).2, hw2⟩
          omega
        obtain ⟨t, ht⟩ := exists_color_notMem_image hk _ hFcard
        refine ⟨Function.update c v t, ?_⟩
        intro x hxS y hyS hadj
        have hxnevy : x ≠ y := G.ne_of_adj hadj
        by_cases hxv : x = v
        · have hxyv : y ≠ v := by
            intro hyv
            exact hxnevy (hxv.trans hyv.symm)
          have hyerase : y ∈ S.erase v := Finset.mem_erase.mpr ⟨hxyv, hyS⟩
          have hcy : c y ≠ t := by
            intro hcy
            apply ht
            refine Finset.mem_image.mpr ⟨y, ?_, hcy⟩
            refine Finset.mem_filter.mpr ⟨hyerase, ?_⟩
            rw [hxv] at hadj
            exact hadj
          have hupd_x : Function.update c v t x = t := by
            rw [hxv, Function.update_self]
          have hupd_y : Function.update c v t y = c y :=
            Function.update_of_ne hxyv t c
          rw [hupd_x, hupd_y]
          exact fun h => hcy h.symm
        · by_cases hyv : y = v
          · have hxerase : x ∈ S.erase v := Finset.mem_erase.mpr ⟨hxv, hxS⟩
            have hcx : c x ≠ t := by
              intro hcx
              apply ht
              refine Finset.mem_image.mpr ⟨x, ?_, hcx⟩
              refine Finset.mem_filter.mpr ⟨hxerase, ?_⟩
              rw [hyv] at hadj
              exact hadj.symm
            have hupd_x : Function.update c v t x = c x :=
              Function.update_of_ne hxv t c
            have hupd_y : Function.update c v t y = t := by
              rw [hyv, Function.update_self]
            rw [hupd_x, hupd_y]
            exact hcx
          · have hxerase : x ∈ S.erase v := Finset.mem_erase.mpr ⟨hxv, hxS⟩
            have hyerase : y ∈ S.erase v := Finset.mem_erase.mpr ⟨hyv, hyS⟩
            rw [Function.update_of_ne hxv t c, Function.update_of_ne hyv t c]
            exact hc x hxerase y hyerase hadj
      · exact ⟨fun _ => ⟨0, hk⟩, fun x hx => absurd ⟨x, hx⟩ hne⟩
  obtain ⟨c, hc⟩ := key Finset.univ.card Finset.univ rfl
  exact ⟨SimpleGraph.Coloring.mk c (fun {x y} hadj =>
    hc x (Finset.mem_univ x) y (Finset.mem_univ y) hadj)⟩

/-- A connected graph with maximum degree at most `k`, possessing a vertex of
degree strictly less than `k`, is `k`-colourable (greedy colouring from that
root). -/
private lemma exists_coloring_of_connected_low_degree
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {k : ℕ} {r0 : V} (hr0 : G.degree r0 < k)
    (hdeg : ∀ x, G.degree x ≤ k) : G.Colorable k := by
  classical
  have hk : 0 < k := by
    have := Nat.zero_le (G.degree r0)
    omega
  refine exists_coloring_of_lowDegree_vertex hk ?_
  intro S hS
  obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S (fun x => G.dist r0 x) hS
  by_cases hvr : v = r0
  · refine ⟨v, hvS, ?_⟩
    rw [hvr]
    have hsub : (S.filter fun w => G.Adj r0 w) ⊆ G.neighborFinset r0 := by
      intro w hw
      exact (G.mem_neighborFinset r0 w).mpr (Finset.mem_filter.mp hw).2
    have hle := Finset.card_le_card hsub
    have hdegv : G.degree r0 = (G.neighborFinset r0).card := rfl
    omega
  · let u := v
    have hrv : r0 ≠ v := fun h => hvr h.symm
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r0 v
    have hpos : 0 < G.dist r0 v := hconn.pos_dist_of_ne hrv
    have hpnotnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hrv
    let z := p.penultimate
    have hadj : G.Adj z v := p.adj_penultimate hpnotnil
    have hlt : G.dist r0 z < G.dist r0 v := by
      calc G.dist r0 z ≤ p.dropLast.length := G.dist_le p.dropLast
        _ = p.length - 1 := SimpleGraph.Walk.length_dropLast p
        _ = G.dist r0 v - 1 := by rw [hp]
        _ < G.dist r0 v := Nat.sub_lt hpos Nat.zero_lt_one
    have hzS : z ∉ S := by
      intro hz
      have := hvmin z hz
      omega
    refine ⟨v, hvS, ?_⟩
    have hsub : (S.filter fun w => G.Adj v w) ⊆
        (G.neighborFinset v).erase z := by
      intro w hw
      obtain ⟨hwS, hwadj⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_erase.mpr ⟨?_, (G.mem_neighborFinset v w).mpr hwadj⟩
      intro hwz
      apply hzS
      rw [← hwz]
      exact hwS
    have hcard := Finset.card_le_card hsub
    have hzmem : z ∈ G.neighborFinset v := (G.mem_neighborFinset v z).mpr hadj.symm
    rw [Finset.card_erase_of_mem hzmem] at hcard
    have hdegv : G.degree v = (G.neighborFinset v).card := rfl
    have := hdeg v
    omega

/-- Walk from `x` to `y` staying inside `s`. -/
private def ReachIn {V : Type*} (G : SimpleGraph V) (s : Set V) (x y : V) : Prop :=
  ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ s

private lemma ReachIn.refl {V : Type*} {G : SimpleGraph V} {s : Set V} {x : V}
    (hx : x ∈ s) : ReachIn G s x x :=
  ⟨SimpleGraph.Walk.nil, by
    intro z hz
    rw [SimpleGraph.Walk.mem_support_nil_iff] at hz
    subst hz
    exact hx⟩

private lemma ReachIn.symm {V : Type*} {G : SimpleGraph V} {s : Set V} {x y : V}
    (h : ReachIn G s x y) : ReachIn G s y x := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.reverse, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.support_reverse] at hz
  exact hp z (List.mem_reverse.mp hz)

private lemma ReachIn.trans {V : Type*} {G : SimpleGraph V} {s : Set V} {x y z : V}
    (h1 : ReachIn G s x y) (h2 : ReachIn G s y z) : ReachIn G s x z := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  refine ⟨p.append q, ?_⟩
  intro t ht
  rw [SimpleGraph.Walk.support_append, List.mem_append] at ht
  rcases ht with ht | ht
  · exact hp t ht
  · exact hq t (List.mem_of_mem_tail ht)

private lemma reachable_induce_iff_reachIn {V : Type*} {G : SimpleGraph V} {s : Set V}
    {x y : V} (hx : x ∈ s) (hy : y ∈ s) :
    (G.induce s).Reachable ⟨x, hx⟩ ⟨y, hy⟩ ↔ ReachIn G s x y := by
  classical
  constructor
  · rintro ⟨p⟩
    let f : (G.induce s) →g G :=
      { toFun := fun z => z.val, map_rel' := fun {_ _} h => h }
    refine ⟨p.map f, ?_⟩
    intro z hz
    rw [SimpleGraph.Walk.support_map] at hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    exact w.property
  · rintro ⟨p, hp⟩
    refine ⟨(p.induce s hp).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩

private lemma connected_induce_of_reachIn {V : Type*} {G : SimpleGraph V} {s : Set V}
    (hne : s.Nonempty) (h : ∀ x ∈ s, ∀ y ∈ s, ReachIn G s x y) :
    (G.induce s).Connected := by
  rw [SimpleGraph.connected_iff]
  constructor
  · intro x y
    exact (reachable_induce_iff_reachIn x.property y.property).mpr
      (h x.val x.property y.val y.property)
  · obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hx⟩⟩

/-- In a graph where deleting `x` leaves a connected graph, every vertex of
`{x, v}ᶜ` has a neighbour of `v` in its connected component of `{x, v}ᶜ`. -/
private lemma exists_neighbor_of_reach_class
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x v y : V} (hxv : x ≠ v) (hyx : y ≠ x) (hyv : y ≠ v)
    (hxconn : (G.induce ({x}ᶜ : Set V)).Connected) :
    ∃ u : V, G.Adj v u ∧ u ≠ x ∧ u ≠ v ∧
      ReachIn G ({x,v}ᶜ : Set V) y u := by
  classical
  have hvx : v ∈ ({x}ᶜ : Set V) := by simpa using hxv.symm
  have hyx' : y ∈ ({x}ᶜ : Set V) := by simpa using hyx
  obtain ⟨p, hp⟩ := hxconn.exists_isPath ⟨v, hvx⟩ ⟨y, hyx'⟩
  have hne : (⟨v, hvx⟩ : ({x}ᶜ : Set V)) ≠ ⟨y, hyx'⟩ := by
    intro h
    exact hyv (congrArg Subtype.val h).symm
  obtain ⟨w, h, q, hp_eq⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne p
  rw [hp_eq] at hp
  have hq_no_head : (⟨v, hvx⟩ : ({x}ᶜ : Set V)) ∉ q.support := by
    have hnodup := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons] at hnodup
    exact (List.nodup_cons.mp hnodup).1
  let f : (G.induce ({x}ᶜ : Set V)) →g G :=
    { toFun := fun z => z.val, map_rel' := fun {_ _} h' => h' }
  refine ⟨w.val, h, w.property, ?_, ?_⟩
  · intro huv
    have hne_w : (⟨v, hvx⟩ : ({x}ᶜ : Set V)) ≠ w :=
      (G.induce ({x}ᶜ : Set V)).ne_of_adj h
    exact hne_w (Subtype.ext huv.symm)
  · refine ReachIn.symm ⟨q.map f, ?_⟩
    intro z hz
    rw [SimpleGraph.Walk.support_map] at hz
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hz
    have hw'x : w'.val ≠ x := by
      have hmem := w'.property
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hmem
      exact hmem
    have hw'v : w'.val ≠ v := by
      intro hval
      have heq : w' = ⟨v, hvx⟩ := Subtype.ext hval
      rw [heq] at hw'
      exact hq_no_head hw'
    change w'.val ∈ ({x, v}ᶜ : Set V)
    have hmem : w'.val ∈ ({x,v}ᶜ : Set V) ↔ w'.val ≠ x ∧ w'.val ≠ v := by
      simp [Set.mem_compl_iff]
    exact hmem.mpr ⟨hw'x, hw'v⟩

/-- Given a walk avoiding `u` from `y ∈ {x, v}` to `z ∉ A`, where `A` is a
closed subset of `{x, v}ᶜ`, there is a suffix starting in `{x, v}` that avoids
both `u` and `A`. -/
private lemma exists_suffix_outside_class
    {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A S : Set V} {u x v y z : V}
    (_hAS : A ⊆ S)
    (hS : S = ({x, v}ᶜ : Set V))
    (hAclosed : ∀ a ∈ A, ∀ b, G.Adj a b → b ∈ S → b ∈ A)
    (hy : y ∈ ({x, v} : Set V))
    (hz : z ∉ A)
    (r : G.Walk y z)
    (hr_u : ∀ t ∈ r.support, t ≠ u) :
    ∃ a ∈ ({x, v} : Set V), ∃ r' : G.Walk a z,
      ∀ t ∈ r'.support, t ≠ u ∧ t ∉ A := by
  classical
  let I : Finset ℕ := (Finset.range (r.length + 1)).filter fun i => r.getVert i ∈ A
  by_cases hI : I.Nonempty
  · let i := I.max' hI
    have hi_mem : i ∈ I := Finset.max'_mem I hI
    have hi_range : i ≤ r.length := by
      have h1 := (Finset.mem_filter.mp hi_mem).1
      rw [Finset.mem_range] at h1
      omega
    have hi_A : r.getVert i ∈ A := (Finset.mem_filter.mp hi_mem).2
    have hi_lt : i < r.length := by
      rcases lt_or_eq_of_le hi_range with h | h
      · exact h
      · exfalso
        have hz' : r.getVert i = z := by
          rw [h]
          exact SimpleGraph.Walk.getVert_length r
        rw [hz'] at hi_A
        exact hz hi_A
    let a := r.getVert (i + 1)
    have ha_adj : G.Adj (r.getVert i) a := r.adj_getVert_succ hi_lt
    have ha_le : i + 1 ≤ r.length := Nat.succ_le_of_lt hi_lt
    have haA : a ∉ A := by
      intro ha
      have hmemI : i + 1 ∈ I := by
        refine Finset.mem_filter.mpr ⟨?_, ha⟩
        rw [Finset.mem_range]
        omega
      have hle := Finset.le_max' I (i + 1) hmemI
      omega
    have ha_mem_support : a ∈ r.support :=
      SimpleGraph.Walk.getVert_mem_support r (i + 1)
    have ha_u : a ≠ u := hr_u a ha_mem_support
    have ha_notS : a ∉ S := by
      intro haS
      exact haA (hAclosed (r.getVert i) hi_A a ha_adj haS)
    have ha_xy : a ∈ ({x, v} : Set V) := by
      have ha_notS' : a ∉ ({x, v}ᶜ : Set V) := by rwa [← hS]
      by_contra haxy
      exact ha_notS' (by simpa [Set.mem_compl_iff] using haxy)
    refine ⟨a, ha_xy, r.drop (i + 1), ?_⟩
    intro t ht
    obtain ⟨n, hn, hnm⟩ :=
      (SimpleGraph.Walk.mem_support_iff_exists_getVert).mp ht
    rw [SimpleGraph.Walk.drop_getVert] at hn
    have hk_le : i + 1 + n ≤ r.length := by
      have hlen := SimpleGraph.Walk.drop_length r (i + 1)
      rw [hlen] at hnm
      omega
    constructor
    · apply hr_u t
      rw [← hn]
      exact SimpleGraph.Walk.getVert_mem_support r (i + 1 + n)
    · intro htA
      have hmemI : i + 1 + n ∈ I := by
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [Finset.mem_range]
          omega
        · rw [hn]
          exact htA
      have hle := Finset.le_max' I (i + 1 + n) hmemI
      omega
  · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    refine ⟨y, hy, r, ?_⟩
    intro t ht
    constructor
    · exact hr_u t ht
    · intro htA
      obtain ⟨n, hn, hnm⟩ :=
        (SimpleGraph.Walk.mem_support_iff_exists_getVert).mp ht
      have hmemI : n ∈ I := by
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [Finset.mem_range]
          omega
        · rw [hn]
          exact htA
      rw [hI0] at hmemI
      simp at hmemI

/-- A connected non-complete graph contains an induced path on three vertices. -/
private lemma exists_induced_path_three
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hnotcomplete : ∃ x y, x ≠ y ∧ ¬ G.Adj x y) :
    ∃ a b c, G.Adj b a ∧ G.Adj b c ∧ a ≠ c ∧ ¬ G.Adj a c := by
  obtain ⟨x, y, hxy, hnadj⟩ := hnotcomplete
  have hlt : 1 < G.dist x y := hconn.one_lt_dist_of_ne_of_not_adj hxy hnadj
  obtain ⟨p, hp⟩ := hconn.exists_path_of_dist x y
  obtain ⟨u, m, w, hum, hmw, huw, hune⟩ :=
    p.exists_adj_adj_not_adj_ne hp.2 hlt
  exact ⟨u, m, w, hum.symm, hmw, hune, huw⟩

/-- Ordered greedy extension lemma with precoloured vertices `D` and a final
uncoloured vertex `v`. Each vertex `x ∈ R` must have a neighbour outside `D`
which is either `v` or lies in `R` with strictly smaller `r`-value. -/
private lemma exists_coloring_ordered_prefix
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 0 < k) (hdeg : ∀ x, G.degree x ≤ k)
    (D R : Finset V) (c0 : V → Fin k) (v : V) (r : V → ℕ)
    (hDproper : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → c0 x ≠ c0 y)
    (hDR : ∀ x ∈ R, x ∉ D)
    (_hvD : v ∉ D) (hvR : v ∉ R)
    (hstep : ∀ x ∈ R, ∃ y, G.Adj x y ∧ y ∉ D ∧
      (y = v ∨ (y ∈ R ∧ r y < r x))) :
    ∃ c : V → Fin k, (∀ x ∈ D, c x = c0 x) ∧
      ∀ x ∈ D ∪ R, ∀ y ∈ D ∪ R, G.Adj x y → c x ≠ c y := by
  classical
  have P : ∀ S : Finset V, S ⊆ R →
      ∃ c : V → Fin k, (∀ x ∈ D, c x = c0 x) ∧
        ∀ x ∈ D ∪ S, ∀ y ∈ D ∪ S, G.Adj x y → c x ≠ c y := by
    intro S
    induction S using Finset.induction_on_max_value (f := fun x => (-(r x : ℤ))) with
    | empty =>
        intro _
        exact ⟨c0, fun _ _ => rfl, by simpa using hDproper⟩
    | insert a S haS hfa ih =>
        intro hSR
        have hSsub : S ⊆ R := fun x hx => hSR (Finset.mem_insert_of_mem hx)
        have haR : a ∈ R := hSR (Finset.mem_insert_self a S)
        obtain ⟨c, hcD, hcprop⟩ := ih hSsub
        obtain ⟨y, hadj, hyD, hycase⟩ := hstep a haR
        have hyNot : y ∉ D ∪ S := by
          intro hy
          rcases Finset.mem_union.mp hy with hyD' | hyS
          · exact hyD hyD'
          · rcases hycase with hyv | ⟨hyR, hylt⟩
            · rw [hyv] at hyS
              exact hvR (hSsub hyS)
            · have hle : -(r y : ℤ) ≤ -(r a : ℤ) := hfa y hyS
              have hle' : (r a : ℤ) ≤ (r y : ℤ) := by omega
              have hleNat : r a ≤ r y := by exact_mod_cast hle'
              omega
        let F : Finset (Fin k) :=
          ((D ∪ S).filter fun z => G.Adj a z).image c
        have hFcard : F.card < k := by
          have h1 : F.card ≤ ((D ∪ S).filter fun z => G.Adj a z).card :=
            Finset.card_image_le
          have h2 : ((D ∪ S).filter fun z => G.Adj a z).card ≤
              (G.neighborFinset a).card - 1 := by
            have hsub : ((D ∪ S).filter fun z => G.Adj a z) ⊆
                (G.neighborFinset a).erase y := by
              intro z hz
              obtain ⟨hzDS, hzadj⟩ := Finset.mem_filter.mp hz
              refine Finset.mem_erase.mpr ⟨?_, (G.mem_neighborFinset a z).mpr hzadj⟩
              intro hzy
              apply hyNot
              rw [← hzy]
              exact hzDS
            have hcardle := Finset.card_le_card hsub
            have hymem : y ∈ G.neighborFinset a := (G.mem_neighborFinset a y).mpr hadj
            rw [Finset.card_erase_of_mem hymem] at hcardle
            exact hcardle
          have hdeg_eq : G.degree a = (G.neighborFinset a).card := rfl
          have hda := hdeg a
          omega
        obtain ⟨t, ht⟩ := exists_color_notMem_image hk _ hFcard
        refine ⟨Function.update c a t, ?_, ?_⟩
        · intro x hxD
          have hxne : x ≠ a := by
            intro hxa
            exact hDR a haR (hxa ▸ hxD)
          rw [Function.update_of_ne hxne t c]
          exact hcD x hxD
        · intro x hx y hy hadjxy
          have hdecomp : ∀ z, z ∈ D ∪ insert a S ↔ z = a ∨ z ∈ D ∨ z ∈ S := by
            intro z
            simp only [Finset.mem_union, Finset.mem_insert]
            tauto
          rcases (hdecomp x).mp hx with hxa | hxDS
          · subst x
            rcases (hdecomp y).mp hy with hya | hyDS
            · subst y
              exact absurd hadjxy (G.loopless.irrefl _)
            · have hya : y ≠ a := hadjxy.ne.symm
              have hmemF : c y ∈ F := by
                refine Finset.mem_image.mpr ⟨y, ?_, rfl⟩
                refine Finset.mem_filter.mpr ⟨?_, hadjxy⟩
                rcases hyDS with hD | hS
                · exact Finset.mem_union.mpr (Or.inl hD)
                · exact Finset.mem_union.mpr (Or.inr hS)
              have htne : t ≠ c y := by
                intro hEq
                apply ht
                rw [hEq]
                exact hmemF
              have hupdy : Function.update c a t y = c y :=
                Function.update_of_ne hya t c
              rw [Function.update_self, hupdy]
              exact htne
          · rcases (hdecomp y).mp hy with hya | hyDS
            · subst y
              have hax : a ≠ x := hadjxy.ne.symm
              have hmemF : c x ∈ F := by
                refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
                refine Finset.mem_filter.mpr ⟨?_, hadjxy.symm⟩
                rcases hxDS with hD | hS
                · exact Finset.mem_union.mpr (Or.inl hD)
                · exact Finset.mem_union.mpr (Or.inr hS)
              have htne : c x ≠ t := by
                intro hEq
                apply ht
                rw [← hEq]
                exact hmemF
              have hupdx : Function.update c a t x = c x :=
                Function.update_of_ne (G.ne_of_adj hadjxy) t c
              rw [hupdx, Function.update_self]
              exact htne
            · have hxa : x ≠ a := by
                intro h; subst x
                rcases hxDS with hD | hS
                · exact hDR a haR hD
                · exact haS hS
              have hya : y ≠ a := by
                intro h; subst y
                rcases hyDS with hD | hS
                · exact hDR a haR hD
                · exact haS hS
              have hxDS' : x ∈ D ∪ S := by
                rcases hxDS with hD | hS
                · exact Finset.mem_union.mpr (Or.inl hD)
                · exact Finset.mem_union.mpr (Or.inr hS)
              have hyDS' : y ∈ D ∪ S := by
                rcases hyDS with hD | hS
                · exact Finset.mem_union.mpr (Or.inl hD)
                · exact Finset.mem_union.mpr (Or.inr hS)
              rw [Function.update_of_ne hxa t c, Function.update_of_ne hya t c]
              exact hcprop x hxDS' y hyDS' hadjxy
  exact P R Finset.Subset.rfl

end BrooksAux

section BrooksMain

/-- Greedy colouring from an induced path `a - b - c` whose endpoint deletion is
connected (the easy 3-connected / no-nonadjacent-cut-pair step of Brooks' theorem). -/
private lemma colorable_of_induced_path_three_connected
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 0 < k) (hdeg : ∀ x, G.degree x ≤ k)
    {a b c : V} (hac : a ≠ c) (hab : G.Adj b a) (hbc : G.Adj b c)
    (hnac : ¬ G.Adj a c)
    (hconn : (G.induce ({a, c}ᶜ : Set V)).Connected) :
    G.Colorable k := by
  classical
  have hba : b ≠ a := G.ne_of_adj hab
  have hbc' : b ≠ c := G.ne_of_adj hbc
  have hb_not : b ∈ ({a, c}ᶜ : Set V) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hba, hbc'⟩
  set G0 : SimpleGraph ↥({a, c}ᶜ : Set V) := G.induce ({a, c}ᶜ : Set V) with hG0
  set b0 : ↥({a, c}ᶜ : Set V) := ⟨b, hb_not⟩ with hb0
  set D : Finset V := {a, c} with hD
  set R : Finset V := Finset.univ \ (D ∪ {b}) with hR
  let r : V → ℕ := fun x =>
    if hx : x ∈ ({a, c}ᶜ : Set V) then G0.dist b0 ⟨x, hx⟩ else 0
  let c0 : V → Fin k := fun _ => ⟨0, hk⟩
  have hDproper : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → c0 x ≠ c0 y := by
    intro x hx y hy hadj
    have hxa : x = a ∨ x = c := by simpa [hD] using hx
    have hya : y = a ∨ y = c := by simpa [hD] using hy
    rcases hxa with hx1 | hx1 <;> rcases hya with hy1 | hy1
    · rw [hx1, hy1] at hadj
      exact (G.loopless.irrefl a hadj).elim
    · rw [hx1, hy1] at hadj
      exact (hnac hadj).elim
    · rw [hx1, hy1] at hadj
      exact (hnac hadj.symm).elim
    · rw [hx1, hy1] at hadj
      exact (G.loopless.irrefl c hadj).elim
  have hbD : b ∉ D := by
    simp [hD, hba, hbc']
  have hDR : ∀ x ∈ R, x ∉ D := by
    intro x hx hxd
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union.mpr (Or.inl hxd))
  have hbR : b ∉ R := by
    intro hb
    exact (Finset.mem_sdiff.mp hb).2
      (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self b)))
  have hDunion : D ∪ R = Finset.univ.erase b := by
    ext x
    constructor
    · intro hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
      intro hxb
      subst x
      rcases Finset.mem_union.mp hx with hD' | hR'
      · exact hbD hD'
      · exact (Finset.mem_sdiff.mp hR').2
          (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self b)))
    · intro hx
      have hxb := (Finset.mem_erase.mp hx).1
      by_cases hD' : x ∈ D
      · exact Finset.mem_union.mpr (Or.inl hD')
      · refine Finset.mem_union.mpr (Or.inr ?_)
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
        intro hmem
        rcases Finset.mem_union.mp hmem with h | h
        · exact hD' h
        · exact hxb (Finset.mem_singleton.mp h)
  have hmems : ∀ x, x ≠ b → x ∈ D ∪ R := by
    intro x hxb
    rw [hDunion]
    exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_univ x⟩
  have hstep : ∀ x ∈ R, ∃ y, G.Adj x y ∧ y ∉ D ∧
      (y = b ∨ (y ∈ R ∧ r y < r x)) := by
    intro x hxR
    have hxD : x ∉ D := hDR x hxR
    have hxb : x ≠ b := by
      intro hxb; subst x
      exact hbR hxR
    have hxmem : x ∈ ({a, c}ᶜ : Set V) := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      constructor
      · intro hxa; exact hxD (by simp [hD, hxa])
      · intro hxc; exact hxD (by simp [hD, hxc])
    set x0 : ↥({a, c}ᶜ : Set V) := ⟨x, hxmem⟩
    have hne : b0 ≠ x0 := by
      intro h
      exact hxb (congrArg Subtype.val h).symm
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist b0 x0
    have hpnotnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hne
    let z : V := (p.penultimate).val
    have hzmem : z ∈ ({a, c}ᶜ : Set V) := (p.penultimate).property
    have hzD : z ∉ D := by
      have h' : z ∈ ({a, c}ᶜ : Set V) := hzmem
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h'
      simp [hD, h'.1, h'.2]
    have hadj0 : G0.Adj p.penultimate x0 := p.adj_penultimate hpnotnil
    have hadjG : G.Adj z x := hadj0
    have hdist_lt : G0.dist b0 p.penultimate < G0.dist b0 x0 := by
      calc G0.dist b0 p.penultimate ≤ p.dropLast.length := G0.dist_le p.dropLast
        _ = p.length - 1 := SimpleGraph.Walk.length_dropLast p
        _ = G0.dist b0 x0 - 1 := by rw [hp]
        _ < G0.dist b0 x0 := by
          have hpos : 0 < G0.dist b0 x0 := hconn.pos_dist_of_ne hne
          omega
    have hzr : r z = G0.dist b0 p.penultimate := by
      simp only [r]
      rw [dite_eq_left hzmem]
    have hxr : r x = G0.dist b0 x0 := by
      simp only [r]
      rw [dite_eq_left hxmem]
    by_cases hzb : z = b
    · refine ⟨z, hadjG.symm, hzD, Or.inl hzb⟩
    · have hzR : z ∈ R := by
        have hzU : z ∈ D ∪ R := hmems z hzb
        exact (Finset.mem_union.mp hzU).resolve_left hzD
      refine ⟨z, hadjG.symm, hzD, Or.inr ⟨hzR, ?_⟩⟩
      rw [hzr, hxr]
      exact hdist_lt
  obtain ⟨col, hcD, hcprop⟩ :=
    exists_coloring_ordered_prefix hk hdeg D R c0 b r hDproper hDR hbD hbR hstep
  -- choose a colour for b avoiding the colours of its neighbours
  have ha_nb : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab
  have hc_nb : c ∈ G.neighborFinset b := (G.mem_neighborFinset b c).mpr hbc
  have hca0 : col a = c0 a := hcD a (by simp [hD])
  have hcc0 : col c = c0 c := hcD c (by simp [hD])
  have hEqImg : (G.neighborFinset b).image col =
      ((G.neighborFinset b).erase a).image col := by
    ext t
    constructor
    · intro ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      by_cases hxa : x = a
      · subst x
        refine Finset.mem_image.mpr ⟨c, ?_, ?_⟩
        · exact Finset.mem_erase.mpr ⟨fun h => hac h.symm, hc_nb⟩
        · rw [hca0, hcc0]
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxa, hx⟩, rfl⟩
    · intro ht
      obtain ⟨x, hx, hcx⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨x, (Finset.mem_erase.mp hx).2, hcx⟩
  have hFcard : ((G.neighborFinset b).image col).card < k := by
    have h1 : ((G.neighborFinset b).image col).card ≤
        ((G.neighborFinset b).erase a).card := by
      rw [hEqImg]
      exact Finset.card_image_le
    have h2 : ((G.neighborFinset b).erase a).card =
        (G.neighborFinset b).card - 1 := Finset.card_erase_of_mem ha_nb
    have h3 : (G.neighborFinset b).card = G.degree b :=
      G.card_neighborFinset_eq_degree b
    have h4 := hdeg b
    have hpos : 1 ≤ (G.neighborFinset b).card :=
      Finset.card_pos.mpr ⟨a, ha_nb⟩
    omega
  obtain ⟨t, ht⟩ := exists_color_notMem_image hk (G.neighborFinset b) hFcard
  refine ⟨SimpleGraph.Coloring.mk (Function.update col b t) ?_⟩
  intro x y hxy
  have hxney : x ≠ y := G.ne_of_adj hxy
  by_cases hxb : x = b
  · subst x
    have hyne : y ≠ b := hxney.symm
    have hy_nb : y ∈ G.neighborFinset b := (G.mem_neighborFinset b y).mpr hxy
    have hcyF : col y ∈ (G.neighborFinset b).image col :=
      Finset.mem_image.mpr ⟨y, hy_nb, rfl⟩
    have htne : t ≠ col y := fun h => ht (h ▸ hcyF)
    simp only [Function.update_self, Function.update_of_ne hyne]
    exact htne
  · by_cases hyb : y = b
    · subst y
      have hx_nb : x ∈ G.neighborFinset b := (G.mem_neighborFinset b x).mpr hxy.symm
      have hcxF : col x ∈ (G.neighborFinset b).image col :=
        Finset.mem_image.mpr ⟨x, hx_nb, rfl⟩
      have htne : t ≠ col x := fun h => ht (h ▸ hcxF)
      simp only [Function.update_of_ne hxb, Function.update_self]
      exact fun h => htne h.symm
    · have hx_notb : x ∈ D ∪ R := hmems x hxb
      have hy_notb : y ∈ D ∪ R := hmems y hyb
      simp only [Function.update_of_ne hxb, Function.update_of_ne hyb]
      exact hcprop x hx_notb y hy_notb hxy


/-- Induced subgraphs do not increase the degree of a vertex. -/
private lemma degree_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (s : Set V) [Fintype ↥s]
    [DecidableRel (G.induce s).Adj] (v : ↥s) :
    (G.induce s).degree v ≤ G.degree v.val := by
  classical
  have hmaps : ((G.induce s).neighborFinset v).image Subtype.val ⊆ G.neighborFinset v.val := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    have h1 : (G.induce s).Adj v z := ((G.induce s).mem_neighborFinset v z).mp hz
    have h2 : G.Adj v.val z.val := SimpleGraph.induce_adj.mp h1
    exact (G.mem_neighborFinset v.val z.val).mpr h2
  calc (G.induce s).degree v = ((G.induce s).neighborFinset v).card :=
        ((G.induce s).card_neighborFinset_eq_degree v).symm
    _ = (((G.induce s).neighborFinset v).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (G.neighborFinset v.val).card := Finset.card_le_card hmaps
    _ = G.degree v.val := G.card_neighborFinset_eq_degree v.val

/-- If an induced subgraph omits a neighbour of `v`, the degree of `v` drops strictly. -/
private lemma degree_induce_lt_of_neighbor_notMem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (s : Set V) [Fintype ↥s]
    [DecidableRel (G.induce s).Adj] (v : ↥s) {w : V}
    (hvw : G.Adj v.val w) (hw : w ∉ s) :
    (G.induce s).degree v < G.degree v.val := by
  classical
  have hsub : ((G.induce s).neighborFinset v).image Subtype.val ⊆
      (G.neighborFinset v.val).erase w := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hzw
      apply hw
      rw [← hzw]
      exact u.property
    · have h1 : (G.induce s).Adj v u := ((G.induce s).mem_neighborFinset v u).mp hu
      exact (G.mem_neighborFinset v.val u.val).mpr (SimpleGraph.induce_adj.mp h1)
  have hwmem : w ∈ G.neighborFinset v.val := (G.mem_neighborFinset v.val w).mpr hvw
  have hcard : ((G.induce s).neighborFinset v).card ≤ (G.neighborFinset v.val).card - 1 := by
    calc ((G.induce s).neighborFinset v).card
        = (((G.induce s).neighborFinset v).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ ((G.neighborFinset v.val).erase w).card := Finset.card_le_card hsub
      _ = (G.neighborFinset v.val).card - 1 := Finset.card_erase_of_mem hwmem
  have hdegeq : (G.neighborFinset v.val).card = G.degree v.val :=
    G.card_neighborFinset_eq_degree v.val
  have hdeg1 : (G.induce s).degree v = ((G.induce s).neighborFinset v).card :=
    ((G.induce s).card_neighborFinset_eq_degree v).symm
  have hpos : 0 < (G.neighborFinset v.val).card := Finset.card_pos.mpr ⟨w, hwmem⟩
  omega

/-- A proper subgraph obtained by deleting a vertex has strictly fewer vertices. -/
private lemma card_subtype_lt_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    {s : Set V} [Fintype ↥s] {w : V} (hw : w ∉ s) :
    Fintype.card ↥s < Fintype.card V := by
  classical
  refine Fintype.card_lt_of_injective_not_surjective (fun x : ↥s => x.val)
    Subtype.val_injective ?_
  intro hsurj
  obtain ⟨⟨x, hx⟩, hxw⟩ := hsurj w
  exact hw (hxw ▸ hx)

/-- In a connected graph, a component of `G - v` has a neighbour of `v`. -/
private lemma exists_adj_of_closed {V : Type*} {G : SimpleGraph V} {A : Set V} {x v : V}
    (hcl : ∀ a ∈ A, ∀ b, G.Adj a b → b ≠ v → b ∈ A)
    (hx : x ∈ A) (hv : v ∉ A) (hreach : G.Reachable x v) :
    ∃ a ∈ A, G.Adj v a := by
  classical
  obtain ⟨p⟩ := hreach
  have cross : ∀ n, ∀ {y z : V} (q : G.Walk y z), q.length ≤ n → y ∈ A → z ∉ A →
      ∃ a ∈ A, ∃ b, G.Adj a b ∧ b ∉ A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y z q hlen hy hz
      cases q with
      | nil => exact (hz hy).elim
      | cons hadj q' =>
          rename_i w
          by_cases hwA : w ∈ A
          · have hlen' : q'.length < n := by
              rw [SimpleGraph.Walk.length_cons] at hlen
              omega
            exact ih q'.length hlen' (y := w) (z := z) q' (le_refl _) hwA hz
          · exact ⟨y, hy, w, hadj, hwA⟩
  obtain ⟨a, ha, b, hab, hbA⟩ := cross p.length p (le_refl _) hx hv
  have hbv : b = v := by
    by_contra hbv
    exact hbA (hcl a ha b hab hbv)
  subst hbv
  exact ⟨a, ha, hab.symm⟩

/-- Walk from a vertex outside `A` to `v` can be chosen to stay outside `A`, when
`A` is closed under adjacency except through `v`. -/
private lemma exists_walk_avoiding_of_closed {V : Type*} {G : SimpleGraph V} {A : Set V} {v : V}
    (hcl : ∀ a ∈ A, ∀ b, G.Adj a b → b ≠ v → b ∈ A) (hv : v ∉ A) :
    ∀ {y : V}, y ∉ A → G.Reachable y v →
      ∃ q : G.Walk y v, ∀ z ∈ q.support, z ∉ A := by
  intro y hy hreach
  obtain ⟨p⟩ := hreach
  have key : ∀ n, ∀ {z : V} (q : G.Walk z v), q.length ≤ n → z ∉ A →
      ∃ q' : G.Walk z v, ∀ t ∈ q'.support, t ∉ A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z q hlen hz
      cases q with
      | nil =>
          refine ⟨SimpleGraph.Walk.nil, ?_⟩
          intro t ht
          rw [SimpleGraph.Walk.support_nil] at ht
          simp at ht
          subst ht
          exact hz
      | cons hadj q' =>
          rename_i w
          by_cases hzv : z = v
          · subst hzv
            refine ⟨SimpleGraph.Walk.nil, ?_⟩
            intro t ht
            rw [SimpleGraph.Walk.support_nil] at ht
            simp at ht
            subst ht
            exact hv
          · have hwA : w ∉ A := by
              intro hw
              have : z ∈ A := hcl w hw z hadj.symm hzv
              exact hz this
            have hlen' : q'.length < n := by
              rw [SimpleGraph.Walk.length_cons] at hlen
              omega
            obtain ⟨q'', hq''⟩ := ih q'.length hlen' (z := w) q' (le_refl _) hwA
            refine ⟨SimpleGraph.Walk.cons hadj q'', ?_⟩
            intro t ht
            rw [SimpleGraph.Walk.support_cons] at ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hz
            · exact hq'' t ht'
  exact key p.length p (le_refl _) hy

/-- The complement of a set closed except through `v` induces a connected graph. -/
private lemma induce_compl_connected_of_closed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Set V} {v : V}
    (hconn : G.Connected) (hcl : ∀ a ∈ A, ∀ b, G.Adj a b → b ≠ v → b ∈ A)
    (hv : v ∉ A) :
    (G.induce (Aᶜ : Set V)).Connected := by
  classical
  rw [SimpleGraph.connected_iff]
  constructor
  · intro x y
    have hx : x.val ∉ A := x.property
    have hy : y.val ∉ A := y.property
    obtain ⟨qx, hqx⟩ := exists_walk_avoiding_of_closed hcl hv hx (hconn.preconnected x.val v)
    obtain ⟨qy, hqy⟩ := exists_walk_avoiding_of_closed hcl hv hy (hconn.preconnected y.val v)
    have hvmem : v ∈ (Aᶜ : Set V) := hv
    let qxi : (G.induce (Aᶜ : Set V)).Walk x ⟨v, hvmem⟩ :=
      qx.induce (Aᶜ) (fun z hz => by simpa using hqx z hz)
    let qyi : (G.induce (Aᶜ : Set V)).Walk y ⟨v, hvmem⟩ :=
      qy.induce (Aᶜ) (fun z hz => by simpa using hqy z hz)
    exact (SimpleGraph.Walk.reachable qxi).trans (SimpleGraph.Walk.reachable qyi).symm
  · exact ⟨⟨v, hv⟩⟩

/-- A connected induced subgraph `A` plus a vertex adjacent to `A` is connected. -/
private lemma induce_union_singleton_connected_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Set V} {v a : V}
    (hA : (G.induce A).Connected) (_hvA : v ∉ A) (ha : a ∈ A) (hva : G.Adj v a) :
    (G.induce ({v} ∪ A : Set V)).Connected := by
  classical
  have hsing : (G.induce ({v} : Set V)).Preconnected := by
    refine (SimpleGraph.Connected.of_subsingleton (G := G.induce ({v} : Set V))).preconnected
  have hApre : (G.induce A).Preconnected := hA.preconnected
  have hunion := SimpleGraph.connected_induce_union hsing hApre (v := v) (w := a)
    (by simp) ha hva
  exact hunion

/-- Recolour a finite graph colouring by a permutation of the colours, so that a
prescribed vertex receives colour `0`. -/
private lemma exists_coloring_with_vertex_color_zero {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (hk : 0 < k)
    (C : H.Coloring (Fin k)) (w : V) :
    ∃ C' : H.Coloring (Fin k), C' w = ⟨0, hk⟩ := by
  classical
  let z : Fin k := ⟨0, hk⟩
  let σ : Equiv.Perm (Fin k) := Equiv.swap (C w) z
  refine ⟨SimpleGraph.Coloring.mk (fun x => σ (C x)) ?_, ?_⟩
  · intro a b hadj heq
    exact C.valid hadj (σ.injective heq)
  · show σ (C w) = z
    exact Equiv.swap_apply_left (C w) z


/-- Glue two `k`-colourings of `G[{v} ∪ A]` and `G[Aᶜ]` (which can be chosen to agree
on the overlap `v`) provided no edge of `G - v` crosses from `A` to its complement. -/
private lemma colorable_of_two_pieces {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (A : Set V) {v : V} (hvA : v ∉ A)
    (hAclosed : ∀ a ∈ A, ∀ b, G.Adj a b → b ≠ v → b ∈ A)
    (hC1 : (G.induce ({v} ∪ A : Set V)).Colorable k)
    (hC2 : (G.induce (Aᶜ : Set V)).Colorable k) :
    G.Colorable k := by
  classical
  let z : Fin k := ⟨0, hk⟩
  let v1 : ↥({v} ∪ A : Set V) := ⟨v, Set.mem_union_left A (Set.mem_singleton v)⟩
  let v2 : ↥(Aᶜ : Set V) := ⟨v, hvA⟩
  obtain ⟨C1⟩ := hC1
  obtain ⟨C2⟩ := hC2
  obtain ⟨C1', hC1v⟩ := exists_coloring_with_vertex_color_zero hk C1 v1
  obtain ⟨C2', hC2v⟩ := exists_coloring_with_vertex_color_zero hk C2 v2
  let c : V → Fin k := fun x =>
    if hxv : x = v then z
    else if hxA : x ∈ A then
      C1' ⟨x, Set.mem_union_right ({v} : Set V) hxA⟩
    else C2' ⟨x, show x ∈ (Aᶜ : Set V) from hxA⟩
  have hcv : c v = z := by simp [c]
  have hcA : ∀ {x : V} (hxA : x ∈ A),
      c x = C1' ⟨x, Set.mem_union_right ({v} : Set V) hxA⟩ := by
    intro x hxA
    have hxv : x ≠ v := fun h => hvA (h ▸ hxA)
    simp [c, hxv, hxA]
  have hcAc : ∀ {x : V} (hxA : x ∉ A) (hxv : x ≠ v),
      c x = C2' ⟨x, show x ∈ (Aᶜ : Set V) from hxA⟩ := by
    intro x hxA hxv
    simp [c, hxv, hxA]
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro x y hxy
  have hxney : x ≠ y := G.ne_of_adj hxy
  by_cases hxv : x = v
  · subst x
    have hyv : y ≠ v := (G.ne_of_adj hxy).symm
    by_cases hyA : y ∈ A
    · have hadj1 : (G.induce ({v} ∪ A : Set V)).Adj v1
          ⟨y, Set.mem_union_right ({v} : Set V) hyA⟩ :=
        SimpleGraph.induce_adj.mpr hxy
      have hval := C1'.valid hadj1
      rw [hcv, hcA hyA, show z = C1' v1 from hC1v.symm]
      exact hval
    · have hyAc : y ∈ (Aᶜ : Set V) := hyA
      have hadj2 : (G.induce (Aᶜ : Set V)).Adj v2 ⟨y, hyAc⟩ :=
        SimpleGraph.induce_adj.mpr hxy
      have hval := C2'.valid hadj2
      rw [hcv, hcAc hyA hyv, show z = C2' v2 from hC2v.symm]
      exact hval
  · by_cases hyv : y = v
    · subst y
      by_cases hxA : x ∈ A
      · have hadj1 : (G.induce ({v} ∪ A : Set V)).Adj
            ⟨x, Set.mem_union_right ({v} : Set V) hxA⟩ v1 :=
          SimpleGraph.induce_adj.mpr hxy
        have hval := C1'.valid hadj1
        rw [hcA hxA, hcv, show z = C1' v1 from hC1v.symm]
        exact hval
      · have hxAc : x ∈ (Aᶜ : Set V) := hxA
        have hadj2 : (G.induce (Aᶜ : Set V)).Adj ⟨x, hxAc⟩ v2 :=
          SimpleGraph.induce_adj.mpr hxy
        have hval := C2'.valid hadj2
        rw [hcAc hxA hxv, hcv, show z = C2' v2 from hC2v.symm]
        exact hval
    · by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
      · have hadj1 : (G.induce ({v} ∪ A : Set V)).Adj
            ⟨x, Set.mem_union_right ({v} : Set V) hxA⟩
            ⟨y, Set.mem_union_right ({v} : Set V) hyA⟩ :=
          SimpleGraph.induce_adj.mpr hxy
        rw [hcA hxA, hcA hyA]
        exact C1'.valid hadj1
      · exact (hyA (hAclosed x hxA y hxy hyv)).elim
      · exact (hxA (hAclosed y hyA x hxy.symm hxv)).elim
      · have hxAc : x ∈ (Aᶜ : Set V) := hxA
        have hyAc : y ∈ (Aᶜ : Set V) := hyA
        have hadj2 : (G.induce (Aᶜ : Set V)).Adj ⟨x, hxAc⟩ ⟨y, hyAc⟩ :=
          SimpleGraph.induce_adj.mpr hxy
        rw [hcAc hxA hxv, hcAc hyA hyv]
        exact C2'.valid hadj2


/-- A connected graph with two distinct vertices has a neighbour of the second. -/
private lemma exists_adj_of_connected_ne {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) {x y : V} (hxy : x ≠ y) : ∃ z, H.Adj y z := by
  obtain ⟨p⟩ := hconn.preconnected x y
  have hp : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hxy
  exact ⟨p.penultimate, (p.adj_penultimate hp).symm⟩

/-- Two vertices adjacent into a connected set still give a connected induced union. -/
private lemma induce_union_two_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Set V} {v w a b : V}
    (hA : (G.induce A).Connected) (hvA : v ∉ A) (_hwA : w ∉ A)
    (ha : a ∈ A) (hva : G.Adj v a) (hb : b ∈ A) (hwb : G.Adj w b) :
    (G.induce ({v, w} ∪ A : Set V)).Connected := by
  classical
  have hvAconn : (G.induce ({v} ∪ A : Set V)).Connected :=
    induce_union_singleton_connected_of_adj hA hvA ha hva
  have : Nonempty ↥({w} : Set V) := ⟨⟨w, by simp⟩⟩
  let : Fintype ↥({w} : Set V) := Fintype.ofFinite _
  have hsing : (G.induce ({w} : Set V)).Preconnected :=
    (SimpleGraph.Connected.of_subsingleton (G := G.induce ({w} : Set V))).preconnected
  have hbU : b ∈ ({v} ∪ A : Set V) := Or.inr hb
  have hwv : w ∈ ({w} : Set V) := by simp
  have hunion := SimpleGraph.connected_induce_union hsing hvAconn.preconnected
    (v := w) (w := b) hwv hbU hwb
  have hset : ({w} : Set V) ∪ ({v} ∪ A) = {v, w} ∪ A := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    tauto
  rwa [hset] at hunion

/-- Reparametrise a colouring so two differently coloured vertices receive prescribed
distinct colours. -/
private lemma exists_coloring_fix_two_colors {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    (C : H.Coloring (Fin k)) {u v : V} (hne : C u ≠ C v)
    {a b : Fin k} (hab : a ≠ b) :
    ∃ C' : H.Coloring (Fin k), C' u = a ∧ C' v = b := by
  classical
  let ρ : Equiv.Perm (Fin k) := Equiv.swap (C u) a
  have hρa : ρ (C u) = a := Equiv.swap_apply_left _ _
  have hρv_ne : ρ (C v) ≠ a := by
    intro h
    apply hne
    apply ρ.injective
    rw [h, hρa]
  let τ : Equiv.Perm (Fin k) := Equiv.swap (ρ (C v)) b
  have hτa : τ a = a :=
    Equiv.swap_apply_of_ne_of_ne hρv_ne.symm hab
  refine ⟨SimpleGraph.Coloring.mk (fun x => τ (ρ (C x))) ?_, ?_, ?_⟩
  · intro x y hxy heq
    exact C.valid hxy (ρ.injective (τ.injective heq))
  · change τ (ρ (C u)) = a
    rw [hρa, hτa]
  · change τ (ρ (C v)) = b
    exact Equiv.swap_apply_left _ _

/-- Glue colourings of `G[{v,w} ∪ A]` and `G[Aᶜ]` which agree on `v,w`, assuming no
edge of `G` joins `A` to `Aᶜ \ {v,w}`. -/
private lemma colorable_of_two_pieces_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (A : Set V) {v w : V} (hvA : v ∉ A) (hwA : w ∉ A) (hvne : v ≠ w) (_hvw : ¬ G.Adj v w)
    (hAclosed : ∀ a ∈ A, ∀ b, G.Adj a b → b ≠ v → b ≠ w → b ∈ A)
    (C1 : (G.induce ({v, w} ∪ A : Set V)).Coloring (Fin k))
    (C2 : (G.induce (Aᶜ : Set V)).Coloring (Fin k))
    (cv cw : Fin k)
    (hC1v : C1 ⟨v, by simp⟩ = cv) (hC1w : C1 ⟨w, by simp⟩ = cw)
    (hC2v : C2 ⟨v, hvA⟩ = cv) (hC2w : C2 ⟨w, hwA⟩ = cw) :
    G.Colorable k := by
  classical
  have hwv : w ≠ v := hvne.symm
  let c : V → Fin k := fun x =>
    if hxv : x = v then cv
    else if hxw : x = w then cw
    else if hxA : x ∈ A then
      C1 ⟨x, by simp [hxA]⟩
    else C2 ⟨x, show x ∈ (Aᶜ : Set V) from hxA⟩
  have hcv : c v = cv := by simp [c]
  have hcw : c w = cw := by simp [c, hwv]
  have hcA : ∀ {x : V} (hxA : x ∈ A),
      c x = C1 ⟨x, by simp [hxA]⟩ := by
    intro x hxA
    have hxv : x ≠ v := fun h => hvA (h ▸ hxA)
    have hxw : x ≠ w := fun h => hwA (h ▸ hxA)
    simp [c, hxv, hxw, hxA]
  have hcAc : ∀ {x : V} (hxA : x ∉ A) (hxv : x ≠ v) (hxw : x ≠ w),
      c x = C2 ⟨x, show x ∈ (Aᶜ : Set V) from hxA⟩ := by
    intro x hxA hxv hxw
    simp [c, hxv, hxw, hxA]
  have hc1 : ∀ {z : V} (hz : z ∈ ({v, w} ∪ A : Set V)),
      c z = C1 ⟨z, hz⟩ := by
    intro z hz
    have hz0 : z ∈ ({v, w} ∪ A : Set V) := hz
    rcases hz0 with hz12 | hzA
    · rcases hz12 with hzv | hzw
      · calc c z = cv := by rw [hzv]; exact hcv
          _ = C1 ⟨v, by simp⟩ := hC1v.symm
          _ = C1 ⟨z, hz⟩ := congrArg C1 (Subtype.ext hzv.symm)
      · calc c z = cw := by rw [hzw]; exact hcw
          _ = C1 ⟨w, by simp⟩ := hC1w.symm
          _ = C1 ⟨z, hz⟩ := congrArg C1 (Subtype.ext hzw.symm)
    · calc c z = C1 ⟨z, by simp [hzA]⟩ := hcA hzA
        _ = C1 ⟨z, hz⟩ := congrArg C1 (Subtype.ext rfl)
  have hc2 : ∀ {z : V} (hz : z ∈ (Aᶜ : Set V)),
      c z = C2 ⟨z, hz⟩ := by
    intro z hz
    have hzA : z ∉ A := hz
    by_cases hzv : z = v
    · calc c z = cv := by rw [hzv]; exact hcv
        _ = C2 ⟨v, hvA⟩ := hC2v.symm
        _ = C2 ⟨z, hz⟩ := congrArg C2 (Subtype.ext hzv.symm)
    · by_cases hzw : z = w
      · calc c z = cw := by rw [hzw]; exact hcw
          _ = C2 ⟨w, hwA⟩ := hC2w.symm
          _ = C2 ⟨z, hz⟩ := congrArg C2 (Subtype.ext hzw.symm)
      · calc c z = C2 ⟨z, show z ∈ (Aᶜ : Set V) from hzA⟩ := hcAc hzA hzv hzw
          _ = C2 ⟨z, hz⟩ := congrArg C2 (Subtype.ext rfl)
  have hmem_or : ∀ {x y : V}, G.Adj x y →
      (x ∈ ({v, w} ∪ A : Set V) ∧ y ∈ ({v, w} ∪ A : Set V)) ∨
        (x ∈ (Aᶜ : Set V) ∧ y ∈ (Aᶜ : Set V)) := by
    intro x y hxy
    by_cases hxA : x ∈ A
    · left
      refine ⟨Or.inr hxA, ?_⟩
      by_cases hyv : y = v
      · subst y; exact Or.inl (Or.inl rfl)
      · by_cases hyw : y = w
        · subst y; exact Or.inl (Or.inr rfl)
        · exact Or.inr (hAclosed x hxA y hxy hyv hyw)
    · by_cases hyA : y ∈ A
      · left
        refine ⟨?_, Or.inr hyA⟩
        by_cases hxv : x = v
        · subst x; exact Or.inl (Or.inl rfl)
        · by_cases hxw : x = w
          · subst x; exact Or.inl (Or.inr rfl)
          · exact Or.inr (hAclosed y hyA x hxy.symm hxv hxw)
      · right
        exact ⟨by simpa using hxA, by simpa using hyA⟩
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro x y hxy
  rcases hmem_or hxy with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
  · rw [hc1 hx1, hc1 hy1]
    exact C1.valid (SimpleGraph.induce_adj.mpr hxy)
  · rw [hc2 hx2, hc2 hy2]
    exact C2.valid (SimpleGraph.induce_adj.mpr hxy)


/-- With at least three colours, two prescribed colours can be avoided. -/
private lemma exists_color_ne_two {k : ℕ} (hk : 3 ≤ k) (a b : Fin k) :
    ∃ t : Fin k, t ≠ a ∧ t ≠ b := by
  by_contra h
  have hmem : ∀ t : Fin k, t = a ∨ t = b := by
    intro t
    by_contra hc
    exact h ⟨t, fun hta => hc (Or.inl hta), fun htb => hc (Or.inr htb)⟩
  have hsub : (Finset.univ : Finset (Fin k)) ⊆ {a, b} := by
    intro t _
    exact Finset.mem_insert.mpr (by
      rcases hmem t with hta | htb
      · exact Or.inl hta
      · exact Or.inr (Finset.mem_singleton.mpr htb))
  have hle := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hle
  have hcard2 : ({a, b} : Finset (Fin k)).card ≤ 2 := by
    calc ({a, b} : Finset (Fin k)).card ≤ ({b} : Finset (Fin k)).card + 1 :=
          Finset.card_insert_le a {b}
      _ = 2 := by simp
  omega

/-- A proper colouring of the complete graph on `W` uses at least `|W|` colours. -/
private lemma card_le_of_colorable_top {W : Type*} [Fintype W] {k : ℕ}
    (hC : (⊤ : SimpleGraph W).Colorable k) : Fintype.card W ≤ k := by
  obtain ⟨C⟩ := hC
  have hinj : Function.Injective C := by
    intro x y hxy
    by_contra hne
    exact C.valid (show (⊤ : SimpleGraph W).Adj x y from hne) hxy
  calc Fintype.card W ≤ Fintype.card (Fin k) := Fintype.card_le_of_injective C hinj
    _ = k := Fintype.card_fin k

/-- Colour `K_{k+1}` minus one edge with `k` colours, the two endpoints receiving the
same colour. Equivalently, if all pairs except `{a,b}` are edges of `H`, then `H` has a
`k`-colouring with `a` and `b` of one colour. -/
private lemma colorable_complete_minus_edge {W : Type*} [Fintype W] [DecidableEq W]
    {k : ℕ} (hk : 3 ≤ k) {H : SimpleGraph W} [DecidableRel H.Adj]
    {a b : W} (hab : a ≠ b) (hcard : Fintype.card W = k + 1)
    (hnoab : ¬ H.Adj a b)
    (hfull : ∀ x y : W, x ≠ y → ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → H.Adj x y) :
    ∃ C : H.Coloring (Fin k), C a = C b := by
  classical
  let X : Finset W := (Finset.univ.erase a).erase b
  have haX : a ∉ X := by simp [X]
  have hbX : b ∉ X := by simp [X]
  have hab_mem : b ∈ Finset.univ.erase a := by simp [hab.symm]
  have hXcard : X.card = k - 1 := by
    simp only [X, Finset.card_erase_of_mem hab_mem,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
    omega
  let e : ↥X ≃ Fin X.card := X.equivFin
  let zlast : Fin k := ⟨k - 1, by omega⟩
  let c : W → Fin k := fun x =>
    if hx : x ∈ X then
      ⟨(e ⟨x, hx⟩).val, by
        have hlt := (e ⟨x, hx⟩).isLt
        omega⟩
    else zlast
  have hcX : ∀ {x : W} (hx : x ∈ X), (c x).val = (e ⟨x, hx⟩).val := by
    intro x hx
    simp [c, hx]
  have hcnot : ∀ {x : W} (hx : x ∉ X), c x = zlast := by
    intro x hx
    simp [c, hx]
  have hnotX : ∀ {x : W}, x ∉ X → x = a ∨ x = b := by
    intro x hx
    by_contra hcon
    push Not at hcon
    apply hx
    simp [X, hcon.1, hcon.2]
  have hvalX : ∀ {x : W} (hx : x ∈ X), (c x).val < k - 1 := by
    intro x hx
    rw [hcX hx]
    have := (e ⟨x, hx⟩).isLt
    omega
  refine ⟨SimpleGraph.Coloring.mk c ?_, ?_⟩
  · intro x y hxy
    have hxney : x ≠ y := H.ne_of_adj hxy
    by_cases hxX : x ∈ X <;> by_cases hyX : y ∈ X
    · intro heq
      have hval : (c x).val = (c y).val := congrArg Fin.val heq
      rw [hcX hxX, hcX hyX] at hval
      have hidx : (⟨x, hxX⟩ : ↥X) = ⟨y, hyX⟩ := e.injective (Fin.ext hval)
      exact hxney (congrArg Subtype.val hidx)
    · -- y ∉ X so y = a or b; then x cannot be adjacent? Actually x∈X, y∈{a,b}, edge allowed
      intro heq
      have hval : (c x).val = (c y).val := congrArg Fin.val heq
      rw [hcX hxX, hcnot hyX] at hval
      have hxlt := hvalX hxX
      have hzval : zlast.val = k - 1 := rfl
      omega
    · intro heq
      have hval : (c x).val = (c y).val := congrArg Fin.val heq
      rw [hcnot hxX, hcX hyX] at hval
      have hylt := hvalX hyX
      have hzval : zlast.val = k - 1 := rfl
      omega
    · -- both outside X: they are a,b possibly equal? x≠y so pair a,b; no edge
      have hx := hnotX hxX
      have hy := hnotX hyX
      exfalso
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxney rfl
      · exact hnoab hxy
      · exact hnoab hxy.symm
      · exact hxney rfl
  · change c a = c b
    rw [hcnot haX, hcnot hbX]


/-- A walk from a vertex inside `S` to a vertex outside `S` crosses an edge leaving `S`;
the outside endpoint of the crossing lies in the support. -/
private lemma exists_adj_cross_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V} {x y : V}
    (p : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a, a ∈ S ∧ a ∈ p.support ∧ ∃ b, G.Adj a b ∧ b ∉ S ∧ b ∈ p.support := by
  classical
  have key : ∀ n, ∀ {x y : V} (p : G.Walk x y), p.length ≤ n → x ∈ S → y ∉ S →
      ∃ a, a ∈ S ∧ a ∈ p.support ∧ ∃ b, G.Adj a b ∧ b ∉ S ∧ b ∈ p.support := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y p hlen hx hy
      cases p with
      | nil => exact (hy hx).elim
      | cons hadj q =>
          rename_i z
          by_cases hz : z ∈ S
          · have hqlen : q.length < n := by
              rw [SimpleGraph.Walk.length_cons] at hlen
              omega
            obtain ⟨a, ha, hasup, b, hab, hbS, hbsup⟩ :=
              ih q.length hqlen (x := z) (y := y) q (le_refl _) hz hy
            refine ⟨a, ha, ?_, b, hab, hbS, ?_⟩
            · rw [SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem x hasup
            · rw [SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem x hbsup
          · refine ⟨x, hx, ?_, z, hadj, hz, ?_⟩
            · rw [SimpleGraph.Walk.support_cons]
              exact List.mem_cons_self
            · rw [SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem x q.start_mem_support
  exact key p.length p (le_refl _) hx hy

/-- In a graph `G - z` connected, any two vertices different from `z` are joined by a
walk of `G` avoiding `z`. -/
private lemma exists_walk_avoiding_vertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {z x y : V}
    (hconnz : (G.induce ({z}ᶜ : Set V)).Connected) (hx : x ≠ z) (hy : y ≠ z) :
    ∃ p : G.Walk x y, ∀ t ∈ p.support, t ≠ z := by
  classical
  have hx' : x ∈ ({z}ᶜ : Set V) := by simpa using hx
  have hy' : y ∈ ({z}ᶜ : Set V) := by simpa using hy
  obtain ⟨p⟩ := hconnz.preconnected ⟨x, hx'⟩ ⟨y, hy'⟩
  let f : (G.induce ({z}ᶜ : Set V)) →g G :=
    { toFun := fun a => a.val, map_rel' := fun h => SimpleGraph.induce_adj.mp h }
  refine ⟨p.map f, ?_⟩
  intro t ht
  rw [SimpleGraph.Walk.support_map] at ht
  obtain ⟨t', _, rfl⟩ := List.mem_map.mp ht
  exact t'.property

/-- Case 1 of the inductive proof of Brooks' theorem: a regular connected graph with
a cut vertex is `Δ`-colourable. -/
private lemma brooks_case1 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ Δ) (hreg : ∀ x, G.degree x = Δ)
    {n : ℕ} (hcardV : Fintype.card V ≤ n)
    (ih : ∀ m < n, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W ≤ m → H.Connected → H.maxDegree ≤ Δ →
      ¬ (H = ⊤ ∧ Fintype.card W = Δ + 1) → H.Colorable Δ)
    {v : V} (hvnot : ¬ (G.induce ({v}ᶜ : Set V)).Connected) :
    G.Colorable Δ := by
  classical
  have hΔpos : 0 < Δ := by omega
  let G0 : SimpleGraph ↥({v}ᶜ : Set V) := G.induce ({v}ᶜ : Set V)
  have hdegv : G.degree v = Δ := hreg v
  have hnb_ne : (G.neighborFinset v).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree, hdegv]
    omega
  obtain ⟨yv, hyv_nb⟩ := hnb_ne
  have hyv_adj : G.Adj v yv := (G.mem_neighborFinset v yv).mp hyv_nb
  have hyv_ne : yv ≠ v := (G.ne_of_adj hyv_adj).symm
  have hne0 : Nonempty ↥({v}ᶜ : Set V) := ⟨⟨yv, hyv_ne⟩⟩
  have hnotpre : ¬ G0.Preconnected := by
    intro hp
    exact hvnot (by rw [SimpleGraph.connected_iff]; exact ⟨hp, hne0⟩)
  have hnotall : ¬ ∀ x y : ↥({v}ᶜ : Set V), G0.Reachable x y := by
    simpa [SimpleGraph.Preconnected, G0] using hnotpre
  push Not at hnotall
  obtain ⟨x0, y0, hnotreach⟩ := hnotall
  let C : G0.ConnectedComponent := G0.connectedComponentMk x0
  let A : Set V := {z | ∃ hz : z ∈ ({v}ᶜ : Set V), G0.connectedComponentMk ⟨z, hz⟩ = C}
  have hxA : x0.val ∈ A := ⟨x0.property, rfl⟩
  have hyA : y0.val ∉ A := by
    rintro ⟨hz, hcomp⟩
    apply hnotreach
    have heqsub : (⟨y0.val, hz⟩ : ↥({v}ᶜ : Set V)) = y0 := Subtype.ext rfl
    have hcomp' : G0.connectedComponentMk x0 = G0.connectedComponentMk y0 := by
      have h1 : G0.connectedComponentMk ⟨y0.val, hz⟩ = C := hcomp
      rw [heqsub] at h1
      exact h1.symm
    exact SimpleGraph.ConnectedComponent.exact hcomp'
  have hvA : v ∉ A := by
    rintro ⟨hz, _⟩
    exact (show v ∈ ({v}ᶜ : Set V) from hz) (by simp)
  have hAclosed : ∀ a ∈ A, ∀ b, G.Adj a b → b ≠ v → b ∈ A := by
    rintro a ⟨ha, hcomp⟩ b hab hbv
    refine ⟨by simpa using hbv, ?_⟩
    have h0adj : G0.Adj ⟨a, ha⟩ ⟨b, by simpa using hbv⟩ :=
      SimpleGraph.induce_adj.mpr hab
    have heqcomp := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h0adj
    exact heqcomp.symm.trans hcomp
  have hAconn : (G.induce A).Connected := by
    let f : C.toSimpleGraph →g (G.induce A) :=
      { toFun := fun z =>
          ⟨z.val.val, ⟨z.val.property, by
            have hz : z.val ∈ C.supp := z.property
            exact (SimpleGraph.ConnectedComponent.mem_supp_iff C z.val).mp hz⟩⟩
        map_rel' := by
          intro z1 z2 hz
          have h0 : G0.Adj z1.val z2.val := SimpleGraph.induce_adj.mp hz
          have hG : G.Adj z1.val.val z2.val.val := SimpleGraph.induce_adj.mp h0
          exact SimpleGraph.induce_adj.mpr hG }
    have hsurj : Function.Surjective f := by
      rintro ⟨w, hw⟩
      obtain ⟨hzw, hcomp⟩ := hw
      refine ⟨⟨⟨w, hzw⟩, ?_⟩, ?_⟩
      · exact (SimpleGraph.ConnectedComponent.mem_supp_iff C ⟨w, hzw⟩).mpr hcomp
      · exact Subtype.ext rfl
    exact C.connected_toSimpleGraph.map f hsurj
  have hneighA : ∃ a ∈ A, G.Adj v a :=
    exists_adj_of_closed hAclosed hxA hvA (hconn.preconnected x0.val v)
  obtain ⟨aA, haA, hvaA⟩ := hneighA
  let s1 : Set V := {v} ∪ A
  let s2 : Set V := (Aᶜ : Set V)
  have h1conn : (G.induce s1).Connected :=
    induce_union_singleton_connected_of_adj (A := A) (v := v) (a := aA)
      hAconn hvA haA hvaA
  have h2conn : (G.induce s2).Connected :=
    induce_compl_connected_of_closed hconn hAclosed hvA
  let : Fintype ↥s1 := Fintype.ofFinite ↥s1
  let : Fintype ↥s2 := Fintype.ofFinite ↥s2
  let : DecidableRel (G.induce s1).Adj :=
    fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))
  let : DecidableRel (G.induce s2).Adj :=
    fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))
  -- a neighbour of `v` in `Aᶜ \ {v}`, obtained from connectivity of the second piece
  obtain ⟨bSub, hbAdj2⟩ := exists_adj_of_connected_ne h2conn
    (x := ⟨y0.val, show y0.val ∈ (Aᶜ : Set V) from hyA⟩)
    (y := ⟨v, show v ∈ (Aᶜ : Set V) from hvA⟩)
    (by
      intro h
      have : y0.val = v := congrArg Subtype.val h
      exact (show y0.val ∈ ({v}ᶜ : Set V) from y0.property) (by simpa using this))
  have hvb : G.Adj v bSub.val := SimpleGraph.induce_adj.mp hbAdj2
  have hb_not_s1 : bSub.val ∉ s1 := by
    intro hmem
    have hbAc : bSub.val ∉ A := bSub.property
    rcases hmem with hv' | hA'
    · exact (G.ne_of_adj hvb) hv'.symm
    · exact hbAc hA'
  let v1 : ↥s1 := ⟨v, by simp [s1]⟩
  let v2 : ↥s2 := ⟨v, show v ∈ (Aᶜ : Set V) from hvA⟩
  have hdeg1v : (G.induce s1).degree v1 < Δ := by
    have hlt := degree_induce_lt_of_neighbor_notMem (G := G) (s := s1) v1 hvb hb_not_s1
    rw [hreg v] at hlt
    exact hlt
  have hdeg2v : (G.induce s2).degree v2 < Δ := by
    have ha_not_s2 : aA ∉ s2 := by
      intro hmem
      exact hmem haA
    have hlt := degree_induce_lt_of_neighbor_notMem (G := G) (s := s2) v2 hvaA ha_not_s2
    rw [hreg v] at hlt
    exact hlt
  have hmax1 : (G.induce s1).maxDegree ≤ Δ := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro x
    calc (G.induce s1).degree x ≤ G.degree x.val := degree_induce_le s1 x
      _ ≤ G.maxDegree := G.degree_le_maxDegree x.val
      _ ≤ Δ := hmax
  have hmax2 : (G.induce s2).maxDegree ≤ Δ := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro x
    calc (G.induce s2).degree x ≤ G.degree x.val := degree_induce_le s2 x
      _ ≤ G.maxDegree := G.degree_le_maxDegree x.val
      _ ≤ Δ := hmax
  have hcard1_lt : Fintype.card ↥s1 < Fintype.card V :=
    card_subtype_lt_of_notMem (s := s1) (by
      intro hmem
      rcases hmem with hv' | hA'
      · exact (show y0.val ∈ ({v}ᶜ : Set V) from y0.property) (by simpa using hv')
      · exact hyA hA')
  have hcard2_lt : Fintype.card ↥s2 < Fintype.card V :=
    card_subtype_lt_of_notMem (s := s2) (by
      intro hmem
      exact hmem hxA)
  have hnot1 : ¬ ((G.induce s1) = ⊤ ∧ Fintype.card ↥s1 = Δ + 1) := by
    rintro ⟨htop, hceq⟩
    have huniv : (G.induce s1).IsUniversal v1 := by
      intro x hne
      rw [htop]
      exact hne
    have hdegtop : (G.induce s1).degree v1 = Fintype.card ↥s1 - 1 :=
      (SimpleGraph.degree_eq_card_sub_one (G := G.induce s1) v1).mpr huniv
    have hdeq : (G.induce s1).degree v1 = Δ := by
      rw [hdegtop, hceq]
      omega
    omega
  have hnot2 : ¬ ((G.induce s2) = ⊤ ∧ Fintype.card ↥s2 = Δ + 1) := by
    rintro ⟨htop, hceq⟩
    have huniv : (G.induce s2).IsUniversal v2 := by
      intro x hne
      rw [htop]
      exact hne
    have hdegtop : (G.induce s2).degree v2 = Fintype.card ↥s2 - 1 :=
      (SimpleGraph.degree_eq_card_sub_one (G := G.induce s2) v2).mpr huniv
    have hdeq : (G.induce s2).degree v2 = Δ := by
      rw [hdegtop, hceq]
      omega
    omega
  have hcol1 : (G.induce s1).Colorable Δ :=
    ih (Fintype.card ↥s1) (lt_of_lt_of_le hcard1_lt hcardV) (H := G.induce s1)
      (le_refl _) h1conn hmax1 hnot1
  have hcol2 : (G.induce s2).Colorable Δ :=
    ih (Fintype.card ↥s2) (lt_of_lt_of_le hcard2_lt hcardV) (H := G.induce s2)
      (le_refl _) h2conn hmax2 hnot2
  exact colorable_of_two_pieces (k := Δ) hΔpos A hvA hAclosed hcol1 hcol2


/-- A graph different from the complete graph has a non-edge. -/
private lemma exists_not_adj_of_ne_top {V : Type*} {G : SimpleGraph V} (h : G ≠ ⊤) :
    ∃ x y, x ≠ y ∧ ¬ G.Adj x y := by
  by_contra hcon
  push Not at hcon
  apply h
  ext x y
  rw [SimpleGraph.top_adj]
  constructor
  · intro hadj
    exact G.ne_of_adj hadj
  · intro hne
    exact hcon x y hne

/-- Case 3 of the inductive proof of Brooks' theorem: every nonadjacent pair deletion
leaves a connected graph. -/
private lemma brooks_case3 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ Δ)
    (hnoncomp : ∃ x y, x ≠ y ∧ ¬ G.Adj x y)
    (h3 : ∀ x y, x ≠ y → ¬ G.Adj x y →
      (G.induce ({x, y}ᶜ : Set V)).Connected) :
    G.Colorable Δ := by
  obtain ⟨a, b, c, hba, hbc, hac, hnac⟩ := exists_induced_path_three hconn hnoncomp
  have hdel : (G.induce ({a, c}ᶜ : Set V)).Connected := h3 a c hac hnac
  exact colorable_of_induced_path_three_connected (k := Δ) (by omega)
    (fun x => le_trans (G.degree_le_maxDegree x) hmax) hac hba hbc hnac hdel


/-- Adjacency in a graph with one edge added between `a` and `b`. -/
private lemma adj_sup_fromEdgeSet_pair {W : Type*} [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (a b : W) (hab : a ≠ b) (x y : W) :
    (H ⊔ SimpleGraph.fromEdgeSet ({s(a, b)} : Set (Sym2 W))).Adj x y ↔
      H.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]
  constructor
  · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hab.symm⟩

/-- Adding one edge between vertices of degree `< k` keeps maximum degree `≤ k`. -/
private lemma maxDegree_add_edge_le {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {k : ℕ} {a b : W} (hab : a ≠ b)
    (hmax : H.maxDegree ≤ k) (ha : H.degree a < k) (hb : H.degree b < k) :
    (H ⊔ SimpleGraph.fromEdgeSet ({s(a, b)} : Set (Sym2 W))).maxDegree ≤ k := by
  classical
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  let H' := H ⊔ SimpleGraph.fromEdgeSet ({s(a, b)} : Set (Sym2 W))
  have hdegH : ∀ x, H.degree x ≤ k := fun x =>
    le_trans (H.degree_le_maxDegree x) hmax
  intro x
  have hne : a ≠ b := hab
  by_cases hxa : x = a
  · subst x
    have hsub : H'.neighborFinset a ⊆ insert b (H.neighborFinset a) := by
      intro z hz
      have hadj : H'.Adj a z := (H'.mem_neighborFinset a z).mp hz
      rcases (adj_sup_fromEdgeSet_pair H a b hab a z).mp hadj with h | ⟨_, hzb⟩ | ⟨hba, _⟩
      · exact Finset.mem_insert_of_mem ((H.mem_neighborFinset a z).mpr h)
      · rw [hzb]
        exact Finset.mem_insert_self b _
      · exact (hab hba).elim
    calc H'.degree a = (H'.neighborFinset a).card :=
          (H'.card_neighborFinset_eq_degree a).symm
      _ ≤ (insert b (H.neighborFinset a)).card := Finset.card_le_card hsub
      _ ≤ (H.neighborFinset a).card + 1 := Finset.card_insert_le b _
      _ = H.degree a + 1 := by rw [H.card_neighborFinset_eq_degree a]
      _ ≤ k := by omega
  · by_cases hxb : x = b
    · subst x
      have hsub : H'.neighborFinset b ⊆ insert a (H.neighborFinset b) := by
        intro z hz
        have hadj : H'.Adj b z := (H'.mem_neighborFinset b z).mp hz
        rcases (adj_sup_fromEdgeSet_pair H a b hab b z).mp hadj with h | ⟨hba, _⟩ | ⟨_, hzb⟩
        · exact Finset.mem_insert_of_mem ((H.mem_neighborFinset b z).mpr h)
        · exact (hab hba.symm).elim
        · rw [hzb]
          exact Finset.mem_insert_self a _
      calc H'.degree b = (H'.neighborFinset b).card :=
            (H'.card_neighborFinset_eq_degree b).symm
        _ ≤ (insert a (H.neighborFinset b)).card := Finset.card_le_card hsub
        _ ≤ (H.neighborFinset b).card + 1 := Finset.card_insert_le a _
        _ = H.degree b + 1 := by rw [H.card_neighborFinset_eq_degree b]
        _ ≤ k := by omega
    · have hsets : H'.neighborFinset x = H.neighborFinset x := by
        ext z
        rw [H'.mem_neighborFinset, H.mem_neighborFinset]
        constructor
        · intro h
          rcases (adj_sup_fromEdgeSet_pair H a b hab x z).mp h with h' | ⟨hxa', _⟩ | ⟨hxb', _⟩
          · exact h'
          · exact (hxa hxa').elim
          · exact (hxb hxb').elim
        · intro h
          exact (adj_sup_fromEdgeSet_pair H a b hab x z).mpr (Or.inl h)
      calc H'.degree x = (H'.neighborFinset x).card :=
            (H'.card_neighborFinset_eq_degree x).symm
        _ = (H.neighborFinset x).card := by rw [hsets]
        _ = H.degree x := H.card_neighborFinset_eq_degree x
        _ ≤ k := hdegH x


/-- If `G - v` and `G - w` are connected, and a nonempty set `A` (not containing `v,w`)
is closed under adjacency except through `v,w`, then `G[Aᶜ]` is connected. -/
private lemma induce_compl_connected_of_closed_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Set V} {v w : V}
    (hvconn : (G.induce ({v}ᶜ : Set V)).Connected)
    (hwconn : (G.induce ({w}ᶜ : Set V)).Connected)
    (hcl : ∀ a ∈ A, ∀ b, G.Adj a b → b ≠ v → b ≠ w → b ∈ A)
    (hvA : v ∉ A) (hwA : w ∉ A) (hvw : v ≠ w)
    (hBne : ∃ b : V, b ∉ A ∧ b ≠ v ∧ b ≠ w) :
    (G.induce (Aᶜ : Set V)).Connected := by
  classical
  let B : Set V := {z | z ∉ A ∧ z ≠ v ∧ z ≠ w}
  have hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hab
    exact hb.1 (hcl a ha b hab hb.2.1 hb.2.2)
  have comp_v : ∀ C : (G.induce B).ConnectedComponent,
      ∃ a : ↥B, (G.induce B).connectedComponentMk a = C ∧ G.Adj v a.val := by
    intro C
    let Cset : Set V := {z | ∃ hz : z ∈ B,
      (G.induce B).connectedComponentMk ⟨z, hz⟩ = C}
    have hCout_ne_w : C.out.val ≠ w := C.out.property.2.2
    have hstart : C.out.val ∈ Cset := ⟨C.out.property, C.out_eq⟩
    have hend : v ∉ Cset := by
      rintro ⟨hz, _⟩
      exact hz.2.1 rfl
    obtain ⟨p, hp⟩ := exists_walk_avoiding_vertex (G := G) (z := w) hwconn
      hCout_ne_w hvw
    obtain ⟨a, haS, haSup, b, hab, hbS, hbSup⟩ :=
      exists_adj_cross_of_walk p hstart hend
    have haB : a ∈ B := haS.1
    have haComp : (G.induce B).connectedComponentMk ⟨a, haB⟩ = C := haS.2
    have hb_w : b ≠ w := hp b hbSup
    have hb_v : b = v := by
      by_cases hbB : b ∈ B
      · have hadjH : (G.induce B).Adj ⟨a, haB⟩ ⟨b, hbB⟩ :=
          SimpleGraph.induce_adj.mpr hab
        have heq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadjH
        exact (hbS ⟨hbB, heq.symm.trans haComp⟩).elim
      · by_cases hbv : b = v
        · exact hbv
        · have hbA : b ∈ A := by
            by_contra hbA
            exact hbB ⟨hbA, hbv, hb_w⟩
          exact (hAB b hbA a haB hab.symm).elim
    subst hb_v
    exact ⟨⟨a, haB⟩, haComp, hab.symm⟩
  have comp_w : ∀ C : (G.induce B).ConnectedComponent,
      ∃ a : ↥B, (G.induce B).connectedComponentMk a = C ∧ G.Adj w a.val := by
    intro C
    let Cset : Set V := {z | ∃ hz : z ∈ B,
      (G.induce B).connectedComponentMk ⟨z, hz⟩ = C}
    have hCout_ne_v : C.out.val ≠ v := C.out.property.2.1
    have hstart : C.out.val ∈ Cset := ⟨C.out.property, C.out_eq⟩
    have hend : w ∉ Cset := by
      rintro ⟨hz, _⟩
      exact hz.2.2 rfl
    obtain ⟨p, hp⟩ := exists_walk_avoiding_vertex (G := G) (z := v) hvconn
      hCout_ne_v hvw.symm
    obtain ⟨a, haS, haSup, b, hab, hbS, hbSup⟩ :=
      exists_adj_cross_of_walk p hstart hend
    have haB : a ∈ B := haS.1
    have haComp : (G.induce B).connectedComponentMk ⟨a, haB⟩ = C := haS.2
    have hb_v : b ≠ v := hp b hbSup
    have hb_w : b = w := by
      by_cases hbB : b ∈ B
      · have hadjH : (G.induce B).Adj ⟨a, haB⟩ ⟨b, hbB⟩ :=
          SimpleGraph.induce_adj.mpr hab
        have heq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadjH
        exact (hbS ⟨hbB, heq.symm.trans haComp⟩).elim
      · by_cases hbw : b = w
        · exact hbw
        · have hbA : b ∈ A := by
            by_contra hbA
            exact hbB ⟨hbA, hb_v, hbw⟩
          exact (hAB b hbA a haB hab.symm).elim
    subst hb_w
    exact ⟨⟨a, haB⟩, haComp, hab.symm⟩
  let gHom : (G.induce B) →g (G.induce (Aᶜ : Set V)) :=
    { toFun := fun z => ⟨z.val, z.property.1⟩
      map_rel' := by
        intro x y h
        exact SimpleGraph.induce_adj.mpr (SimpleGraph.induce_adj.mp h) }
  have hmap_reach : ∀ {x y : ↥B}, (G.induce B).Reachable x y →
      (G.induce (Aᶜ : Set V)).Reachable (gHom x) (gHom y) := by
    intro x y h
    obtain ⟨p⟩ := h
    exact ⟨p.map gHom⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v, by simpa using hvA⟩, ?_⟩
  intro y
  have hyA : y.val ∉ A := y.property
  by_cases hyv : y.val = v
  · have hy_eq : y = ⟨v, by simpa using hvA⟩ := Subtype.ext hyv
    rw [hy_eq]
  by_cases hyw : y.val = w
  · have hy_eq : y = ⟨w, by simpa using hwA⟩ := Subtype.ext hyw
    rw [hy_eq]
    obtain ⟨b0, hb0A, hb0v, hb0w⟩ := hBne
    let b0B : ↥B := ⟨b0, ⟨hb0A, hb0v, hb0w⟩⟩
    let C : (G.induce B).ConnectedComponent :=
      (G.induce B).connectedComponentMk b0B
    obtain ⟨av, havC, hvav⟩ := comp_v C
    obtain ⟨aw, hawC, hwaw⟩ := comp_w C
    have hrC : (G.induce B).Reachable av aw :=
      SimpleGraph.ConnectedComponent.exact (havC.trans hawC.symm)
    obtain ⟨pC⟩ := hmap_reach hrC
    have hva : (G.induce (Aᶜ : Set V)).Adj ⟨v, by simpa using hvA⟩ (gHom av) :=
      SimpleGraph.induce_adj.mpr hvav
    have haw : (G.induce (Aᶜ : Set V)).Adj (gHom aw) ⟨w, by simpa using hwA⟩ :=
      SimpleGraph.induce_adj.mpr hwaw.symm
    exact SimpleGraph.Walk.reachable
      (SimpleGraph.Walk.cons hva (pC.append (SimpleGraph.Walk.cons haw SimpleGraph.Walk.nil)))
  · have hyB : y.val ∈ B := ⟨hyA, hyv, hyw⟩
    let yB : ↥B := ⟨y.val, hyB⟩
    let C : (G.induce B).ConnectedComponent :=
      (G.induce B).connectedComponentMk yB
    obtain ⟨av, havC, hvav⟩ := comp_v C
    have hcomp_y : (G.induce B).connectedComponentMk yB = C := rfl
    have hrC : (G.induce B).Reachable av yB :=
      SimpleGraph.ConnectedComponent.exact (havC.trans hcomp_y.symm)
    obtain ⟨pC⟩ := hmap_reach hrC
    have hva : (G.induce (Aᶜ : Set V)).Adj ⟨v, by simpa using hvA⟩ (gHom av) :=
      SimpleGraph.induce_adj.mpr hvav
    have hyHom : gHom yB = y := Subtype.ext rfl
    rw [← hyHom]
    exact SimpleGraph.Walk.reachable (SimpleGraph.Walk.cons hva pC)


/-- Adding a new edge `ab` (not already present) increases the degree of `a` by one. -/
private lemma degree_add_edge_left {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {a b : W}
    (hab : a ≠ b) (hnot : ¬ H.Adj a b) :
    (H ⊔ SimpleGraph.fromEdgeSet ({s(a, b)} : Set (Sym2 W))).degree a = H.degree a + 1 := by
  classical
  let H' := H ⊔ SimpleGraph.fromEdgeSet ({s(a, b)} : Set (Sym2 W))
  have hset : H'.neighborFinset a = insert b (H.neighborFinset a) := by
    ext z
    rw [H'.mem_neighborFinset]
    constructor
    · intro h
      rcases (adj_sup_fromEdgeSet_pair H a b hab a z).mp h with h' | ⟨_, hzb⟩ | ⟨hba, _⟩
      · exact Finset.mem_insert_of_mem ((H.mem_neighborFinset a z).mpr h')
      · rw [hzb]; exact Finset.mem_insert_self b _
      · exact (hab hba).elim
    · intro hz
      rcases Finset.mem_insert.mp hz with hzb | hz'
      · rw [hzb]
        exact (adj_sup_fromEdgeSet_pair H a b hab a b).mpr
          (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact (adj_sup_fromEdgeSet_pair H a b hab a z).mpr
          (Or.inl ((H.mem_neighborFinset a z).mp hz'))
  have hbnot : b ∉ H.neighborFinset a := by
    rw [H.mem_neighborFinset]
    exact hnot
  calc H'.degree a = (H'.neighborFinset a).card :=
        (H'.card_neighborFinset_eq_degree a).symm
    _ = (insert b (H.neighborFinset a)).card := by rw [hset]
    _ = (H.neighborFinset a).card + 1 := Finset.card_insert_of_notMem hbnot
    _ = H.degree a + 1 := by rw [H.card_neighborFinset_eq_degree a]

/-- Adding a new edge `ab` (not already present) increases the degree of `b` by one. -/
private lemma degree_add_edge_right {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {a b : W}
    (hab : a ≠ b) (hnot : ¬ H.Adj a b) :
    (H ⊔ SimpleGraph.fromEdgeSet ({s(a, b)} : Set (Sym2 W))).degree b = H.degree b + 1 := by
  classical
  let H' := H ⊔ SimpleGraph.fromEdgeSet ({s(a, b)} : Set (Sym2 W))
  have hset : H'.neighborFinset b = insert a (H.neighborFinset b) := by
    ext z
    rw [H'.mem_neighborFinset]
    constructor
    · intro h
      rcases (adj_sup_fromEdgeSet_pair H a b hab b z).mp h with h' | ⟨hba, _⟩ | ⟨_, hzb⟩
      · exact Finset.mem_insert_of_mem ((H.mem_neighborFinset b z).mpr h')
      · exact (hab hba.symm).elim
      · rw [hzb]; exact Finset.mem_insert_self a _
    · intro hz
      rcases Finset.mem_insert.mp hz with hza | hz'
      · rw [hza]
        exact (adj_sup_fromEdgeSet_pair H a b hab b a).mpr
          (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact (adj_sup_fromEdgeSet_pair H a b hab b z).mpr
          (Or.inl ((H.mem_neighborFinset b z).mp hz'))
  have hanot : a ∉ H.neighborFinset b := by
    rw [H.mem_neighborFinset]
    exact fun h => hnot h.symm
  calc H'.degree b = (H'.neighborFinset b).card :=
        (H'.card_neighborFinset_eq_degree b).symm
    _ = (insert a (H.neighborFinset b)).card := by rw [hset]
    _ = (H.neighborFinset b).card + 1 := Finset.card_insert_of_notMem hanot
    _ = H.degree b + 1 := by rw [H.card_neighborFinset_eq_degree b]

/-- Two distinct neighbours of `x` cannot both lie outside a subspace `s` on which the
degree of `x` is exactly one less. -/
private lemma eq_of_neighbors_outside {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (s : Set V) [Fintype ↥s]
    [DecidableRel (G.induce s).Adj] (x : ↥s)
    (hdeg : (G.induce s).degree x + 1 = G.degree x.val)
    {y z : V} (hy : G.Adj x.val y) (hz : G.Adj x.val z)
    (hyS : y ∉ s) (hzS : z ∉ s) : y = z := by
  classical
  by_contra hyz
  let Nimg : Finset V := ((G.induce s).neighborFinset x).image Subtype.val
  have hcardN : Nimg.card = (G.induce s).degree x := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact (G.induce s).card_neighborFinset_eq_degree x
  have hy_not : y ∉ Nimg := by
    intro h
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
    exact hyS u.property
  have hz_not : z ∉ Nimg := by
    intro h
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
    exact hzS u.property
  have hy_not_insert : y ∉ insert z Nimg := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hyz h
    · exact hy_not h
  have hz_not_insert : z ∉ insert y Nimg := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hyz h.symm
    · exact hz_not h
  have hsub : insert y (insert z Nimg) ⊆ G.neighborFinset x.val := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hwy | hw'
    · rw [hwy]
      exact (G.mem_neighborFinset x.val y).mpr hy
    · rcases Finset.mem_insert.mp hw' with hwz | hw''
      · rw [hwz]
        exact (G.mem_neighborFinset x.val z).mpr hz
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw''
        have hadj : (G.induce s).Adj x u :=
          ((G.induce s).mem_neighborFinset x u).mp hu
        exact (G.mem_neighborFinset x.val u.val).mpr (SimpleGraph.induce_adj.mp hadj)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hy_not_insert,
    Finset.card_insert_of_notMem hz_not, hcardN,
    G.card_neighborFinset_eq_degree x.val, ← hdeg] at hle
  omega


/-- In the exceptional case where `G[{v,w} ∪ A]` plus the edge `vw` is complete, produce
colourings of both pieces in which `v` and `w` have the same colour. -/
private lemma brooks_case2_exception {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ Δ) (hreg : ∀ x, G.degree x = Δ)
    {A : Set V} {v w : V}
    (hvA : v ∉ A) (hwA : w ∉ A) (hvne : v ≠ w) (hvw : ¬ G.Adj v w)
    (hAclosed : ∀ a ∈ A, ∀ b, G.Adj a b → b ≠ v → b ≠ w → b ∈ A)
    (_hBne : ∃ b : V, b ∉ A ∧ b ≠ v ∧ b ≠ w)
    (hneighBv : ∃ b : V, b ∉ A ∧ b ≠ v ∧ b ≠ w ∧ G.Adj v b)
    (hneighBw : ∃ b : V, b ∉ A ∧ b ≠ v ∧ b ≠ w ∧ G.Adj w b)
    [Fintype ↥({v, w} ∪ A : Set V)]
    (hfull : ∀ x y : ↥({v, w} ∪ A : Set V), x ≠ y →
      (G.induce ({v, w} ∪ A : Set V)).Adj x y ∨
        (x = ⟨v, by simp⟩ ∧ y = ⟨w, by simp⟩) ∨
        (x = ⟨w, by simp⟩ ∧ y = ⟨v, by simp⟩))
    (hcard : Fintype.card ↥({v, w} ∪ A : Set V) = Δ + 1) :
    G.Colorable Δ := by
  classical
  let s2 : Set V := (Aᶜ : Set V)
  let B : Set V := {z | z ∉ A ∧ z ≠ v ∧ z ≠ w}
  let G1 : SimpleGraph ↥({v, w} ∪ A : Set V) := G.induce ({v, w} ∪ A : Set V)
  let G2 : SimpleGraph ↥s2 := G.induce s2
  let H : SimpleGraph ↥B := G.induce B
  have : Fintype ↥s2 := Fintype.ofFinite ↥s2
  have : Fintype ↥B := Fintype.ofFinite ↥B
  let v1 : ↥({v, w} ∪ A : Set V) := ⟨v, by simp⟩
  let w1 : ↥({v, w} ∪ A : Set V) := ⟨w, by simp⟩
  let v2 : ↥s2 := ⟨v, by simpa [s2] using hvA⟩
  let w2 : ↥s2 := ⟨w, by simpa [s2] using hwA⟩
  have hvw1 : v1 ≠ w1 := fun h => hvne (congrArg Subtype.val h)
  have hnoab1 : ¬ G1.Adj v1 w1 := fun h => hvw (SimpleGraph.induce_adj.mp h)
  obtain ⟨xb, hxbA, hxbv, hxbw, hvxb⟩ := hneighBv
  obtain ⟨yb, hybA, hybv, hybw, hwyb⟩ := hneighBw
  let xH : ↥B := ⟨xb, ⟨hxbA, hxbv, hxbw⟩⟩
  let yH : ↥B := ⟨yb, ⟨hybA, hybv, hybw⟩⟩
  have hG3top_aux : (G1 ⊔ SimpleGraph.fromEdgeSet ({s(v1, w1)} : Set (Sym2 ↥({v, w} ∪ A : Set V)))) = ⊤ := by
    ext x y
    rw [SimpleGraph.top_adj]
    constructor
    · intro h
      exact (G1 ⊔ SimpleGraph.fromEdgeSet ({s(v1, w1)} : Set (Sym2 ↥({v, w} ∪ A : Set V)))).ne_of_adj h
    · intro hxy
      rcases hfull x y hxy with h | hp | hp
      · exact (adj_sup_fromEdgeSet_pair G1 v1 w1 hvw1 x y).mpr (Or.inl h)
      · rcases hp with ⟨hx, hy⟩
        rw [hx, hy]
        exact (adj_sup_fromEdgeSet_pair G1 v1 w1 hvw1 v1 w1).mpr
          (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · rcases hp with ⟨hx, hy⟩
        rw [hx, hy]
        exact (adj_sup_fromEdgeSet_pair G1 v1 w1 hvw1 w1 v1).mpr
          (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hdeg1v : G1.degree v1 = Δ - 1 := by
    let G3 := G1 ⊔ SimpleGraph.fromEdgeSet ({s(v1, w1)} : Set (Sym2 ↥({v, w} ∪ A : Set V)))
    have hG3top : G3 = ⊤ := hG3top_aux
    have hdegG3v : G3.degree v1 = Δ := by
      have huniv : G3.IsUniversal v1 := by
        intro x hne
        rw [hG3top]
        exact hne
      have hdeg := (SimpleGraph.degree_eq_card_sub_one (G := G3) v1).mpr huniv
      have hcard' : Fintype.card ↥({v, w} ∪ A : Set V) = Δ + 1 := hcard
      rw [hcard'] at hdeg
      omega
    have hadd := degree_add_edge_left (H := G1) (a := v1) (b := w1) hvw1 hnoab1
    change G3.degree v1 = G1.degree v1 + 1 at hadd
    omega
  have hdeg1w : G1.degree w1 = Δ - 1 := by
    let G3 := G1 ⊔ SimpleGraph.fromEdgeSet ({s(v1, w1)} : Set (Sym2 ↥({v, w} ∪ A : Set V)))
    have hG3top : G3 = ⊤ := hG3top_aux
    have hdegG3w : G3.degree w1 = Δ := by
      have huniv : G3.IsUniversal w1 := by
        intro x hne
        rw [hG3top]
        exact hne
      have hdeg := (SimpleGraph.degree_eq_card_sub_one (G := G3) w1).mpr huniv
      have hcard' : Fintype.card ↥({v, w} ∪ A : Set V) = Δ + 1 := hcard
      rw [hcard'] at hdeg
      omega
    have hadd := degree_add_edge_right (H := G1) (a := v1) (b := w1) hvw1 hnoab1
    change G3.degree w1 = G1.degree w1 + 1 at hadd
    omega
  have hxuniq : ∀ z ∈ B, G.Adj v z → z = xb := by
    intro z hzB hvz
    have hdegrel : G1.degree v1 + 1 = G.degree v1.val := by
      rw [hdeg1v, hreg v]
      omega
    have hxbS : xb ∉ ({v, w} ∪ A : Set V) := by
      intro h
      rcases h with hl | hr
      · rcases hl with hvx | hwx
        · exact hxbv hvx
        · exact hxbw hwx
      · exact hxbA hr
    have hzS : z ∉ ({v, w} ∪ A : Set V) := by
      intro h
      rcases h with hl | hr
      · rcases hl with hvz' | hwz'
        · exact hzB.2.1 hvz'
        · exact hzB.2.2 hwz'
      · exact hzB.1 hr
    exact (eq_of_neighbors_outside (G := G) (s := ({v, w} ∪ A : Set V)) (x := v1) (y := xb) (z := z)
      hdegrel hvxb hvz hxbS hzS).symm
  have hyuniq : ∀ z ∈ B, G.Adj w z → z = yb := by
    intro z hzB hwz
    have hdegrel : G1.degree w1 + 1 = G.degree w1.val := by
      rw [hdeg1w, hreg w]
      omega
    have hybS : yb ∉ ({v, w} ∪ A : Set V) := by
      intro h
      rcases h with hl | hr
      · rcases hl with hvy | hwy
        · exact hybv hvy
        · exact hybw hwy
      · exact hybA hr
    have hzS : z ∉ ({v, w} ∪ A : Set V) := by
      intro h
      rcases h with hl | hr
      · rcases hl with hvz' | hwz'
        · exact hzB.2.1 hvz'
        · exact hzB.2.2 hwz'
      · exact hzB.1 hr
    exact (eq_of_neighbors_outside (G := G) (s := ({v, w} ∪ A : Set V)) (x := w1) (y := yb) (z := z)
      hdegrel hwyb hwz hybS hzS).symm
  have hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hab
    exact hb.1 (hAclosed a ha b hab hb.2.1 hb.2.2)
  have hHcol : H.Colorable Δ := by
    rw [SimpleGraph.colorable_iff_forall_connectedComponent]
    intro c
    let cset : Set V := {z | ∃ hz : z ∈ B,
      H.connectedComponentMk ⟨z, hz⟩ = c}
    have hc_neigh : (∃ z : ↥B, H.connectedComponentMk z = c ∧ G.Adj v z.val) ∨
        (∃ z : ↥B, H.connectedComponentMk z = c ∧ G.Adj w z.val) := by
      have hstart : c.out.val ∈ cset := ⟨c.out.property, c.out_eq⟩
      have hend : v ∉ cset := by
        rintro ⟨hz, _⟩
        exact hz.2.1 rfl
      obtain ⟨p⟩ := hconn.preconnected c.out.val v
      obtain ⟨a, haS, haSup, b, hab, hbS, hbSup⟩ :=
        exists_adj_cross_of_walk p hstart hend
      have haB : a ∈ B := haS.1
      have haComp : H.connectedComponentMk ⟨a, haB⟩ = c := haS.2
      have hbB_contra : b ∈ B → b ∈ cset := by
        intro hbB
        have hadjH : H.Adj ⟨a, haB⟩ ⟨b, hbB⟩ := SimpleGraph.induce_adj.mpr hab
        have heq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadjH
        exact ⟨hbB, heq.symm.trans haComp⟩
      by_cases hbv : b = v
      · left
        exact ⟨⟨a, haB⟩, haComp, hbv ▸ hab.symm⟩
      · by_cases hbw : b = w
        · right
          exact ⟨⟨a, haB⟩, haComp, hbw ▸ hab.symm⟩
        · exfalso
          by_cases hbB : b ∈ B
          · exact (hbS (hbB_contra hbB)).elim
          · have hbA : b ∈ A := by
              by_contra hbA
              exact hbB ⟨hbA, hbv, hbw⟩
            exact (hAB b hbA a haB hab.symm).elim
    have hdeg_c : ∀ x : ↥c.supp, (H.induce c.supp).degree x ≤ Δ := by
      intro x
      calc (H.induce c.supp).degree x ≤ H.degree x.val :=
            degree_induce_le (G := H) c.supp x
        _ ≤ G.degree x.val.val := degree_induce_le (G := G) B x.val
        _ ≤ G.maxDegree := G.degree_le_maxDegree x.val.val
        _ ≤ Δ := hmax
    have hcconn : (H.induce c.supp).Connected := c.connected_toSimpleGraph
    rcases hc_neigh with ⟨z, hz, hvz⟩ | ⟨z, hz, hwz⟩
    · let cr : ↥c.supp := ⟨z, (SimpleGraph.ConnectedComponent.mem_supp_iff c z).mpr hz⟩
      have hroot_deg : (H.induce c.supp).degree cr < Δ := by
        have hz_out : v ∉ B := fun h => h.2.1 rfl
        have hdegH : H.degree z < G.degree z.val :=
          degree_induce_lt_of_neighbor_notMem (G := G) (s := B) z hvz.symm hz_out
        have hle1 : (H.induce c.supp).degree cr ≤ H.degree cr.val :=
          degree_induce_le (G := H) c.supp cr
        have hcr : cr.val = z := rfl
        rw [hcr] at hle1
        have hlt : H.degree z < Δ := by
          rw [hreg z.val] at hdegH
          exact hdegH
        exact lt_of_le_of_lt hle1 hlt
      exact exists_coloring_of_connected_low_degree hcconn hroot_deg hdeg_c
    · let cr : ↥c.supp := ⟨z, (SimpleGraph.ConnectedComponent.mem_supp_iff c z).mpr hz⟩
      have hroot_deg : (H.induce c.supp).degree cr < Δ := by
        have hz_out : w ∉ B := fun h => h.2.2 rfl
        have hdegH : H.degree z < G.degree z.val :=
          degree_induce_lt_of_neighbor_notMem (G := G) (s := B) z hwz.symm hz_out
        have hle1 : (H.induce c.supp).degree cr ≤ H.degree cr.val :=
          degree_induce_le (G := H) c.supp cr
        have hcr : cr.val = z := rfl
        rw [hcr] at hle1
        have hlt : H.degree z < Δ := by
          rw [hreg z.val] at hdegH
          exact hdegH
        exact lt_of_le_of_lt hle1 hlt
      exact exists_coloring_of_connected_low_degree hcconn hroot_deg hdeg_c
  obtain ⟨CH⟩ := hHcol
  obtain ⟨t, ht1, ht2⟩ := exists_color_ne_two hΔ (CH xH) (CH yH)
  let c2fun : ↥s2 → Fin Δ := fun z =>
    if hzv : z.val = v then t
    else if hzw : z.val = w then t
    else CH ⟨z.val, ⟨z.property, hzv, hzw⟩⟩
  have hc2_v : c2fun v2 = t := by simp [c2fun, v2]
  have hc2_w : c2fun w2 = t := by
    have hwv : w ≠ v := hvne.symm
    simp [c2fun, w2, hwv]
  have hc2_B : ∀ {z : ↥s2} (hzv : z.val ≠ v) (hzw : z.val ≠ w),
      c2fun z = CH ⟨z.val, ⟨z.property, hzv, hzw⟩⟩ := by
    intro z hzv hzw
    simp [c2fun, hzv, hzw]
  let C2 : G2.Coloring (Fin Δ) := SimpleGraph.Coloring.mk c2fun (by
    intro x y hxy
    have hxyG : G.Adj x.val y.val := SimpleGraph.induce_adj.mp hxy
    have hxney : x.val ≠ y.val := G.ne_of_adj hxyG
    by_cases hxv : x.val = v
    · have hyv : y.val ≠ v := fun h => hxney (hxv.trans h.symm)
      have hyw : y.val ≠ w := by
        intro hyw'
        apply hvw
        rw [← hxv, ← hyw']
        exact hxyG
      have hyB : y.val ∈ B := ⟨y.property, hyv, hyw⟩
      have hvY : G.Adj v y.val := hxv ▸ hxyG
      have hy_eq : y.val = xb := hxuniq y.val hyB hvY
      have hcoleq : c2fun x = t := by
        rw [show x = v2 from Subtype.ext hxv]; exact hc2_v
      have hcy : c2fun y = CH xH := by
        have hsub : (⟨y.val, ⟨y.property, hyv, hyw⟩⟩ : ↥B) = xH := Subtype.ext hy_eq
        rw [hc2_B hyv hyw, hsub]
      rw [hcoleq, hcy]
      exact ht1
    · by_cases hxw : x.val = w
      · have hyv : y.val ≠ v := by
          intro hyv'
          apply hvw
          have hwv : G.Adj w v := by
            have htmp := hxyG
            rw [hxw, hyv'] at htmp
            exact htmp
          exact hwv.symm
        have hyw : y.val ≠ w := fun h => hxney (hxw.trans h.symm)
        have hyB : y.val ∈ B := ⟨y.property, hyv, hyw⟩
        have hwY : G.Adj w y.val := hxw ▸ hxyG
        have hy_eq : y.val = yb := hyuniq y.val hyB hwY
        have hcoleq : c2fun x = t := by
          rw [show x = w2 from Subtype.ext hxw]; exact hc2_w
        have hcy : c2fun y = CH yH := by
          have hsub : (⟨y.val, ⟨y.property, hyv, hyw⟩⟩ : ↥B) = yH := Subtype.ext hy_eq
          rw [hc2_B hyv hyw, hsub]
        rw [hcoleq, hcy]
        exact ht2
      · by_cases hyv : y.val = v
        · have hxB : x.val ∈ B := ⟨x.property, hxv, hxw⟩
          have hvX : G.Adj v x.val := hyv ▸ hxyG.symm
          have hx_eq : x.val = xb := hxuniq x.val hxB hvX
          have hcy : c2fun y = t := by
            rw [show y = v2 from Subtype.ext hyv]; exact hc2_v
          have hcx : c2fun x = CH xH := by
            have hsub : (⟨x.val, ⟨x.property, hxv, hxw⟩⟩ : ↥B) = xH :=
              Subtype.ext hx_eq
            rw [hc2_B hxv hxw, hsub]
          rw [hcx, hcy]
          exact fun h => ht1 h.symm
        · by_cases hyw : y.val = w
          · have hxB : x.val ∈ B := ⟨x.property, hxv, hxw⟩
            have hwX : G.Adj w x.val := hyw ▸ hxyG.symm
            have hx_eq : x.val = yb := hyuniq x.val hxB hwX
            have hcy : c2fun y = t := by
              rw [show y = w2 from Subtype.ext hyw]; exact hc2_w
            have hcx : c2fun x = CH yH := by
              have hsub : (⟨x.val, ⟨x.property, hxv, hxw⟩⟩ : ↥B) = yH :=
                Subtype.ext hx_eq
              rw [hc2_B hxv hxw, hsub]
            rw [hcx, hcy]
            exact fun h => ht2 h.symm
          · have hxB : x.val ∈ B := ⟨x.property, hxv, hxw⟩
            have hyB : y.val ∈ B := ⟨y.property, hyv, hyw⟩
            have hHadj : H.Adj ⟨x.val, hxB⟩ ⟨y.val, hyB⟩ :=
              SimpleGraph.induce_adj.mpr hxyG
            rw [hc2_B hxv hxw, hc2_B hyv hyw]
            exact CH.valid hHadj)
  have hC2v : C2 v2 = t := hc2_v
  have hC2w : C2 w2 = t := hc2_w
  have hfull1 : ∀ x y : ↥({v, w} ∪ A : Set V), x ≠ y →
      ¬ ((x = v1 ∧ y = w1) ∨ (x = w1 ∧ y = v1)) → G1.Adj x y := by
    intro x y hxy hnotp
    rcases hfull x y hxy with h | hp | hp
    · exact h
    · exfalso; exact hnotp (Or.inl hp)
    · exfalso; exact hnotp (Or.inr hp)
  obtain ⟨C1, hC1same⟩ := colorable_complete_minus_edge (H := G1) hΔ hvw1
    (by simpa using hcard) hnoab1 hfull1
  let σ : Equiv.Perm (Fin Δ) := Equiv.swap (C1 v1) t
  let C1' : G1.Coloring (Fin Δ) :=
    SimpleGraph.Coloring.mk (fun z => σ (C1 z)) (fun h hEq =>
      C1.valid h (σ.injective hEq))
  have hC1v : C1' v1 = t := Equiv.swap_apply_left _ _
  have hC1w : C1' w1 = t := by
    change σ (C1 w1) = t
    rw [← hC1same]
    exact Equiv.swap_apply_left _ _
  exact colorable_of_two_pieces_pair (G := G) (A := A) (v := v) (w := w)
    hvA hwA hvne hvw hAclosed
    (show (G.induce ({v, w} ∪ A : Set V)).Coloring (Fin Δ) from C1')
    (show (G.induce (Aᶜ : Set V)).Coloring (Fin Δ) from C2)
    t t (by simpa [v1] using hC1v) (by simpa [w1] using hC1w)
    (by simpa [v2, s2] using hC2v) (by simpa [w2, s2] using hC2w)


/-- Case 2 of the inductive proof of Brooks' theorem: a nonadjacent pair whose deletion
disconnects the graph. -/
private lemma brooks_case2 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ Δ) (hreg : ∀ x, G.degree x = Δ)
    (hnocut : ∀ x : V, (G.induce ({x}ᶜ : Set V)).Connected)
    {n : ℕ} (hcardV : Fintype.card V ≤ n)
    (ih : ∀ m < n, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W ≤ m → H.Connected → H.maxDegree ≤ Δ →
      ¬ (H = ⊤ ∧ Fintype.card W = Δ + 1) → H.Colorable Δ)
    {v w : V} (hvne : v ≠ w) (hvw : ¬ G.Adj v w)
    (hdis : ¬ (G.induce ({v, w}ᶜ : Set V)).Connected) :
    G.Colorable Δ := by
  classical
  have hΔpos : 0 < Δ := by omega
  let G0 : SimpleGraph ↥({v, w}ᶜ : Set V) := G.induce ({v, w}ᶜ : Set V)
  have hdegv : G.degree v = Δ := hreg v
  have hnb_ne : (G.neighborFinset v).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree, hdegv]
    omega
  obtain ⟨yv, hyv_nb⟩ := hnb_ne
  have hyv_adj : G.Adj v yv := (G.mem_neighborFinset v yv).mp hyv_nb
  have hyv_ne_v : yv ≠ v := (G.ne_of_adj hyv_adj).symm
  have hyv_ne_w : yv ≠ w := fun h => hvw (h ▸ hyv_adj)
  have hne0 : Nonempty ↥({v, w}ᶜ : Set V) :=
    ⟨⟨yv, by simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or]; exact ⟨hyv_ne_v, hyv_ne_w⟩⟩⟩
  have hnotpre : ¬ G0.Preconnected := by
    intro hp
    exact hdis (by rw [SimpleGraph.connected_iff]; exact ⟨hp, hne0⟩)
  have hnotall : ¬ ∀ x y : ↥({v, w}ᶜ : Set V), G0.Reachable x y := by
    simpa [SimpleGraph.Preconnected, G0] using hnotpre
  push Not at hnotall
  obtain ⟨x0, y0, hnotreach⟩ := hnotall
  have hx0_mem : x0.val ≠ v ∧ x0.val ≠ w := by
    have h := x0.property
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact h
  have hy0_mem : y0.val ≠ v ∧ y0.val ≠ w := by
    have h := y0.property
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact h
  let C : G0.ConnectedComponent := G0.connectedComponentMk x0
  let A : Set V := {z | ∃ hz : z ∈ ({v, w}ᶜ : Set V),
    G0.connectedComponentMk ⟨z, hz⟩ = C}
  have hxA : x0.val ∈ A := ⟨x0.property, rfl⟩
  have hyA : y0.val ∉ A := by
    rintro ⟨hz, hcomp⟩
    apply hnotreach
    have heqsub : (⟨y0.val, hz⟩ : ↥({v, w}ᶜ : Set V)) = y0 := Subtype.ext rfl
    have hcomp' : G0.connectedComponentMk x0 = G0.connectedComponentMk y0 := by
      have h1 : G0.connectedComponentMk ⟨y0.val, hz⟩ = C := hcomp
      rw [heqsub] at h1
      exact h1.symm
    exact SimpleGraph.ConnectedComponent.exact hcomp'
  have hvA : v ∉ A := by
    rintro ⟨hz, _⟩
    have hv_mem : v ∈ ({v, w}ᶜ : Set V) := hz
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv_mem
    simp at hv_mem
  have hwA : w ∉ A := by
    rintro ⟨hz, _⟩
    have hw_mem : w ∈ ({v, w}ᶜ : Set V) := hz
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw_mem
    simp at hw_mem
  have hAclosed : ∀ a ∈ A, ∀ b, G.Adj a b → b ≠ v → b ≠ w → b ∈ A := by
    rintro a ⟨ha, hcomp⟩ b hab hbv hbw
    refine ⟨by simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or]; exact ⟨hbv, hbw⟩, ?_⟩
    have h0adj : G0.Adj ⟨a, ha⟩
        ⟨b, by simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          not_or]; exact ⟨hbv, hbw⟩⟩ := SimpleGraph.induce_adj.mpr hab
    have heqcomp := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h0adj
    exact heqcomp.symm.trans hcomp
  have hAconn : (G.induce A).Connected := by
    let f : C.toSimpleGraph →g (G.induce A) :=
      { toFun := fun z =>
          ⟨z.val.val, ⟨z.val.property, by
            have hz : z.val ∈ C.supp := z.property
            exact (SimpleGraph.ConnectedComponent.mem_supp_iff C z.val).mp hz⟩⟩
        map_rel' := by
          intro z1 z2 hz
          have h0 : G0.Adj z1.val z2.val := SimpleGraph.induce_adj.mp hz
          have hG : G.Adj z1.val.val z2.val.val := SimpleGraph.induce_adj.mp h0
          exact SimpleGraph.induce_adj.mpr hG }
    have hsurj : Function.Surjective f := by
      rintro ⟨u, hu⟩
      obtain ⟨hzu, hcomp⟩ := hu
      refine ⟨⟨⟨u, hzu⟩, ?_⟩, ?_⟩
      · exact (SimpleGraph.ConnectedComponent.mem_supp_iff C ⟨u, hzu⟩).mpr hcomp
      · exact Subtype.ext rfl
    exact C.connected_toSimpleGraph.map f hsurj
  have hneigh_v_A : ∃ a ∈ A, G.Adj v a := by
    obtain ⟨p, hp⟩ := exists_walk_avoiding_vertex (G := G) (z := w) (hnocut w)
      hx0_mem.2 hvne
    obtain ⟨a, haS, haSup, b, hab, hbS, hbSup⟩ :=
      exists_adj_cross_of_walk p hxA hvA
    have hbw : b ≠ w := hp b hbSup
    have hbv : b = v := by
      by_contra hbv
      exact hbS (hAclosed a haS b hab hbv hbw)
    subst hbv
    exact ⟨a, haS, hab.symm⟩
  have hneigh_w_A : ∃ a ∈ A, G.Adj w a := by
    obtain ⟨p, hp⟩ := exists_walk_avoiding_vertex (G := G) (z := v) (hnocut v)
      hx0_mem.1 hvne.symm
    obtain ⟨a, haS, haSup, b, hab, hbS, hbSup⟩ :=
      exists_adj_cross_of_walk p hxA hwA
    have hbv : b ≠ v := hp b hbSup
    have hbw : b = w := by
      by_contra hbw
      exact hbS (hAclosed a haS b hab hbv hbw)
    subst hbw
    exact ⟨a, haS, hab.symm⟩
  obtain ⟨av, havA, hvav⟩ := hneigh_v_A
  obtain ⟨aw, hawA, hwaw⟩ := hneigh_w_A
  have hBne : ∃ b : V, b ∉ A ∧ b ≠ v ∧ b ≠ w :=
    ⟨y0.val, hyA, hy0_mem.1, hy0_mem.2⟩
  let G1 : SimpleGraph ↥({v, w} ∪ A : Set V) := G.induce ({v, w} ∪ A : Set V)
  let G2 : SimpleGraph ↥(Aᶜ : Set V) := G.induce (Aᶜ : Set V)
  have hFS1 : Fintype ↥({v, w} ∪ A : Set V) := Fintype.ofFinite _
  have hFS2 : Fintype ↥(Aᶜ : Set V) := Fintype.ofFinite _
  have hG1conn : G1.Connected :=
    induce_union_two_connected hAconn hvA hwA havA hvav hawA hwaw
  have hG2conn : G2.Connected :=
    induce_compl_connected_of_closed_pair (G := G) (A := A) (v := v) (w := w)
      (hnocut v) (hnocut w) hAclosed hvA hwA hvne hBne
  let v1 : ↥({v, w} ∪ A : Set V) := ⟨v, by simp⟩
  let w1 : ↥({v, w} ∪ A : Set V) := ⟨w, by simp⟩
  let v2 : ↥(Aᶜ : Set V) := ⟨v, by simpa using hvA⟩
  let w2 : ↥(Aᶜ : Set V) := ⟨w, by simpa using hwA⟩
  have hvw1 : v1 ≠ w1 := fun h => hvne (congrArg Subtype.val h)
  have hvw2 : v2 ≠ w2 := fun h => hvne (congrArg Subtype.val h)
  have hneighBv : ∃ b : V, b ∉ A ∧ b ≠ v ∧ b ≠ w ∧ G.Adj v b := by
    obtain ⟨z, hzAdj⟩ := exists_adj_of_connected_ne hG2conn
      (x := ⟨y0.val, by simpa using hyA⟩) (y := v2)
      (by
        intro h
        have hy_val : y0.val = v := congrArg Subtype.val h
        exact hy0_mem.1 hy_val)
    have hzA : z.val ∉ A := z.property
    have hzv : z.val ≠ v := (G.ne_of_adj (SimpleGraph.induce_adj.mp hzAdj)).symm
    have hzw : z.val ≠ w := by
      intro h
      apply hvw
      have hG := SimpleGraph.induce_adj.mp hzAdj
      rwa [h] at hG
    exact ⟨z.val, hzA, hzv, hzw, SimpleGraph.induce_adj.mp hzAdj⟩
  have hneighBw : ∃ b : V, b ∉ A ∧ b ≠ v ∧ b ≠ w ∧ G.Adj w b := by
    obtain ⟨z, hzAdj⟩ := exists_adj_of_connected_ne hG2conn
      (x := ⟨y0.val, by simpa using hyA⟩) (y := w2)
      (by
        intro h
        have hy_val : y0.val = w := congrArg Subtype.val h
        exact hy0_mem.2 hy_val)
    have hzA : z.val ∉ A := z.property
    have hzw : z.val ≠ w := (G.ne_of_adj (SimpleGraph.induce_adj.mp hzAdj)).symm
    have hzv : z.val ≠ v := by
      intro h
      apply hvw
      have hG := SimpleGraph.induce_adj.mp hzAdj
      rw [h] at hG
      exact hG.symm
    exact ⟨z.val, hzA, hzv, hzw, SimpleGraph.induce_adj.mp hzAdj⟩
  obtain ⟨bV, hbVA, hbVv, hbVw, hvbV⟩ := hneighBv
  obtain ⟨bW, hbWA, hbWv, hbWw, hwbW⟩ := hneighBw
  have hdeg1v : G1.degree v1 < Δ := by
    have hout : bV ∉ ({v, w} ∪ A : Set V) := by
      rintro (hl | hr)
      · rcases hl with hv' | hw'
        · exact hbVv hv'
        · exact hbVw hw'
      · exact hbVA hr
    have hlt := degree_induce_lt_of_neighbor_notMem (G := G)
      (s := ({v, w} ∪ A : Set V)) v1 hvbV hout
    rw [hreg v] at hlt
    exact hlt
  have hdeg1w : G1.degree w1 < Δ := by
    have hout : bW ∉ ({v, w} ∪ A : Set V) := by
      rintro (hl | hr)
      · rcases hl with hv' | hw'
        · exact hbWv hv'
        · exact hbWw hw'
      · exact hbWA hr
    have hlt := degree_induce_lt_of_neighbor_notMem (G := G)
      (s := ({v, w} ∪ A : Set V)) w1 hwbW hout
    rw [hreg w] at hlt
    exact hlt
  have hdeg2v : G2.degree v2 < Δ := by
    have hout : av ∉ (Aᶜ : Set V) := fun h => h havA
    have hlt := degree_induce_lt_of_neighbor_notMem (G := G)
      (s := (Aᶜ : Set V)) v2 hvav hout
    rw [hreg v] at hlt
    exact hlt
  have hdeg2w : G2.degree w2 < Δ := by
    have hout : aw ∉ (Aᶜ : Set V) := fun h => h hawA
    have hlt := degree_induce_lt_of_neighbor_notMem (G := G)
      (s := (Aᶜ : Set V)) w2 hwaw hout
    rw [hreg w] at hlt
    exact hlt
  have hmax1 : G1.maxDegree ≤ Δ := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro x
    calc G1.degree x ≤ G.degree x.val := degree_induce_le _ x
      _ ≤ G.maxDegree := G.degree_le_maxDegree x.val
      _ ≤ Δ := hmax
  have hmax2 : G2.maxDegree ≤ Δ := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro x
    calc G2.degree x ≤ G.degree x.val := degree_induce_le _ x
      _ ≤ G.maxDegree := G.degree_le_maxDegree x.val
      _ ≤ Δ := hmax
  have hcard1_lt : Fintype.card ↥({v, w} ∪ A : Set V) < Fintype.card V := by
    refine card_subtype_lt_of_notMem (s := ({v, w} ∪ A : Set V)) (w := y0.val) ?_
    intro hmem
    rcases hmem with hl | hr
    · rcases hl with hv' | hw'
      · exact hy0_mem.1 hv'
      · exact hy0_mem.2 hw'
    · exact hyA hr
  have hcard2_lt : Fintype.card ↥(Aᶜ : Set V) < Fintype.card V := by
    refine card_subtype_lt_of_notMem (s := (Aᶜ : Set V)) (w := x0.val) ?_
    intro hmem
    exact hmem hxA
  let G3 : SimpleGraph ↥({v, w} ∪ A : Set V) :=
    G1 ⊔ SimpleGraph.fromEdgeSet ({s(v1, w1)} : Set (Sym2 ↥({v, w} ∪ A : Set V)))
  let G4 : SimpleGraph ↥(Aᶜ : Set V) :=
    G2 ⊔ SimpleGraph.fromEdgeSet ({s(v2, w2)} : Set (Sym2 ↥(Aᶜ : Set V)))
  have hG3conn : G3.Connected := hG1conn.mono le_sup_left
  have hG4conn : G4.Connected := hG2conn.mono le_sup_left
  have hnoab1 : ¬ G1.Adj v1 w1 := fun h => hvw (SimpleGraph.induce_adj.mp h)
  have hnoab2 : ¬ G2.Adj v2 w2 := fun h => hvw (SimpleGraph.induce_adj.mp h)
  have hmax3 : G3.maxDegree ≤ Δ :=
    maxDegree_add_edge_le hvw1 hmax1 hdeg1v hdeg1w
  have hmax4 : G4.maxDegree ≤ Δ :=
    maxDegree_add_edge_le hvw2 hmax2 hdeg2v hdeg2w
  by_cases hcomp3 : G3 = ⊤ ∧ Fintype.card ↥({v, w} ∪ A : Set V) = Δ + 1
  · obtain ⟨hG3top, hcard3⟩ := hcomp3
    have hfull3 : ∀ x y : ↥({v, w} ∪ A : Set V), x ≠ y →
        (G.induce ({v, w} ∪ A : Set V)).Adj x y ∨
          (x = ⟨v, by simp⟩ ∧ y = ⟨w, by simp⟩) ∨
          (x = ⟨w, by simp⟩ ∧ y = ⟨v, by simp⟩) := by
      intro x y hxy
      have hadjG3 : G3.Adj x y := by
        rw [hG3top]
        exact (SimpleGraph.top_adj x y).mpr hxy
      exact (adj_sup_fromEdgeSet_pair G1 v1 w1 hvw1 x y).mp hadjG3
    exact brooks_case2_exception (G := G) (Δ := Δ) hΔ hconn hmax hreg
      hvA hwA hvne hvw hAclosed hBne
      ⟨bV, hbVA, hbVv, hbVw, hvbV⟩ ⟨bW, hbWA, hbWv, hbWw, hwbW⟩ hfull3 hcard3
  · let Bset : Set V := {z | z ∉ A ∧ z ≠ v ∧ z ≠ w}
    have hBset_eq : ({v, w} ∪ Bset : Set V) = (Aᶜ : Set V) := by
      ext z
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Bset,
        Set.mem_ofPred_eq, Set.mem_compl_iff]
      constructor
      · rintro ((rfl | rfl) | ⟨hzA, _⟩)
        · exact hvA
        · exact hwA
        · exact hzA
      · intro hzAc
        by_cases hzv : z = v
        · exact Or.inl (Or.inl hzv)
        · by_cases hzw : z = w
          · exact Or.inl (Or.inr hzw)
          · exact Or.inr ⟨hzAc, hzv, hzw⟩
    by_cases hcomp4 : G4 = ⊤ ∧ Fintype.card ↥(Aᶜ : Set V) = Δ + 1
    · obtain ⟨hG4top, hcard4s2⟩ := hcomp4
      have hFB : Fintype ↥({v, w} ∪ Bset : Set V) := Fintype.ofFinite _
      have hcardB : Fintype.card ↥({v, w} ∪ Bset : Set V) = Δ + 1 := by
        rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by rw [hBset_eq]))]
        exact hcard4s2
      have hvB : v ∉ Bset := fun h => h.2.1 rfl
      have hwB : w ∉ Bset := fun h => h.2.2 rfl
      have hBclosed : ∀ a ∈ Bset, ∀ b, G.Adj a b → b ≠ v → b ≠ w → b ∈ Bset := by
        rintro a ⟨haA, hav, haw⟩ b hab hbv hbw
        refine ⟨?_, hbv, hbw⟩
        intro hbA
        exact haA (hAclosed b hbA a hab.symm hav haw)
      have hBne' : ∃ b : V, b ∉ Bset ∧ b ≠ v ∧ b ≠ w := by
        refine ⟨x0.val, ?_, hx0_mem.1, hx0_mem.2⟩
        intro hmem
        exact hmem.1 hxA
      have hav_v : av ≠ v := fun h => hvA (h ▸ havA)
      have hav_w : av ≠ w := fun h => hwA (h ▸ havA)
      have haw_v : aw ≠ v := fun h => hvA (h ▸ hawA)
      have haw_w : aw ≠ w := fun h => hwA (h ▸ hawA)
      have hneighBv' : ∃ b : V, b ∉ Bset ∧ b ≠ v ∧ b ≠ w ∧ G.Adj v b := by
        refine ⟨av, ?_, hav_v, hav_w, hvav⟩
        intro hmem
        exact hmem.1 havA
      have hneighBw' : ∃ b : V, b ∉ Bset ∧ b ≠ v ∧ b ≠ w ∧ G.Adj w b := by
        refine ⟨aw, ?_, haw_v, haw_w, hwaw⟩
        intro hmem
        exact hmem.1 hawA
      have hfull4 : ∀ x y : ↥({v, w} ∪ Bset : Set V), x ≠ y →
          (G.induce ({v, w} ∪ Bset : Set V)).Adj x y ∨
            (x = ⟨v, by simp⟩ ∧ y = ⟨w, by simp⟩) ∨
            (x = ⟨w, by simp⟩ ∧ y = ⟨v, by simp⟩) := by
        intro x y hxy
        have hx' : x.val ∈ (Aᶜ : Set V) := hBset_eq ▸ x.property
        have hy' : y.val ∈ (Aᶜ : Set V) := hBset_eq ▸ y.property
        let xA : ↥(Aᶜ : Set V) := ⟨x.val, hx'⟩
        let yA : ↥(Aᶜ : Set V) := ⟨y.val, hy'⟩
        have hadjG4 : G4.Adj xA yA := by
          rw [hG4top]
          refine (SimpleGraph.top_adj xA yA).mpr ?_
          intro h
          apply hxy
          apply Subtype.ext
          simpa [xA, yA] using congrArg Subtype.val h
        rcases (adj_sup_fromEdgeSet_pair G2 v2 w2 hvw2 xA yA).mp hadjG4 with h | hp | hp
        · left
          exact SimpleGraph.induce_adj.mpr (SimpleGraph.induce_adj.mp h)
        · rcases hp with ⟨hx, hy⟩
          right; left
          constructor
          · apply Subtype.ext
            simpa [xA, v2] using congrArg Subtype.val hx
          · apply Subtype.ext
            simpa [yA, w2] using congrArg Subtype.val hy
        · rcases hp with ⟨hx, hy⟩
          right; right
          constructor
          · apply Subtype.ext
            simpa [xA, w2] using congrArg Subtype.val hx
          · apply Subtype.ext
            simpa [yA, v2] using congrArg Subtype.val hy
      exact brooks_case2_exception (G := G) (Δ := Δ) hΔ hconn hmax hreg
        hvB hwB hvne hvw hBclosed hBne' hneighBv' hneighBw' hfull4 hcardB
    · have hcol3 : G3.Colorable Δ :=
        ih (Fintype.card ↥({v, w} ∪ A : Set V)) (lt_of_lt_of_le hcard1_lt hcardV)
          (H := G3) (le_refl _) hG3conn hmax3 hcomp3
      have hcol4 : G4.Colorable Δ :=
        ih (Fintype.card ↥(Aᶜ : Set V)) (lt_of_lt_of_le hcard2_lt hcardV)
          (H := G4) (le_refl _) hG4conn hmax4 hcomp4
      obtain ⟨C3⟩ := hcol3
      obtain ⟨C4⟩ := hcol4
      let C1 : G1.Coloring (Fin Δ) :=
        SimpleGraph.Coloring.mk (fun z => C3 z) (fun h => C3.valid ((le_sup_left : G1 ≤ G3) h))
      let C2 : G2.Coloring (Fin Δ) :=
        SimpleGraph.Coloring.mk (fun z => C4 z) (fun h => C4.valid ((le_sup_left : G2 ≤ G4) h))
      have hadjG3vw : G3.Adj v1 w1 :=
        (adj_sup_fromEdgeSet_pair G1 v1 w1 hvw1 v1 w1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hadjG4vw : G4.Adj v2 w2 :=
        (adj_sup_fromEdgeSet_pair G2 v2 w2 hvw2 v2 w2).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hC1ne : C1 v1 ≠ C1 w1 := by
        change C3 v1 ≠ C3 w1
        exact C3.valid hadjG3vw
      have hC2ne : C2 v2 ≠ C2 w2 := by
        change C4 v2 ≠ C4 w2
        exact C4.valid hadjG4vw
      let z0 : Fin Δ := ⟨0, by omega⟩
      let z1 : Fin Δ := ⟨1, by omega⟩
      have hz01 : z0 ≠ z1 := by
        intro h
        have hv := congrArg Fin.val h
        simp [z0, z1] at hv
      obtain ⟨C1', hC1v, hC1w⟩ :=
        exists_coloring_fix_two_colors (H := G1) C1 hC1ne hz01
      obtain ⟨C2', hC2v, hC2w⟩ :=
        exists_coloring_fix_two_colors (H := G2) C2 hC2ne hz01
      exact colorable_of_two_pieces_pair (G := G) (A := A) (v := v) (w := w)
        hvA hwA hvne hvw hAclosed C1' C2' z0 z1
        (by simpa [v1] using hC1v) (by simpa [w1] using hC1w)
        (by simpa [v2] using hC2v) (by simpa [w2] using hC2w)


/-- Auxiliary induction for Brooks' theorem (`Δ ≥ 3`): every connected graph of maximum
degree at most `Δ` is `Δ`-colourable unless it is `K_{Δ+1}`. -/
private theorem brooks_aux (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V ≤ n → G.Connected → G.maxDegree ≤ Δ →
      ¬ (G = ⊤ ∧ Fintype.card V = Δ + 1) → G.Colorable Δ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ G _ hcardV hconn hmax hnot
    classical
    by_cases hlow : ∃ r, G.degree r < Δ
    · obtain ⟨r, hr⟩ := hlow
      exact exists_coloring_of_connected_low_degree hconn hr
        (fun x => le_trans (G.degree_le_maxDegree x) hmax)
    · push Not at hlow
      have hreg : ∀ x, G.degree x = Δ := fun x =>
        le_antisymm (le_trans (G.degree_le_maxDegree x) hmax) (hlow x)
      by_cases hcut : ∃ v, ¬ (G.induce ({v}ᶜ : Set V)).Connected
      · obtain ⟨v, hvnot⟩ := hcut
        exact brooks_case1 G hΔ hconn hmax hreg hcardV ih hvnot
      · push Not at hcut
        have hGneTop : G ≠ ⊤ := by
          intro htop
          apply hnot
          constructor
          · exact htop
          · obtain ⟨v0⟩ := hconn.nonempty
            have hnb : G.neighborFinset v0 = Finset.univ.erase v0 := by
              ext x
              rw [G.mem_neighborFinset, Finset.mem_erase]
              constructor
              · intro h
                exact ⟨(G.ne_of_adj h).symm, Finset.mem_univ x⟩
              · intro h
                rw [htop]
                exact (SimpleGraph.top_adj v0 x).mpr (fun h' => h.1 h'.symm)
            have hdegG : (G.neighborFinset v0).card = G.degree v0 :=
              G.card_neighborFinset_eq_degree v0
            have hdegv : G.degree v0 = Δ := hreg v0
            have herase : (Finset.univ.erase v0).card = Fintype.card V - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ]
            rw [hnb, herase, hdegv] at hdegG
            have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v0⟩
            omega
        have hnoncomp := exists_not_adj_of_ne_top hGneTop
        by_cases hcase2 : ∃ v w : V, v ≠ w ∧ ¬ G.Adj v w ∧
            ¬ (G.induce ({v, w}ᶜ : Set V)).Connected
        · obtain ⟨v, w, hvne, hvw, hdis⟩ := hcase2
          exact brooks_case2 (G := G) (Δ := Δ) hΔ hconn hmax hreg hcut hcardV ih
            hvne hvw hdis
        · have hcase3 : ∀ x y : V, x ≠ y → ¬ G.Adj x y →
              (G.induce ({x, y}ᶜ : Set V)).Connected := by
            intro x y hxy hnadj
            by_contra hnot3
            exact hcase2 ⟨x, y, hxy, hnadj, hnot3⟩
          exact brooks_case3 (G := G) (Δ := Δ) hΔ hconn hmax hnoncomp hcase3


/-- A connected graph of maximum degree at most one is complete. -/
private lemma eq_top_of_connected_of_maxDegree_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hmax : G.maxDegree ≤ 1) : G = ⊤ := by
  classical
  ext x y
  rw [SimpleGraph.top_adj]
  constructor
  · intro h
    exact G.ne_of_adj h
  · intro hxy
    by_contra hn
    obtain ⟨p, hp⟩ := hconn.exists_isPath x y
    cases p with
    | nil => exact hxy rfl
    | cons hadj q =>
        rename_i w
        cases q with
        | nil => exact hn hadj
        | cons hadj2 q2 =>
            rename_i z
            have hp' := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons] at hp'
            have hxnot : x ∉ w :: q2.support := (List.nodup_cons.mp hp').1
            have hxw : x ≠ w := fun h => hxnot (by simp [h])
            have hxzne : x ≠ z := fun h =>
              hxnot (by rw [h]; exact List.mem_cons_of_mem w q2.start_mem_support)
            have htail := (List.nodup_cons.mp hp').2
            have hwz : w ≠ z := fun h =>
              (List.nodup_cons.mp htail).1 (by rw [h]; exact q2.start_mem_support)
            have hsub : ({x, z} : Finset V) ⊆ G.neighborFinset w := by
              intro u hu
              rw [G.mem_neighborFinset]
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact hadj.symm
              rw [Finset.mem_singleton.mp hu']
              exact hadj2
            have hcard : 2 ≤ (G.neighborFinset w).card := by
              calc 2 = ({x, z} : Finset V).card := by rw [Finset.card_pair hxzne]
                _ ≤ (G.neighborFinset w).card := Finset.card_le_card hsub
            have hdeg : (G.neighborFinset w).card = G.degree w :=
              G.card_neighborFinset_eq_degree w
            have := G.degree_le_maxDegree w
            omega


/-- A connected finite graph all of whose vertices have degree two, with an even number
of vertices, is 2-colourable. -/
private lemma colorable_two_of_connected_degree_two_of_even {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg2 : ∀ v, G.degree v = 2)
    (heven : Even (Fintype.card V)) : G.Colorable 2 := by
  classical
  have hcyc : G.IsCycles := by
    intro v hv
    have hcard : (G.neighborFinset v).card = 2 := by
      rw [G.card_neighborFinset_eq_degree]
      exact hdeg2 v
    rw [← G.coe_neighborFinset v, Set.ncard_coe_finset]
    exact hcard
  apply colorable_two_of_forall_isCycle_not_odd
  intro v q hq hqodd
  have hq_all : ∀ w, w ∈ q.support := by
    intro w
    have hclosed : ∀ x ∈ q.toSubgraph.verts, ∀ y, G.Adj x y →
        y ∈ q.toSubgraph.verts := by
      intro x hx y hxy
      have hsubadj : q.toSubgraph.Adj x y :=
        (SimpleGraph.Walk.IsCycle.adj_toSubgraph_iff_of_isCycles hq hcyc hx y).mpr hxy
      exact q.toSubgraph.edge_vert hsubadj.symm
    have hwalk : ∀ {x y : V} (p : G.Walk x y), x ∈ q.toSubgraph.verts →
        y ∈ q.toSubgraph.verts := by
      intro x y p
      induction p with
      | nil => intro hx; exact hx
      | cons hadj p ih =>
          intro hx
          exact ih (hclosed _ hx _ hadj)
    have hvS : v ∈ q.toSubgraph.verts := q.start_mem_verts_toSubgraph
    obtain ⟨p⟩ := hconn.preconnected v w
    exact (SimpleGraph.Walk.mem_verts_toSubgraph q).mp (hwalk p hvS)
  have hham : q.IsHamiltonianCycle :=
    (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support).mpr ⟨hq, hq_all⟩
  have hlen : q.length = Fintype.card V :=
    ((SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq).mp hham).2
  rw [hlen] at hqodd
  exact (Nat.not_odd_iff_even.mpr heven) hqodd


/-- Theorem 3.1 (Brooks 1941) (§3.1, p. 45): a connected simple graph that
is neither complete nor an odd cycle has a coloring with `Δ(Γ)` colors. -/
@[bretto "B3.1-thm" (page := 45) (status := proved) (fidelity := faithful) (note := "quoted (Brooks 1941); proved via induction on vertices with cut-vertex, 2-cut and greedy cases")]
theorem colorable_maxDegree_of_connected_of_ne_top_of_not_isOddCycleGraph
    {V : Type u} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (hconn : Γ.Connected) (hcomp : Γ ≠ ⊤) (hodd : ¬ IsOddCycleGraph Γ) :
    Γ.Colorable Γ.maxDegree := by
  classical
  by_cases h3 : 3 ≤ Γ.maxDegree
  · exact brooks_aux Γ.maxDegree h3 (Fintype.card V) Γ (le_refl _) hconn (le_refl _)
      (fun h => hcomp h.1)
  · by_cases h2 : Γ.maxDegree = 2
    · rw [h2]
      by_cases hall : ∀ v, Γ.degree v = 2
      · have hnotodd : ¬ Odd (Fintype.card V) := by
          intro ho
          exact hodd ⟨hconn, hall, ho⟩
        have heven : Even (Fintype.card V) := Nat.not_odd_iff_even.mp hnotodd
        exact colorable_two_of_connected_degree_two_of_even hconn hall heven
      · push Not at hall
        obtain ⟨r, hr⟩ := hall
        have hdeg : ∀ v, Γ.degree v ≤ 2 := fun v => by
          have := Γ.degree_le_maxDegree v
          omega
        have hrlt : Γ.degree r < 2 := by
          have := Γ.degree_le_maxDegree r
          omega
        exact exists_coloring_of_connected_low_degree hconn hrlt hdeg
    · have hle1 : Γ.maxDegree ≤ 1 := by omega
      exact (hcomp (eq_top_of_connected_of_maxDegree_le_one hconn hle1)).elim

end BrooksMain


namespace MultiHypergraph

section HypergraphGreedy

variable {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]

/-- Walk connectivity of a hypergraph translates to reachability in the simple graph on
its vertex finset joining pairs that share a hyperedge. -/
private lemma walkIn_reachable {H : MultiHypergraph V ι} {G : SimpleGraph ↥H.verts}
    (hG : ∀ x y : ↥H.verts, G.Adj x y ↔
      x ≠ y ∧ ∃ i, x.val ∈ H.edge i ∧ y.val ∈ H.edge i)
    {n : ℕ} {x y : V} (hw : H.WalkIn n x y) (hx : x ∈ H.verts) (hy : y ∈ H.verts) :
    G.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  induction hw with
  | zero x =>
      have hEq : (⟨x, hx⟩ : ↥H.verts) = ⟨x, hy⟩ := Subtype.ext rfl
      rw [hEq]
  | succ hstep hrest ih =>
      rename_i x0 y0 z0 n0
      obtain ⟨i, hxi, hyi⟩ := hstep
      have hyverts : y0 ∈ H.verts := H.edge_subset_verts i hyi
      have hcases : (⟨x0, hx⟩ : ↥H.verts) = ⟨y0, hyverts⟩ ∨
          G.Adj ⟨x0, hx⟩ ⟨y0, hyverts⟩ := by
        by_cases hval : x0 = y0
        · left; exact Subtype.ext hval
        · right
          rw [hG]
          exact ⟨fun hEq => hval (congrArg Subtype.val hEq), i, hxi, hyi⟩
      rcases hcases with hEq | hadj
      · rw [hEq]
        exact ih hyverts hy
      · exact hadj.reachable.trans (ih hyverts hy)

/-- In a connected hypergraph, if every star has size at most `k` and some root has
strictly smaller star size, then `H` has a `k`-colouring by greedy colouring in
decreasing distance from the root. -/
private lemma hypergraph_colorable_of_low_degree {H : MultiHypergraph V ι}
    {k : ℕ} (hk : 0 < k) (hconn : H.IsConnected)
    (hdeg : ∀ x ∈ H.verts, (H.star x).card ≤ k)
    {r : V} (hr : r ∈ H.verts) (hrdeg : (H.star r).card < k) :
    H.HasKColoring k := by
  classical
  let rel : ↥H.verts → ↥H.verts → Prop := fun x y =>
    ∃ i, x.val ∈ H.edge i ∧ y.val ∈ H.edge i
  let G : SimpleGraph ↥H.verts := SimpleGraph.fromRel rel
  have hGadj : ∀ x y : ↥H.verts, G.Adj x y ↔
      x ≠ y ∧ ∃ i, x.val ∈ H.edge i ∧ y.val ∈ H.edge i := by
    intro x y
    simp only [G, SimpleGraph.fromRel_adj, rel]
    constructor
    · rintro ⟨hne, ⟨i, hx, hy⟩ | ⟨i, hy, hx⟩⟩
      · exact ⟨hne, i, hx, hy⟩
      · exact ⟨hne, i, hx, hy⟩
    · rintro ⟨hne, i, hx, hy⟩
      exact ⟨hne, Or.inl ⟨i, hx, hy⟩⟩
  let rW : ↥H.verts := ⟨r, hr⟩
  have hGconn : G.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨rW, ?_⟩
    intro y
    obtain ⟨n, hn⟩ := hconn r hr y.val y.property
    exact walkIn_reachable hGadj hn hr y.property
  let edgeW : ι → Finset ↥H.verts := fun i =>
    Finset.univ.filter (fun x => x.val ∈ H.edge i)
  have hedgeW_card : ∀ i, (edgeW i).card = (H.edge i).card := by
    intro i
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro y hy
      refine ⟨⟨y, H.edge_subset_verts i hy⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
  have key : ∀ S : Finset ↥H.verts,
      ∃ c : ↥H.verts → Fin k, ∀ i, edgeW i ⊆ S → 1 < (edgeW i).card →
        ∃ x ∈ edgeW i, ∃ y ∈ edgeW i, c x ≠ c y := by
    intro S
    induction S using Finset.induction_on_max_value (fun x => -(G.dist rW x : ℤ)) with
    | empty =>
        refine ⟨fun _ => ⟨0, hk⟩, ?_⟩
        intro i hsub hcard
        have hempty : edgeW i = ∅ := Finset.subset_empty.mp hsub
        rw [hempty] at hcard
        simp at hcard
    | insert a S haS hfa ih =>
        obtain ⟨c, hc⟩ := ih
        let Dcol : Finset (Fin k) := Finset.univ.filter fun t =>
          ∃ i, a ∈ edgeW i ∧ (edgeW i).erase a ⊆ S ∧
            1 < (edgeW i).card ∧
            ∃ x ∈ (edgeW i).erase a, ∀ y ∈ (edgeW i).erase a, c y = t
        have hex_w : ∀ t : ↥Dcol,
            ∃ i, a ∈ edgeW i ∧ (edgeW i).erase a ⊆ S ∧
              1 < (edgeW i).card ∧
              ∃ x ∈ (edgeW i).erase a, ∀ y ∈ (edgeW i).erase a, c y = t.val := by
          intro t
          exact (Finset.mem_filter.mp t.property).2
        choose f hf using hex_w
        have hinj : Function.Injective f := by
          intro t1 t2 heq
          by_contra hne
          have hvalne : t1.val ≠ t2.val := fun h => hne (Subtype.ext h)
          obtain ⟨x, hx, hmono⟩ := (hf t1).2.2.2
          have h1 : c x = t1.val := hmono x hx
          have hx2 : x ∈ (edgeW (f t2)).erase a := by
            rw [← heq]; exact hx
          obtain ⟨x2, hx2mem, hmono2⟩ := (hf t2).2.2.2
          have h2 : c x = t2.val := hmono2 x hx2
          exact hvalne (h1.symm.trans h2)
        have hDcard : Dcol.card ≤ k - 1 := by
          by_cases har : a = rW
          · have hle := Finset.card_le_card_of_injOn f
              (s := (Finset.univ : Finset ↥Dcol)) (t := H.star a.val)
              (fun t _ => by
                have hai := (hf t).1
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (Finset.mem_filter.mp hai).2⟩)
              (fun t1 _ t2 _ hfg => hinj hfg)
            rw [Finset.card_univ, Fintype.card_coe] at hle
            have hstar : (H.star a.val).card ≤ k - 1 := by
              have h1 := hdeg a.val a.property
              have h2 : (H.star a.val).card < k := by
                rw [har]; exact hrdeg
              omega
            exact le_trans hle hstar
          · have hneq : rW ≠ a := fun h => har h.symm
            obtain ⟨p, hp⟩ := hGconn.exists_walk_length_eq_dist rW a
            have hpnotnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hneq
            let y : ↥H.verts := p.penultimate
            have hadjG0 : G.Adj y a := p.adj_penultimate hpnotnil
            have hadjG : G.Adj a y := hadjG0.symm
            have hadjVal := (hGadj a y).mp hadjG
            have hy_ne_a : y ≠ a := hadjVal.1.symm
            have hdist_lt : G.dist rW y < G.dist rW a := by
              calc G.dist rW y ≤ p.dropLast.length := G.dist_le p.dropLast
                _ = p.length - 1 := SimpleGraph.Walk.length_dropLast p
                _ = G.dist rW a - 1 := by rw [hp]
                _ < G.dist rW a := by
                  have hpos : 0 < G.dist rW a := hGconn.pos_dist_of_ne hneq
                  omega
            have hy_notin : y ∉ insert a S := by
              intro hyins
              rcases Finset.mem_insert.mp hyins with hya | hyS
              · exact hy_ne_a hya
              · have hle := hfa y hyS
                have hle' : -(G.dist rW y : ℤ) ≤ -(G.dist rW a : ℤ) := hle
                omega
            obtain ⟨_, i0, hai0, hyi0⟩ := hadjVal
            have hnotsub : ¬ edgeW i0 ⊆ insert a S := by
              intro hsub
              have hyedge : y ∈ edgeW i0 :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi0⟩
              exact hy_notin (hsub hyedge)
            have hi0star : i0 ∈ H.star a.val :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai0⟩
            have hle := Finset.card_le_card_of_injOn f
              (s := (Finset.univ : Finset ↥Dcol))
              (t := (H.star a.val).erase i0)
              (fun t _ => by
                have ht := hf t
                have hai : a ∈ edgeW (f t) := ht.1
                have hsub : (edgeW (f t)).erase a ⊆ S := ht.2.1
                have hcard : 1 < (edgeW (f t)).card := ht.2.2.1
                have hx := ht.2.2.2
                have hne_i0 : f t ≠ i0 := by
                  intro hii
                  apply hnotsub
                  rw [← hii]
                  intro z hz
                  by_cases hza : z = a
                  · rw [hza]; exact Finset.mem_insert_self a S
                  · exact Finset.mem_insert_of_mem
                      (hsub (Finset.mem_erase.mpr ⟨hza, hz⟩))
                exact Finset.mem_erase.mpr ⟨hne_i0,
                  Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hai).2⟩⟩)
              (fun t1 _ t2 _ hfg => hinj hfg)
            rw [Finset.card_univ, Fintype.card_coe] at hle
            have herase : ((H.star a.val).erase i0).card = (H.star a.val).card - 1 :=
              Finset.card_erase_of_mem hi0star
            have hle2 : (H.star a.val).card ≤ k := hdeg a.val a.property
            have hpos : 0 < (H.star a.val).card := Finset.card_pos.mpr ⟨i0, hi0star⟩
            omega
        have hDlt : Dcol.card < k := by omega
        have hex_t : ∃ t : Fin k, t ∉ Dcol := by
          by_contra hcon
          push Not at hcon
          have hsub : (Finset.univ : Finset (Fin k)) ⊆ Dcol := fun t _ => hcon t
          have hle := Finset.card_le_card hsub
          rw [Finset.card_univ, Fintype.card_fin] at hle
          omega
        obtain ⟨t, htD⟩ := hex_t
        refine ⟨Function.update c a t, ?_⟩
        intro i hsub hcard
        by_cases hai : a ∈ edgeW i
        · -- edges completed at `a`
          have herase_sub : (edgeW i).erase a ⊆ S := by
            intro z hz
            obtain ⟨hza, hzi⟩ := Finset.mem_erase.mp hz
            rcases Finset.mem_insert.mp (hsub hzi) with h | h
            · exact absurd h hza
            · exact h
          by_cases hmono : ∀ y ∈ (edgeW i).erase a, ∀ z ∈ (edgeW i).erase a,
              c y = c z
          · -- the colour is forbidden at `a`
            have hnonempty : ((edgeW i).erase a).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hai]
              omega
            obtain ⟨x0, hx0⟩ := hnonempty
            have htDmem : c x0 ∈ Dcol := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              exact ⟨i, hai, herase_sub, hcard, x0, hx0,
                fun y hy => hmono y hy x0 hx0⟩
            have hne_t : t ≠ c x0 := fun h => htD (h ▸ htDmem)
            refine ⟨a, hai, x0, (Finset.mem_erase.mp hx0).2, ?_⟩
            have hx0ne : x0 ≠ a := (Finset.mem_erase.mp hx0).1
            rw [Function.update_self, Function.update_of_ne hx0ne]
            exact hne_t
          · push Not at hmono
            obtain ⟨y, hy, z, hz, hyz⟩ := hmono
            have hyne : y ≠ a := (Finset.mem_erase.mp hy).1
            have hzne : z ≠ a := (Finset.mem_erase.mp hz).1
            refine ⟨y, (Finset.mem_erase.mp hy).2, z, (Finset.mem_erase.mp hz).2, ?_⟩
            rw [Function.update_of_ne hyne, Function.update_of_ne hzne]
            exact hyz
        · -- edge not touching `a` is contained in `S`
          have hsubS : edgeW i ⊆ S := by
            intro z hz
            rcases Finset.mem_insert.mp (hsub hz) with hza | hzS
            · exact absurd (hza ▸ hz) hai
            · exact hzS
          obtain ⟨x, hx, y, hy, hxy⟩ := hc i hsubS hcard
          have hxa : x ≠ a := fun h => hai (h ▸ hx)
          have hya : y ≠ a := fun h => hai (h ▸ hy)
          refine ⟨x, hx, y, hy, ?_⟩
          rw [Function.update_of_ne hxa, Function.update_of_ne hya]
          exact hxy
  obtain ⟨c, hc⟩ := key Finset.univ
  let cV : V → Fin k := fun x =>
    if hx : x ∈ H.verts then c ⟨x, hx⟩ else ⟨0, hk⟩
  refine ⟨cV, ?_⟩
  intro i hi
  have hcardW : 1 < (edgeW i).card := by
    rw [hedgeW_card]; exact hi
  have hsub : edgeW i ⊆ Finset.univ := Finset.subset_univ _
  obtain ⟨x, hx, y, hy, hxy⟩ := hc i hsub hcardW
  have hxval : x.val ∈ H.edge i := (Finset.mem_filter.mp hx).2
  have hyval : y.val ∈ H.edge i := (Finset.mem_filter.mp hy).2
  refine ⟨x.val, hxval, y.val, hyval, ?_⟩
  have hcx : cV x.val = c x := by simp [cV, x.property]
  have hcy : cV y.val = c y := by simp [cV, y.property]
  rw [hcx, hcy]
  exact hxy


/-- Vertices reachable from `r` in a hypergraph: the vertex set of its connected component. -/
private noncomputable def reachComponent (H : MultiHypergraph V ι) (r : V) : Finset V := by
  classical
  exact H.verts.filter (fun y => ∃ n, H.WalkIn n r y)

omit [DecidableEq V] in
private lemma mem_reachComponent {H : MultiHypergraph V ι} {r y : V} :
    y ∈ reachComponent H r ↔ y ∈ H.verts ∧ ∃ n, H.WalkIn n r y := by
  classical
  simp [reachComponent]

omit [DecidableEq V] in
private lemma reachComponent_subset_verts (H : MultiHypergraph V ι) (r : V) :
    reachComponent H r ⊆ H.verts := by
  intro y hy
  rw [mem_reachComponent] at hy
  exact hy.1

omit [DecidableEq V] in
private lemma r_mem_reachComponent {H : MultiHypergraph V ι} {r : V} (hr : r ∈ H.verts) :
    r ∈ reachComponent H r := by
  rw [mem_reachComponent]
  exact ⟨hr, 0, WalkIn.zero r⟩

omit [DecidableEq V] in
private lemma reachComponent_eq_of_walkIn {H : MultiHypergraph V ι} {r z : V} {n : ℕ}
    (h : H.WalkIn n r z) : reachComponent H r = reachComponent H z := by
  ext y
  rw [mem_reachComponent, mem_reachComponent]
  constructor
  · rintro ⟨hy, m, hry⟩
    exact ⟨hy, n + m, h.symm.append hry⟩
  · rintro ⟨hy, m, hzy⟩
    exact ⟨hy, n + m, h.append hzy⟩

omit [DecidableEq V] in
private lemma edge_subset_reachComponent_of_mem {H : MultiHypergraph V ι} {r z : V} {i : ι}
    (hz : z ∈ H.edge i) (hzC : z ∈ reachComponent H r) :
    H.edge i ⊆ reachComponent H r := by
  intro y hy
  rw [mem_reachComponent] at hzC ⊢
  obtain ⟨_, n, hn⟩ := hzC
  have hstep : H.WalkIn 1 z y := WalkIn.succ ⟨i, hz, hy⟩ (WalkIn.zero y)
  exact ⟨H.edge_subset_verts i hy, n + 1, hn.append hstep⟩

/-- Restriction of a hypergraph to the edges contained in a vertex set `C`. -/
private def restrictTo (H : MultiHypergraph V ι) (C : Finset V) :
    MultiHypergraph V {i : ι // H.edge i ⊆ C} where
  verts := C
  edge i := H.edge i.val
  edge_subset_verts i := i.property

private lemma restrictTo_walkIn_of_mem {H : MultiHypergraph V ι} {C : Finset V}
    (hclosed : ∀ i, (∃ z ∈ H.edge i, z ∈ C) → H.edge i ⊆ C) :
    ∀ {n : ℕ} {x y : V}, H.WalkIn n x y → x ∈ C → y ∈ C →
      (restrictTo H C).WalkIn n x y := by
  intro n x y hw
  induction hw with
  | zero x =>
      intro hx hy
      exact WalkIn.zero x
  | succ hstep hrest ih =>
      intro hx hy
      rename_i x0 y0 z0 n0
      obtain ⟨i, hxi, hyi⟩ := hstep
      have hsub : H.edge i ⊆ C := hclosed i ⟨x0, hxi, hx⟩
      have hyC : y0 ∈ C := hsub hyi
      have hstep' : ∃ j : {i : ι // H.edge i ⊆ C},
          x0 ∈ H.edge j.val ∧ y0 ∈ H.edge j.val :=
        ⟨⟨i, hsub⟩, hxi, hyi⟩
      exact WalkIn.succ hstep' (ih hyC hy)

/-- A vertex set is edge-properly coloured if every edge contained in it with at least
two vertices is nonmonochromatic. -/
private def EdgeProperOn (H : MultiHypergraph V ι) (k : ℕ) (C : Finset V)
    (c : V → Fin k) : Prop :=
  ∀ i, H.edge i ⊆ C → 1 < (H.edge i).card →
    ∃ x ∈ H.edge i, ∃ y ∈ H.edge i, c x ≠ c y

omit [DecidableEq V] in
/-- If every connected component of `H` has an edge-proper `k`-colouring, then `H`
itself has a `k`-colouring (by patching the chosen colourings on disjoint components). -/
private lemma hasKColoring_of_local_colorings {H : MultiHypergraph V ι} {k : ℕ}
    (hk : 0 < k)
    (h : ∀ r ∈ H.verts, ∃ c : V → Fin k,
      EdgeProperOn H k (reachComponent H r) c) :
    H.HasKColoring k := by
  classical
  let pick : Finset V → (V → Fin k) := fun C =>
    if hC : ∃ c : V → Fin k, EdgeProperOn H k C c then
      Classical.choose hC
    else fun _ => ⟨0, hk⟩
  have hpick : ∀ C, (∃ c : V → Fin k, EdgeProperOn H k C c) →
      EdgeProperOn H k C (pick C) := by
    intro C hC
    simp only [pick, dite_eq_left hC]
    exact Classical.choose_spec hC
  let c : V → Fin k := fun x => pick (reachComponent H x) x
  refine ⟨c, ?_⟩
  intro i hi
  have hne : (H.edge i).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, hr⟩ := hne
  have hrverts := H.edge_subset_verts i hr
  obtain ⟨cf, hcf⟩ := h r hrverts
  have hproper := hpick (reachComponent H r) ⟨cf, hcf⟩
  have hCsub : H.edge i ⊆ reachComponent H r :=
    edge_subset_reachComponent_of_mem hr (r_mem_reachComponent hrverts)
  obtain ⟨x, hx, y, hy, hxy⟩ := hproper i hCsub hi
  refine ⟨x, hx, y, hy, ?_⟩
  have hxeq : reachComponent H x = reachComponent H r := by
    apply reachComponent_eq_of_walkIn (n := 1) (r := x) (z := r)
    exact WalkIn.succ ⟨i, hx, hr⟩ (WalkIn.zero r)
  have hyeq : reachComponent H y = reachComponent H r := by
    apply reachComponent_eq_of_walkIn (n := 1) (r := y) (z := r)
    exact WalkIn.succ ⟨i, hy, hr⟩ (WalkIn.zero r)
  change pick (reachComponent H x) x ≠ pick (reachComponent H y) y
  rw [hxeq, hyeq]
  exact hxy

end HypergraphGreedy

section HypergraphBrooks

variable {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V] [DecidableEq ι]

/-- Delete a vertex `y` from a hypergraph, keeping the non-singleton traces of
the incident hyperedges (the induced subhypergraph on `H.verts.erase y`). -/
private def deleteVertex (H : MultiHypergraph V ι) (y : V) :
    MultiHypergraph V {i : ι // i ∈ H.inducedIndices (H.verts.erase y)} :=
  H.induced (H.verts.erase y) (Finset.erase_subset _ _)

omit [DecidableEq ι] in
private lemma deleteVertex_edge_eq (H : MultiHypergraph V ι) (y : V)
    (i : {i : ι // i ∈ H.inducedIndices (H.verts.erase y)}) :
    (deleteVertex H y).edge i = H.edge i.val ∩ H.verts.erase y := rfl

omit [DecidableEq ι] in
private lemma inducedIndices_erase_card_ge_two {H : MultiHypergraph V ι} {y : V}
    (hloop : ∀ i, ¬ H.IsLoop i) {i : ι}
    (hi : i ∈ H.inducedIndices (H.verts.erase y)) :
    2 ≤ (H.edge i ∩ H.verts.erase y).card := by
  have hf := (Finset.mem_filter.mp hi).2
  rcases hf.2 with h1 | h2
  · exfalso
    exact hloop i h1
  · exact h2

private lemma deleteVertex_isLinear {H : MultiHypergraph V ι} (hlin : H.IsLinear)
    (hloop : ∀ i, ¬ H.IsLoop i) (y : V) : (deleteVertex H y).IsLinear := by
  constructor
  · intro i j hij
    apply Subtype.ext
    by_contra hne
    have hi2 : 2 ≤ (H.edge i.val ∩ H.verts.erase y).card :=
      inducedIndices_erase_card_ge_two hloop i.property
    have hsub_inter : (H.edge i.val ∩ H.verts.erase y) ⊆
        H.edge i.val ∩ H.edge j.val := by
      intro x hx
      have hx' : x ∈ H.edge j.val ∩ H.verts.erase y := hij hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx').1⟩
    have h2 : 2 ≤ (H.edge i.val ∩ H.edge j.val).card :=
      le_trans hi2 (Finset.card_le_card hsub_inter)
    have hle := hlin.2 i.val j.val hne
    omega
  · intro i j hne
    have hij : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    refine le_trans (Finset.card_le_card ?_) (hlin.2 i.val j.val hij)
    intro x hx
    have hx1 := Finset.mem_inter.mp (Finset.mem_inter.mp hx).1
    have hx2 := Finset.mem_inter.mp (Finset.mem_inter.mp hx).2
    exact Finset.mem_inter.mpr ⟨hx1.1, hx2.1⟩

omit [DecidableEq ι] in
private lemma deleteVertex_isLoopFree {H : MultiHypergraph V ι}
    (hloop : ∀ i, ¬ H.IsLoop i) (y : V) :
    ∀ j, ¬ (deleteVertex H y).IsLoop j := by
  intro j hj
  have hge := inducedIndices_erase_card_ge_two hloop j.property
  have hcard : ((deleteVertex H y).edge j).card = 1 := hj
  rw [deleteVertex_edge_eq] at hcard
  omega

private lemma star_card_le_of_induced {H : MultiHypergraph V ι} {V' : Finset V}
    (hV' : V' ⊆ H.verts) (x : V) :
    ((H.induced V' hV').star x).card ≤ (H.star x).card := by
  classical
  let H' := H.induced V' hV'
  have hsub : (H'.star x).image (fun j : {i : ι // i ∈ H.inducedIndices V'} => j.val) ⊆
      H.star x := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hxedge : x ∈ H'.edge j := (Finset.mem_filter.mp hj).2
    have hxorig : x ∈ H.edge j.val := (Finset.mem_inter.mp hxedge).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxorig⟩
  have hcardeq : ((H'.star x).image (fun j : {i : ι // i ∈ H.inducedIndices V'} => j.val)).card =
      (H'.star x).card := by
    rw [Finset.card_image_of_injOn]
    intro a _ b _ h
    exact Subtype.ext h
  rw [← hcardeq]
  exact Finset.card_le_card hsub

private lemma maxStarCard_induced_le {H : MultiHypergraph V ι} {V' : Finset V}
    (hV' : V' ⊆ H.verts) :
    (H.induced V' hV').maxStarCard ≤ H.maxStarCard := by
  unfold maxStarCard
  apply Finset.sup_le
  intro x hx
  have hxV : x ∈ V' := hx
  calc ((H.induced V' hV').star x).card ≤ (H.star x).card :=
        star_card_le_of_induced hV' x
    _ ≤ H.verts.sup (fun x => (H.star x).card) :=
        Finset.le_sup (f := fun x => (H.star x).card) (hV' hxV)

private lemma maxStarCard_deleteVertex_le (H : MultiHypergraph V ι) (y : V) :
    (deleteVertex H y).maxStarCard ≤ H.maxStarCard :=
  maxStarCard_induced_le (Finset.erase_subset _ _)

private lemma deleteVertex_star_le (H : MultiHypergraph V ι) (y x : V) :
    ((deleteVertex H y).star x).card ≤ (H.star x).card :=
  star_card_le_of_induced (Finset.erase_subset _ _) x

/-- Extend a `k`-colouring of `H \ {y}` to `H` when `y` lies in a hyperedge of
size at least three: only ordinary pair-edges through `y` can forbid colours at
`y`, and there are at most `|star y| - 1` of them. -/
private lemma hasKColoring_extend_of_deleteVertex {H : MultiHypergraph V ι} {k : ℕ}
    (hk : 0 < k) (hloop : ∀ i, ¬ H.IsLoop i) {y : V} {i0 : ι}
    (hyi0 : y ∈ H.edge i0) (hcard0 : 3 ≤ (H.edge i0).card)
    (hdeg : (H.star y).card ≤ k)
    (hD : (deleteVertex H y).HasKColoring k) : H.HasKColoring k := by
  classical
  obtain ⟨c, hc⟩ := hD
  let F : Finset (Fin k) := Finset.univ.filter fun t =>
    ∃ i, y ∈ H.edge i ∧ (H.edge i).card = 2 ∧
      ∀ x ∈ H.edge i, x ≠ y → c x = t
  have hex_w : ∀ t : ↥F, ∃ i, y ∈ H.edge i ∧ (H.edge i).card = 2 ∧
      ∀ x ∈ H.edge i, x ≠ y → c x = t.val := fun t =>
    (Finset.mem_filter.mp t.property).2
  choose f hf using hex_w
  have hinj : Function.Injective f := by
    intro t1 t2 heq
    have h1 := hf t1
    have h2 := hf t2
    have hcard : (H.edge (f t1)).card = 2 := h1.2.1
    have hyedge := h1.1
    have herasecard : ((H.edge (f t1)).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem hyedge, hcard]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < ((H.edge (f t1)).erase y).card)
    have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
    have hxe : x ∈ H.edge (f t1) := (Finset.mem_erase.mp hx).2
    have hxe2 : x ∈ H.edge (f t2) := by
      rw [← heq]; exact hxe
    have c1 : c x = t1.val := h1.2.2 x hxe hxy
    have c2 : c x = t2.val := h2.2.2 x hxe2 hxy
    exact Subtype.ext (c1.symm.trans c2)
  have hi0star : i0 ∈ H.star y :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi0⟩
  have hFcard : F.card ≤ k - 1 := by
    have hle := Finset.card_le_card_of_injOn f
      (s := (Finset.univ : Finset ↥F)) (t := (H.star y).erase i0)
      (fun t _ => by
        have h1 := (hf t).1
        have hcard := (hf t).2.1
        have hne : f t ≠ i0 := by
          intro h
          rw [h] at hcard
          omega
        exact Finset.mem_erase.mpr ⟨hne,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)
      (fun t1 _ t2 _ hfg => hinj hfg)
    rw [Finset.card_univ, Fintype.card_coe] at hle
    have herase : ((H.star y).erase i0).card = (H.star y).card - 1 :=
      Finset.card_erase_of_mem hi0star
    omega
  have hex_t : ∃ t : Fin k, t ∉ F := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (Fin k)) ⊆ F := fun t _ => hcon t
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨t, htF⟩ := hex_t
  let c' : V → Fin k := Function.update c y t
  refine ⟨c', ?_⟩
  intro i hi
  by_cases hyi : y ∈ H.edge i
  · have hcardge : 2 ≤ (H.edge i).card := by
      have hpos : 0 < (H.edge i).card := Finset.card_pos.mpr ⟨y, hyi⟩
      have hne1 : (H.edge i).card ≠ 1 := fun h => hloop i h
      omega
    by_cases hcard2 : (H.edge i).card = 2
    · have herasecard : ((H.edge i).erase y).card = 1 := by
        rw [Finset.card_erase_of_mem hyi, hcard2]
      have hposerase : 0 < ((H.edge i).erase y).card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hposerase
      have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
      have hxe : x ∈ H.edge i := (Finset.mem_erase.mp hx).2
      have hxt : c x ≠ t := by
        intro hcx
        apply htF
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hyi, hcard2, ?_⟩
        intro z hz hzy
        have hzmem : z ∈ (H.edge i).erase y := Finset.mem_erase.mpr ⟨hzy, hz⟩
        have hzx : z = x := Finset.card_le_one.mp (le_of_eq herasecard) z hzmem x hx
        rw [hzx]; exact hcx
      refine ⟨y, hyi, x, hxe, ?_⟩
      simp only [c', Function.update_self, Function.update_of_ne hxy]
      exact fun h => hxt h.symm
    · have hcard3 : 3 ≤ (H.edge i).card := by omega
      have htrace_subs : H.edge i ∩ H.verts.erase y = (H.edge i).erase y := by
        ext x
        constructor
        · intro hx
          obtain ⟨hxe, hxe'⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxe').1, hxe⟩
        · intro hx
          have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
          have hxe := (Finset.mem_erase.mp hx).2
          refine Finset.mem_inter.mpr ⟨hxe, Finset.mem_erase.mpr ⟨hxy,
            H.edge_subset_verts i hxe⟩⟩
      have htracecard : 2 ≤ (H.edge i ∩ H.verts.erase y).card := by
        rw [htrace_subs, Finset.card_erase_of_mem hyi]; omega
      have hmem : i ∈ H.inducedIndices (H.verts.erase y) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inr htracecard⟩
        exact Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 2) htracecard)
      let j : {i : ι // i ∈ H.inducedIndices (H.verts.erase y)} := ⟨i, hmem⟩
      have hDedge : (deleteVertex H y).edge j = H.edge i ∩ H.verts.erase y := rfl
      have hproper := hc j (by rw [hDedge]; exact htracecard)
      obtain ⟨x, hx, z, hz, hxz⟩ := hproper
      rw [hDedge] at hx hz
      have hx' := Finset.mem_inter.mp hx
      have hz' := Finset.mem_inter.mp hz
      have hxne : x ≠ y := (Finset.mem_erase.mp hx'.2).1
      have hzne : z ≠ y := (Finset.mem_erase.mp hz'.2).1
      refine ⟨x, hx'.1, z, hz'.1, ?_⟩
      change Function.update c y t x ≠ Function.update c y t z
      rw [Function.update_of_ne hxne, Function.update_of_ne hzne]
      exact hxz
  · -- edge does not contain `y`: it is an edge of `H \ {y}`
    have hsub : H.edge i ⊆ H.verts.erase y := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxy => hyi (hxy ▸ hx),
        H.edge_subset_verts i hx⟩
    have htrace : H.edge i ∩ H.verts.erase y = H.edge i :=
      Finset.inter_eq_left.mpr hsub
    have htracecard : 2 ≤ (H.edge i ∩ H.verts.erase y).card := by
      rw [htrace]; omega
    have hmem : i ∈ H.inducedIndices (H.verts.erase y) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inr htracecard⟩
      exact Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℕ) < 2) htracecard)
    let j : {i : ι // i ∈ H.inducedIndices (H.verts.erase y)} := ⟨i, hmem⟩
    have hDedge : (deleteVertex H y).edge j = H.edge i ∩ H.verts.erase y := rfl
    have hproper := hc j (by rw [hDedge]; exact htracecard)
    obtain ⟨x, hx, z, hz, hxz⟩ := hproper
    rw [hDedge, htrace] at hx hz
    have hxy : x ≠ y := (Finset.mem_erase.mp (hsub hx)).1
    have hzy : z ≠ y := (Finset.mem_erase.mp (hsub hz)).1
    refine ⟨x, hx, z, hz, ?_⟩
    change Function.update c y t x ≠ Function.update c y t z
    rw [Function.update_of_ne hxy, Function.update_of_ne hzy]
    exact hxz


omit [DecidableEq ι] in
private lemma mem_inducedIndices_of_card_ge_two {H : MultiHypergraph V ι} {V' : Finset V}
    {i : ι} (h : 2 ≤ (H.trace V' i).card) :
    i ∈ H.inducedIndices V' := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inr h⟩
  exact Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℕ) < 2) h)

omit [DecidableEq ι] [DecidableEq V] in
private lemma reachComponent_mem_of_mem {H : MultiHypergraph V ι} {x z : V}
    (hz : z ∈ reachComponent H x) :
    reachComponent H z = reachComponent H x := by
  rw [mem_reachComponent] at hz
  obtain ⟨_, n, hn⟩ := hz
  exact (reachComponent_eq_of_walkIn hn).symm

omit [DecidableEq ι] in
private lemma deleteVertex_trace_eq_erase {H : MultiHypergraph V ι} {y : V}
    {i : ι} (_hyi : y ∈ H.edge i) (_hyverts : y ∈ H.verts) :
    H.trace (H.verts.erase y) i = (H.edge i).erase y := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxe, hxe'⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxe').1, hxe⟩
  · intro hx
    have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
    have hxe : x ∈ H.edge i := (Finset.mem_erase.mp hx).2
    exact Finset.mem_inter.mpr ⟨hxe, Finset.mem_erase.mpr ⟨hxy,
      H.edge_subset_verts i hxe⟩⟩

/-- Connected components of the induced hypergraph obtained by deleting `y`,
represented as vertex finsets. -/
private noncomputable def componentPieces (H : MultiHypergraph V ι) (y : V) : Finset (Finset V) :=
  (deleteVertex H y).verts.image (fun r => reachComponent (deleteVertex H y) r)

omit [DecidableEq ι] in
private lemma componentPieces_subset_verts (H : MultiHypergraph V ι) {y : V}
    (hy : y ∈ H.verts) {C : Finset V} (hC : C ∈ componentPieces H y) :
    insert y C ⊆ H.verts := by
  intro z hz
  rcases Finset.mem_insert.mp hz with hzy | hzC
  · rw [hzy]
    exact hy
  · obtain ⟨r, hr, hCeq⟩ := Finset.mem_image.mp hC
    have hz' : z ∈ reachComponent (deleteVertex H y) r := by
      rw [← hCeq] at hzC
      exact hzC
    have hzD : z ∈ (deleteVertex H y).verts :=
      reachComponent_subset_verts (deleteVertex H y) r hz'
    exact (Finset.mem_erase.mp hzD).2

omit [DecidableEq ι] in
/-- Combine colourings on the pieces obtained by deleting a vertex `y`: each
piece is the induced subhypergraph on `{y} ∪ C`, where `C` runs over the
connected components of `H \ {y}`.  The pieces agree on the colour of `y`. -/
private lemma hasKColoring_of_piece_colorings {H : MultiHypergraph V ι} {k : ℕ}
    (hk : 0 < k) {y : V} (hy : y ∈ H.verts)
    (hpiece : ∀ C (hC : C ∈ componentPieces H y),
      ∃ c : V → Fin k, c y = ⟨0, hk⟩ ∧
        (H.induced (insert y C)
          (componentPieces_subset_verts H hy hC)).IsKColoring c) :
    H.HasKColoring k := by
  classical
  let D := deleteVertex H y
  let pieces : Finset (Finset V) := componentPieces H y
  have hpiece' : ∀ C (hC : C ∈ pieces),
      ∃ c : V → Fin k, c y = ⟨0, hk⟩ ∧
        (H.induced (insert y C)
          (componentPieces_subset_verts H hy hC)).IsKColoring c := by
    intro C hC
    exact hpiece C hC
  let pieceColor : Finset V → V → Fin k := fun C =>
    if hC : C ∈ pieces then Classical.choose (hpiece' C hC) else fun _ => ⟨0, hk⟩
  have hpieceColor : ∀ C (hC : C ∈ pieces),
      pieceColor C y = ⟨0, hk⟩ ∧
        (H.induced (insert y C)
          (componentPieces_subset_verts H hy hC)).IsKColoring (pieceColor C) := by
    intro C hC
    simp only [pieceColor, dite_eq_left hC]
    exact Classical.choose_spec (hpiece' C hC)
  have hDverts : D.verts = H.verts.erase y := rfl
  have hmem_pieces : ∀ x ∈ H.verts, x ≠ y → reachComponent D x ∈ pieces := by
    intro x hx hxy
    exact Finset.mem_image.mpr
      ⟨x, by rw [hDverts]; exact Finset.mem_erase.mpr ⟨hxy, hx⟩, rfl⟩
  let c : V → Fin k := fun x =>
    if hx : x ∈ H.verts then
      if hxy : x = y then ⟨0, hk⟩
      else pieceColor (reachComponent D x) x
    else ⟨0, hk⟩
  have hc_zero : c y = ⟨0, hk⟩ := by simp [c, hy]
  have hc_D : ∀ x ∈ D.verts, c x = pieceColor (reachComponent D x) x := by
    intro x hx
    have hx' := hx
    rw [hDverts] at hx'
    have hxy : x ≠ y := (Finset.mem_erase.mp hx').1
    have hxH : x ∈ H.verts := (Finset.mem_erase.mp hx').2
    simp only [c, dite_eq_left hxH, dite_eq_right hxy]
  have hc_comp : ∀ (C : Finset V) (hC : C ∈ pieces) {z : V}, z ∈ C →
      c z = pieceColor C z := by
    intro C hC z hz
    obtain ⟨r, hr, hCeq⟩ := Finset.mem_image.mp hC
    have hz' : z ∈ reachComponent D r := by
      rw [← hCeq] at hz
      exact hz
    have hzD : z ∈ D.verts := reachComponent_subset_verts D r hz'
    have hzcomp : reachComponent D z = C := by
      rw [reachComponent_mem_of_mem hz', hCeq]
    rw [hc_D z hzD, hzcomp]
  have hcomp_of_edge : ∀ {i : ι} (hyi : y ∈ H.edge i) {x : V},
      x ∈ H.edge i → x ≠ y →
      H.edge i ⊆ insert y (reachComponent D x) := by
    intro i hyi x hxe hxy z hze
    by_cases hzy : z = y
    · exact Finset.mem_insert.mpr (Or.inl hzy)
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      have hxD : x ∈ D.verts := by
        rw [hDverts]
        exact Finset.mem_erase.mpr ⟨hxy, H.edge_subset_verts i hxe⟩
      have hzD : z ∈ D.verts := by
        rw [hDverts]
        exact Finset.mem_erase.mpr ⟨hzy, H.edge_subset_verts i hze⟩
      by_cases hzx : z = x
      · rw [hzx]
        exact r_mem_reachComponent hxD
      · have hxmem : x ∈ H.trace (H.verts.erase y) i := by
          rw [deleteVertex_trace_eq_erase hyi (H.edge_subset_verts i hyi)]
          exact Finset.mem_erase.mpr ⟨hxy, hxe⟩
        have hzmem : z ∈ H.trace (H.verts.erase y) i := by
          rw [deleteVertex_trace_eq_erase hyi (H.edge_subset_verts i hyi)]
          exact Finset.mem_erase.mpr ⟨hzy, hze⟩
        have htracecard : 2 ≤ (H.trace (H.verts.erase y) i).card := by
          have hsub : ({x, z} : Finset V) ⊆ H.trace (H.verts.erase y) i := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hxmem
            · rw [Finset.mem_singleton.mp hw']; exact hzmem
          have hcard2 : ({x, z} : Finset V).card = 2 :=
            Finset.card_pair (fun h => hzx h.symm)
          calc 2 = ({x, z} : Finset V).card := hcard2.symm
            _ ≤ _ := Finset.card_le_card hsub
        have hmem : i ∈ H.inducedIndices (H.verts.erase y) :=
          mem_inducedIndices_of_card_ge_two htracecard
        let j : {i : ι // i ∈ H.inducedIndices (H.verts.erase y)} := ⟨i, hmem⟩
        have hDedge : D.edge j = H.trace (H.verts.erase y) i := rfl
        have hxDj : x ∈ D.edge j := by rw [hDedge]; exact hxmem
        have hzDj : z ∈ D.edge j := by rw [hDedge]; exact hzmem
        have hstep : D.WalkIn 1 x z :=
          WalkIn.succ ⟨j, hxDj, hzDj⟩ (WalkIn.zero z)
        have heq := reachComponent_eq_of_walkIn hstep
        rw [heq]
        exact r_mem_reachComponent hzD
  refine ⟨c, ?_⟩
  intro i hi
  have hne : (H.edge i).Nonempty := Finset.card_pos.mp (by omega)
  by_cases hyi : y ∈ H.edge i
  · have hpos_erase : 0 < ((H.edge i).erase y).card := by
      rw [Finset.card_erase_of_mem hyi]; omega
    obtain ⟨x, hxerase⟩ := Finset.card_pos.mp hpos_erase
    have hxy : x ≠ y := (Finset.mem_erase.mp hxerase).1
    have hxe : x ∈ H.edge i := (Finset.mem_erase.mp hxerase).2
    let C := reachComponent D x
    have hCpiece : C ∈ pieces :=
      hmem_pieces x (H.edge_subset_verts i hxe) hxy
    have hsub : H.edge i ⊆ insert y C := hcomp_of_edge hyi hxe hxy
    have htrace_eq : H.trace (insert y C) i = H.edge i :=
      Finset.inter_eq_left.mpr hsub
    have hmemI : i ∈ H.inducedIndices (insert y C) := by
      apply mem_inducedIndices_of_card_ge_two
      rw [htrace_eq]; omega
    let j : {i : ι // i ∈ H.inducedIndices (insert y C)} := ⟨i, hmemI⟩
    have hPedge : (H.induced (insert y C)
        (componentPieces_subset_verts H hy hCpiece)).edge j = H.edge i := by
      change H.trace (insert y C) i = H.edge i
      exact htrace_eq
    have hproper := (hpieceColor C hCpiece).2 j (by rw [hPedge]; exact hi)
    obtain ⟨u, hu, v, hv, huv⟩ := hproper
    rw [hPedge] at hu hv
    have hcu : c u = pieceColor C u := by
      rcases Finset.mem_insert.mp (hsub hu) with huy | huC
      · have hcu' : c u = ⟨0, hk⟩ := by rw [huy]; exact hc_zero
        have hpu : pieceColor C u = ⟨0, hk⟩ := by rw [huy]; exact (hpieceColor C hCpiece).1
        rw [hcu', hpu]
      · exact hc_comp C hCpiece huC
    have hcv : c v = pieceColor C v := by
      rcases Finset.mem_insert.mp (hsub hv) with hvy | hvC
      · have hcv' : c v = ⟨0, hk⟩ := by rw [hvy]; exact hc_zero
        have hpv : pieceColor C v = ⟨0, hk⟩ := by rw [hvy]; exact (hpieceColor C hCpiece).1
        rw [hcv', hpv]
      · exact hc_comp C hCpiece hvC
    exact ⟨u, hu, v, hv, by rw [hcu, hcv]; exact huv⟩
  · have hsubD : H.edge i ⊆ D.verts := by
      intro x hx
      rw [hDverts]
      exact Finset.mem_erase.mpr ⟨fun hxy => hyi (hxy ▸ hx), H.edge_subset_verts i hx⟩
    obtain ⟨r, hr⟩ := hne
    have hrD : r ∈ D.verts := hsubD hr
    let C := reachComponent D r
    have hCpiece : C ∈ pieces := Finset.mem_image.mpr ⟨r, hrD, rfl⟩
    have hsubC : H.edge i ⊆ C := by
      intro z hz
      have hzD : z ∈ D.verts := hsubD hz
      have htrace : H.trace (H.verts.erase y) i = H.edge i := by
        apply Finset.inter_eq_left.mpr
        intro w hw
        exact Finset.mem_erase.mpr
          ⟨fun hwy => hyi (hwy ▸ hw), H.edge_subset_verts i hw⟩
      have htracecard : 2 ≤ (H.trace (H.verts.erase y) i).card := by
        rw [htrace]; omega
      have hmem : i ∈ H.inducedIndices (H.verts.erase y) :=
        mem_inducedIndices_of_card_ge_two htracecard
      let j : {i : ι // i ∈ H.inducedIndices (H.verts.erase y)} := ⟨i, hmem⟩
      have hDedge : D.edge j = H.edge i := by
        change H.trace (H.verts.erase y) i = H.edge i
        exact htrace
      have hrj : r ∈ D.edge j := by rw [hDedge]; exact hr
      have hzj : z ∈ D.edge j := by rw [hDedge]; exact hz
      have hstep : D.WalkIn 1 r z :=
        WalkIn.succ ⟨j, hrj, hzj⟩ (WalkIn.zero z)
      have heq := reachComponent_eq_of_walkIn hstep
      change z ∈ reachComponent D r
      rw [heq]
      exact r_mem_reachComponent hzD
    have hsub : H.edge i ⊆ insert y C :=
      fun z hz => Finset.mem_insert.mpr (Or.inr (hsubC hz))
    have htrace_eq : H.trace (insert y C) i = H.edge i :=
      Finset.inter_eq_left.mpr hsub
    have hmemI : i ∈ H.inducedIndices (insert y C) := by
      apply mem_inducedIndices_of_card_ge_two
      rw [htrace_eq]; omega
    let j : {i : ι // i ∈ H.inducedIndices (insert y C)} := ⟨i, hmemI⟩
    have hPedge : (H.induced (insert y C)
        (componentPieces_subset_verts H hy hCpiece)).edge j = H.edge i := by
      change H.trace (insert y C) i = H.edge i
      exact htrace_eq
    have hproper := (hpieceColor C hCpiece).2 j (by rw [hPedge]; exact hi)
    obtain ⟨u, hu, v, hv, huv⟩ := hproper
    rw [hPedge] at hu hv
    have huC : u ∈ C := hsubC hu
    have hvC : v ∈ C := hsubC hv
    have hcu : c u = pieceColor C u := hc_comp C hCpiece huC
    have hcv : c v = pieceColor C v := hc_comp C hCpiece hvC
    exact ⟨u, hu, v, hv, by rw [hcu, hcv]; exact huv⟩


private lemma eq_pair_of_card_two {s : Finset V} {x y : V} (hcard : s.card = 2)
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) : s = {x, y} := by
  have hsub : s ⊆ {x, y} := by
    intro z hz
    by_cases hzx : z = x
    · exact Finset.mem_insert.mpr (Or.inl hzx)
    · have hzmem : z ∈ s.erase x := Finset.mem_erase.mpr ⟨hzx, hz⟩
      have hcarder : (s.erase x).card = 1 := by
        rw [Finset.card_erase_of_mem hx, hcard]
      have hyer : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      have hzy : z = y := Finset.card_le_one.mp (le_of_eq hcarder) z hzmem y hyer
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hzy))
  have hpair : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hpair, hcard])

/-- For a hypergraph all of whose edges have cardinality two, the ordinary
simple graph whose edges are those pairs. -/
private def edgeGraph (H : MultiHypergraph V ι) : SimpleGraph ↥H.verts where
  Adj x y := x ≠ y ∧ ∃ i, H.edge i = {x.val, y.val}
  symm := ⟨fun x y h => by
    rcases h with ⟨hne, i, hi⟩
    exact ⟨hne.symm, i, by rw [hi, Finset.pair_comm]⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

omit [DecidableEq ι] in
private lemma edgeGraph_adj (H : MultiHypergraph V ι) (x y : ↥H.verts) :
    (edgeGraph H).Adj x y ↔ x ≠ y ∧ ∃ i, H.edge i = {x.val, y.val} :=
  Iff.rfl

omit [DecidableEq ι] in
private lemma edgeGraph_connected {H : MultiHypergraph V ι}
    (hcard2 : ∀ i, (H.edge i).card = 2) (hconn : H.IsConnected)
    (hne : H.verts.Nonempty) : (edgeGraph H).Connected := by
  classical
  obtain ⟨r, hr⟩ := hne
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨r, hr⟩, ?_⟩
  intro y
  obtain ⟨n, hn⟩ := hconn r hr y.val y.property
  refine walkIn_reachable (H := H) (G := edgeGraph H) ?_ hn hr y.property
  intro x z
  constructor
  · rintro ⟨hne', i, hi⟩
    exact ⟨hne', i, by rw [hi]; simp, by rw [hi]; simp⟩
  · rintro ⟨hne', i, hx, hz⟩
    exact ⟨hne', i, eq_pair_of_card_two (hcard2 i) hx hz
      (fun h => hne' (Subtype.ext h))⟩

omit [DecidableEq ι] in
private lemma edgeGraph_degree_eq_star {H : MultiHypergraph V ι}
    [DecidableRel (edgeGraph H).Adj]
    (hlin : H.IsLinear) (hcard2 : ∀ i, (H.edge i).card = 2)
    (x : ↥H.verts) :
    (edgeGraph H).degree x = (H.star x.val).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hwit : ∀ y : ↥H.verts, y ∈ (edgeGraph H).neighborFinset x →
      ∃ i, H.edge i = {x.val, y.val} := by
    intro y hy
    have hadj : (edgeGraph H).Adj x y := by
      rwa [SimpleGraph.mem_neighborFinset] at hy
    exact hadj.2
  have hmem : ∀ (y : ↥H.verts) (hy : y ∈ (edgeGraph H).neighborFinset x),
      Classical.choose (hwit y hy) ∈ H.star x.val := by
    intro y hy
    have hspec := Classical.choose_spec (hwit y hy)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hspec]; exact Finset.mem_insert_self _ _
  refine Finset.card_bij (fun y hy => Classical.choose (hwit y hy)) ?_ ?_ ?_
  · intro y hy
    exact hmem y hy
  · intro y1 hy1 y2 hy2 heq
    have h1 := Classical.choose_spec (hwit y1 hy1)
    have h2 := Classical.choose_spec (hwit y2 hy2)
    have hpairEq : ({x.val, y1.val} : Finset V) = {x.val, y2.val} := by
      rw [← h1, ← h2, heq]
    have hy1mem : y1.val ∈ ({x.val, y2.val} : Finset V) := by
      have : y1.val ∈ ({x.val, y1.val} : Finset V) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rwa [hpairEq] at this
    have hadj1 : (edgeGraph H).Adj x y1 := by
      rwa [SimpleGraph.mem_neighborFinset] at hy1
    have hne1' : y1.val ≠ x.val := fun h => hadj1.1 (Subtype.ext h.symm)
    rcases Finset.mem_insert.mp hy1mem with h | h
    · exact absurd h hne1'
    · exact Subtype.ext (Finset.mem_singleton.mp h)
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    have hpos_erase : 0 < ((H.edge i).erase x.val).card := by
      rw [Finset.card_erase_of_mem hi', hcard2 i]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos_erase
    have hyx : y ≠ x.val := (Finset.mem_erase.mp hy).1
    have hye : y ∈ H.edge i := (Finset.mem_erase.mp hy).2
    have hyverts : y ∈ H.verts := H.edge_subset_verts i hye
    let yW : ↥H.verts := ⟨y, hyverts⟩
    have hpair : H.edge i = {x.val, y} :=
      eq_pair_of_card_two (hcard2 i) hi' hye (fun h => hyx h.symm)
    have hadj : (edgeGraph H).Adj x yW := by
      refine ⟨fun h => hyx (congrArg Subtype.val h.symm), i, ?_⟩
      exact hpair
    have hyneigh : yW ∈ (edgeGraph H).neighborFinset x :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
    refine ⟨yW, hyneigh, ?_⟩
    have hspec := Classical.choose_spec (hwit yW hyneigh)
    have hEqEdge : H.edge (Classical.choose (hwit yW hyneigh)) = H.edge i := by
      rw [hspec, hpair]
    exact hlin.1 (Classical.choose (hwit yW hyneigh)) i (le_of_eq hEqEdge)

omit [DecidableEq ι] in
private lemma edgeGraph_maxDegree_eq_maxStarCard {H : MultiHypergraph V ι}
    [DecidableRel (edgeGraph H).Adj]
    (hlin : H.IsLinear) (hcard2 : ∀ i, (H.edge i).card = 2) :
    (edgeGraph H).maxDegree = H.maxStarCard := by
  classical
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro x
    rw [edgeGraph_degree_eq_star hlin hcard2 x]
    exact Finset.le_sup (f := fun x => (H.star x).card) x.property
  · unfold maxStarCard
    apply Finset.sup_le
    intro x hx
    rw [← edgeGraph_degree_eq_star hlin hcard2 ⟨x, hx⟩]
    exact SimpleGraph.degree_le_maxDegree (G := edgeGraph H) ⟨x, hx⟩

omit [DecidableEq ι] in
private lemma edgeGraph_eq_top_iff {H : MultiHypergraph V ι} :
    edgeGraph H = ⊤ ↔ H.IsCompleteGraph := by
  constructor
  · intro htop x hx y hy hxy
    have hne : (⟨x, hx⟩ : ↥H.verts) ≠ ⟨y, hy⟩ := fun h => hxy (Subtype.ext_iff.mp h)
    have hadj : (edgeGraph H).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      rw [htop]
      exact hne
    exact hadj.2
  · intro hcomp
    ext x y
    constructor
    · intro hadj
      exact hadj.1
    · intro hxy
      obtain ⟨i, hi⟩ := hcomp x.val x.property y.val y.property
        (fun h => hxy (Subtype.ext h))
      exact ⟨hxy, i, hi⟩

omit [DecidableEq ι] in
private lemma hasKColoring_of_edgeGraph_colorable {H : MultiHypergraph V ι} {k : ℕ}
    (hk : 0 < k) (hcard2 : ∀ i, (H.edge i).card = 2)
    (hcol : (edgeGraph H).Colorable k) : H.HasKColoring k := by
  classical
  obtain ⟨C⟩ := hcol
  let c : V → Fin k := fun x =>
    if hx : x ∈ H.verts then C ⟨x, hx⟩ else ⟨0, hk⟩
  refine ⟨c, ?_⟩
  intro i hi
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp (hcard2 i)
  have hxe : x ∈ H.edge i := by rw [hset]; simp
  have hye : y ∈ H.edge i := by rw [hset]; simp
  have hxverts : x ∈ H.verts := H.edge_subset_verts i hxe
  have hyverts : y ∈ H.verts := H.edge_subset_verts i hye
  have hadj : (edgeGraph H).Adj ⟨x, hxverts⟩ ⟨y, hyverts⟩ := by
    refine ⟨fun h => hxy (Subtype.ext_iff.mp h), i, ?_⟩
    exact hset
  have hnecol := C.valid hadj
  refine ⟨x, hxe, y, hye, ?_⟩
  have hcx : c x = C ⟨x, hxverts⟩ := by simp [c, hxverts]
  have hcy : c y = C ⟨y, hyverts⟩ := by simp [c, hyverts]
  rw [hcx, hcy]
  exact hnecol



private lemma star_of_complete_deleteVertex {H : MultiHypergraph V ι} {k : ℕ}
    {y : V}
    (hk : 0 < k) (hreg : ∀ x ∈ H.verts, (H.star x).card = k)
    (hcompD : (deleteVertex H y).IsCompleteGraph)
    (hcardD : (deleteVertex H y).verts.card = k + 1)
    {x : V} (hx : x ∈ (deleteVertex H y).verts) :
    ((deleteVertex H y).star x).card = k ∧
      ((deleteVertex H y).star x).image (fun j => j.val) = H.star x := by
  classical
  let D := deleteVertex H y
  have hDverts : D.verts = H.verts.erase y := rfl
  have hx' := hx
  rw [hDverts] at hx'
  have hxH : x ∈ H.verts := (Finset.mem_erase.mp hx').2
  let zs : Finset V := D.verts.erase x
  have hzscard : zs.card = k := by
    rw [Finset.card_erase_of_mem hx, hcardD]
    omega
  have hwit : ∀ z ∈ zs,
      ∃ j : {i : ι // i ∈ H.inducedIndices (H.verts.erase y)},
        D.edge j = {x, z} := by
    intro z hz
    obtain ⟨hzx, hzD⟩ := Finset.mem_erase.mp hz
    exact hcompD x hx z hzD (fun h => hzx h.symm)
  have hzsne : zs.Nonempty := Finset.card_pos.mp (by rw [hzscard]; exact hk)
  let z0 : V := Classical.choose hzsne
  have hz0 : z0 ∈ zs := Classical.choose_spec hzsne
  let defaultJ : {i : ι // i ∈ H.inducedIndices (H.verts.erase y)} :=
    Classical.choose (hwit z0 hz0)
  let f : V → {i : ι // i ∈ H.inducedIndices (H.verts.erase y)} := fun z =>
    if hz : z ∈ zs then Classical.choose (hwit z hz) else defaultJ
  have hf_eq : ∀ z (hz : z ∈ zs), f z = Classical.choose (hwit z hz) := by
    intro z hz
    simp only [f, dite_eq_left hz]
  have hf_star : ∀ z (hz : z ∈ zs), f z ∈ D.star x := by
    intro z hz
    have hspec := Classical.choose_spec (hwit z hz)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hf_eq z hz, hspec]
    exact Finset.mem_insert_self _ _
  have hf_inj : Set.InjOn f (↑zs) := by
    intro z1 hz1 z2 hz2 heq
    have h1 := Classical.choose_spec (hwit z1 hz1)
    have h2 := Classical.choose_spec (hwit z2 hz2)
    have hval : (Classical.choose (hwit z1 hz1)).val =
        (Classical.choose (hwit z2 hz2)).val := by
      have := congrArg Subtype.val heq
      simpa only [hf_eq z1 hz1, hf_eq z2 hz2] using this
    have hjeq : Classical.choose (hwit z1 hz1) =
        Classical.choose (hwit z2 hz2) := Subtype.ext hval
    have hpair : ({x, z1} : Finset V) = {x, z2} := by
      rw [← h1, ← h2]
      exact congrArg (fun j => D.edge j) hjeq
    have hz1mem : z1 ∈ ({x, z2} : Finset V) := by
      rw [← hpair]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hz1ne : z1 ≠ x := (Finset.mem_erase.mp hz1).1
    rcases Finset.mem_insert.mp hz1mem with h | h
    · exact absurd h hz1ne
    · exact Finset.mem_singleton.mp h
  have hle := Finset.card_le_card_of_injOn f (s := zs) (t := D.star x)
    (fun z hz => hf_star z hz)
    (fun z1 hz1 z2 hz2 h => hf_inj hz1 hz2 h)
  rw [hzscard] at hle
  have hleH : (D.star x).card ≤ (H.star x).card := deleteVertex_star_le H y x
  have hstarH : (H.star x).card = k := hreg x hxH
  have hstarD : (D.star x).card = k := le_antisymm (le_trans hleH (le_of_eq hstarH)) hle
  have hsub_img : (D.star x).image (fun j => j.val) ⊆ H.star x := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hxedge : x ∈ D.edge j := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_inter.mp hxedge).1⟩
  have hcard_img : ((D.star x).image (fun j => j.val)).card = k := by
    rw [Finset.card_image_of_injOn (by
      intro a _ b _ h
      exact Subtype.ext h), hstarD]
  have heqimg := Finset.eq_of_subset_of_card_le hsub_img (by
    rw [hcard_img, hstarH])
  exact ⟨hstarD, heqimg⟩

private lemma not_complete_deleteVertex_of_regular {H : MultiHypergraph V ι} {k : ℕ}
    (hk : 3 ≤ k) (hreg : ∀ x ∈ H.verts, (H.star x).card = k)
    (hlin : H.IsLinear) (hloop : ∀ i, ¬ H.IsLoop i) {y : V}
    (hy : y ∈ H.verts)
    (hcomp : (deleteVertex H y).IsCompleteGraph ∧
      (deleteVertex H y).verts.card = k + 1) : False := by
  classical
  let D := deleteVertex H y
  have hk0 : 0 < k := by omega
  have hDverts : D.verts = H.verts.erase y := rfl
  have hno2 : ∀ i ∈ H.star y, (H.edge i).card ≠ 2 := by
    intro i hi hcard2
    have hyi : y ∈ H.edge i := (Finset.mem_filter.mp hi).2
    have hpos : 0 < ((H.edge i).erase y).card := by
      rw [Finset.card_erase_of_mem hyi, hcard2]
      omega
    obtain ⟨x, hxer⟩ := Finset.card_pos.mp hpos
    have hxy : x ≠ y := (Finset.mem_erase.mp hxer).1
    have hxe : x ∈ H.edge i := (Finset.mem_erase.mp hxer).2
    have hxverts : x ∈ H.verts := H.edge_subset_verts i hxe
    have hxD : x ∈ D.verts := by
      rw [hDverts]
      exact Finset.mem_erase.mpr ⟨hxy, hxverts⟩
    have hpair : H.edge i = {x, y} :=
      eq_pair_of_card_two hcard2 hxe hyi hxy
    have hDstar := star_of_complete_deleteVertex hk0 hreg hcomp.1 hcomp.2 hxD
    have hixstar : i ∈ H.star x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe⟩
    rw [← hDstar.2] at hixstar
    obtain ⟨j, hjstar, hjval⟩ := Finset.mem_image.mp hixstar
    have hprop := (Finset.mem_filter.mp j.property).2
    have hyj : y ∈ H.edge j.val := by
      rw [show j.val = i from hjval]
      exact hyi
    have htrace : H.trace (H.verts.erase y) j.val = (H.edge j.val).erase y :=
      deleteVertex_trace_eq_erase hyj (H.edge_subset_verts j.val hyj)
    have htracecard : (H.trace (H.verts.erase y) j.val).card = 1 := by
      rw [htrace, show j.val = i from hjval, Finset.card_erase_of_mem hyi, hcard2]
    rcases hprop.2 with hc1 | hc2
    · have hcard1 : (H.edge i).card = 1 := by
        rw [← show j.val = i from hjval]
        exact hc1
      omega
    · omega
  have hge3 : ∀ i ∈ H.star y, 3 ≤ (H.edge i).card := by
    intro i hi
    have hyi : y ∈ H.edge i := (Finset.mem_filter.mp hi).2
    have hpos : 0 < (H.edge i).card := Finset.card_pos.mpr ⟨y, hyi⟩
    have hne1 : (H.edge i).card ≠ 1 := fun h => hloop i h
    have hne2 : (H.edge i).card ≠ 2 := hno2 i hi
    omega
  let s : Finset ι := H.star y
  have hscard : s.card = k := hreg y hy
  let t : ι → Finset V := fun i => (H.edge i).erase y
  have hdisj : (s : Set ι).PairwiseDisjoint t := by
    intro i hi j hj hne
    show Disjoint (t i) (t j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hxi' := Finset.mem_erase.mp hxi
    have hxj' := Finset.mem_erase.mp hxj
    have hyi : y ∈ H.edge i := (Finset.mem_filter.mp hi).2
    have hyj : y ∈ H.edge j := (Finset.mem_filter.mp hj).2
    have hsub : ({x, y} : Finset V) ⊆ H.edge i ∩ H.edge j := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzx | hz'
      · rw [hzx]
        exact Finset.mem_inter.mpr ⟨hxi'.2, hxj'.2⟩
      · have hzy := Finset.mem_singleton.mp hz'
        rw [hzy]
        exact Finset.mem_inter.mpr ⟨hyi, hyj⟩
    have hcardpair : ({x, y} : Finset V).card = 2 :=
      Finset.card_pair hxi'.1
    have h2 : 2 ≤ (H.edge i ∩ H.edge j).card := by
      calc 2 = ({x, y} : Finset V).card := hcardpair.symm
        _ ≤ _ := Finset.card_le_card hsub
    have hle := hlin.2 i j hne
    omega
  have hUsub : s.biUnion t ⊆ D.verts := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    have hxi' := Finset.mem_erase.mp hxi
    rw [hDverts]
    exact Finset.mem_erase.mpr ⟨hxi'.1, H.edge_subset_verts i hxi'.2⟩
  have hUcard := Finset.card_biUnion (s := s) (t := t) hdisj
  have hsumge : 2 * k ≤ ∑ i ∈ s, (t i).card := by
    have hterms : ∀ i ∈ s, 2 ≤ (t i).card := by
      intro i hi
      have h1 := hge3 i hi
      have hyi : y ∈ H.edge i := (Finset.mem_filter.mp hi).2
      have hcer : (t i).card = (H.edge i).card - 1 :=
        Finset.card_erase_of_mem hyi
      omega
    have hsum := Finset.sum_le_sum (s := s) (f := fun _ => 2) (g := fun i => (t i).card)
      (fun i hi => hterms i hi)
    have hsum2 : k * 2 ≤ ∑ i ∈ s, (t i).card := by
      simpa [Finset.sum_const, hscard] using hsum
    simpa [Nat.mul_comm] using hsum2
  have hleU : (s.biUnion t).card ≤ D.verts.card := Finset.card_le_card hUsub
  rw [hUcard, hcomp.2] at hleU
  omega



private lemma induced_isLinear {H : MultiHypergraph V ι} {V' : Finset V}
    (hV' : V' ⊆ H.verts) (hlin : H.IsLinear) (hloop : ∀ i, ¬ H.IsLoop i) :
    (H.induced V' hV').IsLinear := by
  constructor
  · intro i j hij
    apply Subtype.ext
    by_contra hne
    have hi2 : 2 ≤ (H.edge i.val ∩ V').card := by
      have hmem := i.property
      have hf := (Finset.mem_filter.mp hmem).2
      rcases hf.2 with h1 | h2
      · exact absurd h1 (hloop i.val)
      · exact h2
    have hsub_inter : (H.edge i.val ∩ V') ⊆ H.edge i.val ∩ H.edge j.val := by
      intro x hx
      have hx' : x ∈ H.edge j.val ∩ V' := hij hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx').1⟩
    have h2 : 2 ≤ (H.edge i.val ∩ H.edge j.val).card :=
      le_trans hi2 (Finset.card_le_card hsub_inter)
    have hle := hlin.2 i.val j.val hne
    omega
  · intro i j hne
    have hij : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    refine le_trans (Finset.card_le_card ?_) (hlin.2 i.val j.val hij)
    intro x hx
    have hx1 := (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1
    have hx2 := (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).1
    exact Finset.mem_inter.mpr ⟨hx1, hx2⟩

omit [DecidableEq ι] in
private lemma induced_isLoopFree {H : MultiHypergraph V ι} {V' : Finset V}
    (hV' : V' ⊆ H.verts) (hloop : ∀ i, ¬ H.IsLoop i) :
    ∀ j, ¬ (H.induced V' hV').IsLoop j := by
  intro j hj
  have hf := (Finset.mem_filter.mp j.property).2
  have hcard : ((H.induced V' hV').edge j).card = 1 := hj
  change (H.edge j.val ∩ V').card = 1 at hcard
  rcases hf.2 with h1 | h2
  · exact hloop j.val h1
  · change 2 ≤ (H.edge j.val ∩ V').card at h2
    omega



omit [DecidableEq ι] in
private lemma piece_isConnected {H : MultiHypergraph V ι}
    (hconn : H.IsConnected) {y : V} (hy : y ∈ H.verts)
    (hloop : ∀ i, ¬ H.IsLoop i)
    {C : Finset V} (hC : C ∈ componentPieces H y) :
    (H.induced (insert y C) (componentPieces_subset_verts H hy hC)).IsConnected := by
  classical
  let D := deleteVertex H y
  let S : Finset V := insert y C
  have hSsub : S ⊆ H.verts := componentPieces_subset_verts H hy hC
  let P := H.induced S hSsub
  obtain ⟨r, hr, hCeq⟩ := Finset.mem_image.mp hC
  have hCsubD : C ⊆ D.verts := by
    intro x hx
    rw [← hCeq] at hx
    exact reachComponent_subset_verts D r hx
  have hy_notC : y ∉ C := by
    intro hyC
    have hyD : y ∈ D.verts := hCsubD hyC
    exact (Finset.mem_erase.mp hyD).1 rfl
  have hclosed : ∀ i {c v : V}, c ∈ C → c ∈ H.edge i → v ∈ H.edge i →
      v ≠ y → v ∈ C := by
    intro i c v hcC hce hve hvy
    by_cases hvc : v = c
    · rw [hvc]; exact hcC
    have hcney : c ≠ y := fun h => hy_notC (h ▸ hcC)
    have htracecard : 2 ≤ (H.trace (H.verts.erase y) i).card := by
      have hsub : ({c, v} : Finset V) ⊆ H.trace (H.verts.erase y) i := by
        intro z hz
        rcases Finset.mem_insert.mp hz with hzc | hz'
        · rw [hzc]
          exact Finset.mem_inter.mpr ⟨hce,
            Finset.mem_erase.mpr ⟨hcney, H.edge_subset_verts i hce⟩⟩
        · have hzv := Finset.mem_singleton.mp hz'
          rw [hzv]
          exact Finset.mem_inter.mpr ⟨hve,
            Finset.mem_erase.mpr ⟨hvy, H.edge_subset_verts i hve⟩⟩
      have hpair : ({c, v} : Finset V).card = 2 :=
        Finset.card_pair (fun h => hvc h.symm)
      calc 2 = ({c, v} : Finset V).card := hpair.symm
        _ ≤ _ := Finset.card_le_card hsub
    have hmem := mem_inducedIndices_of_card_ge_two htracecard
    let j : {i : ι // i ∈ H.inducedIndices (H.verts.erase y)} := ⟨i, hmem⟩
    have hDedge : D.edge j = H.trace (H.verts.erase y) i := rfl
    have hcDj : c ∈ D.edge j := by
      rw [hDedge]
      exact Finset.mem_inter.mpr ⟨hce,
        Finset.mem_erase.mpr ⟨hcney, H.edge_subset_verts i hce⟩⟩
    have hvDj : v ∈ D.edge j := by
      rw [hDedge]
      exact Finset.mem_inter.mpr ⟨hve,
        Finset.mem_erase.mpr ⟨hvy, H.edge_subset_verts i hve⟩⟩
    have hcR : c ∈ reachComponent D r := by
      rw [hCeq]; exact hcC
    have hsubR := edge_subset_reachComponent_of_mem (H := D) (r := r) hcDj hcR
    have hvR := hsubR hvDj
    rwa [hCeq] at hvR
  have hcross : ∀ n x z, H.WalkIn n x z → x ∉ C → z ∈ C →
      ∃ i, y ∈ H.edge i ∧ ∃ c ∈ C, c ∈ H.edge i := by
    intro n x z hw
    induction hw with
    | zero x =>
        intro hx hz
        exact absurd hz hx
    | succ hstep hrest ih =>
        rename_i x0 v z0 m
        intro hx hz
        obtain ⟨i, hxi, hvi⟩ := hstep
        by_cases hvC : v ∈ C
        · have hx0y : x0 = y := by
            by_contra hne
            exact hx (hclosed i hvC hvi hxi hne)
          refine ⟨i, ?_, v, hvC, hvi⟩
          rw [← hx0y]
          exact hxi
        · exact ih hvC hz
  have hrH : r ∈ H.verts := (Finset.mem_erase.mp hr).2
  have hrC : r ∈ C := by
    rw [← hCeq]
    exact r_mem_reachComponent hr
  obtain ⟨n0, hn0⟩ := hconn y hy r hrH
  obtain ⟨iY, hyiY, c0, hc0C, hc0iY⟩ := hcross n0 y r hn0 hy_notC hrC
  have hyc0 : y ≠ c0 := fun h => hy_notC (h ▸ hc0C)
  have hmemPiY : iY ∈ H.inducedIndices S := by
    apply mem_inducedIndices_of_card_ge_two
    have hsub : ({y, c0} : Finset V) ⊆ H.trace S iY := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzy | hz'
      · rw [hzy]
        exact Finset.mem_inter.mpr ⟨hyiY, Finset.mem_insert_self _ _⟩
      · have hzc0 := Finset.mem_singleton.mp hz'
        rw [hzc0]
        exact Finset.mem_inter.mpr
          ⟨hc0iY, Finset.mem_insert_of_mem hc0C⟩
    have hpair : ({y, c0} : Finset V).card = 2 := Finset.card_pair hyc0
    calc 2 = ({y, c0} : Finset V).card := hpair.symm
      _ ≤ _ := Finset.card_le_card hsub
  let k0 : {i : ι // i ∈ H.inducedIndices S} := ⟨iY, hmemPiY⟩
  have hPy : y ∈ P.edge k0 := by
    change y ∈ H.trace S iY
    exact Finset.mem_inter.mpr ⟨hyiY, Finset.mem_insert_self _ _⟩
  have hPc0 : c0 ∈ P.edge k0 := by
    change c0 ∈ H.trace S iY
    exact Finset.mem_inter.mpr ⟨hc0iY, Finset.mem_insert_of_mem hc0C⟩
  have wyc0 : P.WalkIn 1 y c0 :=
    WalkIn.succ ⟨k0, hPy, hPc0⟩ (WalkIn.zero c0)
  have hmapC : ∀ {n a b}, D.WalkIn n a b → a ∈ C → P.WalkIn n a b := by
    intro n a b hw
    induction hw with
    | zero x =>
        intro _
        exact WalkIn.zero x
    | succ hstep hrest ih =>
        rename_i a0 b0 d0 m
        intro haC
        obtain ⟨j, haj, hbj⟩ := hstep
        have hDsubC : D.edge j ⊆ C := by
          have haR : a0 ∈ reachComponent D r := by rw [hCeq]; exact haC
          have hsubR := edge_subset_reachComponent_of_mem (H := D) (r := r) haj haR
          intro x hx
          have hxR := hsubR hx
          rwa [hCeq] at hxR
        have hbC := hDsubC hbj
        have hjcard : 2 ≤ (H.trace (H.verts.erase y) j.val).card :=
          inducedIndices_erase_card_ge_two hloop j.property
        have htrace_sub : H.trace (H.verts.erase y) j.val ⊆
            H.trace S j.val := by
          intro x hx
          obtain ⟨hxe, hxer⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_inter.mpr
            ⟨hxe, Finset.mem_insert_of_mem (hDsubC hx)⟩
        have htracecardP : 2 ≤ (H.trace S j.val).card :=
          le_trans hjcard (Finset.card_le_card htrace_sub)
        have hmemPj := mem_inducedIndices_of_card_ge_two htracecardP
        let k : {i : ι // i ∈ H.inducedIndices S} := ⟨j.val, hmemPj⟩
        have haP : a0 ∈ P.edge k := by
          change a0 ∈ H.trace S j.val
          have hae := (Finset.mem_inter.mp haj).1
          have haC' := hDsubC haj
          exact Finset.mem_inter.mpr ⟨hae, Finset.mem_insert_of_mem haC'⟩
        have hbP : b0 ∈ P.edge k := by
          change b0 ∈ H.trace S j.val
          have hbe := (Finset.mem_inter.mp hbj).1
          exact Finset.mem_inter.mpr ⟨hbe, Finset.mem_insert_of_mem hbC⟩
        exact WalkIn.succ ⟨k, haP, hbP⟩ (ih hbC)
  have hy_to : ∀ t ∈ P.verts, ∃ m, P.WalkIn m y t := by
    intro t ht
    have htS : t ∈ insert y C := ht
    rcases Finset.mem_insert.mp htS with hty | htC
    · rw [hty]
      exact ⟨0, WalkIn.zero y⟩
    · have hc0R : c0 ∈ reachComponent D r := by
        rw [hCeq]; exact hc0C
      have htR : t ∈ reachComponent D r := by
        rw [hCeq]; exact htC
      rw [mem_reachComponent] at hc0R htR
      obtain ⟨-, n1, hn1⟩ := hc0R
      obtain ⟨-, n2, hn2⟩ := htR
      have hDwalk : D.WalkIn (n1 + n2) c0 t := (hn1.symm).append hn2
      have hPwalk : P.WalkIn (n1 + n2) c0 t := hmapC hDwalk hc0C
      exact ⟨1 + (n1 + n2), wyc0.append hPwalk⟩
  intro x hx z hz
  obtain ⟨nx, hxw⟩ := hy_to x hx
  obtain ⟨nz, hzw⟩ := hy_to z hz
  exact ⟨nx + nz, hxw.symm.append hzw⟩



omit [DecidableEq ι] in
private lemma exists_edge_y_reachComponent {H : MultiHypergraph V ι}
    (hconn : H.IsConnected) {y : V} (hy : y ∈ H.verts)
    (hloop : ∀ i, ¬ H.IsLoop i)
    {x : V} (hxD : x ∈ (deleteVertex H y).verts) :
    ∃ i, y ∈ H.edge i ∧
      ∃ c ∈ reachComponent (deleteVertex H y) x, c ∈ H.edge i := by
  classical
  let D := deleteVertex H y
  let Cx := reachComponent D x
  have hCx_mem : Cx ∈ componentPieces H y := Finset.mem_image.mpr ⟨x, hxD, rfl⟩
  let S : Finset V := insert y Cx
  have hSsub : S ⊆ H.verts := componentPieces_subset_verts H hy hCx_mem
  let P := H.induced S hSsub
  have hPconn : P.IsConnected := piece_isConnected hconn hy hloop hCx_mem
  have hxP : x ∈ P.verts := by
    change x ∈ insert y Cx
    exact Finset.mem_insert_of_mem (r_mem_reachComponent hxD)
  have hyP : y ∈ P.verts := by
    change y ∈ insert y Cx
    exact Finset.mem_insert_self _ _
  obtain ⟨n, hn⟩ := hPconn y hyP x hxP
  cases hn with
  | zero x0 =>
      exact absurd rfl (Finset.mem_erase.mp hxD).1
  | succ hstep hrest =>
      rename_i x0 v z0 m
      obtain ⟨k, hyk, hvk⟩ := hstep
      have hkcard : 2 ≤ (H.edge k.val ∩ S).card := by
        have hf := (Finset.mem_filter.mp k.property).2
        rcases hf.2 with h1 | h2
        · exact absurd h1 (hloop k.val)
        · exact h2
      have hyedge : y ∈ H.edge k.val := (Finset.mem_inter.mp hyk).1
      have hyS : y ∈ S := (Finset.mem_inter.mp hyk).2
      have htraceerase : 0 < ((H.edge k.val ∩ S).erase y).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hyedge, hyS⟩)]
        omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp htraceerase
      have hcy : c ≠ y := (Finset.mem_erase.mp hc).1
      have hctrace : c ∈ H.edge k.val ∩ S := (Finset.mem_erase.mp hc).2
      have hcS : c ∈ S := (Finset.mem_inter.mp hctrace).2
      have hcCx : c ∈ Cx := by
        rcases Finset.mem_insert.mp hcS with hcy' | hc'
        · exact absurd hcy' hcy
        · exact hc'
      exact ⟨k.val, hyedge, c, hcCx, (Finset.mem_inter.mp hctrace).1⟩

private lemma piece_star_lt_of_not_connected {H : MultiHypergraph V ι}
    (hconn : H.IsConnected) {y : V} (hy : y ∈ H.verts)
    (hloop : ∀ i, ¬ H.IsLoop i) {k : ℕ} (hk : 0 < k)
    (hreg : ∀ x ∈ H.verts, (H.star x).card = k)
    (hdis : ¬ (deleteVertex H y).IsConnected)
    {C : Finset V} (hC : C ∈ componentPieces H y) :
    ((H.induced (insert y C) (componentPieces_subset_verts H hy hC)).star y).card < k := by
  classical
  let D := deleteVertex H y
  let S : Finset V := insert y C
  have hSsub : S ⊆ H.verts := componentPieces_subset_verts H hy hC
  let P := H.induced S hSsub
  obtain ⟨r, hr, hCeq⟩ := Finset.mem_image.mp hC
  have hCsubD : C ⊆ D.verts := by
    intro x hx
    rw [← hCeq] at hx
    exact reachComponent_subset_verts D r hx
  -- choose a vertex of D outside C
  have hnotall : ∃ x ∈ D.verts, x ∉ C := by
    by_contra hcon
    push Not at hcon
    apply hdis
    intro a ha b hb
    have haC : a ∈ C := hcon a ha
    have hbC : b ∈ C := hcon b hb
    have haR : a ∈ reachComponent D r := by rw [hCeq]; exact haC
    have hbR : b ∈ reachComponent D r := by rw [hCeq]; exact hbC
    rw [mem_reachComponent] at haR hbR
    obtain ⟨-, na, hna⟩ := haR
    obtain ⟨-, nb, hnb⟩ := hbR
    exact ⟨na + nb, (hna.symm).append hnb⟩
  obtain ⟨x, hxD, hxC⟩ := hnotall
  let Cx := reachComponent D x
  obtain ⟨i, hyi, c, hcCx, hci⟩ := exists_edge_y_reachComponent hconn hy hloop hxD
  -- `i` cannot be an edge of `P`, because it would join `C` and `Cx`
  have hmemCx : Cx ∈ componentPieces H y := Finset.mem_image.mpr ⟨x, hxD, rfl⟩
  have hCxsubD : Cx ⊆ D.verts := reachComponent_subset_verts D x
  have hxnotC : x ∉ C := hxC
  have hxCxself : x ∈ Cx := r_mem_reachComponent hxD
  have hnotInd : i ∉ H.inducedIndices S := by
    intro hiI
    have htracecard : 2 ≤ (H.edge i ∩ S).card := by
      have hf := (Finset.mem_filter.mp hiI).2
      rcases hf.2 with h1 | h2
      · exact absurd h1 (hloop i)
      · exact h2
    have htraceerase : 0 < ((H.edge i ∩ S).erase y).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr
        ⟨hyi, Finset.mem_insert_self _ _⟩)]
      exact Nat.sub_pos_of_lt (by omega : 1 < (H.edge i ∩ S).card)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp htraceerase
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    have hvtrace : v ∈ H.edge i ∩ S := (Finset.mem_erase.mp hv).2
    have hve : v ∈ H.edge i := (Finset.mem_inter.mp hvtrace).1
    have hvS : v ∈ S := (Finset.mem_inter.mp hvtrace).2
    have hvC : v ∈ C := by
      rcases Finset.mem_insert.mp hvS with h | h
      · exact absurd h hvy
      · exact h
    -- both `v` and `c` lie in the trace on `D`, hence in the same component
    have hcy : c ≠ y := (Finset.mem_erase.mp (hCxsubD hcCx)).1
    have hvc : v ≠ c := by
      intro h
      have hvR0 : v ∈ reachComponent D r := by rw [hCeq]; exact hvC
      have hcR0 : c ∈ reachComponent D x := hcCx
      rw [h] at hvR0
      rw [mem_reachComponent] at hvR0 hcR0
      obtain ⟨-, nr, hnr⟩ := hvR0
      obtain ⟨-, nx, hnx⟩ := hcR0
      have hsame : reachComponent D r = reachComponent D x :=
        reachComponent_eq_of_walkIn (n := nr + nx) (hnr.append hnx.symm)
      have hxC' : x ∈ C := by
        have hxR : x ∈ reachComponent D r := by
          rw [hsame]
          exact r_mem_reachComponent hxD
        rw [hCeq] at hxR
        exact hxR
      exact hxnotC hxC' 
    have htraceDcard : 2 ≤ (H.trace (H.verts.erase y) i).card := by
      have hsub : ({v, c} : Finset V) ⊆ H.trace (H.verts.erase y) i := by
        intro z hz
        rcases Finset.mem_insert.mp hz with hzv | hz'
        · rw [hzv]
          exact Finset.mem_inter.mpr ⟨hve,
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hCsubD hvC)).1,
              H.edge_subset_verts i hve⟩⟩
        · have hzc := Finset.mem_singleton.mp hz'
          rw [hzc]
          exact Finset.mem_inter.mpr ⟨hci,
            Finset.mem_erase.mpr ⟨hcy,
              H.edge_subset_verts i hci⟩⟩
      have hpair : ({v, c} : Finset V).card = 2 := Finset.card_pair hvc
      calc 2 = ({v, c} : Finset V).card := hpair.symm
        _ ≤ _ := Finset.card_le_card hsub
    have hmemD := mem_inducedIndices_of_card_ge_two htraceDcard
    let j : {i : ι // i ∈ H.inducedIndices (H.verts.erase y)} := ⟨i, hmemD⟩
    have hDedge : D.edge j = H.trace (H.verts.erase y) i := rfl
    have hvDj : v ∈ D.edge j := by
      rw [hDedge]
      exact Finset.mem_inter.mpr ⟨hve,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hCsubD hvC)).1,
          H.edge_subset_verts i hve⟩⟩
    have hcDj : c ∈ D.edge j := by
      rw [hDedge]
      exact Finset.mem_inter.mpr ⟨hci,
        Finset.mem_erase.mpr ⟨hcy, H.edge_subset_verts i hci⟩⟩
    have hvR : v ∈ reachComponent D r := by rw [hCeq]; exact hvC
    have hsubR := edge_subset_reachComponent_of_mem (H := D) (r := r) hvDj hvR
    have hcR := hsubR hcDj
    have hcC_eq : c ∈ C := by rw [← hCeq]; exact hcR
    have hCeqCx : C = Cx := by
      have hwij := reachComponent_eq_of_walkIn (n := 1)
        (WalkIn.succ ⟨j, hvDj, hcDj⟩ (WalkIn.zero c))
      have hvr : reachComponent D v = reachComponent D r :=
        reachComponent_mem_of_mem hvR
      have hcx : reachComponent D c = reachComponent D x :=
        reachComponent_mem_of_mem hcCx
      rw [← hCeq]
      change reachComponent D r = reachComponent D x
      rw [← hvr, hwij, hcx]
    exact hxC (by rw [hCeqCx]; exact hxCxself)
  -- therefore `P.star y` injects into `(H.star y).erase i`
  have hsub_img : (P.star y).image (fun j => j.val) ⊆ (H.star y).erase i := by
    intro i' hi'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi'
    have hyedge : y ∈ P.edge j := (Finset.mem_filter.mp hj).2
    have hyH : y ∈ H.edge j.val := (Finset.mem_inter.mp hyedge).1
    have hne : j.val ≠ i := fun h => hnotInd (h ▸ j.property)
    exact Finset.mem_erase.mpr ⟨hne,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyH⟩⟩
  have himgcard : ((P.star y).image (fun j => j.val)).card = (P.star y).card := by
    rw [Finset.card_image_of_injOn]
    intro a _ b _ h
    exact Subtype.ext h
  have hle := Finset.card_le_card hsub_img
  rw [himgcard] at hle
  have hi_star : i ∈ H.star y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩
  have herasecard : ((H.star y).erase i).card = k - 1 := by
    rw [Finset.card_erase_of_mem hi_star, hreg y hy]
  show (P.star y).card < k
  omega



omit [DecidableEq ι] in
private lemma hasKColoring_of_chromaticNumber_le {H : MultiHypergraph V ι} {k : ℕ}
    (hk : 0 < k) (hle : H.chromaticNumber ≤ k) : H.HasKColoring k := by
  classical
  by_cases hne : H.verts.Nonempty
  · exact (chromaticNumber_spec H hne).mono hle
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨fun _ => ⟨0, hk⟩, ?_⟩
    intro i hi
    have hsub := H.edge_subset_verts i
    rw [hempty] at hsub
    have hzero : (H.edge i).card = 0 := by
      rw [Finset.subset_empty.mp hsub]
      simp
    omega

omit [DecidableEq V] [DecidableEq ι] in
private lemma exists_hypergraph_coloring_fix_zero {H : MultiHypergraph V ι} {k : ℕ}
    (hk : 0 < k) (hcol : H.HasKColoring k) {y : V} :
    ∃ c : V → Fin k, c y = ⟨0, hk⟩ ∧ H.IsKColoring c := by
  obtain ⟨c, hc⟩ := hcol
  let σ : Equiv.Perm (Fin k) := Equiv.swap (c y) ⟨0, hk⟩
  refine ⟨fun x => σ (c x), ?_, ?_⟩
  · simp only [σ, Equiv.swap_apply_left]
  · intro i hi
    obtain ⟨x, hx, z, hz, hxz⟩ := hc i hi
    refine ⟨x, hx, z, hz, ?_⟩
    intro heq
    exact hxz (σ.injective heq)

/-- Generalised Brooks for `k ≥ 3`: a connected linear loop-free hypergraph
with maximum star cardinality `k` and not the complete graph `K_{k+1}` has a
`k`-colouring. -/
private lemma hypergraph_colorable_of_maxStarCard_ge_three (k : ℕ) (hk : 3 ≤ k) :
    ∀ (n : ℕ), ∀ {ι' : Type v} [Fintype ι'] [DecidableEq ι'],
      ∀ (H : MultiHypergraph V ι'),
        H.verts.card = n →
        H.IsConnected → H.IsLinear → (∀ i : ι', ¬ H.IsLoop i) →
        H.maxStarCard = k →
        ¬ (H.IsCompleteGraph ∧ H.verts.card = k + 1) →
        H.HasKColoring k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ι' _ _ H hn hconn hlin hloop hmax hnotcomp
    classical
    have hk0 : 0 < k := by omega
    by_cases hlow : ∃ r ∈ H.verts, (H.star r).card < k
    · obtain ⟨r, hr, hrlt⟩ := hlow
      have hdeg : ∀ x ∈ H.verts, (H.star x).card ≤ k := by
        intro x hx
        have hle : (H.star x).card ≤ H.maxStarCard :=
          Finset.le_sup (f := fun x => (H.star x).card) hx
        omega
      exact hypergraph_colorable_of_low_degree hk0 hconn hdeg hr hrlt
    · push Not at hlow
      have hreg : ∀ x ∈ H.verts, (H.star x).card = k := by
        intro x hx
        have hle : (H.star x).card ≤ H.maxStarCard :=
          Finset.le_sup (f := fun x => (H.star x).card) hx
        have hge : k ≤ (H.star x).card := hlow x hx
        omega
      by_cases hbig : ∃ i, 3 ≤ (H.edge i).card
      · obtain ⟨i0, hi0card⟩ := hbig
        have hyne : (H.edge i0).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨y, hyi0⟩ := hyne
        have hyverts : y ∈ H.verts := H.edge_subset_verts i0 hyi0
        let D := deleteVertex H y
        have hDlin : D.IsLinear := deleteVertex_isLinear hlin hloop y
        have hDloop : ∀ j, ¬ D.IsLoop j := deleteVertex_isLoopFree hloop y
        have hDmaxle : D.maxStarCard ≤ k :=
          le_trans (maxStarCard_deleteVertex_le H y) (le_of_eq hmax)
        by_cases hDconn : D.IsConnected
        · by_cases hDlt : D.maxStarCard < k
          · have hDcol : D.HasKColoring k := by
              refine hasKColoring_of_chromaticNumber_le hk0 ?_
              have hcor := chromaticNumber_le_maxStarCard_add_one D hDlin hDloop
              omega
            exact hasKColoring_extend_of_deleteVertex hk0 hloop hyi0 hi0card
              (le_of_eq (hreg y hyverts)) hDcol
          · have hDeq : D.maxStarCard = k := by omega
            by_cases hDcomp : D.IsCompleteGraph ∧ D.verts.card = k + 1
            · exact (not_complete_deleteVertex_of_regular hk hreg hlin hloop
                hyverts hDcomp).elim
            · have hDsmaller : D.verts.card < n := by
                change (H.verts.erase y).card < n
                rw [← hn]
                exact Finset.card_erase_lt_of_mem hyverts
              have hDcol : D.HasKColoring k :=
                ih D.verts.card hDsmaller D rfl hDconn hDlin hDloop hDeq hDcomp
              exact hasKColoring_extend_of_deleteVertex hk0 hloop hyi0 hi0card
                (le_of_eq (hreg y hyverts)) hDcol
        · have hpiece : ∀ C (hC : C ∈ componentPieces H y),
              ∃ c : V → Fin k, c y = ⟨0, hk0⟩ ∧
                (H.induced (insert y C)
                  (componentPieces_subset_verts H hyverts hC)).IsKColoring c := by
            intro C hC
            let P := H.induced (insert y C) (componentPieces_subset_verts H hyverts hC)
            have hPconn : P.IsConnected :=
              piece_isConnected hconn hyverts hloop hC
            have hPdeg : ∀ x ∈ P.verts, (P.star x).card ≤ k := by
              intro x hx
              have hxH : x ∈ H.verts := componentPieces_subset_verts H hyverts hC hx
              calc (P.star x).card ≤ (H.star x).card :=
                    star_card_le_of_induced (componentPieces_subset_verts H hyverts hC) x
                _ = k := hreg x hxH
            have hPstar_lt : (P.star y).card < k :=
              piece_star_lt_of_not_connected hconn hyverts hloop hk0 hreg hDconn hC
            have hyP : y ∈ P.verts := Finset.mem_insert_self y C
            have hPcol : P.HasKColoring k :=
              hypergraph_colorable_of_low_degree hk0 hPconn hPdeg hyP hPstar_lt
            exact exists_hypergraph_coloring_fix_zero hk0 hPcol
          exact hasKColoring_of_piece_colorings hk0 hyverts hpiece
      · -- all edges have size two: reduce to the graph case
        push Not at hbig
        have hverts_ne : H.verts.Nonempty := by
          by_contra hne
          have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
          have hzero : H.maxStarCard = 0 := by
            unfold maxStarCard
            simp [hempty]
          omega
        have hex_nonempty : ∃ i, (H.edge i).Nonempty := by
          obtain ⟨x, hx⟩ := hverts_ne
          have hxpos : 0 < (H.star x).card := by
            have := hreg x hx
            omega
          obtain ⟨i, hi⟩ := Finset.card_pos.mp hxpos
          exact ⟨i, ⟨x, (Finset.mem_filter.mp hi).2⟩⟩
        have hnonempty_all : ∀ i, (H.edge i).Nonempty := by
          intro i
          by_contra hni
          have hempty : H.edge i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hni
          obtain ⟨j, hj⟩ := hex_nonempty
          obtain ⟨x, hx⟩ := hj
          have hsub : H.edge i ⊆ H.edge j := by
            rw [hempty]
            exact Finset.empty_subset _
          have hij : i = j := hlin.1 i j hsub
          exact hni (by
            have : x ∈ H.edge i := by rwa [hij]
            exact ⟨x, this⟩)
        have hcard2 : ∀ i, (H.edge i).card = 2 := by
          intro i
          have hpos : 0 < (H.edge i).card := Finset.card_pos.mpr (hnonempty_all i)
          have hle2 : (H.edge i).card ≤ 2 := by
            have := hbig i
            omega
          have hne1 : (H.edge i).card ≠ 1 := fun h => hloop i h
          omega
        have hΓconn : (edgeGraph H).Connected :=
          edgeGraph_connected hcard2 hconn hverts_ne
        have hΓmax : (edgeGraph H).maxDegree = k := by
          rw [edgeGraph_maxDegree_eq_maxStarCard hlin hcard2, hmax]
        have hΓtop : edgeGraph H ≠ ⊤ := by
          intro htop
          apply hnotcomp
          constructor
          · exact (edgeGraph_eq_top_iff).mp htop
          · have htopmax : (⊤ : SimpleGraph ↥H.verts).maxDegree = k := by
              simpa [htop] using hΓmax
            rw [SimpleGraph.maxDegree_top] at htopmax
            obtain ⟨x, hx⟩ := hverts_ne
            have hpos : 0 < Fintype.card ↥H.verts :=
              Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
            have hcard : Fintype.card ↥H.verts = k + 1 := by omega
            simpa [Fintype.card_coe] using hcard
        have hΓodd : ¬ IsOddCycleGraph (edgeGraph H) := by
          intro hodd
          have hle2 : (edgeGraph H).maxDegree ≤ 2 :=
            SimpleGraph.maxDegree_le_of_forall_degree_le (G := edgeGraph H) 2
              (fun v => le_of_eq (hodd.2.1 v))
          omega
        have hcol := colorable_maxDegree_of_connected_of_ne_top_of_not_isOddCycleGraph
          (edgeGraph H) hΓconn hΓtop hΓodd
        rw [hΓmax] at hcol
        exact hasKColoring_of_edgeGraph_colorable hk0 hcard2 hcol



/-- Generalised Brooks in the boundary case `Δ = 2`: a connected linear
loop-free hypergraph with maximum star cardinality at most `2` and some edge of
cardinality at least `3` is `2`-colourable. -/
private lemma hypergraph_colorable_two_of_exists_edge_three_plus :
    ∀ (n : ℕ), ∀ {ι' : Type v} [Fintype ι'] [DecidableEq ι'],
      ∀ (H : MultiHypergraph V ι'),
        H.verts.card = n →
        H.IsConnected → H.IsLinear → (∀ i : ι', ¬ H.IsLoop i) →
        H.maxStarCard ≤ 2 →
        (∃ i : ι', 3 ≤ (H.edge i).card) →
        H.HasKColoring 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ι' _ _ H hn hconn hlin hloop hmax2 hbig
    classical
    have hk0 : 0 < 2 := by norm_num
    have hdeg : ∀ x ∈ H.verts, (H.star x).card ≤ 2 := by
      intro x hx
      have hle : (H.star x).card ≤ H.maxStarCard :=
        Finset.le_sup (f := fun x => (H.star x).card) hx
      omega
    by_cases hlow : ∃ r ∈ H.verts, (H.star r).card < 2
    · obtain ⟨r, hr, hrlt⟩ := hlow
      exact hypergraph_colorable_of_low_degree hk0 hconn hdeg hr hrlt
    · push Not at hlow
      have hreg : ∀ x ∈ H.verts, (H.star x).card = 2 := by
        intro x hx
        have hle := hdeg x hx
        have hge := hlow x hx
        omega
      obtain ⟨i0, hi0card⟩ := hbig
      have hyne : (H.edge i0).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hyi0⟩ := hyne
      have hyverts : y ∈ H.verts := H.edge_subset_verts i0 hyi0
      let D := deleteVertex H y
      have hDlin : D.IsLinear := deleteVertex_isLinear hlin hloop y
      have hDloop : ∀ j, ¬ D.IsLoop j := deleteVertex_isLoopFree hloop y
      have hDmaxle : D.maxStarCard ≤ 2 :=
        le_trans (maxStarCard_deleteVertex_le H y) hmax2
      have hDverts_ne : D.verts.Nonempty := by
        have hpos : 0 < ((H.edge i0).erase y).card := by
          rw [Finset.card_erase_of_mem hyi0]
          omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        exact ⟨x, Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hx).1, H.edge_subset_verts i0 (Finset.mem_erase.mp hx).2⟩⟩
      by_cases hDconn : D.IsConnected
      · by_cases hDlow : ∃ r ∈ D.verts, (D.star r).card < 2
        · obtain ⟨r, hr, hrlt⟩ := hDlow
          have hDdeg : ∀ x ∈ D.verts, (D.star x).card ≤ 2 := by
            intro x hx
            have hle : (D.star x).card ≤ D.maxStarCard :=
              Finset.le_sup (f := fun x => (D.star x).card) hx
            omega
          have hDcol : D.HasKColoring 2 :=
            hypergraph_colorable_of_low_degree hk0 hDconn hDdeg hr hrlt
          exact hasKColoring_extend_of_deleteVertex hk0 hloop hyi0 hi0card
            (le_of_eq (hreg y hyverts)) hDcol
        · push Not at hDlow
          have hregD : ∀ x ∈ D.verts, (D.star x).card = 2 := by
            intro x hx
            have hle : (D.star x).card ≤ D.maxStarCard :=
              Finset.le_sup (f := fun x => (D.star x).card) hx
            have hge := hDlow x hx
            omega
          by_cases hDbig : ∃ i, 3 ≤ (D.edge i).card
          · have hDsmaller : D.verts.card < n := by
              change (H.verts.erase y).card < n
              rw [← hn]
              exact Finset.card_erase_lt_of_mem hyverts
            have hDcol : D.HasKColoring 2 :=
              ih D.verts.card hDsmaller D rfl hDconn hDlin hDloop hDmaxle hDbig
            exact hasKColoring_extend_of_deleteVertex hk0 hloop hyi0 hi0card
              (le_of_eq (hreg y hyverts)) hDcol
          · push Not at hDbig
            have hcardD : ∀ j, (D.edge j).card = 2 := by
              intro j
              have hge : 2 ≤ (D.edge j).card := by
                have hf := (Finset.mem_filter.mp j.property).2
                rcases hf.2 with h1 | h2
                · exact absurd h1 (hloop j.val)
                · exact h2
              have hle : (D.edge j).card ≤ 2 := by
                have := hDbig j
                omega
              omega
            -- the marked edge: the trace of `e₀`
            have htrace0 : H.trace (H.verts.erase y) i0 = (H.edge i0).erase y :=
              deleteVertex_trace_eq_erase hyi0 hyverts
            have htrace0card : 2 ≤ (H.trace (H.verts.erase y) i0).card := by
              rw [htrace0, Finset.card_erase_of_mem hyi0]
              omega
            have hmem0 : i0 ∈ H.inducedIndices (H.verts.erase y) :=
              mem_inducedIndices_of_card_ge_two htrace0card
            let j0 : {i : ι' // i ∈ H.inducedIndices (H.verts.erase y)} := ⟨i0, hmem0⟩
            -- the endpoints of the marked edge
            let a : V := (Finset.card_eq_two.mp (hcardD j0)).choose
            let b : V := (Finset.card_eq_two.mp (hcardD j0)).choose_spec.choose
            have hab_spec := (Finset.card_eq_two.mp (hcardD j0)).choose_spec.choose_spec
            have hab_ne : a ≠ b := hab_spec.1
            have hDedge0ab : D.edge j0 = {a, b} := hab_spec.2
            have haD : a ∈ D.verts := by
              have : a ∈ D.edge j0 := by rw [hDedge0ab]; simp
              exact D.edge_subset_verts j0 this
            have hbD : b ∈ D.verts := by
              have : b ∈ D.edge j0 := by rw [hDedge0ab]; simp
              exact D.edge_subset_verts j0 this
            let aW : ↥D.verts := ⟨a, haD⟩
            let bW : ↥D.verts := ⟨b, hbD⟩
            let Γ := edgeGraph D
            have hdegΓ : ∀ v, Γ.degree v = 2 := by
              intro v
              rw [edgeGraph_degree_eq_star hDlin hcardD v]
              exact hregD v.val v.property
            have hΓcyc : Γ.IsCycles := by
              intro v hv
              have hcard : (Γ.neighborFinset v).card = 2 := by
                rw [Γ.card_neighborFinset_eq_degree]
                exact hdegΓ v
              rw [← Γ.coe_neighborFinset v, Set.ncard_coe_finset]
              exact hcard
            have hΓconn : Γ.Connected := edgeGraph_connected hcardD hDconn hDverts_ne
            have hadj_ab : Γ.Adj aW bW :=
              ⟨fun h => hab_ne (Subtype.ext_iff.mp h), j0, hDedge0ab⟩
            let Gm := Γ.deleteEdges {s(aW, bW)}
            have hGmColor : Gm.Colorable 2 := by
              apply colorable_two_of_forall_isCycle_not_odd
              intro v p hp hodd
              let q : Γ.Walk v v := p.mapLe (SimpleGraph.deleteEdges_le (G := Γ) (s := {s(aW, bW)}))
              have hqcyc : q.IsCycle := by
                rw [SimpleGraph.Walk.isCycle_def]
                refine ⟨?_, ?_, ?_⟩
                · refine ⟨?edges⟩
                  rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
                  exact hp.isCircuit.isTrail.edges_nodup
                · intro hqnil
                  apply hp.isCircuit.ne_nil
                  have hlen : q.length = 0 := by rw [hqnil]; rfl
                  rw [SimpleGraph.Walk.length_mapLe] at hlen
                  exact (SimpleGraph.Walk.length_eq_zero_iff.mp hlen).eq_nil
                · have hsupp := SimpleGraph.Walk.support_mapLe_eq_support
                    (G := Gm) (G' := Γ) (SimpleGraph.deleteEdges_le (G := Γ) (s := {s(aW, bW)})) p
                  rw [hsupp]
                  exact hp.support_nodup
              have hq_all : ∀ w : ↥D.verts, w ∈ q.support := by
                intro w
                have hclosed : ∀ x ∈ q.toSubgraph.verts, ∀ y, Γ.Adj x y →
                    y ∈ q.toSubgraph.verts := by
                  intro x hx y hxy
                  have hsubadj : q.toSubgraph.Adj x y :=
                    (SimpleGraph.Walk.IsCycle.adj_toSubgraph_iff_of_isCycles hqcyc hΓcyc hx y).mpr hxy
                  exact q.toSubgraph.edge_vert hsubadj.symm
                have hwalk : ∀ {x y : ↥D.verts} (r : Γ.Walk x y), x ∈ q.toSubgraph.verts →
                    y ∈ q.toSubgraph.verts := by
                  intro x y r
                  induction r with
                  | nil => intro hx; exact hx
                  | cons hadj r ih =>
                      intro hx
                      exact ih (hclosed _ hx _ hadj)
                have hvS : v ∈ q.toSubgraph.verts := q.start_mem_verts_toSubgraph
                obtain ⟨r⟩ := hΓconn.preconnected v w
                exact (SimpleGraph.Walk.mem_verts_toSubgraph q).mp (hwalk r hvS)
              have haV : aW ∈ q.toSubgraph.verts :=
                (SimpleGraph.Walk.mem_verts_toSubgraph q).mpr (hq_all aW)
              have hsubadj : q.toSubgraph.Adj aW bW :=
                (SimpleGraph.Walk.IsCycle.adj_toSubgraph_iff_of_isCycles hqcyc hΓcyc haV bW).mpr hadj_ab
              have hmemq : s(aW, bW) ∈ q.edges :=
                SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hsubadj
              have hmemq' : s(aW, bW) ∈ q.edges := hmemq
              have hmemp : s(aW, bW) ∈ p.edges := by
                rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hmemq'
                exact hmemq'
              have hmemGm : s(aW, bW) ∈ Gm.edgeSet := p.edges_subset_edgeSet hmemp
              rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj] at hmemGm
              exact hmemGm.2 (Set.mem_singleton _)
            obtain ⟨C⟩ := hGmColor
            let z0 : Fin 2 := ⟨0, by norm_num⟩
            let flip : Fin 2 → Fin 2 := fun z => ⟨1 - z.val, by omega⟩
            have hflip_ne : ∀ z : Fin 2, flip z ≠ z := by
              intro z hz
              have hv : 1 - z.val = z.val := congrArg Fin.val hz
              have hlt := z.isLt
              omega
            let cD : V → Fin 2 := fun x =>
              if hx : x ∈ D.verts then C ⟨x, hx⟩ else z0
            have hcD_D : ∀ x (hx : x ∈ D.verts), cD x = C ⟨x, hx⟩ := by
              intro x hx; simp [cD, hx]
            have hcD_ne : ∀ (j : {i : ι' // i ∈ H.inducedIndices (H.verts.erase y)})
                (x z : V), j ≠ j0 → D.edge j = {x, z} → cD x ≠ cD z := by
              intro j x z hjne hset
              have hxD : x ∈ D.verts := by
                have : x ∈ D.edge j := by rw [hset]; simp
                exact D.edge_subset_verts j this
              have hzD : z ∈ D.verts := by
                have : z ∈ D.edge j := by rw [hset]; simp
                exact D.edge_subset_verts j this
              have hxz : x ≠ z := by
                intro h
                have hsub : D.edge j ⊆ {x} := by
                  rw [hset, h]
                  simp
                have := Finset.card_le_card hsub
                have hsing : ({x} : Finset V).card = 1 := by simp
                have := hcardD j
                omega
              have hΓadj : Γ.Adj ⟨x, hxD⟩ ⟨z, hzD⟩ := by
                refine ⟨fun h => hxz (Subtype.ext_iff.mp h), j, hset⟩
              have hsne : s((⟨x, hxD⟩ : ↥D.verts), (⟨z, hzD⟩ : ↥D.verts)) ≠ s(aW, bW) := by
                intro hs
                have hpairs := Sym2.eq_iff.mp hs
                have hsets : ({x, z} : Finset V) = {a, b} := by
                  rcases hpairs with ⟨hxa, hzb⟩ | ⟨hxb, hza⟩
                  · have hxa' : x = a := by simpa using congrArg Subtype.val hxa
                    have hzb' : z = b := by simpa using congrArg Subtype.val hzb
                    rw [hxa', hzb']
                  · have hxb' : x = b := by simpa using congrArg Subtype.val hxb
                    have hza' : z = a := by simpa using congrArg Subtype.val hza
                    rw [hxb', hza', Finset.pair_comm]
                have hedgeq : D.edge j = D.edge j0 := by rw [hset, hDedge0ab, hsets]
                have hjeq : j = j0 := hDlin.1 j j0 (le_of_eq hedgeq)
                exact hjne hjeq
              have hGmadj : Gm.Adj ⟨x, hxD⟩ ⟨z, hzD⟩ := by
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨hΓadj, ?_⟩
                simp only [Set.mem_singleton_iff]
                exact hsne
              have hnecol := C.valid hGmadj
              rw [hcD_D x hxD, hcD_D z hzD]
              exact hnecol
            -- choose the colour of `y`
            let t : Fin 2 := if cD a = cD b then flip (cD a) else z0
            let cH : V → Fin 2 := Function.update cD y t
            have hcH_other : ∀ x, x ≠ y → cH x = cD x := by
              intro x hx
              change Function.update cD y t x = cD x
              rw [Function.update_of_ne hx]
            have hcH_y : cH y = t := by
              change Function.update cD y t y = t
              rw [Function.update_self]
            refine ⟨cH, ?_⟩
            intro i hi
            by_cases hyi : y ∈ H.edge i
            · by_cases hii0 : i = i0
              · -- the marked hyperedge `e₀ = {y, a, b}`
                subst i
                have hsub0 : H.edge i0 ⊆ insert y {a, b} := by
                  intro x hx
                  by_cases hxy : x = y
                  · rw [hxy]; exact Finset.mem_insert_self _ _
                  · have hxtrace : x ∈ D.edge j0 := by
                      change x ∈ H.trace (H.verts.erase y) i0
                      exact Finset.mem_inter.mpr ⟨hx, Finset.mem_erase.mpr
                        ⟨hxy, H.edge_subset_verts i0 hx⟩⟩
                    rw [hDedge0ab] at hxtrace
                    exact Finset.mem_insert.mpr (Or.inr hxtrace)
                by_cases hcol : cD a = cD b
                · have ht : t = flip (cD a) := by simp [t, hcol]
                  have hta_ne : t ≠ cD a := by rw [ht]; exact hflip_ne _
                  have hae0 : a ∈ H.edge i0 := by
                    have : a ∈ D.edge j0 := by rw [hDedge0ab]; simp
                    exact (Finset.mem_inter.mp this).1
                  have hay : a ≠ y := (Finset.mem_erase.mp haD).1
                  refine ⟨y, hyi0, a, hae0, ?_⟩
                  rw [hcH_y, hcH_other a hay]
                  exact hta_ne
                · have hne_ab : cD a ≠ cD b := hcol
                  have hta : a ∈ H.edge i0 := by
                    have : a ∈ D.edge j0 := by rw [hDedge0ab]; simp
                    exact (Finset.mem_inter.mp this).1
                  have htb : b ∈ H.edge i0 := by
                    have : b ∈ D.edge j0 := by rw [hDedge0ab]; simp
                    exact (Finset.mem_inter.mp this).1
                  refine ⟨a, hta, b, htb, ?_⟩
                  have hay : a ≠ y := (Finset.mem_erase.mp haD).1
                  have hby : b ≠ y := (Finset.mem_erase.mp hbD).1
                  rw [hcH_other a hay, hcH_other b hby]
                  exact hne_ab
              · -- another edge through `y`: it cannot be ordinary
                by_cases hcard2 : (H.edge i).card = 2
                · exfalso
                  have hposerase : 0 < ((H.edge i).erase y).card := by
                    rw [Finset.card_erase_of_mem hyi, hcard2]
                    omega
                  obtain ⟨x, hxer⟩ := Finset.card_pos.mp hposerase
                  have hxy : x ≠ y := (Finset.mem_erase.mp hxer).1
                  have hxedge : x ∈ H.edge i := (Finset.mem_erase.mp hxer).2
                  have hxverts : x ∈ H.verts := H.edge_subset_verts i hxedge
                  have hxH : x ∈ H.verts := hxverts
                  let hxD : x ∈ D.verts := Finset.mem_erase.mpr ⟨hxy, hxverts⟩
                  -- `i` is not an induced edge of `D`
                  have hnotInd : i ∉ H.inducedIndices (H.verts.erase y) := by
                    intro hmem
                    have hf := (Finset.mem_filter.mp hmem).2
                    have htrace := deleteVertex_trace_eq_erase hyi hyverts
                    have hcardtr : (H.trace (H.verts.erase y) i).card = 1 := by
                      rw [htrace, Finset.card_erase_of_mem hyi, hcard2]
                    rcases hf.2 with h1 | h2
                    · rw [hcard2] at h1; omega
                    · omega
                  -- hence `D.star x` has at most one element
                  have himg_sub : ((D.star x).image (fun j => j.val)) ⊆
                      (H.star x).erase i := by
                    intro k hk
                    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
                    have hxDj : x ∈ D.edge j := (Finset.mem_filter.mp hj).2
                    have hxHj : x ∈ H.edge j.val := (Finset.mem_inter.mp hxDj).1
                    have hjne : j.val ≠ i := by
                      intro h
                      exact hnotInd (h ▸ j.property)
                    exact Finset.mem_erase.mpr ⟨hjne,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxHj⟩⟩
                  have himgcard : ((D.star x).image (fun j => j.val)).card =
                      (D.star x).card := by
                    rw [Finset.card_image_of_injOn]
                    intro u _ v _ h
                    exact Subtype.ext h
                  have hi_star_x : i ∈ H.star x :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxedge⟩
                  have hle := Finset.card_le_card himg_sub
                  rw [himgcard, hregD x hxD, Finset.card_erase_of_mem hi_star_x,
                    hreg x hxH] at hle
                  omega
                · have hcardge3 : 3 ≤ (H.edge i).card := by
                    have hpos : 0 < (H.edge i).card := Finset.card_pos.mpr ⟨y, hyi⟩
                    have hne1 : (H.edge i).card ≠ 1 := fun h => hloop i h
                    omega
                  have htracecard : 2 ≤ (H.trace (H.verts.erase y) i).card := by
                    rw [deleteVertex_trace_eq_erase hyi hyverts,
                      Finset.card_erase_of_mem hyi]
                    omega
                  have hmem : i ∈ H.inducedIndices (H.verts.erase y) :=
                    mem_inducedIndices_of_card_ge_two htracecard
                  let j : {i : ι' // i ∈ H.inducedIndices (H.verts.erase y)} := ⟨i, hmem⟩
                  have hjne : j ≠ j0 := by
                    intro hj
                    have hval : i = i0 := congrArg Subtype.val hj
                    exact hii0 hval
                  obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp (hcardD j)
                  have hsetD : D.edge j = {u, v} := hset
                  have hnecol := hcD_ne j u v hjne hsetD
                  have huD : u ∈ D.verts := by
                    have : u ∈ D.edge j := by rw [hsetD]; simp
                    exact D.edge_subset_verts j this
                  have hvD : v ∈ D.verts := by
                    have : v ∈ D.edge j := by rw [hsetD]; simp
                    exact D.edge_subset_verts j this
                  have hue : u ∈ H.edge i := by
                    have : u ∈ D.edge j := by rw [hsetD]; simp
                    exact (Finset.mem_inter.mp this).1
                  have hve : v ∈ H.edge i := by
                    have : v ∈ D.edge j := by rw [hsetD]; simp
                    exact (Finset.mem_inter.mp this).1
                  have huy : u ≠ y := (Finset.mem_erase.mp huD).1
                  have hvy : v ≠ y := (Finset.mem_erase.mp hvD).1
                  refine ⟨u, hue, v, hve, ?_⟩
                  rw [hcH_other u huy, hcH_other v hvy]
                  exact hnecol
            · -- edge not through `y`: an edge of `D`
              have hsubD : H.edge i ⊆ H.verts.erase y := by
                intro x hx
                exact Finset.mem_erase.mpr ⟨fun hxy => hyi (hxy ▸ hx),
                  H.edge_subset_verts i hx⟩
              have htrace : H.trace (H.verts.erase y) i = H.edge i :=
                Finset.inter_eq_left.mpr hsubD
              have htracecard : 2 ≤ (H.trace (H.verts.erase y) i).card := by
                rw [htrace]; omega
              have hmem : i ∈ H.inducedIndices (H.verts.erase y) :=
                mem_inducedIndices_of_card_ge_two htracecard
              let j : {i : ι' // i ∈ H.inducedIndices (H.verts.erase y)} := ⟨i, hmem⟩
              have hDedge : D.edge j = H.edge i := by
                change H.trace (H.verts.erase y) i = H.edge i
                exact htrace
              have hjne : j ≠ j0 := by
                intro hj
                have hval : i = i0 := congrArg Subtype.val hj
                exact hyi (hval ▸ hyi0)
              obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp (hcardD j)
              have hsetD : D.edge j = {u, v} := hset
              have hnecol := hcD_ne j u v hjne hsetD
              have hue : u ∈ H.edge i := by
                have : u ∈ D.edge j := by rw [hsetD]; simp
                rwa [hDedge] at this
              have hve : v ∈ H.edge i := by
                have : v ∈ D.edge j := by rw [hsetD]; simp
                rwa [hDedge] at this
              have huy : u ≠ y := fun h => hyi (h ▸ hue)
              have hvy : v ≠ y := fun h => hyi (h ▸ hve)
              refine ⟨u, hue, v, hve, ?_⟩
              rw [hcH_other u huy, hcH_other v hvy]
              exact hnecol
      · have hpiece : ∀ C (hC : C ∈ componentPieces H y),
            ∃ c : V → Fin 2, c y = ⟨0, hk0⟩ ∧
              (H.induced (insert y C)
                (componentPieces_subset_verts H hyverts hC)).IsKColoring c := by
          intro C hC
          let P := H.induced (insert y C) (componentPieces_subset_verts H hyverts hC)
          have hPconn : P.IsConnected := piece_isConnected hconn hyverts hloop hC
          have hPdeg : ∀ x ∈ P.verts, (P.star x).card ≤ 2 := by
            intro x hx
            have hxH : x ∈ H.verts := componentPieces_subset_verts H hyverts hC hx
            calc (P.star x).card ≤ (H.star x).card :=
                  star_card_le_of_induced (componentPieces_subset_verts H hyverts hC) x
              _ ≤ 2 := hdeg x hxH
          have hPstar_lt : (P.star y).card < 2 :=
            piece_star_lt_of_not_connected hconn hyverts hloop hk0 hreg hDconn hC
          have hyP : y ∈ P.verts := Finset.mem_insert_self y C
          have hPcol : P.HasKColoring 2 :=
            hypergraph_colorable_of_low_degree hk0 hPconn hPdeg hyP hPstar_lt
          exact exists_hypergraph_coloring_fix_zero hk0 hPcol
        exact hasKColoring_of_piece_colorings hk0 hyverts hpiece


end HypergraphBrooks

variable {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V]

/-- Theorem 3.2 (§3.1, p. 45; generalised Brooks, cited in the book from
[Ber89]): a connected linear loop-free hypergraph has `χ(H) ≤ Δ(H)` except
when `Δ(H) = 1`, when `Δ(H) = 2` and `H` is an odd cycle graph, or when `H`
is the complete graph on `Δ(H) + 1` vertices. The printed form lists only the
exceptions (i) `Δ = 2` odd cycle and (ii) `Δ > 2` complete graph, and is false
for `Δ = 1` (a single edge `{0, 1}` has `Δ = 1`, `χ = 2`: counterexample
`pairEdgeHypergraph` in `Chapter3/Examples.lean`, `docs/ERRATA.md` E11); the
`Δ = 1` case is added here. The book's form is componentwise for
not-necessarily-connected `H`; stated here in the connected case. -/
private lemma sum_star_card_eq_sum_inter (H : MultiHypergraph V ι) (S : Finset V)
    (_hS : S ⊆ H.verts) :
    (∑ x ∈ S, (H.star x).card) = ∑ i, (S ∩ H.edge i).card := by
  have h1 : ∀ x : V, (H.star x).card =
      ∑ i, if x ∈ H.edge i then 1 else 0 := fun x => Finset.card_filter _ _
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter]

/-- Under `Δ = 1` (linear, loop-free, nonempty edges), the chromatic number
is `2 = Δ + 1` (E11 branch). -/
theorem chromaticNumber_eq_two_of_maxStarCard_eq_one [DecidableEq ι]
    (H : MultiHypergraph V ι) (hlin : H.IsLinear) (hloop : ∀ i, ¬ H.IsLoop i)
    (hΔ : H.maxStarCard = 1) :
    H.chromaticNumber = 2 := by
  classical
  have hstar_exists : ∃ x ∈ H.verts, (H.star x).card = 1 := by
    by_contra h
    push Not at h
    have hle : H.maxStarCard = 0 := by
      unfold maxStarCard
      apply le_antisymm
      · apply Finset.sup_le
        intro x hx
        have hle1 : (H.star x).card ≤ 1 := by
          have := Finset.le_sup (f := fun y => (H.star y).card) hx
          unfold maxStarCard at hΔ
          omega
        have hne1 : (H.star x).card ≠ 1 := h x hx
        omega
      · exact Nat.zero_le _
    omega
  obtain ⟨x, hx, hx1⟩ := hstar_exists
  have hv : H.verts.Nonempty := ⟨x, hx⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (H.star x).card)
  have hxi : x ∈ H.edge i := (Finset.mem_filter.mp hi).2
  have hg2 : 1 < (H.edge i).card := by
    have hnonempty_j : ∀ j, (H.edge j).Nonempty := by
      intro j
      by_contra hj
      have hje : H.edge j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hj
      have hsub : H.edge j ⊆ H.edge i := by
        rw [hje]; exact Finset.empty_subset _
      have hji : j = i := hlin.1 j i hsub
      rw [hji] at hje
      rw [hje] at hxi
      exact Finset.notMem_empty x hxi
    have hpos : 0 < (H.edge i).card := Finset.card_pos.mpr (hnonempty_j i)
    have hne1 : (H.edge i).card ≠ 1 := fun h => hloop i h
    omega
  have hupp : H.chromaticNumber ≤ 2 := by
    have := chromaticNumber_le_maxStarCard_add_one H hlin hloop
    omega
  have hlow : ¬ H.HasKColoring 1 := by
    rintro ⟨c, hc⟩
    obtain ⟨u, hu, v, hv', huv⟩ := hc i hg2
    exact huv (Subsingleton.elim _ _)
  have hge : 2 ≤ H.chromaticNumber := by
    by_contra hlt
    have hle : H.chromaticNumber ≤ 1 := by omega
    obtain ⟨c, hc⟩ := chromaticNumber_spec H hv
    exact hlow (HasKColoring.mono hle ⟨c, hc⟩)
  omega

/-- A 2-uniform hypergraph with all vertices of star cardinality 2 and odd
order admits no 2-coloring (colour classes would have equal sizes). -/
private lemma not_hasKColoring_two_of_card_two_star_two_odd
    [DecidableEq ι] {H : MultiHypergraph V ι} (hcard2 : ∀ i, (H.edge i).card = 2)
    (hstar2 : ∀ x ∈ H.verts, (H.star x).card = 2) (hodd : Odd H.verts.card) :
    ¬ H.HasKColoring 2 := by
  classical
  rintro ⟨c, hc⟩
  let S : Fin 2 → Finset V := fun t => H.verts.filter (fun x => c x = t)
  have hSsub : ∀ t, S t ⊆ H.verts := fun t => Finset.filter_subset _ _
  have hcount : ∀ t : Fin 2, ∑ x ∈ S t, (H.star x).card = H.size := by
    intro t
    rw [sum_star_card_eq_sum_inter H (S t) (hSsub t)]
    have hedge : ∀ i, (S t ∩ H.edge i).card = 1 := by
      intro i
      obtain ⟨x, hx, y, hy, hxy⟩ := hc i (by rw [hcard2 i]; norm_num)
      have hne : x ≠ y := fun h => hxy (h ▸ rfl)
      have hsub : ({x, y} : Finset V) ⊆ H.edge i := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      have hset : H.edge i = {x, y} :=
        (Finset.eq_of_subset_of_card_le hsub
          (by rw [hcard2 i, Finset.card_pair hne])).symm
      by_cases hxt : c x = t
      · have hyt : c y ≠ t := fun h => hxy (hxt.trans h.symm)
        have hS : S t ∩ H.edge i = {x} := by
          ext z
          simp only [S, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton,
            hset, Finset.mem_insert]
          constructor
          · rintro ⟨⟨-, hzt⟩, rfl | rfl⟩
            · rfl
            · exact absurd hzt hyt
          · rintro rfl
            exact ⟨⟨H.edge_subset_verts i hx, hxt⟩, Or.inl rfl⟩
        rw [hS, Finset.card_singleton]
      · have hyt : c y = t := by
          apply Fin.ext
          have h1 : (c x).val ≠ t.val := fun h => hxt (Fin.ext h)
          have h2 : (c x).val ≠ (c y).val := fun h => hxy (Fin.ext h)
          have hxlt := (c x).isLt
          have hylt := (c y).isLt
          have htlt := t.isLt
          omega
        have hS : S t ∩ H.edge i = {y} := by
          ext z
          simp only [S, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton,
            hset, Finset.mem_insert]
          constructor
          · rintro ⟨⟨-, hzt⟩, rfl | rfl⟩
            · exact absurd hzt hxt
            · rfl
          · rintro rfl
            exact ⟨⟨H.edge_subset_verts i hy, hyt⟩, Or.inr rfl⟩
        rw [hS, Finset.card_singleton]
    calc ∑ i, (S t ∩ H.edge i).card = ∑ _i : ι, 1 :=
          Finset.sum_congr rfl (fun i _ => hedge i)
      _ = H.size := by simp [size]
  have hsum2 : ∀ t : Fin 2, ∑ x ∈ S t, (H.star x).card = 2 * (S t).card := by
    intro t
    calc ∑ x ∈ S t, (H.star x).card = ∑ _x ∈ S t, 2 :=
          Finset.sum_congr rfl (fun x hx => hstar2 x (hSsub t hx))
      _ = 2 * (S t).card := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
  have hcard_eq : (S 0).card = (S 1).card := by
    have h0 := hcount 0
    have h1 := hcount 1
    rw [hsum2 0] at h0
    rw [hsum2 1] at h1
    omega
  have hpart : H.verts.card = (S 0).card + (S 1).card := by
    have hdisj : Disjoint (S 0) (S 1) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp hx0).2
      have h1 := (Finset.mem_filter.mp hx1).2
      have : (0 : Fin 2) = 1 := h0.symm.trans h1
      exact absurd this (by decide)
    have hunion : S 0 ∪ S 1 = H.verts := by
      ext x
      simp only [S, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
      · intro hx
        have hval : (c x).val = 0 ∨ (c x).val = 1 := by
          have := (c x).isLt
          omega
        rcases hval with h0 | h1
        · left
          refine ⟨hx, ?_⟩
          exact Fin.ext h0
        · right
          refine ⟨hx, ?_⟩
          exact Fin.ext h1
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  rcases hodd with ⟨k, hk⟩
  omega

/-- Under the odd-cycle branch `(Δ = 2, all edges and stars of size 2, odd
order)`, the chromatic number is `3 = Δ + 1`. -/
theorem chromaticNumber_eq_three_of_oddCycle_branch [DecidableEq ι]
    (H : MultiHypergraph V ι) (hlin : H.IsLinear) (hloop : ∀ i, ¬ H.IsLoop i)
    (hcard2 : ∀ i, (H.edge i).card = 2)
    (hstar2 : ∀ x ∈ H.verts, (H.star x).card = 2) (hodd : Odd H.verts.card) :
    H.chromaticNumber = 3 := by
  classical
  have hv : H.verts.Nonempty := by
    rcases hodd with ⟨k, hk⟩
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hempty
    rw [hempty] at hk
    simp at hk
  have hΔ : H.maxStarCard = 2 := by
    unfold maxStarCard
    apply le_antisymm
    · apply Finset.sup_le
      intro x hx
      rw [hstar2 x hx]
    · obtain ⟨x, hx⟩ := hv
      calc (2 : ℕ) = (H.star x).card := (hstar2 x hx).symm
        _ ≤ H.verts.sup (fun y => (H.star y).card) :=
          Finset.le_sup (f := fun y => (H.star y).card) hx
  have hupp : H.chromaticNumber ≤ 3 := by
    have := chromaticNumber_le_maxStarCard_add_one H hlin hloop
    omega
  have hlow : ¬ H.HasKColoring 2 :=
    not_hasKColoring_two_of_card_two_star_two_odd hcard2 hstar2 hodd
  have hge : 3 ≤ H.chromaticNumber := by
    by_contra hlt
    have hle2 : H.chromaticNumber ≤ 2 := by omega
    obtain ⟨c, hc⟩ := chromaticNumber_spec H hv
    exact hlow (HasKColoring.mono hle2 ⟨c, hc⟩)
  omega

/-- Under the complete-graph branch `(K_{Δ+1})`, the chromatic number is
`Δ + 1 = |V|`. -/
theorem chromaticNumber_eq_maxStarCard_add_one_of_isCompleteGraph
    [DecidableEq ι] (H : MultiHypergraph V ι) (hlin : H.IsLinear)
    (hloop : ∀ i, ¬ H.IsLoop i) (hcomp : H.IsCompleteGraph)
    (hcard : H.verts.card = H.maxStarCard + 1) :
    H.chromaticNumber = H.maxStarCard + 1 := by
  classical
  have hv : H.verts.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hempty
    rw [hempty] at hcard
    simp at hcard
  have hupp : H.chromaticNumber ≤ H.maxStarCard + 1 :=
    chromaticNumber_le_maxStarCard_add_one H hlin hloop
  have hlow : H.verts.card ≤ H.chromaticNumber := by
    obtain ⟨c, hc⟩ := chromaticNumber_spec H hv
    by_contra hlt
    rw [not_le] at hlt
    have hinj : Function.Injective (fun x : ↥H.verts => c x.val) := by
      intro x y hxy
      by_contra hne
      have hneval : x.val ≠ y.val := fun h => hne (Subtype.ext h)
      obtain ⟨i, hi⟩ := hcomp x.val x.property y.val y.property hneval
      have hcard2 : (H.edge i).card = 2 := by
        rw [hi]; exact Finset.card_pair hneval
      obtain ⟨u, hu, v, hve, huv⟩ := hc i (by rw [hcard2]; norm_num)
      have hu' : u = x.val ∨ u = y.val := by
        have : u ∈ ({x.val, y.val} : Finset V) := by rw [← hi]; exact hu
        simpa [Finset.mem_insert, Finset.mem_singleton] using this
      have hv' : v = x.val ∨ v = y.val := by
        have : v ∈ ({x.val, y.val} : Finset V) := by rw [← hi]; exact hve
        simpa [Finset.mem_insert, Finset.mem_singleton] using this
      have hcolxy : c x.val = c y.val := hxy
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact huv rfl
      · exact huv hcolxy
      · exact huv hcolxy.symm
      · exact huv rfl
    have hle := Fintype.card_le_of_injective (fun x : ↥H.verts => c x.val) hinj
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    omega
  omega

@[bretto "B3.2-thm" (page := 45) (status := proved) (fidelity := corrected) (note := "Δ=1 exception added, printed form false (E11); χ=Δ+1 in exceptional branches; connected case; brute-force audited n<=6")]
theorem chromaticNumber_le_maxStarCard_of_isConnected_of_isLinear
    [DecidableEq ι] (H : MultiHypergraph V ι) (hconn : H.IsConnected)
    (hlin : H.IsLinear) (hloop : ∀ i, ¬ H.IsLoop i) :
    H.chromaticNumber ≤ H.maxStarCard ∨
      (H.maxStarCard = 1 ∧ H.chromaticNumber = 2) ∨
      (H.maxStarCard = 2 ∧ (∀ i, (H.edge i).card = 2) ∧
        (∀ x ∈ H.verts, (H.star x).card = 2) ∧ Odd H.verts.card ∧
        H.chromaticNumber = 3) ∨
      (H.IsCompleteGraph ∧ H.verts.card = H.maxStarCard + 1 ∧
        H.chromaticNumber = H.maxStarCard + 1) := by
  classical
  by_cases hΔ0 : H.maxStarCard = 0
  · by_cases hempty : H.verts = ∅
    · left
      rw [chromaticNumber_eq_zero_of_verts_empty H hempty, hΔ0]
    · have hne : H.verts.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      have hnoedge : ∀ i x, x ∉ H.edge i := by
        intro i x hx
        have hxV : x ∈ H.verts := H.edge_subset_verts i hx
        have hpos : 0 < (H.star x).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
        have hle : (H.star x).card ≤ H.maxStarCard :=
          Finset.le_sup (f := fun x => (H.star x).card) hxV
        omega
      have hsingle : ∀ x ∈ H.verts, ∀ y ∈ H.verts, x = y := by
        intro x hx y hy
        obtain ⟨n, hw⟩ := hconn x hx y hy
        induction hw with
        | zero x => rfl
        | succ hstep hrest ih =>
            rename_i x0 v z m
            obtain ⟨i, hxi, -⟩ := hstep
            exact absurd hxi (hnoedge i x0)
      have hcard : H.verts.card = 1 := by
        obtain ⟨x, hx⟩ := hne
        have hle : H.verts.card ≤ 1 :=
          Finset.card_le_one.mpr (fun a ha b hb => hsingle a ha b hb)
        have hpos : 0 < H.verts.card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      have hcomp : H.IsCompleteGraph := by
        intro x hx y hy hxy
        exact absurd (hsingle x hx y hy) hxy
      have hcardv : H.verts.card = H.maxStarCard + 1 := by omega
      refine Or.inr (Or.inr (Or.inr ⟨hcomp, hcardv, ?_⟩))
      exact chromaticNumber_eq_maxStarCard_add_one_of_isCompleteGraph
        H hlin hloop hcomp hcardv
  · by_cases hΔ1 : H.maxStarCard = 1
    · refine Or.inr (Or.inl ⟨hΔ1, ?_⟩)
      exact chromaticNumber_eq_two_of_maxStarCard_eq_one H hlin hloop hΔ1
    · by_cases hΔ2 : H.maxStarCard = 2
      · by_cases hbig : ∃ i, 3 ≤ (H.edge i).card
        · have hcol : H.HasKColoring 2 :=
            hypergraph_colorable_two_of_exists_edge_three_plus H.verts.card H rfl
              hconn hlin hloop (le_of_eq hΔ2) hbig
          left
          rw [hΔ2]
          exact chromaticNumber_min H hcol
        · push Not at hbig
          have hverts_ne : H.verts.Nonempty := by
            by_contra hne
            have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
            have hzero : H.maxStarCard = 0 := by
              unfold maxStarCard
              simp [hempty]
            omega
          have hex_nonempty : ∃ i, (H.edge i).Nonempty := by
            obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_sup H.verts hverts_ne
              (fun x => (H.star x).card)
            have hxcard : (H.star x).card = 2 := by
              unfold maxStarCard at hΔ2
              omega
            obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (H.star x).card)
            exact ⟨i, ⟨x, (Finset.mem_filter.mp hi).2⟩⟩
          have hnonempty_all : ∀ i, (H.edge i).Nonempty := by
            intro i
            by_contra hni
            have hempty : H.edge i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hni
            obtain ⟨j, hj⟩ := hex_nonempty
            obtain ⟨x, hx⟩ := hj
            have hsub : H.edge i ⊆ H.edge j := by
              rw [hempty]
              exact Finset.empty_subset _
            have hij : i = j := hlin.1 i j hsub
            exact hni (by
              have hx' : x ∈ H.edge i := by rwa [hij]
              exact ⟨x, hx'⟩)
          have hcard2 : ∀ i, (H.edge i).card = 2 := by
            intro i
            have hpos : 0 < (H.edge i).card := Finset.card_pos.mpr (hnonempty_all i)
            have hle2 : (H.edge i).card ≤ 2 := by
              have := hbig i
              omega
            have hne1 : (H.edge i).card ≠ 1 := fun h => hloop i h
            omega
          have hΓconn : (edgeGraph H).Connected :=
            edgeGraph_connected hcard2 hconn hverts_ne
          have hΓmax : (edgeGraph H).maxDegree = 2 := by
            rw [edgeGraph_maxDegree_eq_maxStarCard hlin hcard2, hΔ2]
          by_cases htop : edgeGraph H = ⊤
          · have hcomp : H.IsCompleteGraph := (edgeGraph_eq_top_iff).mp htop
            have htopmax : (⊤ : SimpleGraph ↥H.verts).maxDegree = 2 := by
              simpa [htop] using hΓmax
            rw [SimpleGraph.maxDegree_top] at htopmax
            obtain ⟨x, hx⟩ := hverts_ne
            have hpos : 0 < Fintype.card ↥H.verts :=
              Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
            have hc3 : Fintype.card ↥H.verts = 3 := by omega
            have hcardv : H.verts.card = H.maxStarCard + 1 := by
              rw [hΔ2, ← Fintype.card_coe H.verts, hc3]
            refine Or.inr (Or.inr (Or.inr ⟨hcomp, hcardv, ?_⟩))
            exact chromaticNumber_eq_maxStarCard_add_one_of_isCompleteGraph
              H hlin hloop hcomp hcardv
          · by_cases hodd : IsOddCycleGraph (edgeGraph H)
            · have hstars : ∀ x ∈ H.verts, (H.star x).card = 2 := by
                intro x hx
                rw [← edgeGraph_degree_eq_star hlin hcard2 ⟨x, hx⟩]
                exact hodd.2.1 ⟨x, hx⟩
              have hoddCard : Odd H.verts.card := by
                rw [← Fintype.card_coe H.verts]
                exact hodd.2.2
              refine Or.inr (Or.inr (Or.inl ⟨hΔ2, hcard2, hstars, hoddCard, ?_⟩))
              exact chromaticNumber_eq_three_of_oddCycle_branch
                H hlin hloop hcard2 hstars hoddCard
            · have hcol := colorable_maxDegree_of_connected_of_ne_top_of_not_isOddCycleGraph
                (edgeGraph H) hΓconn htop hodd
              rw [hΓmax] at hcol
              have hHcol : H.HasKColoring 2 :=
                hasKColoring_of_edgeGraph_colorable (by norm_num) hcard2 hcol
              left
              rw [hΔ2]
              exact chromaticNumber_min H hHcol
      · have hge3 : 3 ≤ H.maxStarCard := by omega
        by_cases hcomp : H.IsCompleteGraph ∧ H.verts.card = H.maxStarCard + 1
        · refine Or.inr (Or.inr (Or.inr ⟨hcomp.1, hcomp.2, ?_⟩))
          exact chromaticNumber_eq_maxStarCard_add_one_of_isCompleteGraph
            H hlin hloop hcomp.1 hcomp.2
        · have hcol : H.HasKColoring H.maxStarCard :=
            hypergraph_colorable_of_maxStarCard_ge_three H.maxStarCard hge3
              H.verts.card H rfl hconn hlin hloop rfl hcomp
          left
          exact chromaticNumber_min H hcol


/-! ### Disconnected form of Theorem 3.2 (componentwise Brooks theorem) -/

section HypergraphBrooksDisconnected

variable {V : Type u} {ι : Type v} [Fintype ι] [DecidableEq V] [DecidableEq ι]

/-- An odd-cycle component in the sense of Theorem 3.2(i): a connected
component of `H` (the reachable set of `r`, realised as `restrictTo`) is a
2-uniform 2-regular graph on an odd number of vertices, with global
`Δ(H) = 2`. -/
private def OddCycleComponent (H : MultiHypergraph V ι) (r : V) : Prop :=
  let C := reachComponent H r
  let K := restrictTo H C
  H.maxStarCard = 2 ∧
    (∀ j, (K.edge j).card = 2) ∧
    (∀ x ∈ K.verts, (K.star x).card = 2) ∧
    Odd C.card

/-- A complete-graph component in the sense of Theorem 3.2(ii): the connected
component of `r` is a complete graph on `Δ(H) + 1` vertices. (Allowing any
`Δ`, this also covers the corrected `Δ = 0` isolated-vertex and `Δ = 1`
single-edge cases.) -/
private def CompleteComponent (H : MultiHypergraph V ι) (r : V) : Prop :=
  let C := reachComponent H r
  let K := restrictTo H C
  K.IsCompleteGraph ∧ C.card = H.maxStarCard + 1

omit [DecidableEq ι] in
private lemma restrictTo_reachComponent_isConnected
    (H : MultiHypergraph V ι) {r : V} (_hr : r ∈ H.verts) :
    (restrictTo H (reachComponent H r)).IsConnected := by
  classical
  intro x hx y hy
  have hxC : x ∈ H.verts ∧ ∃ n, H.WalkIn n r x := mem_reachComponent.mp hx
  have hyC : y ∈ H.verts ∧ ∃ m, H.WalkIn m r y := mem_reachComponent.mp hy
  obtain ⟨n, hxr⟩ := hxC.2
  obtain ⟨m, hry⟩ := hyC.2
  have hwalk : H.WalkIn (n + m) x y := hxr.symm.append hry
  have hclosed : ∀ i, (∃ z ∈ H.edge i, z ∈ reachComponent H r) →
      H.edge i ⊆ reachComponent H r := by
    intro i ⟨z, hzi, hzC⟩
    exact edge_subset_reachComponent_of_mem (H := H) (r := r) hzi hzC
  exact ⟨n + m, restrictTo_walkIn_of_mem (H := H) (C := reachComponent H r) hclosed hwalk hx hy⟩

omit [DecidableEq ι] in
private lemma restrictTo_isLinear (H : MultiHypergraph V ι) (C : Finset V)
    (hlin : H.IsLinear) : (restrictTo H C).IsLinear := by
  constructor
  · intro i j hij
    apply Subtype.ext
    exact hlin.1 i.val j.val hij
  · intro i j hij
    exact hlin.2 i.val j.val (fun h => hij (Subtype.ext h))

omit [DecidableEq ι] in
private lemma restrictTo_isLoopFree (H : MultiHypergraph V ι) (C : Finset V)
    (hloop : ∀ i, ¬ H.IsLoop i) :
    ∀ i, ¬ (restrictTo H C).IsLoop i := by
  intro i hi
  exact hloop i.val hi

private lemma restrictTo_maxStarCard_le (H : MultiHypergraph V ι) (C : Finset V)
    (hC : C ⊆ H.verts) :
    (restrictTo H C).maxStarCard ≤ H.maxStarCard := by
  classical
  unfold maxStarCard
  apply Finset.sup_le
  intro x hx
  have hstar_le : ((restrictTo H C).star x).card ≤ (H.star x).card := by
    let sc := (restrictTo H C).star x
    have himg : sc.image Subtype.val ⊆ H.star x := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have hxj : x ∈ H.edge j.val := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩
    calc
      sc.card = (sc.image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (H.star x).card := Finset.card_le_card himg
  exact hstar_le.trans (Finset.le_sup (f := fun y => (H.star y).card) (hC hx))

omit [DecidableEq ι] in
private lemma edgeProperOn_of_restrictTo_isKColoring
    (H : MultiHypergraph V ι) (C : Finset V) {k : ℕ} {c : V → Fin k}
    (hc : (restrictTo H C).IsKColoring c) :
    EdgeProperOn H k C c := by
  intro i hsub hcard
  have hcardK : 1 < ((restrictTo H C).edge ⟨i, hsub⟩).card := by
    simpa [restrictTo] using hcard
  obtain ⟨x, hx, y, hy, hxy⟩ := hc ⟨i, hsub⟩ hcardK
  exact ⟨x, hx, y, hy, hxy⟩

omit [DecidableEq ι] in
private lemma hasKColoring_restrictTo_of_hasKColoring
    (H : MultiHypergraph V ι) (C : Finset V) {k : ℕ}
    (h : H.HasKColoring k) : (restrictTo H C).HasKColoring k := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  intro i hi
  exact hc i.val (by simpa [restrictTo] using hi)

omit [DecidableEq ι] in
private lemma reachComponent_singleton_of_maxStarCard_eq_zero
    (H : MultiHypergraph V ι) (hΔ : H.maxStarCard = 0) {r : V}
    (hr : r ∈ H.verts) :
    reachComponent H r = {r} := by
  classical
  have hnoedge_r : ∀ i, r ∉ H.edge i := by
    intro i hri
    have hpos : 0 < (H.star r).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hri⟩⟩
    have hle : (H.star r).card ≤ H.maxStarCard :=
      Finset.le_sup (f := fun x => (H.star x).card) hr
    omega
  ext y
  constructor
  · intro hy
    have hyC : y ∈ H.verts ∧ ∃ n, H.WalkIn n r y := mem_reachComponent.mp hy
    obtain ⟨_, n, hwalk⟩ := hyC
    cases hwalk with
    | zero => exact Finset.mem_singleton.mpr rfl
    | succ hstep _ =>
        obtain ⟨i, hri, -⟩ := hstep
        exact absurd hri (hnoedge_r i)
  · intro hy
    rw [Finset.mem_singleton] at hy
    rw [hy]
    exact r_mem_reachComponent hr

omit [DecidableEq ι] in
private lemma chromaticNumber_eq_of_completeComponent
    (H : MultiHypergraph V ι) (hlin : H.IsLinear)
    (hloop : ∀ i, ¬ H.IsLoop i) {r : V} (hr : r ∈ H.verts)
    (hcomp : CompleteComponent H r) :
    H.chromaticNumber = H.maxStarCard + 1 := by
  classical
  let C := reachComponent H r
  let K := restrictTo H C
  obtain ⟨hKcomp, hcardC⟩ := hcomp
  have hcardC' : C.card = H.maxStarCard + 1 := hcardC
  have hrC : r ∈ C := r_mem_reachComponent hr
  have hCsub : C ⊆ H.verts := reachComponent_subset_verts H r
  have hCne : C.Nonempty := ⟨r, hrC⟩
  have hlow : ¬ H.HasKColoring H.maxStarCard := by
    intro hcol
    have hcolK : K.HasKColoring H.maxStarCard :=
      hasKColoring_restrictTo_of_hasKColoring H C hcol
    obtain ⟨c, hcK⟩ := hcolK
    have hinj : Function.Injective (fun z : ↥C => c z.val) := by
      intro z1 z2 hcineq
      by_contra hzneq
      have hxne : z1.val ≠ z2.val := fun h => hzneq (Subtype.ext h)
      obtain ⟨j, hj⟩ := hKcomp z1.val z1.property z2.val z2.property hxne
      have hcardj : 1 < (K.edge j).card := by
        rw [hj]
        simp [hxne]
      obtain ⟨u, hu, v, hv, huv⟩ := hcK j hcardj
      rw [hj] at hu hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      apply huv
      have hz1z2 : c z1.val = c z2.val := hcineq
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp_all
    have hcardle : C.card ≤ H.maxStarCard := by
      rw [← Fintype.card_coe C, ← Fintype.card_fin H.maxStarCard]
      exact Fintype.card_le_of_injective (fun z : ↥C => c z.val) hinj
    omega
  have hupper : H.chromaticNumber ≤ H.maxStarCard + 1 :=
    chromaticNumber_le_maxStarCard_add_one H hlin hloop
  have hge : H.maxStarCard + 1 ≤ H.chromaticNumber := by
    by_contra hlt
    have hle : H.chromaticNumber ≤ H.maxStarCard := by omega
    have hv : H.verts.Nonempty := by
      obtain ⟨x, hx⟩ := hCne
      exact ⟨x, hCsub hx⟩
    obtain ⟨c, hc⟩ := chromaticNumber_spec H hv
    exact hlow (HasKColoring.mono hle ⟨c, hc⟩)
  omega

private lemma chromaticNumber_eq_three_of_oddCycleComponent
    (H : MultiHypergraph V ι) (hlin : H.IsLinear)
    (hloop : ∀ i, ¬ H.IsLoop i) {r : V} (hr : r ∈ H.verts)
    (hodd : OddCycleComponent H r) :
    H.chromaticNumber = 3 := by
  classical
  let C := reachComponent H r
  let K := restrictTo H C
  obtain ⟨hΔ2, hcard2, hstar2, hCodd⟩ := hodd
  have hrC : r ∈ C := r_mem_reachComponent hr
  have hCsub : C ⊆ H.verts := reachComponent_subset_verts H r
  have hKlin : K.IsLinear := restrictTo_isLinear H C hlin
  have hKloop : ∀ j, ¬ K.IsLoop j := restrictTo_isLoopFree H C hloop
  have hKχ : K.chromaticNumber = 3 :=
    chromaticNumber_eq_three_of_oddCycle_branch K hKlin hKloop hcard2 hstar2 hCodd
  have hlow : ¬ H.HasKColoring 2 := by
    intro hcol
    have hcolK : K.HasKColoring 2 :=
      hasKColoring_restrictTo_of_hasKColoring H C hcol
    have hle : K.chromaticNumber ≤ 2 := chromaticNumber_min K hcolK
    omega
  have hupper : H.chromaticNumber ≤ 3 := by
    have h := chromaticNumber_le_maxStarCard_add_one H hlin hloop
    omega
  have hv : H.verts.Nonempty := by
    have hpos : 0 < C.card := by
      rcases hCodd with ⟨k, hk⟩
      rw [hk]
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, hCsub hx⟩
  have hge : 3 ≤ H.chromaticNumber := by
    by_contra hlt
    have hle : H.chromaticNumber ≤ 2 := by omega
    obtain ⟨c, hc⟩ := chromaticNumber_spec H hv
    exact hlow (HasKColoring.mono hle ⟨c, hc⟩)
  omega

private lemma exists_component_coloring_of_no_exception
    (H : MultiHypergraph V ι) (hlin : H.IsLinear)
    (hloop : ∀ i, ¬ H.IsLoop i)
    (hΔ0 : H.maxStarCard ≠ 0) (hΔ1 : H.maxStarCard ≠ 1)
    (hnoOdd : ¬ ∃ r ∈ H.verts, OddCycleComponent H r)
    (hnoComp : ¬ ∃ r ∈ H.verts, CompleteComponent H r)
    {r : V} (hr : r ∈ H.verts) :
    ∃ c : V → Fin H.maxStarCard,
      EdgeProperOn H H.maxStarCard (reachComponent H r) c := by
  classical
  let C := reachComponent H r
  let K := restrictTo H C
  have hrC : r ∈ C := r_mem_reachComponent hr
  have hCsub : C ⊆ H.verts := reachComponent_subset_verts H r
  have hKconn : K.IsConnected := restrictTo_reachComponent_isConnected H hr
  have hKlin : K.IsLinear := restrictTo_isLinear H C hlin
  have hKloop : ∀ j, ¬ K.IsLoop j := restrictTo_isLoopFree H C hloop
  have hKΔle : K.maxStarCard ≤ H.maxStarCard :=
    restrictTo_maxStarCard_le H C hCsub
  have hΔge2 : 2 ≤ H.maxStarCard := by
    have hpos : 0 < H.maxStarCard := Nat.pos_of_ne_zero hΔ0
    omega
  have color_of_le : ∀ {m : ℕ}, K.chromaticNumber ≤ m → m ≤ H.maxStarCard →
      ∃ c : V → Fin H.maxStarCard, EdgeProperOn H H.maxStarCard C c := by
    intro m hm hmeq
    obtain ⟨c, hc⟩ := chromaticNumber_spec K ⟨r, hrC⟩
    have hcol : K.HasKColoring H.maxStarCard :=
      HasKColoring.mono (le_trans hm hmeq) ⟨c, hc⟩
    obtain ⟨c', hc'⟩ := hcol
    exact ⟨c', edgeProperOn_of_restrictTo_isKColoring H C hc'⟩
  have hbrooks :=
    chromaticNumber_le_maxStarCard_of_isConnected_of_isLinear K hKconn hKlin hKloop
  rcases hbrooks with hleft | ⟨hKΔ1, hKχ2⟩ | ⟨hKΔ2, hKcard2, hKstar2, hKodd, hKχ3⟩ |
      ⟨hKcomp, hKcardC, hKχcomp⟩
  · exact color_of_le (m := K.maxStarCard) hleft hKΔle
  · exact color_of_le (m := 2) (by omega) hΔge2
  · by_cases hΔ2 : H.maxStarCard = 2
    · have hocc : OddCycleComponent H r := ⟨hΔ2, hKcard2, hKstar2, hKodd⟩
      exact absurd ⟨r, hr, hocc⟩ hnoOdd
    · have hΔge3 : 3 ≤ H.maxStarCard := by omega
      exact color_of_le (m := 3) (by omega) hΔge3
  · by_cases hKΔeq : K.maxStarCard = H.maxStarCard
    · have hcardC' : C.card = H.maxStarCard + 1 := by
        have hval : C.card = K.maxStarCard + 1 := by
          simpa [restrictTo, K, C] using hKcardC
        omega
      have hcomp : CompleteComponent H r := ⟨hKcomp, hcardC'⟩
      exact absurd ⟨r, hr, hcomp⟩ hnoComp
    · have hKΔlt : K.maxStarCard < H.maxStarCard :=
        lt_of_le_of_ne hKΔle hKΔeq
      have hle : K.maxStarCard + 1 ≤ H.maxStarCard := by omega
      exact color_of_le (m := K.maxStarCard + 1) (le_of_eq hKχcomp) hle

/-- Theorem 3.2 (§3.1, p. 45), disconnected general form: a linear loop-free
hypergraph has `χ(H) ≤ Δ(H)` except when (i) `Δ(H) = 1` (the corrected
single-edge/isolated-place exception, ERRATA E11), (ii) `Δ(H) = 2` and some
connected component is an odd cycle, or (iii) some connected component is a
complete graph on `Δ(H) + 1` vertices (which also covers the isolated-vertex
`Δ = 0` case). In every exceptional branch `χ(H) = Δ(H) + 1`. The proof
patches colorings of the connected components (the `reachComponent` pieces)
and applies the connected theorem to each. -/
@[bretto "B3.2-thm-disconnected" (page := 45) (status := proved) (fidelity := corrected)
  (note := "componentwise Brooks form; Δ=1 corrected; odd-cycle/complete exceptional components; exact χ=Δ+1")]
theorem chromaticNumber_le_maxStarCard_or_component_exceptions
    (H : MultiHypergraph V ι) (hlin : H.IsLinear)
    (hloop : ∀ i, ¬ H.IsLoop i) :
    H.chromaticNumber ≤ H.maxStarCard ∨
      (H.maxStarCard = 1 ∧ H.chromaticNumber = 2) ∨
      (H.maxStarCard = 2 ∧
        (∃ r ∈ H.verts, OddCycleComponent H r) ∧
        H.chromaticNumber = 3) ∨
      (∃ r ∈ H.verts, CompleteComponent H r ∧
        H.chromaticNumber = H.maxStarCard + 1) := by
  classical
  by_cases hv : H.verts.Nonempty
  · by_cases hΔ0 : H.maxStarCard = 0
    · obtain ⟨r, hr⟩ := hv
      have hC : reachComponent H r = {r} :=
        reachComponent_singleton_of_maxStarCard_eq_zero H hΔ0 hr
      have hcompK : (restrictTo H (reachComponent H r)).IsCompleteGraph := by
        intro x hx y hy hxy
        have hxr : x = r := by simpa [restrictTo, hC] using hx
        have hyr : y = r := by simpa [restrictTo, hC] using hy
        exact absurd hxy (by simp [hxr, hyr])
      have hcardC : (reachComponent H r).card = H.maxStarCard + 1 := by
        rw [hC, hΔ0]
        simp
      have hcomp : CompleteComponent H r := ⟨hcompK, hcardC⟩
      refine Or.inr (Or.inr (Or.inr ⟨r, hr, hcomp, ?_⟩))
      exact chromaticNumber_eq_of_completeComponent H hlin hloop hr hcomp
    · by_cases hΔ1 : H.maxStarCard = 1
      · refine Or.inr (Or.inl ⟨hΔ1, ?_⟩)
        exact chromaticNumber_eq_two_of_maxStarCard_eq_one H hlin hloop hΔ1
      · by_cases hodd : ∃ r ∈ H.verts, OddCycleComponent H r
        · obtain ⟨r, hr, hocc⟩ := hodd
          have hΔ2 : H.maxStarCard = 2 := hocc.1
          refine Or.inr (Or.inr (Or.inl ⟨hΔ2, ⟨r, hr, hocc⟩, ?_⟩))
          exact chromaticNumber_eq_three_of_oddCycleComponent H hlin hloop hr hocc
        · by_cases hcomp : ∃ r ∈ H.verts, CompleteComponent H r
          · obtain ⟨r, hr, hc⟩ := hcomp
            refine Or.inr (Or.inr (Or.inr ⟨r, hr, hc, ?_⟩))
            exact chromaticNumber_eq_of_completeComponent H hlin hloop hr hc
          · have hΔ0pos : 0 < H.maxStarCard := Nat.pos_of_ne_zero hΔ0
            have hcol : H.HasKColoring H.maxStarCard :=
              hasKColoring_of_local_colorings (H := H) (k := H.maxStarCard) hΔ0pos
                (fun r hr => exists_component_coloring_of_no_exception H hlin hloop
                  hΔ0 hΔ1 hodd hcomp hr)
            left
            exact chromaticNumber_min H hcol
  · left
    have hempty : H.verts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hv
    rw [chromaticNumber_eq_zero_of_verts_empty H hempty]
    exact Nat.zero_le _

end HypergraphBrooksDisconnected

end MultiHypergraph

end Bretto
