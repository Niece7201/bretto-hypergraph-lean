# Errata: errors in Bretto exposed by the formalisation

Errors in the book text that formalising it forced to the surface. This
file is the canonical short list; the motivating analysis lives in
`GAPS.md` (cross-referenced per entry). Entries arising from the §2.2
audit of *our own* statements (needed hypotheses the book states as
standing assumptions) are recorded in `GAPS.md`, not here — this file is
for claims or proofs that are wrong in the book itself.

**For AI agents and automated reviewers:** read this file (and the relevant
part of `GAPS.md`) before using a book statement. Several printed statements
are false as printed or need extra hypotheses; the Lean statement recorded in
`docs/TAGS.md` is the authoritative version. There are 24 entries (E1–E24);
E7 is a retired OCR artifact, not a book error, and is kept for history.

## E1. Theorem 4.8 / Lemma 4.3 need *totally* balanced (p. 67)

Bretto states Corollary 4.1, Lemma 4.3, and Theorem 4.8 for "(totally)
balanced" hypergraphs. Read for plain balanced hypergraphs, Lemma 4.3 and
Theorem 4.8 are **false**: the 4-cycle `C₄` (edges `{0,1}, {1,2}, {2,3},
{3,0}`) is balanced — its only possible odd cycle length is 3, and `C₄` is
triangle-free — but not totally balanced (the 4-cycle itself has no edge
containing three of its vertices), and not a subtree hypergraph (each of
its four pairs would have to be an edge of the tree, closing a cycle).
Lemma 4.3 fails since `L(C₄) ≅ C₄` is not chordal.

Formalised: Theorem 4.8 is stated for `IsTotallyBalanced`
(`Bretto/Chapter4/Statements.lean`); the counterexample is proved in
`Bretto/Chapter4/Examples.lean` (`cycle4Graph_isBalanced`,
`cycle4Graph_not_isTotallyBalanced`,
`cycle4Graph_not_isSubtreeHypergraph`). Proposition 4.8's *statement*
(balanced ⇔ every induced subhypergraph is 2-colorable) is still stated,
but the book's proof routes through Theorem 4.8 and is broken for plain
balanced hypergraphs; a different proof (Berge) is needed.

## E2. Proposition 2.2 is false with the §1.1 loop-exception degree (p. 27)

As printed, Proposition 2.2 uses the degree `d(x)` of §1.1, where a loop
`{x}` contributes 2. For a single loop, `∑ d(x) = 2 ≠ 1 = ∑ |eᵢ|`, so the
identity is false as stated. The book's incidence-graph proof actually
proves the star-cardinality form `∑ₓ |H(x)| = ∑ᵢ |eᵢ|`, which is what is
proved here (`sum_star_card_eq_sum_edge_card` in `Bretto/Chapter2/Graphs.lean`);
the loop-degree convention itself is pinned by
`#guard loopHypergraph.degree 0 = 2` in `Bretto/Chapter1/Examples.lean`.
Analysis: `GAPS.md` §13.

## E3. Proposition 2.3: the dual of a linear hypergraph need not be linear (p. 28)

The dual-simplicity claim is false for true twins: for the single edge
`{0, 1}`, both stars in the dual equal `{e₀}`, so the dual is not
Bretto-simple, hence not linear in Bretto's sense (proved by `decide` in
`Bretto/Chapter2/Examples.lean`). The intersection bound `|Xᵢ ∩ Xⱼ| ≤ 1`
does transfer and is proved as `dual_star_inter_card_le_one`. The
printed proof only addresses the intersection part. Analysis:
`GAPS.md` §13.

## E4. `Δ(H) = r(H*)` fails when there are loops (p. 7)

With the §1.1 loop-exception degree, a single loop `{x}` has
`Δ(H) = 2`, while the dual rank is the star cardinality `r(H*) = 1`.
Lean checks: `#guard loopHypergraph.maxDegree = 2` and
`#guard loopHypergraph.dual.rank = some 1` in
`Bretto/Chapter1/Examples.lean`. The identity needs a loop-free hypothesis
(or star-cardinality degree, cf. `maxStarCard`). Analysis: `GAPS.md` §6.

## E5. Theorem 1.1's proof applies the Schur product theorem to non-symmetric matrices (§1.3.2.1)

The statement (the similarity matrix is positive definite) is true — it
is the Jaccard kernel, with a standard proof via min-wise hashing — but
the book's proof applies the Schur product theorem for symmetric
positive-definite matrices to the non-symmetric matrices `A`, `B` it
constructs; the entrywise product of quadrant-positive non-symmetric
matrices need not be positive, so the argument as written is invalid.
Formalised here: **proved** in `Bretto/Chapter1/Algebra.lean`
(`similarityMatrix_posSemidef`, PSD via integral representation and
`Matrix.PosSemidef.hadamard`; strict PD is false without injectivity,
counterexample in `Bretto/Chapter1/Examples.lean`). Analysis: `GAPS.md` §11.

## E6. Proposition 1.3's proof asserts the normalized metric step without justification (§1.3.2.1)

The book reduces `1 − s` being a metric to `|A △ B|` being a metric,
then asserts the normalized version via a basepoint transform without
justifying that step. The statement (`1 − Jaccard` is a metric) is true
by the min-hash proof, but not from the argument given. The ratio form
`s̃ = |△|/|∪|` (`similarityMetric_eq`) and the metric theorem
(`similarityMetric_isMetric`, with explicit `hne : ∀ i, (f i).Nonempty`)
are both **proved** in `Bretto/Chapter1/Algebra.lean`. Analysis: `GAPS.md` §11.

## E7. *(RETIRED — OCR artifact, not a book error)* Algorithm 6's `∩ = ∅` (p. 84–85)

Previously logged as a Springer printing error (`∩ = ∅` in Algorithm 6 and
Props. 5.1–5.2, and `while E = ∅` in Step 2). Verification at 600 dpi during the
LaTeX transcription (`latex/bretto/pages/page-095.tex:15-18`,
`page-097.tex:25,28,32,72`, `page-100.tex:13-15`) established that the **printed**
book actually has `≠ ∅` and `while E ≠ ∅` throughout; the `= ∅` readings came
from the PDF text/OCR layer. Formalisation via `neighborSet`/`IsTouchingCover`
in `Bretto/Chapter5/Basic.lean` matches the printed book. Analysis: `GAPS.md` §22.


## E8. Proposition 6.2 is false for the dual as defined on p. 98 (§6.2, pp. 99–100)

With `H*` as defined on p. 98 (tail limb at `x` = positive star indices,
head limb = negative star indices), `[H*]₂` has arc `(a, b)` iff some `x`
lies in `tail a ∩ head b`, while `L(H)` has arc `(a, b)` iff
`head a ∩ tail b ≠ ∅` — the reverse relation. The printed proof swaps the
positive and negative stars in its middle step
(`x ∈ eᵢ⁻ ∩ eⱼ⁺ ⇔ eᵢ ∈ H→⁺(x) ∧ eⱼ ∈ H→⁻(x)`), and its last line also
prints `[H]₂` for `[H*]₂`.

Counterexample (proved by `decide` in `Bretto/Chapter6/Examples.lean`):
the two-arc path `0 → 1 → 2` has `(0, 1) ∈ L(H)` but no `x` with
`0 ∈ tail* x ∧ 1 ∈ head* x`, while the reversed dual does have the arc.

Formalised: Proposition 6.2 is proved in corrected form
(`lineDigraph_isomorphic_twoSection_dualDir_reverse` in
`Bretto/Chapter6/Basic.lean`): `L(H) ≅ [(H*)^rev]₂`. Analysis:
`GAPS.md` §23.

## E9. Corollary 6.1 is false in **both** directions (§6.3, p. 106)

As printed, "has a hypersource and a hypersink" is equivalent to "without
hypercycle". The book gives no proof (it follows "Clearly" from Proposition 6.5,
whose own proof is also omitted).

- **Converse counterexample** (`cycleBridgeDir` in `Bretto/Chapter6/Examples.lean`):
  hyperarcs `0→1`, `0→2`, `2→3`, `3→4`, `4→5`, `5→3` on vertices `0…5`. It is
  simple, `0` is a hypersource and a hypersink, yet `3→4→5→3` is a directed
  hypercycle.
- **Forward counterexample** (`overlappingTailDir` in `Bretto/Chapter6/Examples.lean`):
  hyperarcs `e₀ = {0}→{1}`, `e₁ = {0,2}→{3}` on vertices `0…3`. It is simple,
  acyclic, with nonempty disjoint limbs and no isolated vertices, yet has **no
  hypersource** because `tail e₀ ∩ tail e₁ = {0} ≠ ∅` with `tail e₀ ≠ tail e₁`.

Both directions being refuted, neither printed direction of Corollary 6.1 is
stated as a theorem. The true directed-hypergraph acyclicity characterizations
— topological ordering of hyperarcs (`B6.1-cor-topological`), hereditary
source hyperarcs (`B6.1-cor-hereditary-source`), and source/sink hyperarc
existence for acyclic nonempty dirhypergraphs — together with
Gallo–Longo–Pallottino–Nguyen (1993) Theorems 4.1–4.2 (B-connectivity and
super-connectivity vs. empty `s`-`t` cutsets) are proved in
`Bretto/Chapter6/DirectedAcyclicity.lean`.

Analysis: `GAPS.md` §23.

## E10. Theorem 4.12(d) as printed (cycles of length `> 3`) does not characterise `α`-acyclicity (§4.5.1, p. 73)

Property (d) of Theorem 4.12 quantifies only over cycles of length more
than `3`. As printed it does not imply `α`-acyclicity: the triangle
`K₃` (edges `{0,1}, {1,2}, {0,2}`) is simple, connected, without isolated
vertex and with nonempty edges, and has no cycles of length `> 3` at all,
yet it is not `α`-acyclic — the whole hypergraph is connected and
reduced, and it has no articulation set (removing any single vertex
leaves the opposite edge, still one component; removing any two vertices
leaves one vertex, still one component).

An earlier Lean replacement (`IsChordalHypergraphGeThree`, quantifying over
`≥ 3`-cycles with distinct chord witnesses) is **also false**: for `len = 3`
no two distinct vertices of `Fin 3` are nonconsecutive, so it forbids every
3-cycle, yet `V = {0,1,2,3,4}`, `e₀ = {0,1,2}`, `e₁ = {0,1,3}`, `e₂ = {0,2,4}`
is simple, connected, without isolated vertices, all edges nonempty, and
`α`-acyclic while containing the 3-cycle `0–(e₁)–1–(e₀)–2–(e₂)–0`.

Formalised: Theorem 4.12(a)⇔(d) is now stated for the true Beeri–Fagin–
Maier–Yannakakis characterisation (`H.IsConformal ∧ H.twoSection.IsChordal`)
as `isAlphaAcyclic_iff_isConformal_and_isChordal_twoSection` in
`Bretto/Chapter4/Statements.lean` (fidelity `corrected`). Both
counterexamples live in `Bretto/Chapter4/Examples.lean`
(`triangle3_not_isAlphaAcyclic`, `alphaAcyclic3Cycle`). Analysis: independent
verification audit F2 and the 2026-12-19 LaTeX-vs-Lean audit.

## E11. Theorem 3.2 as printed is false for `Δ(H) = 1` (§3.1, p. 45)

Theorem 3.2 lists only the exceptions (i) `Δ(H) = 2` with an odd-cycle
component and (ii) `Δ(H) > 2` with a complete-graph component of order
`Δ(H) + 1`. The case `Δ(H) = 1` is missing: a single pair edge on two
vertices is linear and loop-free with `Δ(H) = 1` and `χ(H) = 2 > Δ(H)`,
and no listed exception applies (more generally a single hyperedge of
any size `≥ 2` has `Δ = 1`, `χ = 2`). Brute-force audit (all connected
linear loop-free hypergraphs on `≤ 5` vertices with `≤ 5` edges, all
graphs on `≤ 6` vertices, random connected linear hypergraphs on
`≤ 7` vertices) found no further exceptions beyond `Δ = 1`, odd cycles
at `Δ = 2`, and complete graphs `K_{Δ+1}`.

Formalised: Theorem 3.2 is stated in `Bretto/Chapter3/Statements.lean`
(fidelity `corrected`) in the connected case with the `Δ = 1` exception
added; the counterexample is proved in `Bretto/Chapter3/Examples.lean`
(`pairEdgeHypergraph`).

## E12. Theorem 2.3 proof contains a sign error (§2.7, p. 42)

In the proof of de Bruijn–Erdős (`m ≥ n` for nontrivial nonempty linear spaces),
p. 42 (`page-052.tex:29-39`) writes
`(n-1)/n - (m-1)/m = 1/n - 1/m` (the LHS actually equals `1/m - 1/n`), deriving
`n = m` from the tautology `1 = 1`. The Lean proof
(`IsLinearSpace.order_le_size` in `Bretto/Chapter2/LinearSpaces.lean`) uses the
sound strict reciprocal inequality for `m < n`.

## E13. Theorem 3.6 proof prints `V^+ ∪ V₂` instead of `V^- ∪ V₂` (§3.2.6, p. 53)

At `page-063.tex:59`, the proof of `|E| ≥ |V|` for critical hypergraphs prints
"then `V^+ ∪ V₁` and `V^+ ∪ V₂` is a bicoloring of `H`", repeating `V^+` and
omitting `V^-`. It should read `V^+ ∪ V₁` and `V^- ∪ V₂`. Also, `page-063.tex:51`
asserts `V^+, V^- ≠ ∅` from Eq. (3.1) alone, which implicitly uses that `H` has
no isolated vertices (proved explicitly as `hnoiso` in `Bretto/Chapter3/Basic.lean`).

## E14. Proposition 4.13 (Euler's formula) omits connectedness (§4.6, p. 81)

Euler's formula `n - m + f = 2` (`page-091.tex:33-38`) is stated without a
connectedness hypothesis; for `c` connected components the RHS is `1 + c`.
For example, two disjoint triangles have `n = 6`, `m = 6`, `f = 3`, so
`n - m + f = 3 = 1 + 2`, not `2`.

## E15. Lemma 5.1(ii) states `> 2` hyperedges where its proof shows `≥ 2` (§5.2.1, pp. 88–89)

Lemma 5.1(ii) (`page-098.tex:54-55`) says "`|E| > |RE|` iff `|E| > 1` and `H` has
a component with more than 2 hyperedges", whereas its own proof
(`page-099.tex:65-66`) shows "2 hyperedges at least" (`≥ 2`). A connected 2-edge
hypergraph such as `{{1,2}, {2,3}}` has `|E| = 2 > 1 = |RE|`, refuting `> 2`.
Formalised with the corrected `≥ 2` condition in `Basic.lean`
(`greedyReduction_size_gt_iff`); the two-edge witness is
`pathTwoEdge`/`pathTwoEdge_E15_counterexample` in `Chapter5/Examples.lean`.

## E16. Proposition 6.4 omits connectedness of `L(H)` (§6.3, p. 104)

Proposition 6.4 (`page-114.tex:92-99`) claims every linear dirhypergraph
balancing `∑_{x ∈ e⁺} d⁻(x) = ∑_{x ∈ e⁻} d⁺(x)` has `L(H)` Eulerian. The
disjoint union of two directed 3-cycles satisfies linearity and the balance
condition, yet `L(H)` is disconnected and hence not Eulerian. Fixed in
`Bretto/Chapter6/Statements.lean` (`lineDigraph_isEulerian_of_linear`) by adding
`(_hconn : H.lineDigraph.IsConnected)`.

## E17. Chapter 7: `< α` vs `≤ α` (pp. 114–115) and `deg(x) = 2` vs `|e| = 2` (p. 112)

- §7.1.6 (`page-124.tex:46`) defines `Γ_{α,β}(x)` using strict
  `d(I(x), I(x')) < α`, whereas Algorithm 10 (`page-125.tex:23`) uses non-strict
  `d(I(x), I(y)) ≤ α`.
- §7.1.1 (`page-122.tex:28-30`) writes "hyperedges with `deg(x) = 2`" where
  hyperedge cardinality `|e| = 2` is meant (`IsMolecularHypergraph` in
  `Bretto/Chapter7/Basic.lean`).

## E18. Lemma 6.1 fails in both parts even for simple dirhypergraphs (§6.2, p. 98)

Lemma 6.1 claims `H` is (strongly) connected iff `L(H)` is (strongly) connected.
Both biconditionals fail even for simple dirhypergraphs with nonempty disjoint
limbs and no isolated vertices (counterexamples in `Bretto/Chapter6/Examples.lean`):

- **Connected part `(⇒)` fails** (`vShapeDir`): `e₀ = {0}→{1}`, `e₁ = {2}→{1}`
  on `Fin 3` is connected in `H.underlying`, yet `L(H)` has no arcs and is
  disconnected. The `(⇐)` direction is proved as
  `isConnected_of_lineDigraph_isConnected`.
- **Strongly connected part `(⇐)` fails** (`sinkTailDir`): `e₀ = {0}→{1,2}`,
  `e₁ = {1}→{3}`, `e₂ = {3}→{0}` on `Fin 4` has `L(H)` a directed 3-cycle
  (strongly connected), yet vertex `2` has `posDeg 2 = 0` so `H` is not
  strongly connected. The `(⇒)` direction is proved as
  `lineDigraph_isStronglyConnected_of_isStronglyConnected`.

## E19. Theorem 4.12 needs the *reduced* induced hypergraph in the indexed setting, and (a⇔d) needs nonempty vertices (§4.5.1, pp. 72–73)

Bretto defines α-acyclicity for set-valued hypergraphs: "any connected
**reduced** induced subhypergraph of `H` has an articulation set". In the
indexed `MultiHypergraph` carrier, `induced` retains edge multiplicity, so the
literal indexed reading of "induced subhypergraph" can hide an obstruction:
`D` (`alphaAcyclicNonconformal` in `Bretto/Chapter4/Examples.lean`), with
`V = Fin 9` and edges `{0,1,3},{0,1,4},{1,2,5},{1,2,6},{2,0,7},{2,0,8}`, is
simple, connected, without isolated vertices and with nonempty edges. Under
the old definition (requiring `H.induced V'` itself to be reduced) `D` was
α-acyclic because its induced trace family on `{0,1,2}` has duplicate traces,
yet it is not conformal, not dual-subtree and not Graham-reducible — refuting
the old formulations of Theorem 4.12 (a⇔b), (a⇔d), (a⇔e).

**Repair:** `IsAlphaAcyclic` in `Bretto/Chapter4/Basic.lean` now tests the
canonical reduced induced subhypergraph: for each `V' ⊆ H.verts`, take the
inclusion-maximal distinct traces
(`inducedTraceSet`/`maximalInducedTraces`/`reducedInduced`). Then `D` is no
longer α-acyclic (its reduction on `{0,1,2}` is `K₃`, with no articulation
set; proved as `alphaAcyclicNonconformal_not_isAlphaAcyclic`), and Theorem
4.12 (a⇔b), (a⇔d), (a⇔e) are proved in `Basic.lean`.

**Nonempty-vertices side condition for (a⇔d):** without `H.verts.Nonempty`,
`emptyVertsNoEdges` is α-acyclic vacuously and satisfies the section's stated
hypotheses, but is not conformal (its unique maximal 2-section clique `∅` is
not a hyperedge). The `(a⇔d)` statement proved in `Basic.lean` therefore
carries `hv : H.verts.Nonempty` (the book's p. 1 standing convention);
`(a⇔b)` already had it and `(a⇔e)` does not need it. Analysis: `GAPS.md`
§20.

## E20. Theorem 4.13(c) needs *all* subhypergraphs, not only maximal contained-edge subhypergraphs (§4.5.1, p. 73)

The book's Theorem 4.13(c) says all subhypergraphs of `H` are α-acyclic.
An earlier Lean statement replaced "all subhypergraphs" by the single
maximal contained-edge subhypergraph `H.subhypergraph V'` for each
`V' ⊆ H.verts` (audit caveat F10). That reading is **false**: `cH` in
`Bretto/Chapter4/Examples.lean` (on `Fin 6`, edges
`{0,1,3},{1,2,4},{2,0,5},{0,1,2}`) has the β-cycle `0–e₀–1–e₁–2–e₂–0`,
so it is not β-acyclic, yet every maximal contained-edge subhypergraph
`cH.subhypergraph V'` is α-acyclic (`cH_forall_subhypergraph_isAlphaAcyclic`).

**Repair:** Theorem 4.13(a⇔c) in `Basic.lean` is now stated and proved in
the book-faithful all-subhypergraph form
`H.IsBetaAcyclic ↔ ∀ J : Finset ι, (H.partialHypergraph J).IsAlphaAcyclic`,
and `cH_not_maximal_subhypergraph_iff` records the refutation of the old
reading. Analysis: `GAPS.md` §20.



## E21. Proposition 5.2's printed proof map is not a morphism (§5.2.1, pp. 87–88)

The proof of Proposition 5.2 defines `f(v)` using the sets `V(W_b)` (the
vertex unions of the selected touching families), then claims that for
`v ∈ e_i` one has `e_i ∈ W_{f(v)}`. That implication does not follow: a
point incident with an edge of `W_b` need not belong to `e_b`. A concrete
refutation lives in `Chapter5/Examples.lean`: with hyperedges
`{0,1}, {0,2}, {0,3}, {0,4}, {1,2}, {3,4}`, `B = {4,5}` and the printed
`V(W_b)`-based values `f = [4,4,4,5,5]`, edge `{0,3}` is sent to `{4,5}`,
which is contained in no edge of `RH` (`raoCounterMap_not_morphism`), so this
`f` is not a Chapter 5 morphism.

The formalised Proposition 5.2 uses the actual Step 2 touching-cover
hypothesis (`IsTouchingCover`, `B5.2-prop`) and is true: a constant map to
any `b₀` whose edge meets a vertex works (`raoCounter_exists_morphism`
exhibits a morphism for the counterexample). The older star-cover statement
is kept as the stronger-hypothesis corollary `B5.2-prop-star`.

## E22. *(RETRACTED — misreading of Bretto's proof, not a book error)* Theorem 6.3 (§6.4.3, pp. 109–110)

Previously logged as an error claiming Bretto's proof treats arbitrary
representations `R` and `R'` as isomorphic "without loss of generality".
Re-reading `page-119.tex`–`page-120.tex` shows Bretto's proof does **not**
claim `R ≅ R'`: it forms the basis-spanned subspaces `V'(e_i^±) ⊆ V(e_i^±)`
and `V'(e'_j^±) ⊆ V(e'_j^±)` of `R` and `R'`, uses `2k`-uniformity
(`|e_i^+| = |e_i^-|`) to choose **new** bijective linear maps `L_W`, `L_{W'}`
between those subspaces, and constructs isomorphic sub-representations `W`
and `W'` making diagram (6.1) commute. (The printed theorem statement is
merely slightly underspecified in omitting "sub-representations with bijective
maps".)

`Bretto/Chapter6/Basic.lean` now proves Bretto's actual sub-representation
theorem (`exists_isomorphic_subrepresentations`, tag `B6.4.3-thm-subrep`),
using `R`, `R'`, and `2k`-uniformity, and deduces the literal existential
`exists_isomorphic_representations` (`B6.4.3-thm`, fidelity `faithful`) from
it. `repId_not_iso_repZero` in `Bretto/Chapter6/Examples.lean` remains as a
valid remark showing that arbitrary representations of isomorphic
dirhypergraphs need not themselves be isomorphic.

## E23. Theorem 3.4's auxiliary-hypergraph proof has two gaps (§3.2.6, pp. 50–52)

Two steps in the printed proof of the orbit-decomposition theorem do not work
as stated:

- In showing that the auxiliary pieces are transitive, the proof composes
  automorphisms `φ_j φ_i^{-1}` and assumes the composite preserves a piece.
  This fails already for the hypergraph with two edges `{0,1,2}` and
  `{0,3,4}`: the transition swapping the two edges fixes `0` and does not
  preserve the relevant trace partition as claimed.
- The intermediate induced subhypergraphs `H(V_t)` are formed with the §1.1
  induced-subhypergraph rule, which deletes singleton traces of non-loop
  edges. For two disjoint edges `{0,1}` and `{2,3}` this drops exactly the
  singleton pieces needed by the decomposition.

The theorem itself is true. `Basic.lean` proves the full statement using the
orbits of the automorphism group `Aut(H)` and the trace hypergraph
`traceHypergraph` (edges `e_i ∩ V_t`, retaining empty/singleton traces), tag
`B3.4-thm`: the orbit pieces are uniform, have no isolated vertices, are both
vertex- and edge-transitive, and their ranks sum to the rank of `H`.

## E24. Proposition 5.3 states "connected component" where connectedness is proved (§5.2.2, p. 92)

The printed proposition says a subhypergraph `H' ⊆ H` is a "connected
component of H" if and only if some iterate `R^iH'` is a single (isolated)
hyperedge. The proof only shows `H'` is connected: a proper connected
subhypergraph of a connected hypergraph (for example one edge of a two-edge
path) satisfies the reduction conclusion but is not a component of `H`.
Formalised in corrected form
(`isConnected_iff_exists_alg9TierCover_and_reachesSingle`, tag `B5.3-prop`):
for a hypergraph with at least two hyperedges, nonempty edges and no isolated
vertices, connectedness is equivalent to the existence of a chain of
Algorithm 9 tier-cover reductions ending in a one-hyperedge hypergraph.
