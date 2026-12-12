# Blueprint outline

The contract between the blueprint chapters and the Lean files: every result, its label, its Lean
name and file, its proof route, and what the dependencies already provide. Written before any
blueprint or Lean (2026-12-11).

## Sources and keys

- **[Cle25]** E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4 (Int. J. Approx. Reason.). The paper of this project, in `source/`. Its
  numbering: Definitions 1–8, Lemmas 1–7, Propositions 1–4, Theorems 1–4; Proposition 3 is the
  unlabelled confidence-sequence proposition of §5; Lemmas 4–7, Theorem 4, Proposition 4 and
  Definitions 7–8 are in the appendix. Sections and appendices are cited as the PDF of v4 numbers
  them: §6.1 multi-round e-variables, §6.2 the i.i.d. remark, §6.3 e-processes; Appendices A.1
  (proof of Proposition 2), A.2 (the i.i.d. example), A.3 and A.4 (proofs of Theorems 2 and 3),
  A.5 (Lusin's separation). Phase 1 numbered them §5.1–§5.3 and Appendices A–D by mistake, which
  the round of 2026-12-12 corrected, except in the docstrings of the frozen comparator challenges
  and in the names `appendix_b_*`, which formalize Appendix A.2.
- **[Cle26b]** E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2 (LMLExplore's key). Numbering: Lemma 1 (effective domain), Lemma 2 (affine
  e-variables), Proposition 1 (one-step complete class), Lemma 3 (affine products are
  e-processes), Theorem 1 (sequential complete class), Lemma 4 (one-step domination), Lemma 5
  (= [Cle26c, Corollary 3]), Lemma 6, Proposition 2, Corollary 1 (equality constraints);
  appendix: Theorems 2–3 (Carathéodory, separation), Lemmas 7–9 (convex hull of means, faces,
  Carathéodory downward), Lemmas 10–11 (face of the effective domain, relatively open
  reduction), Lemmas 12–13 (coarsened hypotheses), Lemma 14 and Corollary 2 (equal suprema),
  Lemma 15 (masks), Proposition 3 (the continuation envelope is upper semi-analytic).
- **[Cle26c]** E. Clerico, *Borel selection of dominating hyperplanes*, arXiv:2603.19973v2.
  Numbering: Lemma 1 (analytic sandwich, which extends [Cle25, Proposition 4]), Lemma 2 (Borel
  majorant, from Novikov's separation theorem), Theorem 1 (hyperplane selection), Corollaries
  1–3 (analytic domains, linear functionals, features), Corollary 4 (subgradients).

## Decisions taken with the user (2026-12-11)

1. Theorems 2 and 3 of [Cle25] are derived from the general complete class [Cle26b, Theorem 1],
   proved in general (any standard Borel space, any finite-dimensional statistic, any convex set,
   Borel bets), as LMLRoadmaps EValues Layer 4.4 prescribes ("derive, with no separate proofs").
   The direct one-dimensional proof of [Cle25, Appendices A.3–A.4] is not formalized.
2. The results of [Cle25] that no roadmap target covers are formalized too: Proposition 2
   (Hoeffding), Lemmas 1–2 (optimal e-classes), the i.i.d. remark of §6.2 and its example of
   Appendix A.2, the confidence sequence of Proposition 3.
3. The measurable-selection material may be copied from the `brownian-motion` project
   (`BrownianMotion/Choquet/`: capacities, Choquet's capacitability theorem, analytic sets for a
   paving, the measurable projection theorem), adapting it to LMLExplore's rules.

## What exists

- **Theorem 1 of [Cle25] on `[0, 1]`.** `LMLExplore/EValues/ConstraintNull/UnitInterval.lean`:
  `meanEqNull m`, `isEVar_meanEqNull_iff` (the e-variables are the measurable functions below a
  bet `1 + l (x - m)`, `l ∈ Icc (-(1 - m)⁻¹) m⁻¹`), `isAdmissibleEVar_meanEqNull_iff` (the
  admissible ones are the bets), `quasiSure_meanEqNull` (quasi-sure is everywhere). The paper's
  `𝓧` is a Borel subset of `[0, 1]` containing `0` and `1`; the headline statement takes that
  generality and is derived from [Cle26b, Proposition 1].
- **Complete classes in an order.** `LMLExplore/Order/Filter/CompleteClass.lean`:
  `Filter.IsAdmissible l 𝓑 f`, `Filter.IsCompleteClass l 𝓑 𝓒`, `Filter.IsMinimalCompleteClass`,
  `Filter.isAdmissible_top_iff` (with `l = ⊤`, admissible is Mathlib's `Maximal`),
  `IsCompleteClass.exists_eventuallyEq_of_isAdmissible`, `exists_isMinimalCompleteClass_iff`,
  `IsMinimalCompleteClass.setOf_isAdmissible`, `IsMinimalCompleteClass.exists_eventuallyEq`.
  With `l = ⊤`, Clerico's *maximal* is `IsAdmissible ⊤`, *majorising e-class* is
  `IsCompleteClass ⊤`, and Lemmas 1–2 of [Cle25] are these lemmas plus the link between his
  *optimal* (contained in every majorising class) and `IsMinimalCompleteClass ⊤`.
- **E-variables, e-processes, Ville.** Statlib's `IsEVar`; `IsEProcess E ℱ S`
  (`EValues/EProcess/Basic.lean`: adapted, an e-variable at every bounded stopping time);
  `IsTestSupermartingale`, `isTestSupermartingale_prod` and Ville's inequality
  `IsTestSupermartingale.measure_exists_inv_le_le`; `Filtration.piLT`
  (`Probability/Process/Filtration.lean`, time `n` sees `ω 0, …, ω (n - 1)`).
- **Nulls.** `iidNull` (`EValues/Null/Basic.lean`), `sequentialNull` with kernels
  (`EValues/TestSupermartingale/SequentialNull.lean`), `sequentialConstraintNull`
  (`EValues/ConstraintNull/Sequential.lean`, set-integral form, products of bets are test
  supermartingales), `constraintNull` and its complete class (`EValues/ConstraintNull/`).
- **The pathwise sequential complete class, for one null.**
  `EValues/SubGaussian/SequentialCompleteClass.lean`: the envelope of a history (the largest mean
  at a bounded stopping time under a finitely supported continuation), grafting, the one-step
  domination applied to ratios of envelopes, the clock change `piLE`/`piLT`; no measurability of
  the dominating parameters. Its machinery is the model for the pathwise half of [Cle26b,
  Theorem 1]; LMLRoadmaps EValues 4.4 ("from one-step to sequential complete classes") asks for
  the general form, of which `IsEProcess.exists_le_prod_lintegral_exp` becomes an instance.
- **Confidence sequences.** `IsConfSeq` (`EValues/Confidence/Sequence.lean`).
- **Descriptive set theory.** Mathlib: `MeasureTheory.AnalyticSet`, `MeasurableSet.analyticSet_image`,
  `AnalyticSet.image_of_continuous`, Lusin separation `AnalyticSet.measurablySeparable`,
  Souslin (`MeasurableSet` of analytic with analytic complement). Tau Ceti:
  `TauCeti/MeasureTheory/Constructions/Polish/Analytic.lean` (binary intersections and unions,
  `AnalyticSet.prod`, `image2`, `relImage`, `relPreimage`),
  `TauCeti/MeasureTheory/MeasurableSpace/Analytic.lean` (`analyticSet_setOf_iInf_lt`, analytic
  sets are universally measurable), `TauCeti/MeasureTheory/MeasurableSpace/Uniformization.lean`
  (Jankov–von Neumann), `TauCeti/MeasureTheory/Constructions/Polish/Graph.lean` (Borel graphs).
  Absent everywhere: semi-analytic functions, the analytic sandwich, Novikov's separation, the
  hyperplane selection theorem.
- **Convexity.** Mathlib: Carathéodory (`Analysis/Convex/Caratheodory.lean`), geometric
  Hahn–Banach, `affineSpan`, `intrinsicInterior` (the relative interior), `Convex.integral_mem`
  (closed sets only). Absent: the mean of `Φ` lies in the convex hull of its range without
  closedness ([Cle26b, Lemma 7]), faces as used in [Cle26b, Lemmas 8, 10–11].

## Modelling

- **Observation space.** `𝓧` with `[MeasurableSpace 𝓧] [StandardBorelSpace 𝓧]`.
- **Statistic and constraint.** `Φ : 𝓧 → V` measurable, `V` a finite-dimensional real inner
  product space with its Borel σ-algebra (`[NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]`), `S : Set V` convex, not assumed
  Borel or nonempty. Bets are vectors `λ : V`, the affine e-variable is `1 + ⟪λ, Φ x⟫ - σ λ`.
- **One-step null** `meanNull Φ S : Set (Measure 𝓧)`: probability measures `μ` with `Φ`
  integrable and `∫ x, Φ x ∂μ ∈ S`.
- **Effective domain** `chargedSet N : Set 𝓧 := {x | ∃ μ ∈ N, μ {x} ≠ 0}` for any set of measures
  `N`, and `effectiveDomain Φ S := chargedSet (meanNull Φ S)`.
- **Support function** `meanSupport Φ S λ : EReal := ⨆ y ∈ S ∩ affineSpan ℝ (Φ '' D), ⟪λ, y⟫`
  with `D` the effective domain; **bets** `meanBets Φ S : Set V`, the `λ` with
  `meanSupport Φ S λ ≤ 1 + ⟪λ, Φ x⟫` for every `x ∈ D`; **affine e-variable**
  `affineEVar Φ S λ x : ℝ≥0∞`, `(1 + ⟪λ, Φ x⟫ - meanSupport Φ S λ).toENNReal` on `D` and `∞`
  off `D`.
- **Sequential null** on `Ω = ℕ → 𝓧` with the coordinates and `Filtration.piLT`:
  `condMeanNull Φ S : Set (Measure (ℕ → 𝓧))`, the probability measures `P` with
  `Φ (ω k)` integrable and `P[fun ω ↦ Φ (ω k) | piLT k] ω ∈ S` for `P`-almost every `ω`, for
  every `k`. This is the null of [Cle26b, §2] and of LMLRoadmaps EValues 4.4 (integrability and
  conditional mean in `S`), in conditional-expectation form.
- **Predictable affine products.** Bets `λ : ℕ → (ℕ → 𝓧) → V`, `λ k` measurable for
  `piLT k` with values in `meanBets Φ S`; the wealth `affineWealth Φ S λ n ω` is
  `∏ k ∈ range n, affineEVar Φ S (λ k ω) (ω k)` when `ω k ∈ D` for every `k < n`, and `∞`
  otherwise. This encodes Clerico's convention `0 · ∞ = ∞` without changing `ℝ≥0∞`'s.
- **E-processes** are `IsEProcess E Filtration.piLT N` for `E : ℕ → (ℕ → 𝓧) → ℝ≥0∞`: adapted to
  `piLT` (so `E n` is a Borel function of the first `n` observations) and an e-variable at every
  bounded stopping time, as in [Cle26b, §2] and [Cle25, Definition 6] (which uses finite
  stopping times; for nonnegative processes they are equivalent by Fatou, [RRLK, Lemma 6]).
- **Order.** E-variables and e-processes are compared everywhere: maximal is
  `Filter.IsAdmissible ⊤`, majorising is `Filter.IsCompleteClass ⊤`, with `𝓑` the e-variables
  (or e-processes, as functions `ℕ → (ℕ → 𝓧) → ℝ≥0∞` with the pointwise order).
- **Coin betting** ([Cle25]): `𝓧` is the subtype of a measurable `X ⊆ ℝ` with `X ⊆ Icc 0 1`,
  `0 ∈ X`, `1 ∈ X`; `Φ = (↑)`, `V = ℝ`, `S = {μ}` with `μ ∈ Ioo 0 1`. Then the effective domain
  is everything, `meanSupport = λ μ`, the bets are `betInterval μ = Icc (-(1 - μ)⁻¹) μ⁻¹` (the
  paper's `I_μ`), and the affine e-variable is `coinBet μ λ x = 1 + λ (x - μ)`.
- **Finite horizon** (Theorem 2): an e-variable for `H_μ^T` is stated on `ℕ → 𝓧` as a function
  measurable for `piLT T` (it depends on the first `T` observations), with the null
  `condMeanNull`. The laws of the first `T` observations under `condMeanNull` are exactly
  `H_μ^T` (every member of `H_μ^T` extends by i.i.d. observations of mean `μ`), so the two
  statements are equivalent; the relation is `closeMatch`.
- **I.i.d. null**: `iidNull (meanNull (↑) {μ})` on `ℕ → 𝓧`, and for horizon `T` the functions
  measurable for `piLT T`, as for Theorem 2.

## Part I: the paper

One Lean file per result in `Clerico2025Optimality/Cle2025/`; headline statements in namespace
`Clerico2025Optimality`. The paper-specific objects (`betInterval`, `coinBet`, `coinBettingWealth`,
`hoeffdingEVar`, `IsOptimalClass`, the classes `coinBettingClass`, `coinBettingClassT`,
`coinBettingProcesses`) live in `Cle2025/Defs.lean`.

### Chapter `onestep.tex` (area A: one-step testing, §§2–5)

| Label | Result | Lean | Route |
|---|---|---|---|
| `def:game`, `prop:game` | Definition 1, Proposition 1: the reward of a testing-by-betting game with i.i.d. data stays below `log (1/δ)` forever with probability `≥ 1 - δ` | `proposition_1` | product of conditional e-variables is a test supermartingale (`isTestSupermartingale_prod`), Ville |
| `def:coin` | Definition 2, the coin-betting game and `I_μ` | `betInterval`, `coinBet` | definitions |
| `lem:hoeffding-bernoulli` | Hoeffding's lemma for a Bernoulli law, strict away from `0` (library-shaped, R22) | `Real.one_sub_mul_exp_add_mul_exp_lt_exp_sq_div_eight` | `t ^ 2 / 8 - ψ` has a strictly increasing derivative vanishing at `0` |
| `prop:hoef` | Proposition 2: the coin-betting class majorises the Hoeffding class, strictly | `proposition_2` | first part: the convexity proof of Appendix A.1, with Hoeffding's lemma for the Bernoulli law of parameter `μ` (not Theorem 1); second part: at `0` and `1`, the strict Hoeffding lemma for a Bernoulli law (erratum E1) |
| `def:maximal`, `def:majorises`, `def:optimal` | Definitions 3–5 | `Filter.IsAdmissible ⊤`, `Filter.IsCompleteClass ⊤`, `IsOptimalClass` | definitions |
| `lem:maj` | Lemma 1: a majorising class contains every maximal e-variable | `lemma_1` | `IsCompleteClass.exists_eventuallyEq_of_isAdmissible` at `⊤` |
| `lem:maxopt` | Lemma 2: an optimal class exists iff the maximal e-variables form a majorising class; it is then unique, equal to the set of maximal e-variables, and the only majorising class of maximal e-variables | `lemma_2` | the members of an optimal class are maximal (`IsOptimalClass.isAdmissible`: swap one for a larger e-variable), then Lemma 1 |
| `lem:F` | Lemma 3: the two-point laws charge every point; `F_μ` majorises every e-variable | `lemma_3` | explicit two-point laws |
| `thm:main` | Theorem 1: `coinBettingClass μ` is the optimal e-class for `H_μ` | `theorem_1` | the one-step domination of [Cle26b, Lemma 4] (`lem:dom-finite`) for `Φ = (↑)`, `S = {μ}`, whose affine e-variables are below the coin bets (`lem:coin-instance`); the coin bets are maximal (`lem:coin-maximal`); then `lemma_1` |
| `prop:conf` | Proposition 3: the sets `{μ | R_n(μ) ≤ log (1/δ)}` form a confidence sequence | `proposition_3` | Proposition 1 at the true mean; `IsConfSeq` |

`lem:hoeffding-bernoulli` is library-shaped (R22, in `ForLMLExplore/Analysis/SpecialFunctions/Exp.lean`)
but sits in this chapter, beside its only use.

### Chapter `sequential.tex` (area B: multi-round e-variables and e-processes, §6.1, §6.3)

| Label | Result | Lean | Route |
|---|---|---|---|
| `lem:coin-wealth` | for `Φ = (↑)`, `S = {μ}`, the bets are `I_μ` and the predictable affine wealths are the coin-betting wealths | `setOf_affineWealth_subtypeVal_singleton` | the support function is `λ ↦ λ μ` (`meanSupport_singleton`) and the effective domain is `X` (`lem:coin-instance`) |
| `thm:multi` | Theorem 2: the `T`-round coin-betting class is optimal for `H_μ^T` | `theorem_2` | Theorem 3 applied to the process equal to `E` at time `T` and `0` elsewhere (the paper's own reduction); each wealth is maximal already for the i.i.d. null (`rem:iid-maximal`), which `condMeanNull` contains (`lem:iid-condmean`) |
| `def:eproc`, `thm:proc` | Definition 6, Theorem 3: the coin-betting e-processes form the optimal class of e-processes for `H_μ^∞` | `theorem_3` | [Cle26b, Theorem 1] and [Cle26b, Corollary 1] for `Φ = (↑)`, `S = {μ}` |

[Cle25, Lemmas 4–7, Proposition 4] are not formalized as such: Proposition 4 is the case of
[Cle26c, Lemma 1] that the blueprint cites, and Lemmas 4–5 are replaced by their [Cle26b]
counterparts (Proposition 3, Lemma 4).

### Chapter `iid.tex` (area C: the i.i.d. remark, §6.2 and Appendix A.2)

| Label | Result | Lean | Route |
|---|---|---|---|
| `rem:iid-maximal` | the `T`-round coin-betting e-variables are maximal for the i.i.d. null `Ĥ_μ^T` | `remark_iid_maximal` | each point is charged by a product law `Q^{⊗T}` (footnote of §6.2), and the coin-betting e-variables have mean `1` under it |
| `rem:iid-not-optimal` | for finite `𝓧` with at least three points and `T ≥ 2`, the `T`-round coin-betting class is not majorising for `Ĥ_μ^T` | `remark_iid_not_optimal` | an explicit e-variable for `Ĥ_μ^T` above every coin-betting e-variable fails, built as in Appendix A.2 on three points `0 < c < 1`; the paper's argument through closed convex hulls [LRR24] is an alternative |
| `lem:iid-example` | Appendix A.2: for `𝓧 = {0, 1/2, 1}`, `μ = 1/2`, `T = 2`, the e-variables for `Ĥ` are characterized by `ξ₀ ≤ 1`, `ξ₂ ≤ 1`, `ξ₁ ≤ 1 + √((1 - ξ₀)(1 - ξ₂))` | `appendix_b_isEVar_iff` | the quadratic in `q` |
| `ex:iid-example` | `4 · 𝟙{(1, 1/2)}` is a maximal e-variable for `Ĥ_{1/2}^2`, not an e-variable for `H_{1/2}^2` | `appendix_b_example` | the characterization; the law of `(1, 1/2)` with conditional mean `1/2` |

## Part II: library-shaped prerequisites

In `Clerico2025Optimality/ForLMLExplore/`, at LMLExplore's paths and namespaces, under its rules.

### Chapter `semianalytic.tex` (area D: semi-analytic functions and Borel selection)

Proved on 2026-12-11. The Lean forms, and where they differ from the plan below, are in
`notes/semianalytic.md`.

File `ForLMLExplore/MeasureTheory/Constructions/Polish/SemiAnalytic.lean` (namespace
`MeasureTheory`):

- `def:usa`: `UpperSemiAnalytic f` for `f : α → EReal` (every superlevel set `{f > c}` is
  analytic), `LowerSemiAnalytic f`. API: Borel ⇒ both; both ⇒ Borel (Souslin); precomposition by
  a measurable map; `max`, finite sums of nonnegative ones, products by nonnegative Borel
  functions; countable `⨆`; `⨆` over an analytic (or Borel) parameter set of a jointly usa
  function, `x ↦ ⨆ y ∈ A, f (x, y)` ([Cle26c, §2]; projection of analytic sets).
- `lem:sandwich` [Cle26c, Lemma 1] (= [Cle25, Proposition 4]): `u` usa, `l` lsa, `u ≤ l`, real
  valued, ⇒ a Borel `f` with `u ≤ f ≤ l`. Route of the paper: indicators (Lusin), simple
  functions, bounded (dyadic approximations, `limsup`), unbounded (truncation).

File `ForLMLExplore/MeasureTheory/Constructions/Polish/Novikov.lean`:

- `lem:novikov-sep`: for analytic `A n` with `⋂ n, A n = ∅` there are Borel `B n ⊇ A n` with
  `⋂ n, B n = ∅` (Novikov's separation theorem, Kechris 28.5). Route: Mathlib's proof of
  `measurablySeparable_range_of_disjoint`, with non-separability preserved under countable unions
  in one coordinate and a diagonal refinement of all coordinates.
- `lem:novikov` [Cle26c, Lemma 2]: a real-valued usa function has a real Borel majorant.

File `ForLMLExplore/MeasureTheory/Constructions/Polish/HyperplaneSelection.lean`:

- `thm:hyperplane` [Cle26c, Theorem 1]: `f : X × Y → ℝ` usa, `Y ⊆ ℝⁿ` Borel,
  `f (x, y) ≤ b x · y + c x` for some maps ⇒ Borel `B`, `C` with the same bound. Induction on
  `n` through the hyperplane `yₙ = 0`.
- `cor:hyperplane-analytic`, `cor:linfunc`, `cor:feature` [Cle26c, Corollaries 1–3]. Only
  Corollary 3 is used downstream ([Cle26b, Lemma 5]). State the dimension through
  `EuclideanSpace ℝ (Fin n)` in the induction and transfer Corollary 3 to a finite-dimensional
  inner product space `V` by an orthonormal basis.

### Chapter `meanconstraint.tex` (area E: one-step conditional-mean constraints, [Cle26b, §3])

Proved in phase 2 (2026-12-11). The results need measurable singletons on `𝓧`, not a standard
Borel space.

File `ForLMLExplore/Analysis/Convex/MeanHull.lean`:

- `lem:convexhull` [Cle26b, Lemma 7]: `MeasureTheory.integral_mem_convexHull` (a function with
  values almost surely in `T` has its mean in `conv T`), by strong induction on the dimension of the
  direction of `T`, separating inside `aff T` thickened by a complement of its direction; the
  converse through finite combinations of Dirac masses (`integral_sum_ofReal_smul_dirac`).
- `lem:face-ae`: a face (Mathlib's `IsExtreme`) of `conv T` containing the mean contains the
  function almost surely (with Tau Ceti's `IsExtreme.convexHull_inter_subset`).
- `lem:affine-dom`: the separation step of [Cle26b, proof of Lemma 4], for any index type, with a
  continuous linear functional: `Convex.exists_forall_le_one_add_map_sub`.

File `ForLMLExplore/Analysis/Convex/Face.lean`:

- `lem:face`, replacing [Cle26b, Lemma 8]: the submodule `Convex.faceDirection` of the directions
  in which a point `y` of a convex `C` can move both ways; the `z ∈ C` with `z - y` in it form the
  smallest face through `y`; a convex `G ⊆ C` has a point whose face direction is maximal and
  contains `G - y₀`. No relative interior is needed.

File `ForLMLExplore/EValues/MeanNull/Basic.lean`:

- the definitions of the Modelling section, with their API.
- `lem:XP` [Cle26b, Lemmas 1, 10]: `mem_effectiveDomain_iff` (the effective domain through the
  rays in the convex hull of the range), `exists_effectiveDomain_eq` (`X_P = Φ⁻¹(y₀ + D(y₀))` for
  the point `y₀` of `lem:face` applied to `conv Φ(𝓧) ∩ S`), `measurableSet_effectiveDomain`,
  `ae_mem_effectiveDomain`.
- `lem:EePevar` [Cle26b, Lemma 2]: `isEVar_affineEVar`.
- `lem:ropen` [Cle26b, Lemma 11] is not part of EValues 1.4 and is left to area F, which alone
  uses it. `lem:bets-bounded` serves only [Cle26b, Lemma 6] and is not formalized.

File `ForLMLExplore/EValues/MeanNull/CompleteClass.lean` (the one-step complete class, EValues
Layer 1.4; its own file since `Envelope.lean` imports `Sequential.lean`, which imports
`Basic.lean`; decided at the tagging of `PAPER_ROADMAP.md`, 2026-12-11, item R13):

- `lem:dom-finite` (the one-step half of [Cle26b, Lemma 4]):
  `exists_mem_meanBets_le_affineEVar`. A function `g : 𝓧 → ℝ≥0∞` with `∫⁻ g ∂P ≤ 1` for every
  finitely supported `P ∈ meanNull Φ S` (`∃ t : Finset 𝓧, P tᶜ = 0`) is below some
  `affineEVar Φ S λ` with `λ ∈ meanBets Φ S`, with no assumption on the effective domain:
  `lem:affine-dom` is applied on the subtype of the effective domain.
- `prop:evar` [Cle26b, Proposition 1]: `isEVar_meanNull_iff` and `isCompleteClass_affineEVar`,
  derived directly from `lem:dom-finite`, not from `thm:eprocess-maj`.
- `meanNull_subtypeVal_singleton`: on `[0, 1]`, `meanNull (↑) {m} = meanEqNull m`.

### Chapter `sequentialmean.tex` (area F: the sequential complete class, [Cle26b, §§4–5])

File `ForLMLExplore/EValues/MeanNull/Sequential.lean`:

- `condMeanNull`, `affineWealth`; `lem:EePinfeproc` [Cle26b, Lemma 3]: the wealth is a test
  supermartingale, hence an e-process, for `condMeanNull Φ S`.

File `ForLMLExplore/EValues/MeanNull/Envelope.lean` (the pathwise half, generalizing
`EValues/SubGaussian/SequentialCompleteClass.lean`):

- `def:envelope`: for a process `E` and a history `x` of length `k`, the continuation envelope
  `⨆` over finitely supported members `Q` of the null (conditional laws finitely supported, with
  means in `S`) and bounded stopping times `τ` of `∫⁻ E^{x}_τ ∂Q`.
- `lem:graft`: grafting finitely many continuations below a finitely supported one-step law gives
  a finitely supported member and a bounded stopping time.
- the envelope of an e-process at the root is at most `1`, and the ratio of consecutive
  envelopes satisfies the hypothesis of `lem:dom-finite` (in `CompleteClass.lean`), from
  `lem:graft`: the sequential half of [Cle26b, Lemma 4].
- **Deviation from [Cle26b]:** the envelope is taken over finitely supported continuations only,
  as LMLExplore's sub-Gaussian file does. The e-process property under `condMeanNull` gives it,
  and it is all the domination argument uses; so [Cle26b, Lemma 14 and Corollary 2] (equality of
  suprema) and [Cle26b, Lemma 9] (Carathéodory downward) are not needed.

Files `ForLMLExplore/EValues/EProcess/SemiAnalyticEnvelope.lean` and
`ForLMLExplore/EValues/MeanNull/SemiAnalytic.lean` (decided in the round of 2026-12-12, which
replaced the planned `Coarse.lean`; see `notes/sequential-complete-class.md`):

- `lem:snell`: the envelope is the supremum of backward inductions over finitely supported laws,
  instead of the coarsened tree laws and masks of [Cle26b, Lemmas 12–13, 15].
- `lem:mixing`: `S` is replaced by the relative interior of `S ∩ conv Φ(𝓧)`, which is Borel,
  instead of [Cle26b, Lemma 11] (`lem:ropen`, not formalized).
- `prop:envelope-usa` [Cle26b, Proposition 3].

File `ForLMLExplore/EValues/MeanNull/SequentialCompleteClass.lean`:

- `lem:tree-condmean`, `lem:borel-step`, `thm:eprocess-maj` [Cle26b, Theorem 1], for a nonempty
  null: the bets are chosen round by round from the wealth so far, with the selection of
  `cor:feature` over a countable dense subset of `S ∩ aff Φ(X_P)`.
- `lem:mcc-martingale`, `cor:mcc` [Cle26b, Corollary 1]. Direct proof (each history is charged by
  a product of finitely supported members, under which the wealth has mean `1` at every time).
- [Cle26b, Lemma 6, Proposition 2] (minimal complete class for general `S`) need the
  Arsenin–Kunugui uniformization and are not used by [Cle25]: not formalized.

Proved in phase 2 (2026-12-12).

## Dependencies between areas

- A needs E (`theorem_1` from `prop:evar`; `lemma_1`, `lemma_2`, `proposition_1`,
  `proposition_2` second part, `proposition_3`, `lemma_3` need nothing new).
- B needs F (hence D and E).
- C is independent of D, E, F.
- D is independent; E needs only Mathlib/LMLExplore; F needs D and E.

So the independent areas at the start are A (except `theorem_1`), C, D and E; F waits on D and
E, B on F.
