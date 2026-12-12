# Paper roadmap: On the optimality of coin-betting for mean estimation

Paper: RemyDegenne/Clerico2025Optimality · LMLExplore af71cb11cdc4 · LMLRoadmaps 46bbb375594b · Refreshed 2026-12-12

## Items

| Id | Item | Tag | Link | Status | Files |
|---|---|---|---|---|---|
| R1 | Admissible elements, complete classes and minimal complete classes in an order | exists | `Filter.IsCompleteClass` | – | |
| R2 | E-processes, test supermartingales of products of conditional e-variables, and Ville's inequality | exists | `ProbabilityTheory.IsEProcess` | – | |
| R3 | The filtration of the past observations on sequences | exists | `MeasureTheory.Filtration.piLT` | – | |
| R4 | The i.i.d. null of a one-step null | exists | `ProbabilityTheory.iidNull` | – | |
| R5 | Confidence sequences from families of e-processes | exists | `ProbabilityTheory.isConfSeq_of_isEProcess` | – | |
| R6 | Hoeffding's lemma | exists | `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` | – | |
| R7 | Analytic sets: closure properties, Lusin separation, measurable projection | exists | `MeasureTheory.AnalyticSet.measurablySeparable` | – | |
| R8 | Upper and lower semi-analytic functions, their API, and the analytic sandwich | target | EValues 4.4 | PR #901 | `ForLMLExplore/MeasureTheory/Constructions/Polish/SemiAnalytic.lean` |
| R9 | Novikov's separation theorem and Borel majorants of upper semi-analytic functions | target | EValues 4.4 | merged #911 | `ForLMLExplore/MeasureTheory/Constructions/Polish/Novikov.lean` |
| R10 | Borel selection of dominating hyperplanes | target | EValues 4.4 | PR #913 | `ForLMLExplore/MeasureTheory/Constructions/Polish/HyperplaneSelection.lean` |
| R11 | The means of a vector statistic fill the convex hull of its range, and faces of that hull | target | EValues 1.4 | merged #906 | `ForLMLExplore/Analysis/Convex/MeanHull.lean`, `ForLMLExplore/Analysis/Convex/Face.lean` |
| R12 | The null of a mean in a convex set: effective domain, support function, bets, affine e-variables | target | EValues 1.4 | PR #912 | `ForLMLExplore/EValues/MeanNull/Basic.lean` |
| R13 | The one-step complete class for a mean in a convex set | target | EValues 1.4 | proved | `ForLMLExplore/EValues/MeanNull/CompleteClass.lean` |
| R14 | The conditional null of a mean, predictable affine wealths, and their test supermartingale property | target | EValues 4.4 | proved | `ForLMLExplore/EValues/MeanNull/Sequential.lean` |
| R15 | The continuation envelope of a process and the grafting of finitely supported continuations | target | EValues 4.4 | PR #910 | `ForLMLExplore/EValues/EProcess/TreeLaw.lean`, `ForLMLExplore/EValues/EProcess/Envelope.lean` |
| R16 | The envelope by backward induction and its upper semi-analyticity | target | EValues 4.4 | proved | `ForLMLExplore/EValues/EProcess/SemiAnalyticEnvelope.lean`, `ForLMLExplore/EValues/MeanNull/SemiAnalytic.lean` |
| R17 | The sequential complete class for a conditional mean in a convex set, and maximality for an equality constraint | target | EValues 4.4 | proved | `ForLMLExplore/EValues/MeanNull/SequentialCompleteClass.lean` |
| R18 | Coin-betting objects: bet interval, coin bets and wealths, Hoeffding e-variables, optimal classes, confidence sets | paper | | proved | `Cle2025/Defs.lean` |
| R19 | One round: the testing-by-betting game, the Hoeffding comparison, optimal e-classes, the optimality of coin betting, confidence sequences | paper | | proved | `Cle2025/Proposition1.lean`, `Cle2025/Proposition2.lean`, `Cle2025/Lemma1.lean`, `Cle2025/Lemma2.lean`, `Cle2025/Lemma3.lean`, `Cle2025/Theorem1.lean`, `Cle2025/Proposition3.lean` |
| R20 | Multi-round coin-betting e-variables and e-processes | paper | | proved | `Cle2025/Theorem2.lean`, `Cle2025/Theorem3.lean` |
| R21 | The i.i.d. remark of §6.2 and its example of Appendix A.2 | paper | | proved | `Cle2025/CoinBettingWealth.lean`, `Cle2025/RemarkIIDMaximal.lean`, `Cle2025/RemarkIIDNotOptimal.lean`, `Cle2025/AppendixBIsEVarIff.lean`, `Cle2025/AppendixBExample.lean` |
| R22 | Hoeffding's lemma for a Bernoulli law, with strict inequality away from `0` | staged | S1 | proved | `ForLMLExplore/Analysis/SpecialFunctions/Exp.lean` |

## Notes

- R1: [Cle25]'s *maximal* e-variable is `Filter.IsAdmissible ⊤` and its *majorising* e-class is
  `Filter.IsCompleteClass ⊤`. [Cle25, Lemmas 1–2] are
  `Filter.IsCompleteClass.exists_eventuallyEq_of_isAdmissible`,
  `Filter.exists_isMinimalCompleteClass_iff` and `Filter.IsMinimalCompleteClass.setOf_isAdmissible`
  at `⊤`, once the paper's *optimal* class (`IsOptimalClass`, R18) is shown to be
  `Filter.IsMinimalCompleteClass ⊤`.
- R2: also `ProbabilityTheory.isTestSupermartingale_prod`,
  `ProbabilityTheory.isTestSupermartingale_prod_sequentialNull`,
  `ProbabilityTheory.IsTestSupermartingale.isEProcess` and Ville's inequality
  `ProbabilityTheory.IsTestSupermartingale.measure_exists_inv_le_le`.
- R7: Tau Ceti adds the closure properties of analytic sets
  (`TauCeti/MeasureTheory/Constructions/Polish/Analytic.lean`), Choquet's capacitability theorem
  (`TauCeti.IsChoquetCapacity.analyticSet_eq_biSup_isCompact`) and the Jankov–von Neumann
  uniformization (`MeasureTheory.AnalyticSet.exists_measurable_uniformization`). Decision 3 of
  `notes/blueprint-outline.md` planned to copy capacitability from the `brownian-motion` project;
  use Tau Ceti's instead.
- R8–R10: EValues 4.4 asks for the complete class [Cle26b, Theorem 1] with Borel bets of the past
  observations. The proof selects them with [Cle26c, Corollary 3] (R10), applied to the envelope,
  which is upper semi-analytic (R16). [Cle26c, Theorem 1] rests on the analytic sandwich
  [Cle26c, Lemma 1] (R8, which extends [Cle25, Proposition 4]) and on Borel majorants
  [Cle26c, Lemma 2] (R9, from Novikov's separation theorem [Kec95, Theorem 28.5]). So R8–R10 were
  tagged as being on the direct path of the target; PR #913 has since found a route to R10 without
  the sandwich, see below. They belong in
  `LMLExplore/MeasureTheory/Constructions/Polish/`, in the namespace `MeasureTheory`, at the
  generality of [Cle26c] and [Kec95]:
  - semi-analytic functions on any topological space, valued in any order, with analytic sets in
    Mathlib's sense (`MeasureTheory.AnalyticSet`, which needs a topology); a standard Borel space
    is used through a compatible Polish topology (`upgradeStandardBorel`);
  - Novikov's theorem for any sequence of analytic sets in a Hausdorff space;
  - [Cle26c, Theorem 1] for any Polish parameter space, on `Fin n → ℝ` with `EReal`-valued
    functions, so that a function on an analytic `Y ⊆ ℝⁿ` is the case of its extension by `⊥`
    ([Cle26c, Corollary 1]);
  - [Cle26c, Corollary 3] for any finite-dimensional real inner product space.

  Proved in the round of 2026-12-11; the decisions are in `notes/semianalytic.md`.

  PR #901 (R8) now names the classes `MeasureTheory.UpperSemianalytic` and `LowerSemianalytic`, in
  `Semianalytic.lean`, and the lemmas with them (`UpperSemianalytic.biSup_right`,
  `upperSemianalytic_coe_real_ereal_iff` for `upperSemiAnalytic_coe_ereal_iff`). The definitions are
  not exposed: their level sets are reached through `UpperSemianalytic.analyticSet` and
  `upperSemianalytic_iff`. The ports of R16 and R17 start from these names.

  PR #901 was taken from commit `adeeeff5ab68`, before the round of 2026-12-12 added to
  `SemiAnalytic.lean` the lemmas `UpperSemiAnalytic.ennreal_add`, `ennreal_finsetSum`,
  `ennreal_mul_left`, `coe_ereal`, `sub_const_ereal` and `ite_bot`. It does not have them: the port
  of R16 brings the first three, which R16 uses, and the port of R17 the last three, unless #901
  gains them first.

  PR #911 (R9, merged) does not depend on #901. Novikov's theorem is
  `MeasureTheory.AnalyticSet.exists_measurableSet_superset_iInter_eq_empty`, for any countable
  family. The majorant is `MeasureTheory.exists_measurable_ge_of_analyticSet`, which assumes that the
  sets `{x | n < u x}`, `n : ℕ`, are analytic, in place of `UpperSemiAnalytic.exists_measurable_ge`.

  PR #913 (R10) depends on neither #901 nor the induction on the dimension of [Cle26c]: it derives
  both selections from a Borel selection of closed-valued maps, proved with Novikov's theorem. So the
  analytic sandwich of R8 is no longer on the path to EValues 4.4; R16 still uses the semi-analytic
  functions of R8. The form that R17 uses is
  `MeasureTheory.exists_measurable_le_inner_of_analyticSet`, in place of
  `exists_measurable_le_inner`:
  - it assumes `∀ c, AnalyticSet {p | c < f p}`, which is `hf.analyticSet` for
    `hf : UpperSemianalytic f`;
  - it assumes the bound pointwise, `∀ x, ∃ b, ∀ y, f (x, y) ≤ ⟪b, φ y⟫`, with no function `γ`
    chosen beforehand;
  - `X` is any Hausdorff space whose open sets are measurable, and `Y` any topological space with its
    Borel σ-algebra.

  The dot-product forms on `Fin n → ℝ` and the forms for real `f` are not there: they are cases.
- R11: [Cle26b, Lemma 7] removes the closedness that `Convex.integral_mem` needs. Its proof needs
  no inner product: state it for any finite-dimensional real normed space with its Borel
  σ-algebra. Faces are Mathlib's `IsExtreme` convex subsets, or `IsExposed` where that suffices;
  add no local `IsFace` unless both fail. The smallest face through a point is described by the
  submodule `Convex.faceDirection` of the directions in which the point can move both ways
  (`Face.lean`), with Mathlib's `IsExtreme` for the face itself; this replaces the relative
  interiors of [Cle26b, Lemmas 8, 10]. `MeanHull.lean` also holds the separation step of
  [Cle26b, proof of Lemma 4] (`Convex.exists_forall_le_one_add_map_sub`), stated with a
  continuous linear functional and no inner product.

  PR #906 (R11, merged) changes the statements that R13 uses, whose port starts from its forms:
  `MeasureTheory.mem_convexHull_range_iff` for [Cle26b, Lemma 7],
  `Convex.ae_mem_of_integral_mem_of_isExtreme` with no measurability of the face,
  `Convex.isLeast_setOf_sub_mem_faceDirection` and `Convex.exists_forall_sub_mem_faceDirection` for
  the smallest face, and `Convex.exists_forall_snd_le_add_map_sub`, with a point of the intrinsic
  interior, for the separation step. It drops the lemmas on finite combinations of Dirac masses for
  LMLExplore's `LMLExplore.integral_sum_smul_dirac` and
  `LMLExplore.isProbabilityMeasure_sum_smul_dirac`.
- R12: EValues 1.4 states [Cle26b, Proposition 1] for `Φ : 𝓧 → ℝ^m` on a standard Borel space.
  Here `V` is any finite-dimensional real inner product space, which contains that case. The
  e-variables are written `{E | IsEVar E (meanNull Φ S)}`, with no name of their own (Conventions,
  "Nulls"). For `𝓧 = unitInterval`, `Φ = (↑)` and `S = {m}`, `meanNull` is LMLExplore's
  `ProbabilityTheory.meanEqNull m`. Prove that identification in the port, so that
  `ProbabilityTheory.isEVar_meanEqNull_iff` reads as a case of R13
  (`ProbabilityTheory.meanNull_subtypeVal_singleton`, in `CompleteClass.lean`). The results need
  measurable singletons on `𝓧`, not a standard Borel space. [Cle26b, Lemma 11] (`lem:ropen`) is not
  part of EValues 1.4: only the sequential complete class uses it, and it is formalized with
  R16–R17. `lem:bets-bounded` serves only [Cle26b, Lemma 6], which this project does not
  formalize.

  PR #912 (R12) does not depend on #906: it derives the effective domain from LMLExplore's theory of
  finitely many constraints, with no face. The ports of R13, R14, R16 and R17 start from its forms:
  - the effective domain is defined for any set of measures, as
    `ProbabilityTheory.effectiveDomain (meanNull Φ S)` in `LMLExplore/Probability/QuasiSure.lean`, in
    place of `chargedSet` and `effectiveDomain Φ S`. `mem_effectiveDomain_iff` is now membership, not
    the description by rays, which is not there;
  - `ProbabilityTheory.meanSpan Φ S` names the affine span of the values of `Φ` on it, and
    `preimage_meanSpan` writes the effective domain as its preimage, in place of
    `exists_effectiveDomain_eq`. `integral_mem_meanSpan` is the step that R17's
    `exists_mem_inter_affineSpan` proves;
  - no measurable singletons are assumed on `𝓧`, and no convexity of `S` for
    `ae_mem_effectiveDomain_of_mem_meanNull`;
  - it already has some lemmas of the later files: `measurable_meanSupport` and
    `measurable_uncurry_affineEVar` (R14), `meanNull_mono` (R16), `meanSupport_singleton` and
    `zero_mem_meanBets` (R17);
  - the definitions are not exposed: their members are reached through `mem_meanNull_iff`,
    `mem_meanBets_iff`, `meanSupport_eq_iSup` and `affineEVar_of_mem`.

  It does not have the finitely supported members of the null
  (`sum_ofReal_smul_dirac_mem_meanNull`, `exists_mem_meanNull_of_mem_effectiveDomain`), which R13,
  R16 and R17 use: the port of R13 brings them. It does not have the identification with
  `meanEqNull` either, which also comes with R13.
- R13: [Cle26b, Proposition 1] is a one-step result of EValues 1.4. It is proved from the one-step
  half of [Cle26b, Lemma 4] (`lem:dom-finite`, the domination of functions whose mean is at most
  `1` under the finitely supported members), through the restriction to the effective domain. It
  does not use the sequential theorem, through which [Cle26b, §3] derives it. Both statements live
  in their own file, `CompleteClass.lean`. `Envelope.lean` imports `Sequential.lean`, which
  imports `Basic.lean`, so neither of those can hold them. The outline and the blueprint were
  changed to match at this tagging.

  #906 is merged, so the port waits only for #912. The separation step of #906
  (`Convex.exists_forall_snd_le_add_map_sub`) takes a point of `S` in the intrinsic interior of the
  convex hull of `Φ '' effectiveDomain (meanNull Φ S)`. Here that point comes from the face of
  `exists_effectiveDomain_eq`, which #912 does not have, so the port has to prove that it exists when
  the null is not empty.
- R14: The Conventions of EValues ("Nulls") ask that nulls be built with the named operations,
  and that validity be stated for the largest null. So the port states the test supermartingale
  property and R17 for `sequentialNull (fun _ _ ↦ meanNull Φ S) (fun k ω ↦ ω k) Filtration.piLT`
  (LMLExplore's `ProbabilityTheory.sequentialNull`, whose conditional laws are given by
  `HasCondDistrib`). For a standard Borel `𝓧` that null contains `condMeanNull Φ S`: the paper's
  statements use `condMeanNull Φ S`, the integrable form of [Cle26b, §2], which the port keeps
  only as a lemma of inclusion. [Cle26b, Lemma 3] is then
  `ProbabilityTheory.isTestSupermartingale_prod_sequentialNull` with [Cle26b, Lemma 2] (R12):
  every member is carried by the effective domain, so the wealth is almost surely the product.

  Proved in the round of 2026-12-12: `ProbabilityTheory.isTestSupermartingale_affineWealth` for the
  sequential null, and `ProbabilityTheory.condMeanNull_eq_sequentialNull_inter` (standard Borel `𝓧`)
  for the inclusion. The decisions are in `notes/sequential-complete-class.md`.
- R15: The private `envelope`, `graftLaw` and `graftTime` of LMLExplore's
  `EValues/SubGaussian/SequentialCompleteClass.lean` are the case of the one-sided sub-Gaussian
  null on `ℝ`. EValues 4.4's "From one-step to sequential complete classes" (the Suggested
  `IsEProcess.exists_le_prod_of_finitary`) needs the same envelope and grafting for any one-step
  null. The port states them for any one-step null `H` on a space with measurable singletons,
  over its finitely supported members, so that both complete classes use them. The envelope is
  taken over finitely supported continuations only, a deviation from [Cle26b, §4]; it makes
  [Cle26b, Lemmas 9, 14, Corollary 2] unnecessary.

  Proved in the round of 2026-12-11, with `ProbabilityTheory.IsEProcess.exists_le_prod_of_finitary`
  itself, from the set form `ProbabilityTheory.exists_le_prod_of_forall_lintegral_le_one`. It is
  stated for `Filtration.piLT`: the Suggested statement uses `Filtration.piLE` as the filtration of
  `sequentialNull`, whose members then need the Dirac mass at each observation in `H`. It drops the
  Suggested's compact metrizable `Θ`, the continuity of `h` in `θ` and `IsEVar (h θ) H`, which the
  domination does not use. The finitary strategies (`ProbabilityTheory.FinitaryStrategy`) are
  finite trees given by their data at each round, so that values and grafting are finite sums; their
  tree laws are members of the sequential null (`FinitaryStrategy.law_mem_continuationNull`). The
  decisions are in `notes/envelope.md`.

  LMLExplore's #890, merged on 2026-12-12, does not replace any part of R15. It derives the one-step
  domination of the one-sided sub-Gaussian null from its sub-ψ complete class, and leaves the private
  envelope and grafting of `EValues/SubGaussian/SequentialCompleteClass.lean` in place. PR #910
  deletes those, so it conflicts with `main` in that file and has to be rebased.

  PR #910 (R15) makes the sub-Gaussian file a case of the general theorem, and changes the forms
  that R16 and R17 use. Their ports start from its forms:
  - there are no strategies. The envelope is the recursion
    `ProbabilityTheory.finitaryEnvelopeWithin H E m n ω` over at most `m` more rounds, which is
    R16's `finitarySnell H E m n ω` with the one-step supremum written over a support `s` and
    weights `p`, and `finitaryEnvelope` is its supremum over `m` (`finitaryEnvelope_def`);
  - `le_finitaryEnvelope` and the recursion `finitaryEnvelope_eq_sup` need no finitely supported
    member of `H`;
  - the laws are the inductive predicate `ProbabilityTheory.IsTreeLaw H ν n ω`, in place of
    `FinitaryStrategy.law` and `continuationNull`, with `IsTreeLaw.mem_sequentialNull`;
  - the bound at the root is `finitaryEnvelope_le_of_forall_lintegral_le`, for any bound `C` and any
    time `n`;
  - `finitaryEnvelope_congr` is `dependsOn_finitaryEnvelope`, and `finitaryEnvelope_update_eq_zero`,
    which R17 uses, is not there: it follows from `sum_mul_finitaryEnvelope_update_le`.
- R16: Proved in the round of 2026-12-12, by backward induction instead of the coarsened tree laws
  and masks of [Cle26b, Lemmas 12–13, 15]: `ProbabilityTheory.finitaryEnvelope_eq_iSup_finitarySnell`
  writes the envelope of R15 as the supremum of one-step recursions over finitely supported members,
  which `ProbabilityTheory.upperSemiAnalytic_finitarySnell` shows upper semi-analytic when the
  weights and locations of the finitely supported members of the one-step null form analytic sets.
  For the null of a mean, [Cle26b, Lemma 11] is replaced by a mixing argument with the relative
  interior of `S ∩ conv Φ(𝓧)` (`ProbabilityTheory.finitaryStep_meanNull_intrinsicInterior`), so
  `ProbabilityTheory.upperSemiAnalytic_finitaryEnvelope_meanNull` holds for every convex `S`. The
  sums and products of `ℝ≥0∞`-valued upper semi-analytic functions it needs were added to R8's
  `SemiAnalytic.lean`. See `notes/sequential-complete-class.md`.

  With PR #910, `finitarySnell` is `finitaryEnvelopeWithin` and
  `finitaryEnvelope_eq_iSup_finitarySnell` is the definition of the envelope. So the port adds no
  second recursion and drops the comparison with strategies. What remains is the one-step supremum
  over the weights and locations of `N` atoms (`finitaryStep_eq_iSup`), the upper semi-analyticity
  by induction on `m`, and `MeanNull/SemiAnalytic.lean`. It needs #901 and #910, and for
  `MeanNull/SemiAnalytic.lean` also R12.
- R17: EValues 4.4 also asks for:
  - the minimal complete class [Cle26b, Lemma 6, Proposition 2], which needs the Arsenin–Kunugui
    uniformization. This project does not formalize it, so the port leaves that part of the
    target open.
  - the inequality constraints `Φ = g`, `S = (-∞, 0]^ι` (the Suggested
    `IsEProcess.exists_betting_dominates`, with LMLExplore's `sequentialConstraintNull`), and
    [WSR24, Proposition 2]: derive both from Theorem 1 in the port.
  - [Cle25, Theorems 2–3] (R20): derive them, with no separate proofs, as this project does.

  Theorem 1 here dominates everywhere, on every path, which is stronger than the almost-sure form
  of the Suggested statement.

  Proved in the round of 2026-12-12, in `SequentialCompleteClass.lean`. `isEProcess_condMeanNull_iff`
  now assumes the null nonempty: with an empty null every adapted process is an e-process, while
  the wealth is `1` at time `0`. The bets are chosen round by round from the wealth so far
  (`ProbabilityTheory.exists_measurable_le_mul_affineEVar`), with the Borel selection of R10. The
  proof uses the e-process property only under the tree laws of R15, which lie in both
  `condMeanNull Φ S` and the sequential null, so the port can state it for the sequential null as
  R14 asks.

  With the tree laws of PR #910, the root bound (`finitaryEnvelope_meanNull_zero_le_one`) is
  `finitaryEnvelope_le_of_forall_lintegral_le` with `IsTreeLaw.mem_sequentialNull`, for `ν` a
  finitely supported member of `meanNull Φ S`. The form for `condMeanNull Φ S` also needs every
  `Φ (ω k)` integrable under a tree law, by induction on `IsTreeLaw`, which replaces
  `FinitaryStrategy.integrable_law`. `IsTreeLaw.exists_measure_compl_finset_eq_zero` does not give
  it in general: it takes `ν = δ x`, which is in `meanNull Φ S` only when `Φ x ∈ S`.
- R19: `theorem_1` is the one-step domination of R13 (`exists_mem_meanBets_le_affineEVar`) for
  `Φ = (↑)`, `S = {μ}`, with the coin bets maximal. `proposition_2` uses R22 and not Theorem 1 of
  [Cle25].
- R20: proved in the round of 2026-12-12. Theorem 3 is R17 for `Φ = (↑)`, `S = {μ}`, where the
  predictable affine wealths are the coin-betting wealths
  (`Clerico2025Optimality.setOf_affineWealth_subtypeVal_singleton`). Theorem 2 follows from it, with
  `ProbabilityTheory.isEProcess_ite_eq` and the maximality for i.i.d. observations (R21).
- R21: independent of R8–R17. `Cle2025/CoinBettingWealth.lean` holds the facts on coin bets
  that R19 and R20 can reuse: coin bets are exact e-variables for `H_μ`, coin-betting wealths are
  test martingales for the null of a constant conditional mean, and finitely many points are
  charged by one law of mean `μ`. Its `smul_add_smul_mem_meanNull` is a case of the convexity of
  `meanNull Φ S` for convex `S` (R12), which may replace it.
- R22: the second claim of [Cle25, Proposition 2], at the points `0` and `1` as erratum E1
  corrects it, needs the strict inequality. LMLExplore has the non-strict Bernoulli case through
  Tau Ceti's `TauCeti.Probability.chord_le_exp`, in the form of a two-point law on `{a, b}`, and
  Mathlib's `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`; the port puts the strict lemma in
  `LMLExplore/Analysis/SpecialFunctions/Exp.lean`, and its non-strict corollary
  `Real.one_sub_mul_exp_add_mul_exp_le_exp_sq_div_eight` may be derived from `chord_le_exp`
  instead.

## Proposed targets

### S1. Hoeffding's lemma, strict form

For a real random variable `X` with values in `[a, b]` almost surely, `a < b`, and `t ≠ 0`,
`mgf (X - 𝔼[X]) t < exp (t ^ 2 (b - a) ^ 2 / 8)`, the strict form of Mathlib's
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`. The second derivative of the log-moment
generating function is the variance of a tilted law, at most `(b - a) ^ 2 / 4`, with equality only
when that law is the symmetric two-point law on `{a, b}`, which happens for at most one tilt. The
Bernoulli case `(1 - p) e^{-p t} + p e^{(1 - p) t} < e^{t ^ 2 / 8}` for `p ∈ (0, 1)` (R22) comes
first. References: W. Hoeffding, *Probability inequalities for sums of bounded random variables*,
J. Amer. Statist. Assoc. 58 (1963); [Cle25, Appendix A].
