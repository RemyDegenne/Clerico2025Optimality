# The sequential complete class (R14, R16, R17)

Decisions of the round of 2026-12-12 that proved the rest of chapter `sequentialmean.tex`
(`lem:condmean-seq` to `cor:mcc`), in `ForLMLExplore/EValues/MeanNull/Sequential.lean`,
`ForLMLExplore/EValues/EProcess/SemiAnalyticEnvelope.lean`,
`ForLMLExplore/EValues/MeanNull/SemiAnalytic.lean` and
`ForLMLExplore/EValues/MeanNull/SequentialCompleteClass.lean`.

## The conditional null and the sequential null (R14)

The test supermartingale property of the wealth [Cle26b, Lemma 3] is proved for the sequential null
`sequentialNull (fun _ _ ↦ meanNull Φ S) (fun k ω ↦ ω k) Filtration.piLT`, for any measurable space
with measurable singletons, through LMLExplore's `isTestSupermartingale_prod_sequentialNull`: under
its members the path stays in the effective domain, where the wealth is the product of the affine
e-variables. On a standard Borel space, `condMeanNull Φ S` is the set of the members of that null
under which every `Φ (ω k)` is integrable (`condMeanNull_eq_sequentialNull_inter`), so the
statements for `condMeanNull` follow.

## The envelope by backward induction (R16)

[Cle26b, Proposition 3] parametrizes finite trees of laws and uses masks for the stopping times
[Cle26b, Lemmas 12–13, 15]. Here the finitary envelope of R15 is the supremum over `m` of the
recursion `finitarySnell H E m k`: `E k` with no round left, and otherwise the maximum of `E k` and
of the largest mean, under a finitely supported member of `H`, of the recursion with one round less
after one more observation (`finitaryEnvelope_eq_iSup_finitarySnell`). Only one finitely supported
law is parametrized at a time, by its weights and locations in `(Fin N → ℝ≥0∞) × (Fin N → 𝓧)`, with
repetitions allowed. Upper semi-analyticity then needs: Borel functions are upper semi-analytic,
sums and products by Borel functions of `ℝ≥0∞`-valued upper semi-analytic functions are (added to
`SemiAnalytic.lean`), suprema over an analytic set of parameters, and countable suprema.

## A non-Borel convex set (R16)

A convex `S` need not be Borel, so the weights and locations of the finitely supported members of
`meanNull Φ S` need not form an analytic set. [Cle26b, Lemma 11] replaces `S` by the relative
interior of `S ∩ aff Φ(X_P)` and shows that the null keeps its effective domain, support function
and bets. Here `S` is replaced by `S' = intrinsicInterior ℝ (S ∩ conv Φ(𝓧))`, which is Borel, and
the one-step suprema do not change (`finitaryStep_meanNull_intrinsicInterior`): mixing a member
with mean `a ∈ S` (weight `c < 1`) and a member with mean `b ∈ S'` gives a member with mean in the
open segment from `b` to `a`, inside `S'` (Mathlib's
`Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior`), whose mean of a
nonnegative function is at least `c` times that of the first. So the backward inductions, hence the
envelope, are those of `S'`, and Lemma 11 is not formalized.

## The Borel bets (R17)

The bets are chosen round by round from the wealth function so far, not from the earlier bets:
`exists_measurable_le_mul_affineEVar` takes a wealth `w`, measurable for the past and above the
envelope at time `k`, and returns a bet measurable for the past with the envelope at time `k + 1`
below `w * affineEVar` on the effective domain. The proof of `isEProcess_condMeanNull_iff` defines
the wealths by recursion (`Nat.rec` on wealth functions) and shows that they are the
`affineWealth` of the chosen bets.

The selection applies [Cle26c, Corollary 3] (`exists_measurable_le_inner`) to the function
`(ω, (y, z)) ↦ W (k + 1) (update ω k y) / w ω - 1`, restricted to `0 < w ω < ∞`, `y` in the
effective domain and `z` in a countable dense subset of `S ∩ aff Φ(X_P)`, and `⊥` elsewhere, with the
feature `Φ y - z`. A countable subset is Borel, and a linear form has the same supremum on it as on
the whole set, so this needs neither `S` Borel nor [Cle26b, Lemma 11]. The selected map is evaluated
at the history truncated before `k`, so that the bet only depends on the past. Where `w ω = 0`, the
envelope vanishes after every point of the effective domain, and any bet works.

The root bound needs the tree laws of R15 in `condMeanNull Φ S`: they are members of the sequential
null under which every `Φ (ω k)` is integrable (`FinitaryStrategy.integrable_law`).

## A correction of a library statement

The phase-1 statement of `isEProcess_condMeanNull_iff` had no nonemptiness hypothesis, and is false
without one: if `meanNull Φ S` is empty (for instance `S = ∅`), then `condMeanNull Φ S` is empty,
every adapted process (the constant `5`) is an e-process, while `affineWealth Φ S λ 0 = 1`. The
statement now assumes `(meanNull Φ S).Nonempty`, as `isAdmissible_affineWealth_singleton` already
did. This is not a headline result (it is not in `comparator/targets.txt`), so no statement
correction is needed; whether [Cle26b] states the assumption explicitly was not checked against its
source, which this repository does not contain.
