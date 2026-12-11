# The continuation envelope and finitary strategies

Decisions of the round of 2026-12-11 that proved R15 (chapter `sequentialmean.tex`, labels
`def:contnull` to `thm:finitary`), in `ForLMLExplore/EValues/EProcess/TreeLaw.lean` and
`ForLMLExplore/EValues/EProcess/Envelope.lean`.

## Generality

Everything holds for any one-step null `H : Set (Measure 𝓧)` of probability measures, on a space
with measurable singletons, with its sequential null
`sequentialNull (fun _ _ ↦ H) (fun i ω ↦ ω i) Filtration.piLT`. The null of a mean in a convex set
is the case `H = meanNull Φ S`; the one-sided sub-Gaussian null of LMLExplore's
`EValues/SubGaussian/SequentialCompleteClass.lean` is another, whose private envelope and grafting
the port can replace by these.

## Strategies are finite trees, not measures

[Cle26b, §4] and the sub-Gaussian file take the envelope over pairs (law on sequences, bounded
stopping time). Here a strategy (`ProbabilityTheory.FinitaryStrategy`) is its data at each round, as
functions of the path: a `Finset` support and weights for the law of the next observation, and a
stopping set. Validity (`FinitaryStrategy.IsValid σ H k`) asks that the data at round `n` depend
only on the observations before `n` (`DependsOn`), that the stopping sets be measurable for
`Filtration.piLT n`, and that the laws played from round `k` on be in `H`. No measurability of the
supports or weights is needed.

- The value (`FinitaryStrategy.value`, with a number `m` of remaining rounds) is a finite sum, so
  grafting (`FinitaryStrategy.graft`) is a combination of data, with no measure on sequences. The
  grafted strategy stops at once off the support `s`, so its stopping sets stay measurable.
- The tree law (`FinitaryStrategy.law`) connects values to means: it is a finite mixture of the
  product laws `prefixLaw ω n ν` (the history, then i.i.d. `ν`), with `ν` the law played at the
  root. `sum_smul_mem_continuationNull` builds the conditional distributions of a finite mixture
  round by round, with `Kernel.piecewise` on the paths through each point of the support.
- For R16, the values of the strategies with at most `T` rounds and supports of size at most `N`
  are those of trees of depth `T` with `N` children per node. A parametrized tree may have siblings
  at the same location; its value is then below that of a strategy that keeps, among the siblings
  of a location, the subtree of largest value. So no distinctness constraint is needed on the
  parameters.

## The domination theorem

`ProbabilityTheory.exists_le_prod_of_forall_lintegral_le_one` takes a set `G` of finite functions,
(C) every point charged by a finitely supported member of `H`, (F) every function with mean at most
`1` under the finitely supported members below a member of `G`, and a process `E` with `E n`
depending only on the observations before `n` and mean at most `1` at bounded stopping times under
the sequential null. `ProbabilityTheory.IsEProcess.exists_le_prod_of_finitary` is the form of
EValues 4.4 with a family `h : Θ → 𝓧 → ℝ≥0∞`. Differences with the Suggested statement of
LMLRoadmaps (commit `46bbb375594b`):

- the filtration is `Filtration.piLT`, and the product is over `Finset.range n`. The Suggested
  statement uses `Filtration.piLE` in `sequentialNull`, which conditions the observation of round
  `k` on itself: its members need `δ (ω k) ∈ H` almost surely, which is not the intended null;
- no compact metrizable `Θ`, no continuity of `h` in `θ`, no `IsEVar (h θ) H`: the domination does
  not use them (they serve to prove (F) for a given null, which is the job of the one-step complete
  classes).

The members of `G` are chosen by the axiom of choice, with no measurability in the past. The
headline `isEProcess_condMeanNull_iff` needs Borel bets: R17 follows the proof of the theorem with
the Borel selection of `exists_measurable_le_inner` (R10), which needs the envelope, normalized by
the wealth, to be upper semi-analytic (R16). The lemmas it uses are public:
`finitaryEnvelope_congr`, `le_finitaryEnvelope`, `finitaryEnvelope_zero_le_one`,
`finitaryEnvelope_update_eq_zero` and `sum_mul_finitaryEnvelope_update_div_le_one`. For
`condMeanNull`, the root bound needs the tree laws in `condMeanNull`: they are members of the
sequential null of `meanNull Φ S` whose observations take finitely many values before the
continuation by i.i.d. draws of a law of `meanNull Φ S`, so `Φ (ω k)` is integrable, and its
conditional expectation is the mean of the conditional law.
