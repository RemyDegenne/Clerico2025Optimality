/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Clerico2025Optimality.ForLMLExplore.EValues.MeanNull.Basic
public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.Order.Filter.CompleteClass
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# The conditional null of a mean in a set, and predictable products of affine e-variables

Observe a sequence `ω : ℕ → 𝓧`, with the filtration `Filtration.piLT` of the past: at time `k` the
observations `ω 0, …, ω (k - 1)` have been made. For a statistic `Φ : 𝓧 → V` and a set `S ⊆ V`,
the conditional null `ProbabilityTheory.condMeanNull Φ S` is the set of probability measures under
which every `Φ (ω k)` is integrable and has its conditional mean given the past in `S`, almost
surely [Cle26b, §2]. For `𝓧 ⊆ [0, 1]`, `Φ` the inclusion and `S = {m}`, it is the null `H_m^∞` of
a constant conditional mean [Cle25, §5.3].

A bettor who chooses, before each round `k`, a bet `λ k ω` from the past multiplies its wealth by
the affine e-variable of that bet (`ProbabilityTheory.affineEVar`). The wealth
`ProbabilityTheory.affineWealth Φ S λ n ω` is the product of the first `n` factors while the path
stays in the effective domain, and `∞` once it leaves it: this is the convention `0 · ∞ = ∞` of
[Cle26b, §4], under which an affine factor `∞` off the effective domain makes the wealth infinite
even after a factor `0`.

The complete class theorem [Cle26b, Theorem 1] says that the e-processes for the conditional null
are exactly the adapted processes below such a wealth for Borel bets of the past; for an equality
constraint every such wealth is a maximal e-process [Cle26b, Corollary 1].

## Main definitions

* `ProbabilityTheory.condMeanNull Φ S`: the conditional null of a mean of `Φ` in `S`.
* `ProbabilityTheory.affineWealth Φ S λ`: the wealth of the predictable bets `λ`.

## Main statements

* `ProbabilityTheory.isEProcess_condMeanNull_iff`: the complete class theorem
  [Cle26b, Theorem 1].
* `ProbabilityTheory.isAdmissible_affineWealth_singleton`: for an equality constraint, the wealth
  of predictable Borel bets is a maximal e-process [Cle26b, Corollary 1].

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

/-- The conditional null of a mean in a set: the probability measures on `ℕ → 𝓧` under which
every `Φ (ω k)` is integrable with conditional mean in `S` given the observations before `k`,
almost surely [Cle26b, §2]. -/
def condMeanNull (Φ : 𝓧 → V) (S : Set V) : Set (Measure (ℕ → 𝓧)) :=
  {P | IsProbabilityMeasure P ∧ ∀ k, Integrable (fun ω : ℕ → 𝓧 ↦ Φ (ω k)) P ∧
    ∀ᵐ ω ∂P, (P[fun ω' : ℕ → 𝓧 ↦ Φ (ω' k) | Filtration.piLT k]) ω ∈ S}

open Classical in
/-- The wealth of predictable bets `λ` against the null of a mean in a set: the product of the
affine e-variables `affineEVar Φ S (λ k ω) (ω k)` for `k < n` while the path stays in the
effective domain, and `∞` once it leaves it [Cle26b, §4]. -/
noncomputable def affineWealth (Φ : 𝓧 → V) (S : Set V) (l : ℕ → (ℕ → 𝓧) → V) (n : ℕ)
    (ω : ℕ → 𝓧) : ℝ≥0∞ :=
  if ∀ k < n, ω k ∈ effectiveDomain Φ S then
    ∏ k ∈ Finset.range n, affineEVar Φ S (l k ω) (ω k)
  else ∞

variable [StandardBorelSpace 𝓧] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **The complete class theorem for conditional mean constraints** [Cle26b, Theorem 1]: an
adapted process is an e-process for the conditional null of a mean of `Φ` in a convex set `S`
exactly when it is below, everywhere, the wealth of bets chosen measurably from the past. -/
lemma isEProcess_condMeanNull_iff {Φ : 𝓧 → V} (hΦ : Measurable Φ) {S : Set V} (hS : Convex ℝ S)
    {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞} (hE : Adapted Filtration.piLT E) :
    IsEProcess E Filtration.piLT (condMeanNull Φ S) ↔
      ∃ l : ℕ → (ℕ → 𝓧) → V, (∀ k, Measurable[Filtration.piLT k] (l k)) ∧
        (∀ k ω, l k ω ∈ meanBets Φ S) ∧ ∀ n ω, E n ω ≤ affineWealth Φ S l n ω := by
  sorry

/-- For an equality constraint, the wealth of bets chosen measurably from the past is a maximal
e-process for the conditional null [Cle26b, Corollary 1]. -/
lemma isAdmissible_affineWealth_singleton {Φ : 𝓧 → V} (hΦ : Measurable Φ) {m : V}
    (hne : (meanNull Φ {m}).Nonempty) {l : ℕ → (ℕ → 𝓧) → V}
    (hl : ∀ k, Measurable[Filtration.piLT k] (l k)) (hlm : ∀ k ω, l k ω ∈ meanBets Φ {m}) :
    IsAdmissible ⊤ {E | IsEProcess E Filtration.piLT (condMeanNull Φ {m})}
      (affineWealth Φ {m} l) := by
  sorry

end ProbabilityTheory
