/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Defs

/-!
# Theorem 2: the `T`-round coin-betting e-class is optimal

For a Borel set `X ⊆ [0, 1]` containing `0` and `1`, `μ ∈ (0, 1)` and a horizon `T`, the wealths
after `T` rounds of the coin-betting strategies form the optimal e-class for the null `H_μ^T` of a
constant conditional mean `μ` over `T` rounds [Cle25, Theorem 2].

An e-variable for `H_μ^T` is a function of the first `T` observations. It is stated here on the
sequences `ℕ → X`, as a function measurable for `Filtration.piLT T` (it depends on `ω 0, …,
ω (T - 1)` only), for the null `condMeanNull` of a constant conditional mean at every round: the
laws of the first `T` observations under that null are exactly the members of `H_μ^T`. The paper
assumes `T ≥ 1`; the statement also holds for `T = 0`.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

variable {X : Set ℝ} {μ : ℝ}

/-- **The `T`-round coin-betting e-class is optimal** [Cle25, Theorem 2]. -/
theorem theorem_2 (hX : MeasurableSet X) (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    (hμ : μ ∈ Ioo 0 1) (T : ℕ) :
    IsOptimalClass {E : (ℕ → X) → ℝ≥0∞ | Measurable[Filtration.piLT T] E ∧
      IsEVar E (condMeanNull (fun x : X ↦ (x : ℝ)) {μ})} (coinBettingClassT X μ T) := by
  sorry

end Clerico2025Optimality
