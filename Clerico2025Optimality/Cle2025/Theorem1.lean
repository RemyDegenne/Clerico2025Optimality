/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Defs

/-!
# Theorem 1: the coin-betting e-class is optimal

For a Borel set `X ⊆ [0, 1]` containing `0` and `1` and `μ ∈ (0, 1)`, the coin-betting e-class
`{x ↦ 1 + λ (x - μ) | λ ∈ I_μ}` is the optimal e-class for the null `H_μ` of the laws on `X` of
mean `μ` [Cle25, Theorem 1].

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

variable {X : Set ℝ} {μ : ℝ}

/-- **The coin-betting e-class is optimal** [Cle25, Theorem 1]. -/
theorem theorem_1 (hX : MeasurableSet X) (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    (hμ : μ ∈ Ioo 0 1) :
    IsOptimalClass {E | IsEVar E (meanNull (fun x : X ↦ (x : ℝ)) {μ})} (coinBettingClass X μ) := by
  sorry

end Clerico2025Optimality
