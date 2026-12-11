/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Defs

/-!
# The i.i.d. remark: coin betting is not optimal for the i.i.d. null

For a finite set `X ⊆ [0, 1]` with at least three points, containing `0` and `1`, `μ ∈ (0, 1)` and
a horizon `T ≥ 2`, the `T`-round coin-betting e-class is not the optimal e-class for the null
`Ĥ_μ^T` of i.i.d. observations of mean `μ` [Cle25, §5.2]. The paper leaves `T ≥ 2` implicit: for
`T = 1` the two nulls are the same; see `notes/paper-errata.md`, E2.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

variable {X : Set ℝ} {μ : ℝ}

/-- **Coin betting is not optimal for the i.i.d. null** [Cle25, §5.2], on a finite space with at
least three points and over at least two rounds. -/
theorem remark_iid_not_optimal [Finite X] (hcard : 3 ≤ Nat.card X) (hX01 : X ⊆ Icc 0 1)
    (h0 : 0 ∈ X) (h1 : 1 ∈ X) (hμ : μ ∈ Ioo 0 1) {T : ℕ} (hT : 2 ≤ T) :
    ¬ IsOptimalClass {E : (ℕ → X) → ℝ≥0∞ | Measurable[Filtration.piLT T] E ∧
      IsEVar E (iidNull (meanNull (fun x : X ↦ (x : ℝ)) {μ}))} (coinBettingClassT X μ T) := by
  sorry

end Clerico2025Optimality
