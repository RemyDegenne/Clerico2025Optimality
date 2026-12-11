/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Defs

/-!
# The i.i.d. remark: coin betting stays maximal

For a Borel set `X ⊆ [0, 1]` containing `0` and `1`, `μ ∈ (0, 1)` and a horizon `T`, each `T`-round
coin-betting e-variable is a maximal e-variable for the null `Ĥ_μ^T` of i.i.d. observations of
mean `μ` [Cle25, §5.2]. As for Theorem 2, e-variables are functions of the first `T` observations,
stated on the sequences `ℕ → X`, and the null is LMLExplore's `iidNull`.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

variable {X : Set ℝ} {μ : ℝ}

/-- **Coin betting is maximal for the i.i.d. null** [Cle25, §5.2]. -/
theorem remark_iid_maximal (hX : MeasurableSet X) (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    (hμ : μ ∈ Ioo 0 1) {T : ℕ} {l : ℕ → (ℕ → X) → ℝ} (hl : IsCoinBettingStrategy μ l) :
    IsAdmissible ⊤ {E : (ℕ → X) → ℝ≥0∞ | Measurable[Filtration.piLT T] E ∧
      IsEVar E (iidNull (meanNull (fun x : X ↦ (x : ℝ)) {μ}))} (coinBettingWealth μ l T) := by
  sorry

end Clerico2025Optimality
