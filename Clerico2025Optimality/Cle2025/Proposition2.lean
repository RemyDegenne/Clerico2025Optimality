/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Defs

/-!
# Proposition 2: coin betting majorises the Hoeffding e-class

For `X ⊆ [0, 1]` containing `0` and `1` and `μ ∈ (0, 1)`, every Hoeffding e-variable
`x ↦ exp (α (x - μ) - α ^ 2 / 8)` is majorised on `X` by a coin-betting e-variable
`x ↦ 1 + λ (x - μ)` with `λ ∈ I_μ`, and no Hoeffding e-variable majorises a coin-betting
e-variable with `λ ≠ 0` [Cle25, Proposition 2]. The paper's proof of the second part evaluates at
`x = μ`, which need not be a point of `X`; see `notes/paper-errata.md`, E1.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

variable {X : Set ℝ} {μ : ℝ}

/-- **Coin betting majorises the Hoeffding e-class, strictly** [Cle25, Proposition 2]: every
Hoeffding e-variable is below some coin-betting e-variable on `X`, and every coin-betting
e-variable with a nonzero bet is above every Hoeffding e-variable at some point of `X`. -/
theorem proposition_2 (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X) (hμ : μ ∈ Ioo 0 1) :
    (∀ α : ℝ, ∃ l ∈ betInterval μ, ∀ x : X, hoeffdingEVar μ α x ≤ coinBet μ l x) ∧
      ∀ l ∈ betInterval μ, l ≠ 0 → ∀ α : ℝ, ∃ x : X, hoeffdingEVar μ α x < coinBet μ l x := by
  sorry

end Clerico2025Optimality
