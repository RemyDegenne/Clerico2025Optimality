/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Defs
public import Clerico2025Optimality.ForLMLExplore.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Proposition 2: coin betting majorises the Hoeffding e-class

For `X ⊆ [0, 1]` containing `0` and `1` and `μ ∈ (0, 1)`, every Hoeffding e-variable
`x ↦ exp (α (x - μ) - α ^ 2 / 8)` is majorised on `X` by a coin-betting e-variable
`x ↦ 1 + λ (x - μ)` with `λ ∈ I_μ`, and no Hoeffding e-variable majorises a coin-betting
e-variable with `λ ≠ 0` [Cle25, Proposition 2]. The paper's proof of the second part evaluates at
`x = μ`, which need not be a point of `X`; see `notes/paper-errata.md`, E1.

The proof does not use Theorem 1 of [Cle25]; it is the direct argument of [Cle25, Appendix A.1] for
the first claim, and the correction of E1 for the second. Write `c₀` and `c₁` for the values of
the Hoeffding e-variable `E^H_α` at `0` and `1`.

* `E^H_α` is convex, so on `[0, 1]` it is below its chord `c₀ + (c₁ - c₀) x`, which is
  `m + λ (x - μ)` with `λ = c₁ - c₀` and `m = (1 - μ) c₀ + μ c₁`. Hoeffding's lemma for the
  Bernoulli law of parameter `μ` (`Real.one_sub_mul_exp_add_mul_exp_le_exp_sq_div_eight`) is
  `m ≤ 1`. So `E^H_α ≤ 1 + λ (x - μ)`, and `λ ∈ I_μ` since this coin bet is at least `c₀ > 0` at
  `0` and `c₁ > 0` at `1`.
* If `E_λ ≤ E^H_α` at `0` and `1`, averaging with the weights `1 - μ` and `μ` gives `1 ≤ m`. For
  `α ≠ 0` this contradicts the strict form of Hoeffding's lemma
  (`Real.one_sub_mul_exp_add_mul_exp_lt_exp_sq_div_eight`); for `α = 0`, `E^H_0 = 1` and
  `E_λ (0) ≤ 1`, `E_λ (1) ≤ 1` force `λ = 0`.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

variable {X : Set ℝ} {μ : ℝ}

/-- The values of a Hoeffding e-variable at `0` and `1`, averaged with the weights `1 - μ` and `μ`:
the moment generating function of the centred Bernoulli law of parameter `μ`, times
`exp (-α ^ 2 / 8)`. -/
private lemma one_sub_mul_exp_add_mul_exp_eq (μ α : ℝ) :
    (1 - μ) * Real.exp (α * (0 - μ) - α ^ 2 / 8) + μ * Real.exp (α * (1 - μ) - α ^ 2 / 8) =
      ((1 - μ) * Real.exp (-(μ * α)) + μ * Real.exp ((1 - μ) * α)) * Real.exp (-(α ^ 2 / 8)) := by
  rw [add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  ring_nf

/-- `exp (α ^ 2 / 8) exp (-α ^ 2 / 8) = 1`. -/
private lemma mul_exp_neg_sq_div_eight (α : ℝ) :
    Real.exp (α ^ 2 / 8) * Real.exp (-(α ^ 2 / 8)) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- **Coin betting majorises the Hoeffding e-class, strictly** [Cle25, Proposition 2]: every
Hoeffding e-variable is below some coin-betting e-variable on `X`, and every coin-betting
e-variable with a nonzero bet is above every Hoeffding e-variable at some point of `X`. The second
claim does not use the hypothesis `λ ∈ I_μ`. -/
theorem proposition_2 (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X) (hμ : μ ∈ Ioo 0 1) :
    (∀ α : ℝ, ∃ l ∈ betInterval μ, ∀ x : X, hoeffdingEVar μ α x ≤ coinBet μ l x) ∧
      ∀ l ∈ betInterval μ, l ≠ 0 → ∀ α : ℝ, ∃ x : X, hoeffdingEVar μ α x < coinBet μ l x := by
  obtain ⟨hμ0, hμ1⟩ := hμ
  simp only [hoeffdingEVar, coinBet, Nat.cast_ofNat]
  refine ⟨fun α ↦ ?_, fun l _ hl α ↦ ?_⟩
  · set c₀ := Real.exp (α * (0 - μ) - α ^ 2 / 8)
    set c₁ := Real.exp (α * (1 - μ) - α ^ 2 / 8)
    -- Hoeffding's lemma: `m = (1 - μ) c₀ + μ c₁ ≤ 1`
    have hm : (1 - μ) * c₀ + μ * c₁ ≤ 1 := by
      rw [one_sub_mul_exp_add_mul_exp_eq]
      exact (mul_le_mul_of_nonneg_right
        (Real.one_sub_mul_exp_add_mul_exp_le_exp_sq_div_eight ⟨hμ0.le, hμ1.le⟩ α)
        (Real.exp_pos _).le).trans_eq (mul_exp_neg_sq_div_eight α)
    have hc₀ : 0 < c₀ := Real.exp_pos _
    have hc₁ : 0 < c₁ := Real.exp_pos _
    refine ⟨c₁ - c₀, ⟨?_, ?_⟩, fun x ↦ ENNReal.ofReal_le_ofReal ?_⟩
    · rw [neg_le, inv_eq_one_div, le_div_iff₀ (sub_pos.2 hμ1)]
      nlinarith
    · rw [inv_eq_one_div, le_div_iff₀ hμ0]
      nlinarith
    · -- the chord of the convex function `x ↦ exp (α (x - μ) - α ^ 2 / 8)` over `[0, 1]`
      obtain ⟨hx0, hx1⟩ := hX01 x.property
      have h := convexOn_exp.2 (mem_univ (α * (0 - μ) - α ^ 2 / 8))
        (mem_univ (α * (1 - μ) - α ^ 2 / 8)) (sub_nonneg.2 hx1) hx0 (sub_add_cancel 1 (x : ℝ))
      simp only [smul_eq_mul] at h
      refine (le_of_eq_of_le ?_ h).trans ?_
      · congr 1
        ring
      · nlinarith
  · by_contra h
    simp only [not_exists, not_lt] at h
    have h₀ := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 (h ⟨0, h0⟩)
    have h₁ := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 (h ⟨1, h1⟩)
    simp only at h₀ h₁
    rcases eq_or_ne α 0 with rfl | hα
    · simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        sub_self, Real.exp_zero] at h₀ h₁
      rcases hl.lt_or_gt with hl | hl <;> nlinarith
    · have hlt := Real.one_sub_mul_exp_add_mul_exp_lt_exp_sq_div_eight ⟨hμ0, hμ1⟩ hα
      have hm : (1 - μ) * Real.exp (α * (0 - μ) - α ^ 2 / 8) +
          μ * Real.exp (α * (1 - μ) - α ^ 2 / 8) < 1 := by
        rw [one_sub_mul_exp_add_mul_exp_eq]
        exact (mul_lt_mul_of_pos_right hlt (Real.exp_pos _)).trans_eq (mul_exp_neg_sq_div_eight α)
      nlinarith

end Clerico2025Optimality
