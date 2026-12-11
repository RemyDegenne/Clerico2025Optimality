/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Order.Monotone.Union

/-!
# Hoeffding's lemma for a Bernoulli law, with strict inequality

For `p ∈ [0, 1]`, the moment generating function of the centred Bernoulli law of parameter `p`,
`t ↦ (1 - p) exp (-p t) + p exp ((1 - p) t)`, is at most `exp (t ^ 2 / 8)`: this is Hoeffding's
lemma for a law on `[0, 1]` in the case of the two-point law on `{0, 1}`, which Tau Ceti's
`TauCeti.Probability.chord_le_exp` proves for any two-point law. For `p ∈ (0, 1)` the inequality
is strict at every `t ≠ 0`.

The proof of the strict inequality is the classical proof of Hoeffding's lemma. The logarithm
`ψ (t) = log (1 - p + p e^t) - p t` of the moment generating function has `ψ (0) = ψ' (0) = 0` and
`ψ'' = q (1 - q) ≤ 1 / 4`, where `q = p e^t / (1 - p + p e^t)`, with equality only where
`q = 1 / 2`, at a single point. So `t / 4 - ψ'` is strictly increasing and vanishes at `0`, and
`t ^ 2 / 8 - ψ (t)` is positive away from `0`.

## Main statements

* `Real.one_sub_mul_exp_add_mul_exp_lt_exp_sq_div_eight`: the strict inequality, for `p ∈ (0, 1)`
  and `t ≠ 0`.
* `Real.one_sub_mul_exp_add_mul_exp_le_exp_sq_div_eight`: the inequality, for `p ∈ [0, 1]`.
-/

@[expose] public section

open Set

namespace Real

/-- **Hoeffding's lemma for a Bernoulli law, strict form**: for `p ∈ (0, 1)` and `t ≠ 0`, the
moment generating function of the centred Bernoulli law of parameter `p` is strictly below
`exp (t ^ 2 / 8)`. -/
lemma one_sub_mul_exp_add_mul_exp_lt_exp_sq_div_eight {p t : ℝ} (hp : p ∈ Ioo 0 1) (ht : t ≠ 0) :
    (1 - p) * exp (-(p * t)) + p * exp ((1 - p) * t) < exp (t ^ 2 / 8) := by
  obtain ⟨hp0, hp1⟩ := hp
  -- `D` is the moment generating function of the Bernoulli law of parameter `p`
  set D : ℝ → ℝ := fun s ↦ 1 - p + p * exp s with hD_def
  have hD (s : ℝ) : 0 < D s := by
    have := exp_pos s
    simp only [hD_def]
    nlinarith
  have hD' (s : ℝ) : HasDerivAt D (p * exp s) s :=
    (((hasDerivAt_exp s).const_mul p).const_add (1 - p)).congr_deriv rfl
  -- `k` is the derivative of `g s = s ^ 2 / 8 + p s - log (D s)`
  set k : ℝ → ℝ := fun s ↦ s / 4 + p - p * exp s / D s with hk_def
  have hk (s : ℝ) : HasDerivAt k (1 / 4 - (1 - p) * (p * exp s) / D s ^ 2) s := by
    refine ((((hasDerivAt_id s).div_const 4).add_const p).sub
      (((hasDerivAt_exp s).const_mul p).div (hD' s) (hD s).ne')).congr_deriv ?_
    simp only [hD_def]
    ring
  set g : ℝ → ℝ := fun s ↦ s ^ 2 / 8 + p * s - log (D s) with hg_def
  have hg (s : ℝ) : HasDerivAt g (k s) s := by
    refine ((((hasDerivAt_pow 2 s).div_const 8).add ((hasDerivAt_id s).const_mul p)).sub
      ((hD' s).log (hD s).ne')).congr_deriv ?_
    simp only [hk_def]
    norm_num
    ring
  -- `k' > 0` except where `p e^s = 1 - p`
  have hk_pos (s : ℝ) (hs : p * exp s ≠ 1 - p) :
      0 < 1 / 4 - (1 - p) * (p * exp s) / D s ^ 2 := by
    rw [sub_pos, div_lt_iff₀ (pow_pos (hD s) 2)]
    have := sq_pos_of_ne_zero (sub_ne_zero.2 hs)
    simp only [hD_def]
    nlinarith
  set s₀ := log ((1 - p) / p)
  have hs₀ : p * exp s₀ = 1 - p := by
    rw [exp_log (div_pos (by linarith) hp0)]
    field_simp
  have hk_cont : Continuous k := continuous_iff_continuousAt.2 fun s ↦ (hk s).continuousAt
  have hk_mono : StrictMono k := by
    have h₁ : StrictMonoOn k (Iic s₀) :=
      strictMonoOn_of_deriv_pos (convex_Iic s₀) hk_cont.continuousOn fun s hs ↦ by
        rw [interior_Iic] at hs
        rw [(hk s).deriv]
        refine hk_pos s (ne_of_lt ?_)
        rw [← hs₀]
        exact mul_lt_mul_of_pos_left (exp_lt_exp.2 hs) hp0
    have h₂ : StrictMonoOn k (Ici s₀) :=
      strictMonoOn_of_deriv_pos (convex_Ici s₀) hk_cont.continuousOn fun s hs ↦ by
        rw [interior_Ici] at hs
        rw [(hk s).deriv]
        refine hk_pos s (ne_of_gt ?_)
        rw [← hs₀]
        exact mul_lt_mul_of_pos_left (exp_lt_exp.2 hs) hp0
    have h := h₁.union h₂ isGreatest_Iic isLeast_Ici
    rwa [Iic_union_Ici, strictMonoOn_univ] at h
  have hk0 : k 0 = 0 := by simp [hk_def, hD_def]
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun s ↦ (hg s).continuousAt
  have hg0 : g 0 = 0 := by simp [hg_def, hD_def]
  have hgt : 0 < g t := by
    rw [← hg0]
    rcases ht.lt_or_gt with ht | ht
    · have h : StrictAntiOn g (Iic 0) :=
        strictAntiOn_of_deriv_neg (convex_Iic 0) hg_cont.continuousOn fun s hs ↦ by
          rw [interior_Iic] at hs
          rw [(hg s).deriv, ← hk0]
          exact hk_mono hs
      exact h ht.le (mem_Iic.2 le_rfl) ht
    · have h : StrictMonoOn g (Ici 0) :=
        strictMonoOn_of_deriv_pos (convex_Ici 0) hg_cont.continuousOn fun s hs ↦ by
          rw [interior_Ici] at hs
          rw [(hg s).deriv, ← hk0]
          exact hk_mono hs
      exact h (mem_Ici.2 le_rfl) ht.le ht
  have hDt : D t < exp (t ^ 2 / 8 + p * t) := by
    rw [← log_lt_iff_lt_exp (hD t)]
    simp only [hg_def] at hgt
    linarith
  calc (1 - p) * exp (-(p * t)) + p * exp ((1 - p) * t) = D t * exp (-(p * t)) := by
        rw [show (1 - p) * t = t + -(p * t) by ring, exp_add]
        simp only [hD_def]
        ring
    _ < exp (t ^ 2 / 8 + p * t) * exp (-(p * t)) := mul_lt_mul_of_pos_right hDt (exp_pos _)
    _ = exp (t ^ 2 / 8) := by
        rw [← exp_add]
        ring_nf

/-- **Hoeffding's lemma for a Bernoulli law**: for `p ∈ [0, 1]`, the moment generating function of
the centred Bernoulli law of parameter `p` is at most `exp (t ^ 2 / 8)`. -/
lemma one_sub_mul_exp_add_mul_exp_le_exp_sq_div_eight {p : ℝ} (hp : p ∈ Icc 0 1) (t : ℝ) :
    (1 - p) * exp (-(p * t)) + p * exp ((1 - p) * t) ≤ exp (t ^ 2 / 8) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases hp.1.eq_or_lt with rfl | hp0
  · simpa using one_le_exp (by positivity)
  rcases hp.2.eq_or_lt with rfl | hp1
  · simpa using one_le_exp (by positivity)
  exact (one_sub_mul_exp_add_mul_exp_lt_exp_sq_div_eight ⟨hp0, hp1⟩ ht).le

end Real
