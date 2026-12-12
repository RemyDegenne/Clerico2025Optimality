/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Appendix A.2: the e-variables for two i.i.d. observations on three points

Take `X = {0, 1/2, 1}`, indexed by `Fin 3` through `![0, 1/2, 1]`, `μ = 1/2` and `T = 2`. A
function `E` of two observations is an e-variable for the null `Ĥ_{1/2}^2` of two i.i.d.
observations of mean `1/2` exactly when `ξ₀ ≤ 1`, `ξ₂ ≤ 1` and `ξ₁ ≤ 1 + √((1 - ξ₀)(1 - ξ₂))`,
where `ξ₀ = E (1/2, 1/2)`, `ξ₁` is the average of `E` at the four pairs with exactly one
coordinate `1/2`, and `ξ₂` the average at the four pairs in `{0, 1}²` [Cle25, Appendix A.2]. The
paper's intermediate computation has two typos; see `notes/paper-errata.md`, E3.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

/-! ### The quadratic in `q` -/

/-- **The real form of [Cle25, Appendix A.2].** For `a, c ≤ 1`, the quadratic
`q² a + 2 q (1 - q) b + (1 - q)² c` stays at most `1` on `[0, 1]` exactly when
`b ≤ 1 + √((1 - a)(1 - c))`. When `b > 1`, its maximum is at `q = (b - c) / (2 b - a - c)`. -/
private lemma forall_quadratic_le_one_iff {a b c : ℝ} (ha1 : a ≤ 1) (hc1 : c ≤ 1) :
    (∀ q ∈ Icc (0 : ℝ) 1, q ^ 2 * a + 2 * q * (1 - q) * b + (1 - q) ^ 2 * c ≤ 1) ↔
      b ≤ 1 + √((1 - a) * (1 - c)) := by
  constructor
  · intro h
    by_contra! hlt
    have hb1 : 1 < b := lt_of_le_of_lt (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hlt
    set D := 2 * b - a - c with hDdef
    have hD : 0 < D := by linarith
    set q := (b - c) / D with hqdef
    have hqD : q * D = b - c := div_mul_cancel₀ _ hD.ne'
    have hq := h q ⟨div_nonneg (by linarith) hD.le, (div_le_one hD).2 (by linarith)⟩
    -- the value at `q` is `c + q (b - c)`
    have hf : q ^ 2 * a + 2 * q * (1 - q) * b + (1 - q) ^ 2 * c =
        c + 2 * q * (b - c) - q * (q * D) := by
      rw [hDdef]
      ring
    rw [hf, hqD] at hq
    have h2 : (b - c) ^ 2 ≤ (1 - c) * D :=
      calc (b - c) ^ 2 = q * (b - c) * D := by rw [mul_right_comm, hqD]; ring
        _ ≤ (1 - c) * D := mul_le_mul_of_nonneg_right (by linarith) hD.le
    have h3 : (b - 1) ^ 2 ≤ (1 - a) * (1 - c) := by
      have : (b - 1) ^ 2 - (1 - a) * (1 - c) = (b - c) ^ 2 - (1 - c) * D := by
        rw [hDdef]
        ring
      linarith
    have h4 : b - 1 ≤ √((1 - a) * (1 - c)) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ b - 1)]
      exact Real.sqrt_le_sqrt h3
    linarith
  · intro h q ⟨hq0, hq1⟩
    have hs := Real.sq_sqrt (sub_nonneg.2 ha1)
    have ht := Real.sq_sqrt (sub_nonneg.2 hc1)
    rw [Real.sqrt_mul (sub_nonneg.2 ha1)] at h
    have hqq : 0 ≤ q * (1 - q) := mul_nonneg hq0 (sub_nonneg.2 hq1)
    have e1 : q ^ 2 * √(1 - a) ^ 2 = q ^ 2 * (1 - a) := by rw [hs]
    have e2 : (1 - q) ^ 2 * √(1 - c) ^ 2 = (1 - q) ^ 2 * (1 - c) := by rw [ht]
    nlinarith [mul_le_mul_of_nonneg_left h hqq, sq_nonneg (q * √(1 - a) - (1 - q) * √(1 - c))]

/-- The quadratic of [Cle25, Appendix A.2] in `ℝ≥0∞`, with `A = ξ₀`, `S₁ = 4 ξ₁` and `S₂ = 4 ξ₂`:
it stays at most `1` on `[0, 1]` exactly when `ξ₀ ≤ 1`, `ξ₂ ≤ 1` and
`ξ₁ ≤ 1 + √((1 - ξ₀)(1 - ξ₂))`. -/
private lemma forall_le_one_iff (A S₁ S₂ : ℝ≥0∞) :
    (∀ q ∈ Icc (0 : ℝ) 1, ENNReal.ofReal q ^ 2 * A +
        ENNReal.ofReal q * ENNReal.ofReal ((1 - q) / 2) * S₁ +
        ENNReal.ofReal ((1 - q) / 2) ^ 2 * S₂ ≤ 1) ↔
      A ≤ 1 ∧ S₂ / 4 ≤ 1 ∧
        S₁ / 4 ≤ 1 + ENNReal.ofReal (√((1 - A.toReal) * (1 - (S₂ / 4).toReal))) := by
  have h12 : ENNReal.ofReal ((1 - 2⁻¹) / 2) ≠ 0 := by norm_num
  -- an infinite value makes both sides false
  by_cases hA : A = ∞
  · subst hA
    refine iff_of_false (fun h ↦ ?_) (by simp)
    simpa using h 1 (by simp)
  by_cases hS₂ : S₂ = ∞
  · subst hS₂
    refine iff_of_false (fun h ↦ ?_) (by simp [ENNReal.top_div_of_ne_top])
    simpa using h 0 (by simp)
  by_cases hS₁ : S₁ = ∞
  · subst hS₁
    refine iff_of_false (fun h ↦ ?_) (by simp [ENNReal.top_div_of_ne_top])
    have := h 2⁻¹ (by norm_num)
    simp [ENNReal.mul_top, h12] at this
  -- the finite case
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ A = ENNReal.ofReal a :=
    ⟨A.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hA).symm⟩
  obtain ⟨s₁, hs₁, rfl⟩ : ∃ s, 0 ≤ s ∧ S₁ = ENNReal.ofReal s :=
    ⟨S₁.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hS₁).symm⟩
  obtain ⟨s₂, hs₂, rfl⟩ : ∃ s, 0 ≤ s ∧ S₂ = ENNReal.ofReal s :=
    ⟨S₂.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hS₂).symm⟩
  have hdiv (s : ℝ) : ENNReal.ofReal s / 4 = ENNReal.ofReal (s / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hG (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
      ENNReal.ofReal q ^ 2 * ENNReal.ofReal a +
        ENNReal.ofReal q * ENNReal.ofReal ((1 - q) / 2) * ENNReal.ofReal s₁ +
        ENNReal.ofReal ((1 - q) / 2) ^ 2 * ENNReal.ofReal s₂ =
      ENNReal.ofReal (q ^ 2 * a + 2 * q * (1 - q) * (s₁ / 4) + (1 - q) ^ 2 * (s₂ / 4)) := by
    obtain ⟨hq0, hq1⟩ := hq
    have h1q : 0 ≤ (1 - q) / 2 := by linarith
    rw [← ENNReal.ofReal_pow hq0, ← ENNReal.ofReal_pow h1q, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hR : ENNReal.ofReal (s₁ / 4) ≤ 1 + ENNReal.ofReal (√((1 - a) * (1 - s₂ / 4))) ↔
      s₁ / 4 ≤ 1 + √((1 - a) * (1 - s₂ / 4)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rw [hdiv, hdiv, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal (by positivity),
    ENNReal.ofReal_le_one, ENNReal.ofReal_le_one, hR,
    forall₂_congr fun q hq ↦ by rw [hG q hq, ENNReal.ofReal_le_one]]
  constructor
  · intro h
    have ha1 : a ≤ 1 := by simpa using h 1 (by simp)
    have hc1 : s₂ / 4 ≤ 1 := by simpa using h 0 (by simp)
    exact ⟨ha1, hc1, (forall_quadratic_le_one_iff ha1 hc1).1 h⟩
  · rintro ⟨ha1, hc1, hb⟩
    exact (forall_quadratic_le_one_iff ha1 hc1).2 hb

/-! ### The laws of mean `1/2` on `{0, 1/2, 1}` -/

/-- A law of mean `1/2` on `{0, 1/2, 1}` gives the same mass `(1 - q) / 2` to `0` and `1`, with
`q ∈ [0, 1]` its mass at `1/2`. -/
private lemma measure_eq_of_mem_meanNull {Q : Measure (Fin 3)}
    (hQ : Q ∈ meanNull ![(0 : ℝ), 1 / 2, 1] {1 / 2}) :
    Q.real {1} ∈ Icc (0 : ℝ) 1 ∧ Q {1} = ENNReal.ofReal (Q.real {1}) ∧
      Q {0} = ENNReal.ofReal ((1 - Q.real {1}) / 2) ∧
      Q {2} = ENNReal.ofReal ((1 - Q.real {1}) / 2) := by
  obtain ⟨hQ, -, hmean⟩ := hQ
  rw [mem_singleton_iff, integral_fintype (.of_finite), Fin.sum_univ_three] at hmean
  have hsum := sum_measureReal_singleton (μ := Q) Finset.univ
  rw [Fin.sum_univ_three, Finset.coe_univ, probReal_univ] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, smul_eq_mul, mul_zero, zero_add, mul_one] at hmean
  have h0 : Q.real {0} = (1 - Q.real {1}) / 2 := by linarith
  have h2 : Q.real {2} = (1 - Q.real {1}) / 2 := by linarith
  have hnn : 0 ≤ Q.real {0} := measureReal_nonneg
  refine ⟨⟨measureReal_nonneg, by linarith⟩, (ofReal_measureReal).symm, ?_, ?_⟩
  · rw [← h0, ofReal_measureReal]
  · rw [← h2, ofReal_measureReal]

/-- For every `q ∈ [0, 1]`, a law of mean `1/2` on `{0, 1/2, 1}` gives the mass `q` to `1/2`. -/
private lemma exists_mem_meanNull_measureReal_eq {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    ∃ Q ∈ meanNull ![(0 : ℝ), 1 / 2, 1] {1 / 2}, Q.real {1} = q := by
  obtain ⟨hq0, hq1⟩ := hq
  have h1q : 0 ≤ (1 - q) / 2 := by linarith
  let Q : Measure (Fin 3) := ENNReal.ofReal ((1 - q) / 2) • Measure.dirac 0 +
    ENNReal.ofReal q • Measure.dirac 1 + ENNReal.ofReal ((1 - q) / 2) • Measure.dirac 2
  have hQ0 : Q.real {0} = (1 - q) / 2 := by
    simp [Q, measureReal_def, ENNReal.toReal_ofReal h1q]
  have hQ1 : Q.real {1} = q := by simp [Q, measureReal_def, ENNReal.toReal_ofReal hq0]
  have hQ2 : Q.real {2} = (1 - q) / 2 := by
    simp [Q, measureReal_def, ENNReal.toReal_ofReal h1q]
  have hQuniv : Q univ = 1 := by
    simp only [Q, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h1q hq0, ← ENNReal.ofReal_add (by positivity) h1q,
      show (1 - q) / 2 + q + (1 - q) / 2 = 1 by ring, ENNReal.ofReal_one]
  have : IsFiniteMeasure Q := ⟨by simp [hQuniv]⟩
  refine ⟨Q, ⟨⟨hQuniv⟩, .of_finite, ?_⟩, hQ1⟩
  rw [mem_singleton_iff, integral_fintype (.of_finite), Fin.sum_univ_three, hQ0, hQ1, hQ2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, smul_eq_mul]
  ring

/-- Under two i.i.d. observations of a law of mean `1/2` on `{0, 1/2, 1}` with mass `q` at `1/2`,
the mean of `E` is `q² ξ₀ + 2 q (1 - q) ξ₁ + (1 - q)² ξ₂`, written with `A = ξ₀`, `S₁ = 4 ξ₁`
and `S₂ = 4 ξ₂`. -/
private lemma lintegral_prod_eq {Q : Measure (Fin 3)}
    (hQ : Q ∈ meanNull ![(0 : ℝ), 1 / 2, 1] {1 / 2}) (E : Fin 3 × Fin 3 → ℝ≥0∞) :
    ∫⁻ p, E p ∂Q.prod Q = ENNReal.ofReal (Q.real {1}) ^ 2 * E (1, 1) +
      ENNReal.ofReal (Q.real {1}) * ENNReal.ofReal ((1 - Q.real {1}) / 2) *
        (E (2, 1) + E (1, 2) + E (1, 0) + E (0, 1)) +
      ENNReal.ofReal ((1 - Q.real {1}) / 2) ^ 2 * (E (2, 2) + E (2, 0) + E (0, 2) + E (0, 0)) := by
  have := hQ.1
  obtain ⟨-, h1, h0, h2⟩ := measure_eq_of_mem_meanNull hQ
  rw [lintegral_fintype, Fintype.sum_prod_type]
  simp only [← Set.singleton_prod_singleton, Measure.prod_prod, Fin.sum_univ_three, h0, h1, h2]
  ring

/-- **The e-variables for two i.i.d. observations of mean `1/2` on `{0, 1/2, 1}`**
[Cle25, Appendix A.2]. -/
theorem appendix_b_isEVar_iff (E : Fin 3 × Fin 3 → ℝ≥0∞) :
    IsEVar E ((fun Q : Measure (Fin 3) ↦ Q.prod Q) '' meanNull ![(0 : ℝ), 1 / 2, 1] {1 / 2}) ↔
      E (1, 1) ≤ 1 ∧ (E (2, 2) + E (2, 0) + E (0, 2) + E (0, 0)) / 4 ≤ 1 ∧
        (E (2, 1) + E (1, 2) + E (1, 0) + E (0, 1)) / 4 ≤
          1 + ENNReal.ofReal (√((1 - (E (1, 1)).toReal) *
            (1 - ((E (2, 2) + E (2, 0) + E (0, 2) + E (0, 0)) / 4).toReal))) := by
  rw [← forall_le_one_iff]
  constructor
  · intro hE q hq
    obtain ⟨Q, hQ, rfl⟩ := exists_mem_meanNull_measureReal_eq hq
    rw [← lintegral_prod_eq hQ E]
    exact hE.lintegral_le_one ⟨Q, hQ, rfl⟩
  · intro h
    refine ⟨measurable_of_countable E, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    rw [lintegral_prod_eq hQ E]
    exact h _ (measure_eq_of_mem_meanNull hQ).1

end Clerico2025Optimality
