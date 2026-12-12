/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Defs
public import LMLExplore.EValues.TestSupermartingale.SequentialNull

/-!
# Coin bets and coin-betting wealths

Fix a set `X ⊆ [0, 1]` and a candidate mean `μ ∈ (0, 1)`. This file collects the facts about the
coin-betting objects of `Clerico2025Optimality/Cle2025/Defs.lean` that several results of [Cle25]
use, and the laws of mean `μ` on `X` that they evaluate them under.

* A coin bet `1 + λ (x - μ)` with `λ ∈ I_μ` is nonnegative on `[0, 1]`, and has mean exactly `1`
  under every law of mean `μ`: it is an exact e-variable for `H_μ` [Cle25, §2.2].
* The wealth of a coin-betting strategy is a test martingale for the null of a constant conditional
  mean `μ`, LMLExplore's `sequentialNull` of the one-step null `meanNull (↑) {μ}`. So its mean is
  `1` at every time under every law of independent observations of mean `μ`.
* Two points `x < y` of `X` with `x ≤ μ ≤ y` carry a law of mean `μ`, and, when `0` and `1` are in
  `X`, every finite set of points of `X` is charged by a single law of mean `μ` (the footnote of
  [Cle25, §6.2]).

## Main statements

* `Clerico2025Optimality.isExactEVar_coinBet`: coin bets are exact e-variables for `H_μ`.
* `Clerico2025Optimality.isTestMartingale_coinBettingWealth`: coin-betting wealths are test
  martingales for the null of a constant conditional mean.
* `Clerico2025Optimality.lintegral_coinBettingWealth_of_mem_indepNull`: their mean under
  independent observations of mean `μ` is `1`.
* `Clerico2025Optimality.exists_mem_meanNull_forall_measure_singleton_ne_zero`: a law of mean `μ`
  charging finitely many given points.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

variable {X : Set ℝ} {μ l : ℝ}

/-! ### Coin bets -/

/-- A coin bet `1 + λ (x - μ)` with `λ ∈ I_μ` is nonnegative at every `x ∈ [0, 1]`. -/
lemma one_add_mul_sub_nonneg (hμ : μ ∈ Ioo 0 1) (hl : l ∈ betInterval μ) {x : ℝ}
    (hx : x ∈ Icc 0 1) : 0 ≤ 1 + l * (x - μ) := by
  obtain ⟨hμ0, hμ1⟩ := hμ
  obtain ⟨hl0, hl1⟩ := hl
  obtain ⟨hx0, hx1⟩ := hx
  rcases le_total 0 l with h | h
  · have h' : l * μ ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hl1 hμ0.le
      rwa [inv_mul_cancel₀ hμ0.ne'] at this
    nlinarith [mul_nonneg h hx0]
  · have h' : -l * (1 - μ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (neg_le.1 hl0) (sub_pos.2 hμ1).le
      rwa [inv_mul_cancel₀ (sub_pos.2 hμ1).ne'] at this
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 hx1)]

lemma measurable_coinBet (μ l : ℝ) : Measurable (coinBet (X := X) μ l) :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.add (measurable_const.mul (measurable_subtypeVal.sub measurable_const)))

/-- **Coin bets are exact e-variables** [Cle25, §2.2]: for `X ⊆ [0, 1]` and `λ ∈ I_μ`, the coin bet
`1 + λ (x - μ)` has mean `1` under every law of mean `μ` on `X`. -/
lemma isExactEVar_coinBet (hX01 : X ⊆ Icc 0 1) (hμ : μ ∈ Ioo 0 1) (hl : l ∈ betInterval μ) :
    IsExactEVar (coinBet (X := X) μ l) (meanNull (fun x : X ↦ (x : ℝ)) {μ}) := by
  refine .of_lintegral_eq_one (measurable_coinBet μ l) fun Q ⟨hQ, hint, hmean⟩ ↦ ?_
  rw [mem_singleton_iff] at hmean
  have h1 : Integrable (fun x : X ↦ (x : ℝ) - μ) Q := hint.sub (integrable_const μ)
  have h2 : Integrable (fun x : X ↦ l * ((x : ℝ) - μ)) Q := h1.const_mul l
  have h3 : Integrable (fun x : X ↦ 1 + l * ((x : ℝ) - μ)) Q := (integrable_const 1).add h2
  simp only [coinBet]
  rw [← ofReal_integral_eq_lintegral_ofReal h3
    (ae_of_all _ fun x ↦ one_add_mul_sub_nonneg hμ hl (hX01 x.property)),
    integral_add (integrable_const 1) h2, integral_const_mul,
    integral_sub hint (integrable_const μ), hmean]
  simp

/-! ### Coin-betting wealths -/

/-- **Coin-betting wealths are test martingales** for the null of a constant conditional mean
`μ`: the sequential null of the one-step null `meanNull (↑) {μ}`, for the coordinates and the
filtration `Filtration.piLT` of the strict past. -/
lemma isTestMartingale_coinBettingWealth (hX01 : X ⊆ Icc 0 1) (hμ : μ ∈ Ioo 0 1)
    {l : ℕ → (ℕ → X) → ℝ} (hl : IsCoinBettingStrategy μ l) :
    IsTestMartingale (coinBettingWealth μ l) Filtration.piLT
      (sequentialNull (fun _ _ ↦ meanNull (fun x : X ↦ (x : ℝ)) {μ}) (fun k ω ↦ ω k)
        Filtration.piLT) := by
  refine isTestMartingale_prod_sequentialNull (r := fun k ω ↦ coinBet μ (l k ω))
    (fun k ↦ Filtration.measurable_piLT_apply k.lt_succ_self) (fun k ↦ ?_)
    fun k ω ↦ isExactEVar_coinBet hX01 hμ (hl.2 k ω)
  have h1 : Measurable[(Filtration.piLT k).prod inferInstance]
      fun p : (ℕ → X) × X ↦ l k p.1 :=
    (hl.1 k).comp (@measurable_fst _ _ (Filtration.piLT k) _)
  have h2 : Measurable[(Filtration.piLT k).prod inferInstance]
      fun p : (ℕ → X) × X ↦ (p.2 : ℝ) :=
    measurable_subtypeVal.comp (@measurable_snd _ _ (Filtration.piLT k) _)
  exact ENNReal.measurable_ofReal.comp (measurable_const.add (h1.mul (h2.sub measurable_const)))

/-- Under a law of independent observations of mean `μ` on `X ⊆ [0, 1]`, the wealth of a
coin-betting strategy has mean `1` at every time. -/
lemma lintegral_coinBettingWealth_of_mem_indepNull (hX01 : X ⊆ Icc 0 1) (hμ : μ ∈ Ioo 0 1)
    {l : ℕ → (ℕ → X) → ℝ} (hl : IsCoinBettingStrategy μ l) {P : Measure (ℕ → X)}
    (hP : P ∈ indepNull (meanNull (fun x : X ↦ (x : ℝ)) {μ})) (n : ℕ) :
    ∫⁻ ω, coinBettingWealth μ l n ω ∂P = 1 := by
  have hP' := indepNull_subset_sequentialNull
    (fun Q (hQ : Q ∈ meanNull (fun x : X ↦ (x : ℝ)) {μ}) ↦ hQ.1) hP
  have := isProbabilityMeasure_of_mem_sequentialNull hP'
  rw [(isTestMartingale_coinBettingWealth hX01 hμ hl).lintegral_eq hP' 0 n]
  simp [coinBettingWealth]

/-! ### Laws of mean `μ` -/

/-- **Two-point laws.** Two points `x < y` of `X` with `x ≤ μ ≤ y` carry a law of mean `μ`, which
gives the mass `(y - μ) / (y - x)` to `x` and `(μ - x) / (y - x)` to `y`. -/
lemma exists_mem_meanNull_le_measure_singleton {x y : X} (hxy : (x : ℝ) < y) (hxμ : (x : ℝ) ≤ μ)
    (hμy : μ ≤ y) :
    ∃ Q ∈ meanNull (fun x : X ↦ (x : ℝ)) {μ}, ENNReal.ofReal ((y - μ) / (y - x)) ≤ Q {x} ∧
      ENNReal.ofReal ((μ - x) / (y - x)) ≤ Q {y} := by
  have hyx : 0 < (y : ℝ) - x := sub_pos.2 hxy
  set a := ((y : ℝ) - μ) / (y - x) with ha_def
  set b := (μ - (x : ℝ)) / (y - x) with hb_def
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 hμy) hyx.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.2 hxμ) hyx.le
  have hab : a + b = 1 := by
    rw [ha_def, hb_def, ← add_div, div_eq_one_iff_eq hyx.ne']
    ring
  refine ⟨ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y,
    ⟨⟨?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · simp [← ENNReal.ofReal_add ha hb, hab]
  · exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  · rw [mem_singleton_iff, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, ha_def, hb_def, smul_eq_mul,
      smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hyx.ne']
    ring
  · exact le_add_right (by simp)
  · exact le_add_left (by simp)

/-- **Mixtures.** The average of two laws of mean `μ` is a law of mean `μ`. -/
lemma smul_add_smul_mem_meanNull {Q₁ Q₂ : Measure X}
    (h₁ : Q₁ ∈ meanNull (fun x : X ↦ (x : ℝ)) {μ}) (h₂ : Q₂ ∈ meanNull (fun x : X ↦ (x : ℝ)) {μ}) :
    (2⁻¹ : ℝ≥0∞) • Q₁ + (2⁻¹ : ℝ≥0∞) • Q₂ ∈ meanNull (fun x : X ↦ (x : ℝ)) {μ} := by
  obtain ⟨hQ₁, hint₁, hmean₁⟩ := h₁
  obtain ⟨hQ₂, hint₂, hmean₂⟩ := h₂
  rw [mem_singleton_iff] at hmean₁ hmean₂
  have hi₁ := hint₁.smul_measure (c := (2⁻¹ : ℝ≥0∞)) (by simp)
  have hi₂ := hint₂.smul_measure (c := (2⁻¹ : ℝ≥0∞)) (by simp)
  refine ⟨⟨?_⟩, hi₁.add_measure hi₂, ?_⟩
  · simp [ENNReal.inv_two_add_inv_two]
  · rw [mem_singleton_iff, integral_add_measure hi₁ hi₂, integral_smul_measure,
      integral_smul_measure, hmean₁, hmean₂]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    ring

/-- **Every point is charged** by a law of mean `μ` [Cle25, proof of Lemma 3]: on `X ⊆ [0, 1]`
containing `0` and `1`, a two-point law with the other point `0` or `1`. -/
lemma exists_mem_meanNull_measure_singleton_ne_zero (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X)
    (h1 : 1 ∈ X) (hμ : μ ∈ Ioo 0 1) (x : X) :
    ∃ Q ∈ meanNull (fun x : X ↦ (x : ℝ)) {μ}, Q {x} ≠ 0 := by
  obtain ⟨hμ0, hμ1⟩ := hμ
  have hx := hX01 x.property
  rcases le_or_gt (x : ℝ) μ with hxμ | hxμ
  · obtain ⟨Q, hQ, hQx, -⟩ := exists_mem_meanNull_le_measure_singleton (μ := μ) (x := x)
      (y := ⟨1, h1⟩) (by simp only; linarith) hxμ hμ1.le
    refine ⟨Q, hQ, (lt_of_lt_of_le ?_ hQx).ne'⟩
    exact ENNReal.ofReal_pos.2 (div_pos (by simp only; linarith) (by simp only; linarith))
  · obtain ⟨Q, hQ, -, hQx⟩ := exists_mem_meanNull_le_measure_singleton (μ := μ) (x := ⟨0, h0⟩)
      (y := x) (by simp only; linarith) hμ0.le hxμ.le
    refine ⟨Q, hQ, (lt_of_lt_of_le ?_ hQx).ne'⟩
    exact ENNReal.ofReal_pos.2 (div_pos (by simp only; linarith) (by simp only; linarith))

/-- **Finitely many points are charged by one law** of mean `μ` (the footnote of [Cle25, §6.2]):
on `X ⊆ [0, 1]` containing `0` and `1`, an average of the laws of
`exists_mem_meanNull_measure_singleton_ne_zero`. -/
lemma exists_mem_meanNull_forall_measure_singleton_ne_zero (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X)
    (h1 : 1 ∈ X) (hμ : μ ∈ Ioo 0 1) (F : Finset X) :
    ∃ Q ∈ meanNull (fun x : X ↦ (x : ℝ)) {μ}, ∀ x ∈ F, Q {x} ≠ 0 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨Q, hQ, -⟩ := exists_mem_meanNull_measure_singleton_ne_zero hX01 h0 h1 hμ ⟨0, h0⟩
    exact ⟨Q, hQ, by simp⟩
  | insert x F _ ih =>
    obtain ⟨Q₁, hQ₁, hQ₁F⟩ := ih
    obtain ⟨Q₂, hQ₂, hQ₂x⟩ := exists_mem_meanNull_measure_singleton_ne_zero hX01 h0 h1 hμ x
    refine ⟨_, smul_add_smul_mem_meanNull hQ₁ hQ₂, fun y hy ↦ ?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul, ne_eq, add_eq_zero,
      mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, not_and]
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact fun _ ↦ hQ₂x
    · exact fun h ↦ absurd h (hQ₁F y hy)

end Clerico2025Optimality
