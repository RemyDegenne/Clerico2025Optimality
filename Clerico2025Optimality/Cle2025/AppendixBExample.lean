/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.AppendixBIsEVarIff

/-!
# Appendix A.2: an i.i.d. e-variable that is not a conditional one

On `X = {0, 1/2, 1}`, indexed by `Fin 3` through `![0, 1/2, 1]`, the function equal to `4` at the
pair `(1, 1/2)` and to `0` elsewhere is an e-variable for the null `Ĥ_{1/2}^2` of two i.i.d.
observations of mean `1/2`, and not an e-variable for the null `H_{1/2}^2` of a constant
conditional mean `1/2` over two rounds [Cle25, §6.2]. The latter null is written on the finite
space: the first observation has mean `1/2`, and so has the second one given each value of the
first.

The paper calls this function maximal. It is not: adding `4` at the pair `(1/2, 1)` gives a larger
e-variable for `Ĥ_{1/2}^2`. By the characterization of Appendix A.2, the function equal to `8` at
`(1, 1/2)` and to `0` elsewhere is maximal, and it is not an e-variable for `H_{1/2}^2` either: the
statement below is the corrected example, see `notes/paper-errata.md`, E4.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

/-- **An i.i.d. e-variable that is not a conditional e-variable** [Cle25, §6.2], corrected: the
function `4 · 𝟙{(1, 1/2)}` of the paper is an e-variable for the i.i.d. null, not for the
conditional null, and not maximal; the function `8 · 𝟙{(1, 1/2)}` is a maximal e-variable for the
i.i.d. null and not an e-variable for the conditional null. -/
theorem appendix_b_example :
    let Hiid : Set (Measure (Fin 3 × Fin 3)) :=
      (fun Q : Measure (Fin 3) ↦ Q.prod Q) '' meanNull ![(0 : ℝ), 1 / 2, 1] {1 / 2}
    let Hcond : Set (Measure (Fin 3 × Fin 3)) :=
      {P | IsProbabilityMeasure P ∧
        ∑ i, (P ({i} ×ˢ univ)).toReal * ![(0 : ℝ), 1 / 2, 1] i = 1 / 2 ∧
        ∀ i, ∑ j, (P {(i, j)}).toReal * ![(0 : ℝ), 1 / 2, 1] j =
          1 / 2 * (P ({i} ×ˢ univ)).toReal}
    let E (c : ℝ≥0∞) : Fin 3 × Fin 3 → ℝ≥0∞ := fun p ↦ if p = (2, 1) then c else 0
    (IsEVar (E 4) Hiid ∧ ¬ IsAdmissible ⊤ {E | IsEVar E Hiid} (E 4) ∧ ¬ IsEVar (E 4) Hcond) ∧
      IsAdmissible ⊤ {E | IsEVar E Hiid} (E 8) ∧ ¬ IsEVar (E 8) Hcond := by
  intro Hiid Hcond E
  -- the law with first observation uniform on `{0, 1}` and second observation `1/2`
  let P : Measure (Fin 3 × Fin 3) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, 1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (2, 1)
  have hP : P ∈ Hcond := by
    refine ⟨⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩, ?_, fun i ↦ ?_⟩
    · simp [P, Fin.sum_univ_three]
    · fin_cases i <;> simp [P, Fin.sum_univ_three]
  have hnot (c : ℝ≥0∞) (hc : 2 < c) : ¬ IsEVar (E c) Hcond := fun h ↦ by
    have h1 := h.lintegral_le_one hP
    simp only [Fin.isValue, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      Prod.mk.injEq, Fin.reduceEq, and_true, ↓reduceIte, smul_eq_mul, mul_zero, zero_add, P,
      E] at h1
    rw [ENNReal.inv_mul_le_iff (by norm_num) (by norm_num), mul_one] at h1
    exact absurd h1 (not_le.2 hc)
  have h44 : (4 : ℝ≥0∞) / 4 = 1 := ENNReal.div_self (by norm_num) (by norm_num)
  have h4 : IsEVar (E 4) Hiid := (appendix_b_isEVar_iff (E 4)).2 (by
    simp only [E]
    simp [h44])
  -- adding `4` at `(1/2, 1)` keeps an e-variable
  let G : Fin 3 × Fin 3 → ℝ≥0∞ := fun p ↦ if p = (2, 1) ∨ p = (1, 2) then 4 else 0
  have hG : IsEVar G Hiid := (appendix_b_isEVar_iff G).2 (by
    simp only [G]
    simp only [Prod.mk.injEq, Fin.isValue, true_and, and_true, true_or, or_true, ↓reduceIte]
    norm_num
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num)
  refine ⟨⟨h4, fun h ↦ ?_, hnot 4 (by norm_num)⟩, ?_, hnot 8 (by norm_num)⟩
  · have := h.eventuallyLE hG (eventually_top.2 fun p ↦ by
      simp only [E, G]
      split_ifs <;> simp_all)
    simpa [E, G] using eventually_top.1 this (1, 2)
  · -- the corrected example is maximal
    have h8 : IsEVar (E 8) Hiid := (appendix_b_isEVar_iff (E 8)).2 (by
      simp only [E]
      norm_num
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
      norm_num)
    refine isAdmissible_top_iff.2 ⟨h8, fun g hg hle ↦ ?_⟩
    obtain ⟨hg11, hg2, hg1⟩ := (appendix_b_isEVar_iff g).1 hg
    have h21 : 8 ≤ g (2, 1) := by simpa [E] using hle (2, 1)
    set S₁ := g (2, 1) + g (1, 2) + g (1, 0) + g (0, 1) with hS₁
    set S₂ := g (2, 2) + g (2, 0) + g (0, 2) + g (0, 0) with hS₂
    have ha0 : 0 ≤ (g (1, 1)).toReal := ENNReal.toReal_nonneg
    have ha1 : (g (1, 1)).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa)
    have hc0 : 0 ≤ (S₂ / 4).toReal := ENNReal.toReal_nonneg
    have hc1 : (S₂ / 4).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa)
    -- `ξ₁ ≥ 2` forces `ξ₀ = ξ₂ = 0`
    have hS₁8 : 2 ≤ S₁ / 4 := by
      rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
      norm_num
      exact h21.trans (by simp only [hS₁, add_assoc]; exact le_self_add)
    have hsqrt : 1 ≤ √((1 - (g (1, 1)).toReal) * (1 - (S₂ / 4).toReal)) := by
      have h := hS₁8.trans hg1
      rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num] at h
      have h' := ENNReal.le_of_add_le_add_left ENNReal.one_ne_top h
      rwa [ENNReal.one_le_ofReal] at h'
    rw [Real.one_le_sqrt] at hsqrt
    have ha : (g (1, 1)).toReal = 0 := by nlinarith
    have hc : (S₂ / 4).toReal = 0 := by nlinarith
    have hg11' : g (1, 1) = 0 := ((ENNReal.toReal_eq_zero_iff _).1 ha).resolve_right
      (ne_top_of_le_ne_top ENNReal.one_ne_top hg11)
    have hS₂0 : S₂ = 0 := by
      have := ((ENNReal.toReal_eq_zero_iff _).1 hc).resolve_right
        (ne_top_of_le_ne_top ENNReal.one_ne_top hg2)
      simpa [ENNReal.div_eq_zero_iff] using this
    simp only [hS₂, add_eq_zero] at hS₂0
    -- `ξ₁ ≤ 2` forces `g = 8 · 𝟙{(1, 1/2)}`
    have hS₁le : S₁ ≤ 8 := by
      have h := hg1
      rw [ha, hc] at h
      simp only [sub_zero, mul_one, Real.sqrt_one, ENNReal.ofReal_one] at h
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num)] at h
      norm_num at h
      exact h
    have hrest : g (1, 2) + g (1, 0) + g (0, 1) = 0 := by
      have h : 8 + (g (1, 2) + g (1, 0) + g (0, 1)) ≤ 8 + 0 := by
        rw [add_zero]
        refine le_trans ?_ hS₁le
        simp only [hS₁, add_assoc]
        gcongr
      exact le_antisymm (ENNReal.le_of_add_le_add_left (by norm_num) h) (by simp)
    simp only [add_eq_zero] at hrest
    have h21' : g (2, 1) ≤ 8 :=
      le_trans (by simp only [hS₁, add_assoc]; exact le_self_add) hS₁le
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp_all [E]

end Clerico2025Optimality
