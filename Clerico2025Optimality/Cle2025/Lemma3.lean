/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.CoinBettingWealth

/-!
# Lemma 3: the majorant `F_μ`

For `X ⊆ [0, 1]` containing `0` and `1` and `μ ∈ (0, 1)`, every point `x` of `X` carries mass
`1 / F_μ (x)` under some law on `X` of mean `μ`, and `F_μ` majorises every e-variable for the
null `H_μ` of the laws of mean `μ` [Cle25, Lemma 3].

For `x ≥ μ` the law is `(μ / x) δ_x + (1 - μ / x) δ_0`, and for `x < μ` the law of mean `μ` on
`{x, 1}`; both are the two-point laws of `exists_mem_meanNull_le_measure_singleton`, whose masses
are exact since they add up to `1`. An e-variable `E` then has `E x / F_μ (x) ≤ ∫⁻ E ≤ 1`.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

variable {X : Set ℝ} {μ : ℝ}

/-- A probability measure that gives at least `a` to `x` and at least `b` to another point `y`, with
`a + b = 1`, gives exactly `a` to `x`. -/
private lemma measure_singleton_eq_of_le {Q : Measure X} [IsProbabilityMeasure Q] {x y : X}
    (hxy : x ≠ y) {a b : ℝ≥0∞} (hb : b ≠ ∞) (hab : a + b = 1) (ha : a ≤ Q {x})
    (hby : b ≤ Q {y}) : Q {x} = a := by
  refine le_antisymm ?_ ha
  have h : Q {x} + Q {y} ≤ 1 := by
    rw [← measure_union (disjoint_singleton.2 hxy) (measurableSet_singleton y)]
    exact prob_le_one
  exact (ENNReal.add_le_add_iff_right hb).1 ((add_le_add_right hby _).trans (h.trans hab.ge))

/-- **The majorant `F_μ`** [Cle25, Lemma 3]: every point `x` has mass `1 / F_μ (x)` under some law
of mean `μ`, and every e-variable for the laws of mean `μ` is at most `F_μ`. -/
theorem lemma_3 (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X) (hμ : μ ∈ Ioo 0 1) :
    (∀ x : X, ∃ P ∈ meanNull (fun y : X ↦ (y : ℝ)) {μ}, P {x} = (meanMajorant μ x)⁻¹) ∧
      ∀ E : X → ℝ≥0∞, IsEVar E (meanNull (fun y : X ↦ (y : ℝ)) {μ}) →
        ∀ x, E x ≤ meanMajorant μ x := by
  obtain ⟨hμ0, hμ1⟩ := hμ
  have hP (x : X) : ∃ P ∈ meanNull (fun y : X ↦ (y : ℝ)) {μ}, P {x} = (meanMajorant μ x)⁻¹ := by
    have hx := hX01 x.property
    rcases le_or_gt μ (x : ℝ) with hxμ | hxμ
    · have hx0 : (0 : ℝ) < x := hμ0.trans_le hxμ
      obtain ⟨Q, hQ, hQ0, hQx⟩ := exists_mem_meanNull_le_measure_singleton (μ := μ)
        (x := ⟨0, h0⟩) (y := x) hx0 hμ0.le hxμ
      have := hQ.1
      refine ⟨Q, hQ, (measure_singleton_eq_of_le (fun h ↦ hx0.ne (congrArg Subtype.val h).symm)
        ENNReal.ofReal_ne_top ?_ hQx hQ0).trans ?_⟩
      · rw [← ENNReal.ofReal_add (div_nonneg (by linarith) (by linarith))
          (div_nonneg (by linarith) (by linarith)), ← add_div]
        simp [div_self hx0.ne']
      · have hmax : max ((x : ℝ) / μ) ((1 - x) / (1 - μ)) = x / μ := by
          refine max_eq_left (((div_le_one (by linarith)).2 (by linarith)).trans ?_)
          rwa [one_le_div hμ0]
        rw [meanMajorant, hmax, ← ENNReal.ofReal_inv_of_pos (div_pos hx0 hμ0), inv_div]
        simp
    · have hx1 : (x : ℝ) < 1 := hxμ.trans hμ1
      obtain ⟨Q, hQ, hQx, hQ1⟩ := exists_mem_meanNull_le_measure_singleton (μ := μ)
        (x := x) (y := ⟨1, h1⟩) hx1 hxμ.le hμ1.le
      have := hQ.1
      refine ⟨Q, hQ, (measure_singleton_eq_of_le (fun h ↦ hx1.ne (congrArg Subtype.val h))
        ENNReal.ofReal_ne_top ?_ hQx hQ1).trans ?_⟩
      · rw [← ENNReal.ofReal_add (div_nonneg (by linarith) (by linarith))
          (div_nonneg (by linarith) (by linarith)), ← add_div]
        simp [div_self (sub_pos.2 hx1).ne']
      · have hmax : max ((x : ℝ) / μ) ((1 - x) / (1 - μ)) = (1 - x) / (1 - μ) := by
          refine max_eq_right ((((div_le_one hμ0).2 hxμ.le)).trans ?_)
          rw [one_le_div (by linarith)]
          linarith
        rw [meanMajorant, hmax,
          ← ENNReal.ofReal_inv_of_pos (div_pos (by linarith) (by linarith)), inv_div]
  refine ⟨hP, fun E hE x ↦ ?_⟩
  obtain ⟨P, hP, hPx⟩ := hP x
  have hF : meanMajorant μ x ≠ 0 := by
    have hle : (1 : ℝ) ≤ max ((x : ℝ) / μ) ((1 - x) / (1 - μ)) := by
      rcases le_or_gt μ (x : ℝ) with hxμ | hxμ
      · exact le_max_of_le_left ((one_le_div hμ0).2 hxμ)
      · exact le_max_of_le_right ((one_le_div (by linarith)).2 (by linarith))
    simp only [meanMajorant, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hEx : E x * P {x} ≤ 1 := by
    refine le_trans ?_ (hE.lintegral_le_one hP)
    refine le_trans ?_ (mul_meas_ge_le_lintegral₀ hE.measurable.aemeasurable (E x))
    refine mul_le_mul_right (measure_mono fun y hy ↦ ?_) _
    rw [mem_singleton_iff.1 hy]
    exact le_refl (E x)
  rw [hPx, ← div_eq_mul_inv, ENNReal.div_le_iff hF (by simp [meanMajorant]), one_mul] at hEx
  exact hEx

end Clerico2025Optimality
