/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.CoinBettingWealth

/-!
# The i.i.d. remark: coin betting is not optimal for the i.i.d. null

For a finite set `X ⊆ [0, 1]` with at least three points, containing `0` and `1`, `μ ∈ (0, 1)` and
a horizon `T ≥ 2`, the `T`-round coin-betting e-class is not the optimal e-class for the null
`Ĥ_μ^T` of i.i.d. observations of mean `μ` [Cle25, §6.2]. The paper leaves `T ≥ 2` implicit: for
`T = 1` the two nulls are the same; see `notes/paper-errata.md`, E2.

The paper argues through the closed convex hull of the i.i.d. null. The proof here is explicit, as
the example of Appendix A.2: the class is not even majorising. Take a third point `c ∈ X ∩ (0, 1)`.
If `c ≥ μ`, the function `4 c / μ² · 𝟙{ω 0 = 1, ω 1 = c}` is an e-variable for the i.i.d. null,
since `Q {1} + c Q {c} ≤ μ` for every law `Q` of mean `μ`; under independent observations with
the law of mean `μ` on `{0, 1}`, then the law of mean `μ` on `{0, c}`, it has mean `4`, while every
coin-betting wealth has mean `1`. If `c < μ`, the same holds with `0` in place of `1` and `1 - x`
in place of `x`.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

variable {X : Set ℝ} {μ : ℝ}

/-- The masses of two points under a finite measure, weighted by a nonnegative integrable function
`φ`, add up to at most the integral of `φ`. -/
private lemma measureReal_mul_add_measureReal_mul_le_integral {Q : Measure X} [IsFiniteMeasure Q]
    {φ : X → ℝ} (hφ : 0 ≤ φ) (hint : Integrable φ Q) {p q : X} (hpq : p ≠ q) :
    Q.real {p} * φ p + Q.real {q} * φ q ≤ ∫ x, φ x ∂Q := by
  have hle : ({p} : Set X).indicator (fun _ ↦ φ p) + ({q} : Set X).indicator (fun _ ↦ φ q) ≤ φ := by
    intro x
    by_cases hxp : x = p
    · subst hxp
      simp [hpq]
    · by_cases hxq : x = q
      · subst hxq
        simp [hxp]
      · simpa [hxp, hxq] using hφ x
  have hi₁ : Integrable (({p} : Set X).indicator fun _ ↦ φ p) Q :=
    (integrable_const _).indicator (measurableSet_singleton p)
  have hi₂ : Integrable (({q} : Set X).indicator fun _ ↦ φ q) Q :=
    (integrable_const _).indicator (measurableSet_singleton q)
  calc Q.real {p} * φ p + Q.real {q} * φ q
      = ∫ x, (({p} : Set X).indicator (fun _ ↦ φ p) +
          ({q} : Set X).indicator fun _ ↦ φ q) x ∂Q := by
        rw [integral_add' hi₁ hi₂, integral_indicator_const _ (measurableSet_singleton p),
          integral_indicator_const _ (measurableSet_singleton q), smul_eq_mul, smul_eq_mul]
    _ ≤ ∫ x, φ x ∂Q := integral_mono (hi₁.add hi₂) hint hle

/-- The i.i.d. bound: if `Q {x} + g Q {y} ≤ m`, then `4 g / m² · Q {x} Q {y} ≤ 1`. -/
private lemma ofReal_mul_measure_mul_le_one {Q : Measure X} [IsFiniteMeasure Q] {x y : X}
    {g m : ℝ} (hg : 0 ≤ g) (hm : 0 < m) (h : Q.real {x} + g * Q.real {y} ≤ m) :
    ENNReal.ofReal (4 * g / m ^ 2) * (Q {x} * Q {y}) ≤ 1 := by
  rw [← ofReal_measureReal (s := {x}), ← ofReal_measureReal (s := {y}),
    ← ENNReal.ofReal_mul measureReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_one, div_mul_eq_mul_div, div_le_one (by positivity)]
  have hu : 0 ≤ Q.real {x} := measureReal_nonneg
  have hv : 0 ≤ Q.real {y} := measureReal_nonneg
  nlinarith [sq_nonneg (Q.real {x} - g * Q.real {y}),
    mul_self_le_mul_self (add_nonneg hu (mul_nonneg hg hv)) h]

/-- The bound fails for two different laws: if `m ≤ Q₀ {x}` and `m / g ≤ Q₁ {y}`, then
`4 g / m² · Q₀ {x} Q₁ {y} ≥ 4`. -/
private lemma one_lt_ofReal_mul_measure_mul {Q₀ Q₁ : Measure X} {x y : X} {g m : ℝ} (hg : 0 < g)
    (hm : 0 < m) (h₀ : ENNReal.ofReal m ≤ Q₀ {x}) (h₁ : ENNReal.ofReal (m / g) ≤ Q₁ {y}) :
    1 < ENNReal.ofReal (4 * g / m ^ 2) * (Q₀ {x} * Q₁ {y}) := by
  calc (1 : ℝ≥0∞)
    _ < ENNReal.ofReal (4 * g / m ^ 2) * (ENNReal.ofReal m * ENNReal.ofReal (m / g)) := by
      rw [← ENNReal.ofReal_mul hm.le, ← ENNReal.ofReal_mul (by positivity),
        show 4 * g / m ^ 2 * (m * (m / g)) = 4 by field_simp]
      norm_num
    _ ≤ _ := by gcongr

/-- **The two-round counterexample.** If `a Q {x} Q {y} ≤ 1` under every law `Q` of mean `μ`, but
`1 < a Q₀ {x} Q₁ {y}` for two laws `Q₀`, `Q₁` of mean `μ`, then `a 𝟙{ω 0 = x, ω 1 = y}` is an
e-variable for the i.i.d. null that no `T`-round coin-betting wealth dominates, for `T ≥ 2`: under
independent observations of laws `Q₀`, `Q₁`, … the wealths have mean `1` and the function has mean
`a Q₀ {x} Q₁ {y}`. -/
private lemma not_isCompleteClass_of_one_lt [Finite X] (hX01 : X ⊆ Icc 0 1) (hμ : μ ∈ Ioo 0 1)
    {T : ℕ} (hT : 2 ≤ T) {x y : X} {a : ℝ≥0∞}
    (hiid : ∀ Q ∈ meanNull (fun x : X ↦ (x : ℝ)) {μ}, a * (Q {x} * Q {y}) ≤ 1)
    {Q₀ Q₁ : Measure X} (hQ₀ : Q₀ ∈ meanNull (fun x : X ↦ (x : ℝ)) {μ})
    (hQ₁ : Q₁ ∈ meanNull (fun x : X ↦ (x : ℝ)) {μ}) (hlt : 1 < a * (Q₀ {x} * Q₁ {y})) :
    ¬ IsCompleteClass ⊤ {E : (ℕ → X) → ℝ≥0∞ | Measurable[Filtration.piLT T] E ∧
      IsEVar E (iidNull (meanNull (fun x : X ↦ (x : ℝ)) {μ}))} (coinBettingClassT X μ T) := by
  intro h
  let t : ℕ → Set X := fun k ↦ if k = 0 then {x} else {y}
  let C : Set (ℕ → X) := {ω | ω 0 = x ∧ ω 1 = y}
  have hCpi : C = Set.pi (Finset.range 2 : Set ℕ) t := by
    ext ω
    simp only [C, t, mem_ofPred_eq, Set.mem_pi, Finset.coe_range, mem_Iio]
    constructor
    · rintro ⟨h0, h1⟩ i hi
      interval_cases i <;> simp [h0, h1]
    · intro h
      exact ⟨by simpa using h 0 (by norm_num), by simpa using h 1 (by norm_num)⟩
  have hCm : MeasurableSet C := by
    rw [hCpi]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun k _ ↦ by
      simp only [t]
      split_ifs <;> exact measurableSet_singleton _
  let f : (ℕ → X) → ℝ≥0∞ := C.indicator fun _ ↦ a
  have hlint (Qs : ℕ → Measure X) [∀ k, IsProbabilityMeasure (Qs k)] :
      ∫⁻ ω, f ω ∂Measure.infinitePi Qs = a * (Qs 0 {x} * Qs 1 {y}) := by
    rw [lintegral_indicator_const hCm, hCpi, Measure.infinitePi_pi (μ := Qs) fun k _ ↦ by
      simp only [t]
      split_ifs <;> exact measurableSet_singleton _]
    simp [t, Finset.prod_range_succ]
  have hfT : Measurable[Filtration.piLT T] f := by
    refine Filtration.measurable_piLT_of_dependsOn_of_countable fun ω ω' hωω' ↦ ?_
    have h0 : ω 0 = ω' 0 := hωω' 0 (by simp only [mem_Iio]; omega)
    have h1 : ω 1 = ω' 1 := hωω' 1 (by simp only [mem_Iio]; omega)
    have hmem : ω ∈ C ↔ ω' ∈ C := by simp only [C, mem_ofPred_eq, h0, h1]
    simp only [f]
    by_cases hω : ω' ∈ C
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hmem.2 hω)]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt hmem.1 hω)]
  have hf : f ∈ {E : (ℕ → X) → ℝ≥0∞ | Measurable[Filtration.piLT T] E ∧
      IsEVar E (iidNull (meanNull (fun x : X ↦ (x : ℝ)) {μ}))} := by
    refine ⟨hfT, ⟨hfT.mono (Filtration.piLT.le T) le_rfl, fun P hP ↦ ?_⟩⟩
    obtain ⟨Q, hQ, rfl⟩ := mem_iidNull.1 hP
    have := hQ.1
    rw [hlint]
    exact hiid Q hQ
  obtain ⟨g, ⟨l, hl, rfl⟩, hfg⟩ := h.exists_eventuallyLE f hf
  -- independent observations with laws `Q₀`, then `Q₁`
  let Qs : ℕ → Measure X := fun k ↦ if k = 0 then Q₀ else Q₁
  have hQs : ∀ k, Qs k ∈ meanNull (fun x : X ↦ (x : ℝ)) {μ} := fun k ↦ by
    simp only [Qs]
    split_ifs
    exacts [hQ₀, hQ₁]
  have := fun k ↦ (hQs k).1
  have hW := lintegral_coinBettingWealth_of_mem_indepNull hX01 hμ hl
    (infinitePi_mem_indepNull hQs) T
  have hle : ∫⁻ ω, f ω ∂Measure.infinitePi Qs ≤
      ∫⁻ ω, coinBettingWealth μ l T ω ∂Measure.infinitePi Qs :=
    lintegral_mono fun ω ↦ eventually_top.1 hfg ω
  rw [hW, hlint] at hle
  simp only [Qs, one_ne_zero, ↓reduceIte] at hle
  exact absurd hle (not_le.2 hlt)

/-- **Coin betting is not optimal for the i.i.d. null** [Cle25, §6.2], on a finite space with at
least three points and over at least two rounds. -/
theorem remark_iid_not_optimal [Finite X] (hcard : 3 ≤ Nat.card X) (hX01 : X ⊆ Icc 0 1)
    (h0 : 0 ∈ X) (h1 : 1 ∈ X) (hμ : μ ∈ Ioo 0 1) {T : ℕ} (hT : 2 ≤ T) :
    ¬ IsOptimalClass {E : (ℕ → X) → ℝ≥0∞ | Measurable[Filtration.piLT T] E ∧
      IsEVar E (iidNull (meanNull (fun x : X ↦ (x : ℝ)) {μ}))} (coinBettingClassT X μ T) := by
  refine fun h ↦ ?_
  -- a third point `c ∈ (0, 1)`
  obtain ⟨c, hcX, hc0, hc1⟩ : ∃ c ∈ X, 0 < c ∧ c < 1 := by
    by_contra! hc
    have hsub : X ⊆ {0, 1} := fun z hz ↦ by
      obtain ⟨hz0, hz1⟩ := hX01 hz
      rcases hz0.eq_or_lt with rfl | hz0
      · exact Or.inl rfl
      · exact Or.inr (le_antisymm hz1 (hc z hz hz0))
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair zero_ne_one, ← Nat.card_coe_set_eq] at this
    omega
  obtain ⟨hμ0, hμ1⟩ := hμ
  have hoi : ((⟨0, h0⟩ : X) : ℝ) < (⟨1, h1⟩ : X) := by simp
  -- the law of mean `μ` on `{0, 1}`
  obtain ⟨Q₀, hQ₀, hQ₀0, hQ₀1⟩ :=
    exists_mem_meanNull_le_measure_singleton (μ := μ) hoi hμ0.le hμ1.le
  simp only [sub_zero, div_one] at hQ₀0 hQ₀1
  rcases le_or_gt μ c with hμc | hcμ
  · -- the e-variable `4 c / μ² · 𝟙{(1, c)}`, against the laws `Q₀` and `Q₁` on `{0, c}`
    obtain ⟨Q₁, hQ₁, -, hQ₁c⟩ := exists_mem_meanNull_le_measure_singleton (μ := μ)
      (x := ⟨0, h0⟩) (y := ⟨c, hcX⟩) hc0 hμ0.le hμc
    simp only [sub_zero] at hQ₁c
    refine not_isCompleteClass_of_one_lt hX01 ⟨hμ0, hμ1⟩ hT (fun Q hQ ↦ ?_) hQ₀ hQ₁
      (one_lt_ofReal_mul_measure_mul hc0 hμ0 hQ₀1 hQ₁c) h.1
    have := hQ.1
    have hle := measureReal_mul_add_measureReal_mul_le_integral (Q := Q)
      (φ := fun x : X ↦ (x : ℝ)) (fun x ↦ (hX01 x.property).1) hQ.2.1
      (p := ⟨1, h1⟩) (q := ⟨c, hcX⟩) (by simp [Subtype.ext_iff, hc1.ne'])
    rw [mem_singleton_iff.1 hQ.2.2] at hle
    exact ofReal_mul_measure_mul_le_one hc0.le hμ0 (by simp only at hle; linarith)
  · -- the e-variable `4 (1 - c) / (1 - μ)² · 𝟙{(0, c)}`, against `Q₀` and `Q₁` on `{c, 1}`
    obtain ⟨Q₁, hQ₁, hQ₁c, -⟩ := exists_mem_meanNull_le_measure_singleton (μ := μ)
      (x := ⟨c, hcX⟩) (y := ⟨1, h1⟩) hc1 hcμ.le hμ1.le
    refine not_isCompleteClass_of_one_lt hX01 ⟨hμ0, hμ1⟩ hT (fun Q hQ ↦ ?_) hQ₀ hQ₁
      (one_lt_ofReal_mul_measure_mul (sub_pos.2 hc1) (sub_pos.2 hμ1) hQ₀0 hQ₁c) h.1
    have := hQ.1
    have hint : Integrable (fun x : X ↦ 1 - (x : ℝ)) Q := (integrable_const 1).sub hQ.2.1
    have hle := measureReal_mul_add_measureReal_mul_le_integral (Q := Q)
      (φ := fun x : X ↦ 1 - (x : ℝ)) (fun x ↦ sub_nonneg.2 (hX01 x.property).2) hint
      (p := ⟨0, h0⟩) (q := ⟨c, hcX⟩) (by simp [Subtype.ext_iff, hc0.ne])
    rw [integral_sub (integrable_const 1) hQ.2.1, mem_singleton_iff.1 hQ.2.2] at hle
    exact ofReal_mul_measure_mul_le_one (sub_pos.2 hc1).le (sub_pos.2 hμ1)
      (by
        simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, sub_zero] at hle
        linarith)

end Clerico2025Optimality
