/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Clerico2025Optimality.ForLMLExplore.EValues.EProcess.SemiAnalyticEnvelope
public import Clerico2025Optimality.ForLMLExplore.EValues.MeanNull.Basic
public import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Combination

/-!
# The finitary envelope for the null of a mean is upper semi-analytic

Let `Φ : 𝓧 → V` be a Borel statistic on a Polish space, with values in a finite-dimensional real
inner product space, and `S ⊆ V` a convex set. The finitary envelope of a Borel process for the
null `ProbabilityTheory.meanNull Φ S` (`EValues/EProcess/Envelope.lean`) is upper semi-analytic
[Cle26b, Proposition 3].

When `S` is Borel, the weights and locations of the finitely supported members of the null form a
Borel set, and `ProbabilityTheory.upperSemiAnalytic_finitarySnell` applies. A convex set need not be
Borel. It is replaced by the relative interior `S'` of `S ∩ conv Φ(𝓧)`, which is Borel and does not
change the largest mean of a function under the finitely supported members of the null: mixing a
member with mean `a ∈ S` and a member with mean `b ∈ S'`, with a weight close to `1` on the first,
gives a member with mean in `S'` (`ProbabilityTheory.finitaryStep_meanNull_intrinsicInterior`). This
plays the part of the reduction [Cle26b, Lemma 11], which replaces `S` by the relative interior of
`S ∩ aff Φ(X_P)`.

## Main statements

* `ProbabilityTheory.finitaryStep_meanNull_intrinsicInterior`: the one-step supremum does not
  change when `S` is replaced by the relative interior of `S ∩ conv Φ(𝓧)`.
* `ProbabilityTheory.upperSemiAnalytic_finitaryEnvelope_meanNull`: [Cle26b, Proposition 3], the
  finitary envelope for the null of a mean in a convex set is upper semi-analytic.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

/-- The relative interior of a set in a finite-dimensional real normed space is Borel. -/
lemma measurableSet_intrinsicInterior {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (s : Set V) :
    MeasurableSet (intrinsicInterior ℝ s) :=
  (MeasurableEmbedding.subtypeVal (AffineSubspace.isClosed_of_finiteDimensional
    (affineSpan ℝ s)).measurableSet).measurableSet_image.2 isOpen_interior.measurableSet

namespace ProbabilityTheory

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Φ : 𝓧 → V} {S T : Set V}

/-- The null of a mean grows with the set of the means. -/
lemma meanNull_mono (h : S ⊆ T) : meanNull Φ S ⊆ meanNull Φ T :=
  fun _ hμ ↦ ⟨hμ.1, hμ.2.1, h hμ.2.2⟩

variable [MeasurableSingletonClass 𝓧] [CompleteSpace V]

/-- A point of `S` in the convex hull of the range of `Φ` is the mean of a finitely supported member
of the null. -/
lemma exists_mem_meanNull_integral_eq {y : V} (hy : y ∈ convexHull ℝ (range Φ)) (hyS : y ∈ S) :
    ∃ μ ∈ meanNull Φ S, (∃ t : Finset 𝓧, μ (↑t)ᶜ = 0) ∧ ∫ x, Φ x ∂μ = y := by
  classical
  rw [convexHull_range_eq_exists_affineCombination, mem_ofPred_eq] at hy
  obtain ⟨t, w, hw₀, hw₁, hwy⟩ := hy
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁] at hwy
  refine ⟨_, sum_ofReal_smul_dirac_mem_meanNull hw₀ hw₁ (hwy.symm ▸ hyS),
    ⟨_, sum_ofReal_smul_dirac_compl_image⟩, ?_⟩
  rw [integral_sum_ofReal_smul_dirac hw₀]
  exact hwy

variable [FiniteDimensional ℝ V]

/-- **Mixing.** Replacing `S` by the relative interior of `S ∩ conv Φ(𝓧)` does not change the
largest mean of a function under the finitely supported members of the null of a mean in a convex
set. -/
lemma finitaryStep_meanNull_intrinsicInterior (hS : Convex ℝ S) (u : 𝓧 → ℝ≥0∞) :
    finitaryStep (meanNull Φ (intrinsicInterior ℝ (S ∩ convexHull ℝ (range Φ)))) u =
      finitaryStep (meanNull Φ S) u := by
  classical
  set K := S ∩ convexHull ℝ (range Φ) with hK_def
  have hK : Convex ℝ K := hS.inter (convex_convexHull ℝ _)
  refine le_antisymm (finitaryStep_le fun μ hμ ⟨t, ht⟩ ↦ le_finitaryStep
    (meanNull_mono (intrinsicInterior_subset.trans inter_subset_left) hμ) ht)
    (finitaryStep_le fun μ hμ ⟨t, ht⟩ ↦ ?_)
  have := hμ.1
  have ha : ∫ x, Φ x ∂μ ∈ K := (integral_mem_convexHull_inter hμ).symm
  obtain ⟨b, hb⟩ := Set.Nonempty.intrinsicInterior hK ⟨_, ha⟩
  obtain ⟨ν, hν, ⟨t', ht'⟩, hνb⟩ :=
    exists_mem_meanNull_integral_eq (intrinsicInterior_subset hb).2 hb
  have := hν.1
  refine ENNReal.le_of_forall_lt_one_mul_le fun c hc ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have hc' : c ≠ ∞ := ne_top_of_lt hc
  have hc1 : (1 - c) ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
  -- the mixture
  set ρ := c • μ + (1 - c) • ν with hρ
  have hρint : Integrable Φ ρ :=
    (hμ.2.1.smul_measure hc').add_measure (hν.2.1.smul_measure hc1)
  have hρmem : ρ ∈ meanNull Φ (intrinsicInterior ℝ K) := by
    refine ⟨⟨?_⟩, hρint, ?_⟩
    · simp [hρ, add_tsub_cancel_of_le hc.le]
    · rw [hρ, integral_add_measure (hμ.2.1.smul_measure hc') (hν.2.1.smul_measure hc1),
        integral_smul_measure, integral_smul_measure, hνb,
        ENNReal.toReal_sub_of_le hc.le ENNReal.one_ne_top, ENNReal.toReal_one]
      refine hK.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hb
        (subset_intrinsicClosure ha) ⟨1 - c.toReal, c.toReal, ?_, ?_, by ring, add_comm _ _⟩
      · have := ENNReal.toReal_lt_of_lt_ofReal (b := 1) (by simpa using hc)
        linarith
      · exact ENNReal.toReal_pos hc0 hc'
  have hρt : ρ (↑(t ∪ t'))ᶜ = 0 := by
    simp only [hρ, add_apply, smul_apply, smul_eq_mul, Finset.coe_union, compl_union]
    rw [measure_mono_null inter_subset_left ht, measure_mono_null inter_subset_right ht']
    simp
  calc c * ∫⁻ x, u x ∂μ ≤ c * ∫⁻ x, u x ∂μ + (1 - c) * ∫⁻ x, u x ∂ν := le_self_add
    _ = ∫⁻ x, u x ∂ρ := by
        rw [hρ, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
        rfl
    _ ≤ _ := le_finitaryStep hρmem hρt

/-- A nonempty null of a mean has a finitely supported member. -/
lemma exists_sum_smul_dirac_mem_meanNull (hne : (meanNull Φ S).Nonempty) :
    ∃ (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞), ∑ y ∈ s, p y • Measure.dirac y ∈ meanNull Φ S := by
  obtain ⟨μ, hμ⟩ := hne
  have ha := integral_mem_convexHull_inter hμ
  obtain ⟨ν, hν, ⟨t, ht⟩, -⟩ := exists_mem_meanNull_integral_eq ha.1 ha.2
  refine ⟨t, fun y ↦ ν {y}, ?_⟩
  rwa [eq_sum_smul_dirac_of_measure_compl_eq_zero ht] at hν

variable [MeasurableSpace V] [BorelSpace V]

/-- When `S` is Borel, the weights and locations of `N` atoms whose combination is a member of the
null of a mean in `S` form a Borel set. -/
lemma measurableSet_setOf_sum_smul_dirac_mem_meanNull (hΦ : Measurable Φ) (hS : MeasurableSet S)
    (N : ℕ) : MeasurableSet {p : (Fin N → ℝ≥0∞) × (Fin N → 𝓧) |
      ∑ i, p.1 i • Measure.dirac (p.2 i) ∈ meanNull Φ S} := by
  have h : {p : (Fin N → ℝ≥0∞) × (Fin N → 𝓧) | ∑ i, p.1 i • Measure.dirac (p.2 i) ∈
      meanNull Φ S} = {p | ∑ i, p.1 i = 1} ∩ {p | ∑ i, (p.1 i).toReal • Φ (p.2 i) ∈ S} := by
    ext ⟨w, z⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_meanNull]
    have hmass : (∑ i, w i • Measure.dirac (z i)) univ = ∑ i, w i := by simp
    have hfin (h1 : ∑ i, w i = 1) (i : Fin N) : w i ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (h1 ▸ Finset.single_le_sum (fun j _ ↦ zero_le) (Finset.mem_univ i))
    have hint (h1 : ∑ i, w i = 1) : Integrable Φ (∑ i, w i • Measure.dirac (z i)) :=
      integrable_finsetSum_measure.2 fun i _ ↦
        (integrable_dirac eNorm_lt_top).smul_measure (hfin h1 i)
    have hmean (h1 : ∑ i, w i = 1) :
        ∫ x, Φ x ∂(∑ i, w i • Measure.dirac (z i)) = ∑ i, (w i).toReal • Φ (z i) := by
      rw [integral_finsetSum_measure fun i _ ↦
        (integrable_dirac eNorm_lt_top).smul_measure (hfin h1 i)]
      simp [integral_smul_measure]
    constructor
    · rintro ⟨hprob, -, hS'⟩
      have h1 : ∑ i, w i = 1 := hmass ▸ hprob.measure_univ
      exact ⟨h1, hmean h1 ▸ hS'⟩
    · rintro ⟨h1, hS'⟩
      exact ⟨⟨hmass.trans h1⟩, hint h1, (hmean h1).symm ▸ hS'⟩
  rw [h]
  refine MeasurableSet.inter ?_ ?_
  · exact (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst)
      (measurableSet_singleton 1)
  · exact (Finset.measurable_sum _ fun i _ ↦
      ((ENNReal.measurable_toReal.comp ((measurable_pi_apply i).comp measurable_fst)).smul
        (hΦ.comp ((measurable_pi_apply i).comp measurable_snd)))) hS

variable [TopologicalSpace 𝓧] [PolishSpace 𝓧] [BorelSpace 𝓧]

/-- **The finitary envelope is upper semi-analytic** [Cle26b, Proposition 3]: for a Borel statistic
on a Polish space, a convex set `S` with a nonempty null and a Borel process, the finitary envelope
for the null of a mean in `S` is upper semi-analytic. The set `S` need not be Borel: its backward
inductions are those of the relative interior of `S ∩ conv Φ(𝓧)`, which is. -/
lemma upperSemiAnalytic_finitaryEnvelope_meanNull (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hne : (meanNull Φ S).Nonempty) {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞} (hE : ∀ n, Measurable (E n))
    (k : ℕ) : UpperSemiAnalytic (finitaryEnvelope (meanNull Φ S) E k) := by
  set S' := intrinsicInterior ℝ (S ∩ convexHull ℝ (range Φ)) with hS'
  obtain ⟨s, p, hP⟩ := exists_sum_smul_dirac_mem_meanNull hne
  have hsnell (m : ℕ) : ∀ k, finitarySnell (meanNull Φ S) E m k =
      finitarySnell (meanNull Φ S') E m k := by
    induction m with
    | zero => exact fun k ↦ rfl
    | succ m ih =>
      intro k
      funext ω
      rw [finitarySnell_succ, finitarySnell_succ, ih, finitaryStep_meanNull_intrinsicInterior hS]
  rw [show finitaryEnvelope (meanNull Φ S) E k = fun ω ↦ ⨆ m, finitarySnell (meanNull Φ S') E m k ω
    from funext fun ω ↦ by simp_rw [finitaryEnvelope_eq_iSup_finitarySnell hP, hsnell]]
  exact UpperSemiAnalytic.iSup fun m ↦ upperSemiAnalytic_finitarySnell hE (fun N ↦
    (measurableSet_setOf_sum_smul_dirac_mem_meanNull hΦ (measurableSet_intrinsicInterior _)
      N).analyticSet) m k

end ProbabilityTheory
