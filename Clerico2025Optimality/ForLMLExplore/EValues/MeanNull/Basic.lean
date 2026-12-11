/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Clerico2025Optimality.ForLMLExplore.Analysis.Convex.Face
public import Clerico2025Optimality.ForLMLExplore.Analysis.Convex.MeanHull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.EReal.Operations
public import Statlib.EValues.EVariable
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Nulls of a mean of a statistic in a convex set

Let `Φ : 𝓧 → V` be a statistic with values in a real inner product space `V` and `S ⊆ V` a set,
convex in the results that follow. The one-step null `ProbabilityTheory.meanNull Φ S` is the set of
probability measures under which `Φ` is integrable with mean in `S` [Cle26b, §2]. This file defines
it and the objects of its complete class [Cle26b, §3]:

* the points charged by some member of a set of measures, `ProbabilityTheory.chargedSet`, and the
  *effective domain* `ProbabilityTheory.effectiveDomain Φ S`, the points charged by a member of
  `meanNull Φ S`: off it, a dominating e-variable may be infinite;
* the support function `ProbabilityTheory.meanSupport Φ S λ` of `S` restricted to the affine span of
  the values of `Φ` on the effective domain: the largest value of `⟪λ, y⟫` at a feasible mean `y`;
* the bets `ProbabilityTheory.meanBets Φ S`, the `λ` for which `1 + ⟪λ, Φ x⟫ - meanSupport Φ S λ`
  is nonnegative on the effective domain;
* the affine e-variables `ProbabilityTheory.affineEVar Φ S λ`, equal to
  `1 + ⟪λ, Φ x⟫ - meanSupport Φ S λ` on the effective domain and to `∞` off it.

For `𝓧 ⊆ [0, 1]` containing `0` and `1`, `Φ` the inclusion and `S = {m}`, the effective domain is
`𝓧`, the support function is `λ ↦ λ m`, the bets are `[-1 / (1 - m), 1 / m]` and the affine
e-variables are the coin bets `1 + λ (x - m)` [Cle25, Definition 2].

## Main definitions

* `ProbabilityTheory.meanNull Φ S`: the probability measures under which `Φ` is integrable with
  mean in `S`.
* `ProbabilityTheory.chargedSet N`: the points `x` with `μ {x} ≠ 0` for some `μ ∈ N`.
* `ProbabilityTheory.effectiveDomain Φ S`: `chargedSet (meanNull Φ S)`.
* `ProbabilityTheory.meanSupport Φ S`: the support function of `S ∩ affineSpan ℝ (Φ '' D)`.
* `ProbabilityTheory.meanBets Φ S`: the bets.
* `ProbabilityTheory.affineEVar Φ S λ`: the affine e-variable of the bet `λ`.

## Main statements

In finite dimension, on a measurable space with measurable singletons, for a convex `S`:

* `ProbabilityTheory.mem_effectiveDomain_iff`: `x` is in the effective domain exactly when, for
  some `y ∈ S`, the ray from `Φ x` through `y` goes on beyond `y` in the convex hull of the range of
  `Φ`; `ProbabilityTheory.exists_mem_meanNull_of_mem_effectiveDomain`: such an `x` is charged by a
  finitely supported member of the null.
* `ProbabilityTheory.exists_effectiveDomain_eq`: the effective domain is the preimage under `Φ` of
  an affine subspace through a point of `S`, along the smallest face of the convex hull of the range
  of `Φ` that contains its intersection with `S` [Cle26b, Lemma 10].
* `ProbabilityTheory.measurableSet_effectiveDomain`, `ProbabilityTheory.ae_mem_effectiveDomain`:
  for a measurable `Φ`, the effective domain is measurable and carries every member of the null
  [Cle26b, Lemma 1].
* `ProbabilityTheory.isEVar_affineEVar`: the affine e-variables of the bets are e-variables
  [Cle26b, Lemma 2].

## Implementation notes

[Cle26b] describes the effective domain through the minimal face of the convex hull of the range
of `Φ` containing a point of the relative interior of its intersection with `S`. Here the face is
that of a point `y₀` of this intersection whose face direction (`Convex.faceDirection`) is maximal,
which needs no topology. The results hold on any measurable space with measurable singletons, not
only on standard Borel spaces.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The one-step null of a mean in a set: the probability measures under which `Φ` is integrable
with mean in `S` [Cle26b, §2]. -/
def meanNull (Φ : 𝓧 → V) (S : Set V) : Set (Measure 𝓧) :=
  {μ | IsProbabilityMeasure μ ∧ Integrable Φ μ ∧ ∫ x, Φ x ∂μ ∈ S}

/-- The points charged by some member of a set of measures. -/
def chargedSet (N : Set (Measure 𝓧)) : Set 𝓧 :=
  {x | ∃ μ ∈ N, μ {x} ≠ 0}

/-- The effective domain of the null of a mean in a set: the points charged by some member
[Cle26b, §3]. -/
def effectiveDomain (Φ : 𝓧 → V) (S : Set V) : Set 𝓧 :=
  chargedSet (meanNull Φ S)

/-- The support function of `S` restricted to the affine span of the values of `Φ` on the
effective domain: the largest value of `⟪λ, y⟫` at a feasible mean `y` [Cle26b, §3]. -/
noncomputable def meanSupport (Φ : 𝓧 → V) (S : Set V) (l : V) : EReal :=
  ⨆ y ∈ S ∩ (affineSpan ℝ (Φ '' effectiveDomain Φ S) : Set V), ((⟪l, y⟫ : ℝ) : EReal)

/-- The bets of the null of a mean in a set: the `λ` with `meanSupport Φ S λ ≤ 1 + ⟪λ, Φ x⟫` on
the effective domain [Cle26b, §3]. -/
def meanBets (Φ : 𝓧 → V) (S : Set V) : Set V :=
  {l | ∀ x ∈ effectiveDomain Φ S, meanSupport Φ S l ≤ ((1 + ⟪l, Φ x⟫ : ℝ) : EReal)}

open Classical in
/-- The affine e-variable of a bet `λ`: `1 + ⟪λ, Φ x⟫ - meanSupport Φ S λ` on the effective
domain, and `∞` off it [Cle26b, §3]. -/
noncomputable def affineEVar (Φ : 𝓧 → V) (S : Set V) (l : V) (x : 𝓧) : ℝ≥0∞ :=
  if x ∈ effectiveDomain Φ S then (((1 + ⟪l, Φ x⟫ : ℝ) : EReal) - meanSupport Φ S l).toENNReal
  else ∞


section API

variable {Φ : 𝓧 → V} {S : Set V} {μ : Measure 𝓧} {N : Set (Measure 𝓧)} {x : 𝓧} {l : V}

@[simp]
lemma mem_meanNull :
    μ ∈ meanNull Φ S ↔ IsProbabilityMeasure μ ∧ Integrable Φ μ ∧ ∫ x, Φ x ∂μ ∈ S :=
  Iff.rfl

@[simp]
lemma mem_chargedSet : x ∈ chargedSet N ↔ ∃ μ ∈ N, μ {x} ≠ 0 :=
  Iff.rfl

lemma effectiveDomain_def : effectiveDomain Φ S = chargedSet (meanNull Φ S) :=
  rfl

lemma meanSupport_def : meanSupport Φ S l =
    ⨆ y ∈ S ∩ (affineSpan ℝ (Φ '' effectiveDomain Φ S) : Set V), ((⟪l, y⟫ : ℝ) : EReal) :=
  rfl

@[simp]
lemma mem_meanBets : l ∈ meanBets Φ S ↔
    ∀ x ∈ effectiveDomain Φ S, meanSupport Φ S l ≤ ((1 + ⟪l, Φ x⟫ : ℝ) : EReal) :=
  Iff.rfl

open Classical in
lemma affineEVar_def : affineEVar Φ S l = fun x ↦ if x ∈ effectiveDomain Φ S then
    (((1 + ⟪l, Φ x⟫ : ℝ) : EReal) - meanSupport Φ S l).toENNReal else ∞ :=
  rfl

lemma affineEVar_of_mem (hx : x ∈ effectiveDomain Φ S) :
    affineEVar Φ S l x = (((1 + ⟪l, Φ x⟫ : ℝ) : EReal) - meanSupport Φ S l).toENNReal := by
  simp [affineEVar_def, hx]

@[simp]
lemma affineEVar_of_notMem (hx : x ∉ effectiveDomain Φ S) : affineEVar Φ S l x = ∞ := by
  simp [affineEVar_def, hx]

/-- The support function is at least `⟪λ, y⟫` at a point `y` of `S` in the affine span of the
values of `Φ` on the effective domain. -/
lemma le_meanSupport {y : V} (hyS : y ∈ S)
    (hyA : y ∈ affineSpan ℝ (Φ '' effectiveDomain Φ S)) :
    ((⟪l, y⟫ : ℝ) : EReal) ≤ meanSupport Φ S l :=
  le_iSup₂_of_le (f := fun y (_ : y ∈ S ∩ (affineSpan ℝ (Φ '' effectiveDomain Φ S) : Set V)) ↦
    ((⟪l, y⟫ : ℝ) : EReal)) y ⟨hyS, hyA⟩ le_rfl

/-- The support function is at most `c` when `⟪λ, y⟫ ≤ c` at every point `y` of `S` in the affine
span of the values of `Φ` on the effective domain. -/
lemma meanSupport_le {c : EReal}
    (h : ∀ y ∈ S, y ∈ affineSpan ℝ (Φ '' effectiveDomain Φ S) → ((⟪l, y⟫ : ℝ) : EReal) ≤ c) :
    meanSupport Φ S l ≤ c :=
  iSup₂_le fun y hy ↦ h y hy.1 hy.2

end API

section FiniteSupport

variable [MeasurableSingletonClass 𝓧] [CompleteSpace V] {Φ : 𝓧 → V} {S : Set V} {ι : Type*}
  {t : Finset ι} {w : ι → ℝ} {x : ι → 𝓧}

/-- A finite combination of Dirac masses, with nonnegative weights of sum `1`, belongs to the
null of a mean in `S` when the same combination of the values of `Φ` lies in `S`. -/
lemma sum_ofReal_smul_dirac_mem_meanNull (hw : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1)
    (hS : ∑ i ∈ t, w i • Φ (x i) ∈ S) :
    ∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac (x i) ∈ meanNull Φ S :=
  ⟨isProbabilityMeasure_sum_ofReal_smul_dirac hw hw₁, integrable_finsetSum_measure.2 fun _ _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top,
    by rwa [integral_sum_ofReal_smul_dirac hw]⟩

end FiniteSupport

section EffectiveDomain

variable [FiniteDimensional ℝ V] {Φ : 𝓧 → V} {S : Set V} {μ : Measure 𝓧} {x : 𝓧}

/-- The mean under a member of the null lies in `S` and in the convex hull of the range of
`Φ`. -/
lemma integral_mem_convexHull_inter (hμ : μ ∈ meanNull Φ S) :
    ∫ x, Φ x ∂μ ∈ convexHull ℝ (range Φ) ∩ S :=
  have := hμ.1
  ⟨integral_mem_convexHull hμ.2.1 (ae_of_all _ mem_range_self), hμ.2.2⟩

/-- If `S` does not meet the convex hull of the range of `Φ`, the null is empty, and so is its
effective domain. -/
lemma effectiveDomain_eq_empty (hne : ¬(convexHull ℝ (range Φ) ∩ S).Nonempty) :
    effectiveDomain Φ S = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ hne ?_
  obtain ⟨μ, hμ, -⟩ := hx
  exact ⟨_, integral_mem_convexHull_inter hμ⟩

variable [MeasurableSingletonClass 𝓧]

/-- If `y ∈ S` and the point `y + ε • (y - Φ x)`, beyond `y` on the ray from `Φ x`, lies in the
convex hull of the range of `Φ` for some `ε > 0`, then `x` is charged by a finitely supported
member of the null. -/
lemma exists_mem_meanNull_measure_singleton_ne_zero {y : V} (hyS : y ∈ S) {ε : ℝ} (hε : 0 < ε)
    (hy : y + ε • (y - Φ x) ∈ convexHull ℝ (range Φ)) :
    ∃ μ ∈ meanNull Φ S, (∃ t : Finset 𝓧, μ (↑t)ᶜ = 0) ∧ μ {x} ≠ 0 := by
  classical
  rw [convexHull_range_eq_exists_affineCombination, mem_ofPred_eq] at hy
  obtain ⟨t, w, hw₀, hw₁, hwy⟩ := hy
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁] at hwy
  set a := ε / (1 + ε) with ha_def
  have ha : 0 < a := by positivity
  have ha₁ : a < 1 := by rw [ha_def, div_lt_one (by positivity)]; linarith
  set w' : Option 𝓧 → ℝ := fun o ↦ o.elim a fun z ↦ (1 - a) * w z with hw'_def
  set x' : Option 𝓧 → 𝓧 := fun o ↦ o.elim x id with hx'_def
  have hw'₀ : ∀ o ∈ t.insertNone, 0 ≤ w' o := by
    rintro (_ | z) hz
    · exact ha.le
    · exact mul_nonneg (by linarith) (hw₀ z (Finset.some_mem_insertNone.1 hz))
  have hw'₁ : ∑ o ∈ t.insertNone, w' o = 1 := by
    rw [Finset.sum_insertNone]
    simp only [hw'_def, Option.elim_none, Option.elim_some, ← Finset.mul_sum, hw₁]
    ring
  have hmean : ∑ o ∈ t.insertNone, w' o • Φ (x' o) = y := by
    rw [Finset.sum_insertNone]
    simp only [hw'_def, hx'_def, Option.elim_none, Option.elim_some, id, mul_smul,
      ← Finset.smul_sum, hwy, ha_def]
    have h1 : (1 + ε) ≠ 0 := by positivity
    match_scalars <;> field_simp <;> ring
  refine ⟨_, sum_ofReal_smul_dirac_mem_meanNull hw'₀ hw'₁ (hmean ▸ hyS),
    ⟨_, sum_ofReal_smul_dirac_compl_image⟩, ?_⟩
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_insertNone]
  refine (lt_of_lt_of_le ?_ le_self_add).ne'
  simp [hw'_def, hx'_def, ha]

/-- **The effective domain**: a point `x` is charged by a member of the null of a mean in `S`
exactly when, for some `y ∈ S` and some `ε > 0`, the point `y + ε • (y - Φ x)` beyond `y` on the
ray from `Φ x` lies in the convex hull of the range of `Φ`. -/
lemma mem_effectiveDomain_iff : x ∈ effectiveDomain Φ S ↔
    ∃ y ∈ S, ∃ ε : ℝ, 0 < ε ∧ y + ε • (y - Φ x) ∈ convexHull ℝ (range Φ) := by
  refine ⟨?_, fun ⟨y, hyS, ε, hε, hy⟩ ↦ ?_⟩
  · rintro ⟨μ, hμ, hx⟩
    have := hμ.1
    refine ⟨∫ z, Φ z ∂μ, hμ.2.2, ?_⟩
    by_cases hc : μ {x}ᶜ = 0
    · have hae : ∀ᵐ z ∂μ, Φ z = Φ x := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hc] with z hz
        rw [mem_compl_iff, not_not, mem_singleton_iff] at hz
        rw [hz]
      refine ⟨1, one_pos, ?_⟩
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul, sub_self, smul_zero,
        add_zero]
      exact subset_convexHull ℝ _ (mem_range_self x)
    set a := μ.real {x} with ha_def
    set b := μ.real {x}ᶜ with hb_def
    have ha : 0 < a := ENNReal.toReal_pos hx (measure_ne_top μ _)
    have hb : 0 < b := ENNReal.toReal_pos hc (measure_ne_top μ _)
    have hab : a + b = 1 := probReal_add_probReal_compl (measurableSet_singleton x)
    have hz := setAverage_mem_convexHull hc (measure_ne_top μ _) hμ.2.1.integrableOn
      (ae_of_all _ fun z ↦ mem_range_self (f := Φ) z)
    have hm : ∫ z, Φ z ∂μ = a • Φ x + b • ⨍ z in {x}ᶜ, Φ z ∂μ := by
      rw [← integral_add_compl (measurableSet_singleton x) hμ.2.1, Measure.restrict_singleton,
        integral_smul_measure, integral_dirac, setAverage_eq, smul_smul, ← hb_def,
        mul_inv_cancel₀ hb.ne', one_smul, ← measureReal_def]
    refine ⟨a / b, div_pos ha hb, ?_⟩
    convert hz using 1
    rw [hm, eq_sub_of_add_eq hab]
    match_scalars <;> field_simp <;> ring
  · obtain ⟨μ, hμ, -, hx⟩ := exists_mem_meanNull_measure_singleton_ne_zero hyS hε hy
    exact ⟨μ, hμ, hx⟩

/-- Every point of the effective domain is charged by a finitely supported member of the
null. -/
lemma exists_mem_meanNull_of_mem_effectiveDomain (hx : x ∈ effectiveDomain Φ S) :
    ∃ μ ∈ meanNull Φ S, (∃ t : Finset 𝓧, μ (↑t)ᶜ = 0) ∧ μ {x} ≠ 0 := by
  obtain ⟨y, hyS, ε, hε, hy⟩ := mem_effectiveDomain_iff.1 hx
  exact exists_mem_meanNull_measure_singleton_ne_zero hyS hε hy

/-- **The effective domain is a face** [Cle26b, Lemma 10]: if `S` is convex and meets the convex
hull `C` of the range of `Φ`, there is a point `y₀ ∈ S ∩ C` such that `y - y₀` is a face direction
of `y₀` in `C` for every `y ∈ C ∩ S`, and the effective domain is the set of the `x` such that
`Φ x - y₀` is a face direction of `y₀`. -/
lemma exists_effectiveDomain_eq (hS : Convex ℝ S) (hne : (convexHull ℝ (range Φ) ∩ S).Nonempty) :
    ∃ y₀ ∈ S, ∃ hy₀ : y₀ ∈ convexHull ℝ (range Φ),
      (∀ y ∈ convexHull ℝ (range Φ) ∩ S,
        y - y₀ ∈ (convex_convexHull ℝ (range Φ)).faceDirection hy₀) ∧
      effectiveDomain Φ S =
        {x | Φ x - y₀ ∈ (convex_convexHull ℝ (range Φ)).faceDirection hy₀} := by
  have hC := convex_convexHull ℝ (range Φ)
  obtain ⟨y₀, ⟨hy₀C, hy₀S⟩, hmax⟩ :=
    hC.exists_forall_faceDirection_le (hC.inter hS) inter_subset_left hne
  refine ⟨y₀, hy₀S, hy₀C, fun y hy ↦ (hmax y hy).2, ?_⟩
  ext x
  have hxC : Φ x ∈ convexHull ℝ (range Φ) := subset_convexHull ℝ _ (mem_range_self x)
  rw [mem_effectiveDomain_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hyS, ε, hε, hy⟩
    have hyC := hC.mem_of_add_smul_sub_mem hxC hε hy
    have hxy := (hC.sub_mem_faceDirection_iff hyC hxC).2 ⟨ε, hε, hy⟩
    simpa using add_mem ((hmax y ⟨hyC, hyS⟩).1 hxy) (hmax y ⟨hyC, hyS⟩).2
  · intro h
    obtain ⟨ε, hε, hy⟩ := (hC.sub_mem_faceDirection_iff hy₀C hxC).1 h
    exact ⟨y₀, hy₀S, ε, hε, hy⟩

variable [MeasurableSpace V] [BorelSpace V]

/-- The effective domain is measurable: the first half of [Cle26b, Lemma 1]. -/
lemma measurableSet_effectiveDomain (hΦ : Measurable Φ) (hS : Convex ℝ S) :
    MeasurableSet (effectiveDomain Φ S) := by
  by_cases hne : (convexHull ℝ (range Φ) ∩ S).Nonempty
  · obtain ⟨y₀, -, hy₀, -, heq⟩ := exists_effectiveDomain_eq hS hne
    rw [heq]
    exact (hΦ.sub_const y₀) (Submodule.isClosed_of_finiteDimensional _).measurableSet
  · rw [effectiveDomain_eq_empty hne]
    exact MeasurableSet.empty

/-- Every member of the null of a mean in a convex set is carried by the effective domain: the
second half of [Cle26b, Lemma 1]. -/
lemma ae_mem_effectiveDomain (hΦ : Measurable Φ) (hS : Convex ℝ S) (hμ : μ ∈ meanNull Φ S) :
    ∀ᵐ x ∂μ, x ∈ effectiveDomain Φ S := by
  have := hμ.1
  have hm := integral_mem_convexHull_inter hμ
  obtain ⟨y₀, -, hy₀, hmax, heq⟩ := exists_effectiveDomain_eq hS ⟨_, hm⟩
  have hF := (convex_convexHull ℝ (range Φ)).isExtreme_setOf_sub_mem_faceDirection hy₀
  have hpre : {x | Φ x ∈ {y | y ∈ convexHull ℝ (range Φ) ∧
      y - y₀ ∈ (convex_convexHull ℝ (range Φ)).faceDirection hy₀}} = effectiveDomain Φ S := by
    rw [heq]
    ext x
    simp only [mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun _ ↦ subset_convexHull ℝ _ (mem_range_self x)
  have := ae_mem_of_integral_mem_of_isExtreme hμ.2.1 (ae_of_all _ mem_range_self) hF
    (hpre ▸ measurableSet_effectiveDomain hΦ hS) ⟨hm.1, hmax _ hm⟩
  filter_upwards [this] with x hx
  exact hpre ▸ hx

/-- The affine e-variables are measurable. -/
@[fun_prop]
lemma measurable_affineEVar (hΦ : Measurable Φ) (hS : Convex ℝ S) (l : V) :
    Measurable (affineEVar Φ S l) := by
  classical
  rw [affineEVar_def]
  have hmono : Monotone fun r : ℝ ↦ ((r : EReal) - meanSupport Φ S l).toENNReal :=
    fun r s hrs ↦ EReal.toENNReal_le_toENNReal
      (EReal.sub_le_sub (EReal.coe_le_coe_iff.2 hrs) le_rfl)
  exact Measurable.ite (measurableSet_effectiveDomain hΦ hS)
    (hmono.measurable.comp (measurable_const.add hΦ.const_inner)) measurable_const

/-- **The affine e-variables are e-variables** [Cle26b, Lemma 2]: for a bet `λ`, the affine
e-variable `affineEVar Φ S λ` is an e-variable for the null of a mean in a convex set `S`. -/
lemma isEVar_affineEVar (hΦ : Measurable Φ) (hS : Convex ℝ S) {l : V} (hl : l ∈ meanBets Φ S) :
    IsEVar (affineEVar Φ S l) (meanNull Φ S) where
  measurable := measurable_affineEVar hΦ hS l
  lintegral_le_one μ hμ := by
    have := hμ.1
    have hD := ae_mem_effectiveDomain hΦ hS hμ
    -- the mean lies in `S` and in the affine span of the values on the effective domain
    have hmA : ∫ x, Φ x ∂μ ∈ affineSpan ℝ (Φ '' effectiveDomain Φ S) :=
      (affineSpan ℝ _).convex.integral_mem (AffineSubspace.isClosed_of_finiteDimensional _)
        (hD.mono fun x hx ↦ subset_affineSpan ℝ _ (mem_image_of_mem Φ hx)) hμ.2.1
    have hσm := le_meanSupport (l := l) hμ.2.2 hmA
    obtain ⟨x₀, hx₀⟩ := hD.exists
    have hσ : meanSupport Φ S l = ((meanSupport Φ S l).toReal : EReal) :=
      (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hl x₀ hx₀))
        (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hσm)).symm
    set σ := (meanSupport Φ S l).toReal with hσ_def
    rw [hσ, EReal.coe_le_coe_iff] at hσm
    have hpos : ∀ x ∈ effectiveDomain Φ S, 0 ≤ 1 + ⟪l, Φ x⟫ - σ := fun x hx ↦ by
      have := hl x hx
      rw [hσ, EReal.coe_le_coe_iff] at this
      linarith
    have hae : affineEVar Φ S l =ᵐ[μ] fun x ↦ ENNReal.ofReal (1 + ⟪l, Φ x⟫ - σ) :=
      hD.mono fun x hx ↦ by
        rw [affineEVar_of_mem hx, hσ, ← EReal.coe_sub, EReal.real_coe_toENNReal]
    have h₁ : Integrable (fun x ↦ 1 + ⟪l, Φ x⟫) μ :=
      (integrable_const 1).add (hμ.2.1.const_inner l)
    have h₂ : Integrable (fun x ↦ 1 + ⟪l, Φ x⟫ - σ) μ := h₁.sub (integrable_const σ)
    rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal h₂ (hD.mono hpos),
      ENNReal.ofReal_le_one,
      integral_sub h₁ (integrable_const σ), integral_add (integrable_const 1)
      (hμ.2.1.const_inner l), integral_inner hμ.2.1]
    simp only [integral_const, probReal_univ, one_smul]
    linarith

end EffectiveDomain

end ProbabilityTheory
