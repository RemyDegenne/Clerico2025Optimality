/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Clerico2025Optimality.ForLMLExplore.EValues.MeanNull.CompleteClass
public import Clerico2025Optimality.ForLMLExplore.EValues.MeanNull.SemiAnalytic
public import Clerico2025Optimality.ForLMLExplore.EValues.MeanNull.Sequential
public import Clerico2025Optimality.ForLMLExplore.MeasureTheory.Constructions.Polish.HyperplaneSelection
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Probability.ProductMeasure

/-!
# The sequential complete class for a conditional mean in a convex set

Observe a sequence `ω : ℕ → 𝓧` in a standard Borel space, with the filtration `Filtration.piLT` of
the past, against the conditional null `ProbabilityTheory.condMeanNull Φ S` of a mean of a
statistic `Φ : 𝓧 → V` in a convex set `S` of a finite-dimensional real inner product space. The
e-processes for this null are exactly the adapted processes dominated, at every time and on every
path, by the wealth `ProbabilityTheory.affineWealth Φ S λ` of bets `λ` chosen measurably from the
past [Cle26b, Theorem 1]. For an equality constraint `S = {m}`, every such wealth is a maximal
e-process [Cle26b, Corollary 1].

## Main statements

* `ProbabilityTheory.isExactEVar_affineEVar_singleton`,
  `ProbabilityTheory.isTestMartingale_affineWealth_singleton`: for an equality constraint, the
  affine e-variables are exact and the wealth of predictable bets is a test martingale.
* `ProbabilityTheory.isAdmissible_affineWealth_singleton`: for an equality constraint, the wealth
  of predictable Borel bets is a maximal e-process [Cle26b, Corollary 1].
* `ProbabilityTheory.finitaryEnvelope_meanNull_zero_le_one`: the finitary envelope of an e-process
  for the conditional null is at most `1` at the root.
* `ProbabilityTheory.exists_measurable_le_mul_affineEVar`: one step of the domination with a bet
  chosen measurably from the past.
* `ProbabilityTheory.isEProcess_condMeanNull_iff`: the complete class theorem
  [Cle26b, Theorem 1].

## Implementation notes

[Cle26b] chooses the bets by induction on the horizon, after reducing `S` to a Borel set with
[Cle26b, Lemma 11]. Here the bet of round `k` is chosen from the wealth after `k` rounds
(`ProbabilityTheory.exists_measurable_le_mul_affineEVar`), by the Borel selection of
[Cle26c, Corollary 3] applied to the ratio of the finitary envelope to the wealth, which is upper
semi-analytic (`ProbabilityTheory.upperSemiAnalytic_finitaryEnvelope_meanNull`). The selection runs
over a countable dense subset of the points of `S` in the affine span of the values of `Φ` on the
effective domain, which is Borel, so [Cle26b, Lemma 11] is not needed. The wealths are defined by
recursion on the rounds, and are the wealths `ProbabilityTheory.affineWealth` of the chosen bets.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
* [Cle26c] E. Clerico, *Borel selection of dominating hyperplanes*, arXiv:2603.19973v2.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section Singleton

variable [MeasurableSingletonClass 𝓧] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Φ : 𝓧 → V} {m : V}

/-- For an equality constraint with a nonempty null, the support function is `λ ↦ ⟪λ, m⟫`: the
point `m` lies in the affine span of the values of `Φ` on the effective domain. -/
lemma meanSupport_singleton (hΦ : Measurable Φ) (hne : (meanNull Φ {m}).Nonempty) (l : V) :
    meanSupport Φ {m} l = ((⟪l, m⟫ : ℝ) : EReal) := by
  obtain ⟨μ, hμ⟩ := hne
  have := hμ.1
  have hD := ae_mem_effectiveDomain hΦ (convex_singleton m) hμ
  have hmA : m ∈ affineSpan ℝ (Φ '' effectiveDomain Φ {m}) := by
    have := (affineSpan ℝ _).convex.integral_mem (AffineSubspace.isClosed_of_finiteDimensional _)
      (hD.mono fun x hx ↦ subset_affineSpan ℝ _ (mem_image_of_mem Φ hx)) hμ.2.1
    rwa [mem_singleton_iff.1 hμ.2.2] at this
  exact le_antisymm (meanSupport_le fun y hy _ ↦ by rw [mem_singleton_iff.1 hy])
    (le_meanSupport rfl hmA)

/-- For an equality constraint with a nonempty null, the affine e-variables of the bets are exact:
their mean is `1` under every member of the null. -/
lemma isExactEVar_affineEVar_singleton (hΦ : Measurable Φ) (hne : (meanNull Φ {m}).Nonempty)
    {l : V} (hl : l ∈ meanBets Φ {m}) :
    IsExactEVar (affineEVar Φ {m} l) (meanNull Φ {m}) := by
  refine isExactEVar_iff.2 ⟨measurable_affineEVar hΦ (convex_singleton m) l, fun μ hμ ↦ ?_⟩
  have := hμ.1
  have hD := ae_mem_effectiveDomain hΦ (convex_singleton m) hμ
  have hσ := meanSupport_singleton hΦ hne l
  have hpos : ∀ x ∈ effectiveDomain Φ {m}, 0 ≤ 1 + ⟪l, Φ x⟫ - ⟪l, m⟫ := fun x hx ↦ by
    have := hl x hx
    rw [hσ, EReal.coe_le_coe_iff] at this
    linarith
  have hae : affineEVar Φ {m} l =ᵐ[μ] fun x ↦ ENNReal.ofReal (1 + ⟪l, Φ x⟫ - ⟪l, m⟫) :=
    hD.mono fun x hx ↦ by
      rw [affineEVar_of_mem hx, hσ, ← EReal.coe_sub, EReal.real_coe_toENNReal]
  have h₁ : Integrable (fun x ↦ 1 + ⟪l, Φ x⟫) μ :=
    (integrable_const 1).add (hμ.2.1.const_inner l)
  have h₂ : Integrable (fun x ↦ 1 + ⟪l, Φ x⟫ - ⟪l, m⟫) μ := h₁.sub (integrable_const _)
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal h₂ (hD.mono hpos),
    integral_sub h₁ (integrable_const _), integral_add (integrable_const 1)
    (hμ.2.1.const_inner l), integral_inner hμ.2.1, mem_singleton_iff.1 hμ.2.2]
  simp

variable {l : ℕ → (ℕ → 𝓧) → V}

/-- For an equality constraint with a nonempty null, the wealth of bets chosen measurably from the
past is a test martingale for the sequential null of the null of a mean. -/
lemma isTestMartingale_affineWealth_singleton (hΦ : Measurable Φ)
    (hne : (meanNull Φ {m}).Nonempty) (hl : ∀ k, Measurable[Filtration.piLT k] (l k))
    (hlm : ∀ k ω, l k ω ∈ meanBets Φ {m}) :
    IsTestMartingale (affineWealth Φ {m} l) Filtration.piLT
      (sequentialNull (fun _ _ ↦ meanNull Φ {m}) (fun k ω ↦ ω k) Filtration.piLT) := by
  have hprod := isTestMartingale_prod_sequentialNull (S₁ := fun _ _ ↦ meanNull Φ {m})
    (X := fun k (ω : ℕ → 𝓧) ↦ ω k) (ℱ := Filtration.piLT)
    (r := fun k ω ↦ affineEVar Φ {m} (l k ω))
    (fun k ↦ Filtration.measurable_piLT_apply k.lt_succ_self)
    (fun k ↦ (measurable_affineEVar_uncurry hΦ (convex_singleton m)).comp
      (((hl k).comp measurable_fst).prodMk measurable_snd))
    (fun k ω ↦ isExactEVar_affineEVar_singleton hΦ hne (hlm k ω))
  refine hprod.congr (adapted_affineWealth hΦ (convex_singleton m) hl) fun n ↦ ?_
  refine eventually_quasiSure_iff.2 fun P hP ↦ ?_
  filter_upwards [ae_forall_mem_effectiveDomain hΦ (convex_singleton m) hP] with ω hω
  exact (affineWealth_of_forall_mem fun k _ ↦ hω k).symm

variable [StandardBorelSpace 𝓧]

/-- **Maximality for an equality constraint** [Cle26b, Corollary 1]: if the null of a mean equal
to `m` is nonempty, the wealth of bets chosen measurably from the past is a maximal e-process for
the conditional null. A history in the effective domain is charged by a product of finitely
supported members of the null, under which the wealth has mean `1`; an e-process above the wealth
then equals it there. Off the effective domain the wealth is infinite. The minimal complete class
of [Cle26b, Lemma 6, Proposition 2] is not needed. -/
lemma isAdmissible_affineWealth_singleton (hΦ : Measurable Φ) (hne : (meanNull Φ {m}).Nonempty)
    (hl : ∀ k, Measurable[Filtration.piLT k] (l k)) (hlm : ∀ k ω, l k ω ∈ meanBets Φ {m}) :
    IsAdmissible ⊤ {E | IsEProcess E Filtration.piLT (condMeanNull Φ {m})}
      (affineWealth Φ {m} l) := by
  refine ⟨isEProcess_affineWealth hΦ (convex_singleton m) hl hlm, fun F hF hWF ↦ ?_⟩
  simp only [Filter.EventuallyLE, Filter.eventually_top] at hWF ⊢
  intro n ω
  by_cases hω : ∀ k < n, ω k ∈ effectiveDomain Φ {m}
  swap
  · push Not at hω
    obtain ⟨k, hk, hkD⟩ := hω
    rw [affineWealth_of_notMem hk hkD]
    exact le_top
  -- a product law charging the history `ω` before `n`
  choose μ hμ _ hcharge using fun k (hk : k < n) ↦
    exists_mem_meanNull_of_mem_effectiveDomain (hω k hk)
  obtain ⟨ν, hν⟩ := hne
  let μ' : ℕ → Measure 𝓧 := fun k ↦ if hk : k < n then μ k hk else ν
  have hμ' (k : ℕ) : μ' k ∈ meanNull Φ {m} := by
    simp only [μ']
    split_ifs with hk
    exacts [hμ k hk, hν]
  have : ∀ k, IsProbabilityMeasure (μ' k) := fun k ↦ (hμ' k).1
  have hQseq : Measure.infinitePi μ' ∈
      sequentialNull (fun _ _ ↦ meanNull Φ {m}) (fun k ω ↦ ω k) Filtration.piLT :=
    infinitePi_mem_sequentialNull fun k ↦ Eventually.of_forall fun _ ↦ hμ' k
  have hQ : Measure.infinitePi μ' ∈ condMeanNull Φ {m} :=
    mem_condMeanNull_of_mem_sequentialNull hΦ hQseq fun k ↦ by
      have h := (hμ' k).2.1
      rw [← Measure.infinitePi_map_eval μ' k] at h
      exact (integrable_map_measure hΦ.aestronglyMeasurable
        (measurable_pi_apply k).aemeasurable).1 h
  -- the wealth has mean `1`, and the e-process mean at most `1`: they agree almost surely
  have hW1 : ∫⁻ ω', affineWealth Φ {m} l n ω' ∂(Measure.infinitePi μ') = 1 := by
    rw [(isTestMartingale_affineWealth_singleton hΦ ⟨ν, hν⟩ hl hlm).lintegral_eq hQseq 0 n]
    simp
  have hae : ∀ᵐ ω' ∂(Measure.infinitePi μ'), affineWealth Φ {m} l n ω' = F n ω' :=
    ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ (hWF n)) (by simp [hW1])
      (hF.measurable n).aemeasurable (((hF.isEVar n).lintegral_le_one hQ).trans hW1.ge)
  -- the cylinder of the history has positive probability
  have hC : Measure.infinitePi μ' ((Finset.range n : Set ℕ).pi fun k ↦ {ω k}) ≠ 0 := by
    rw [Measure.infinitePi_pi μ' fun k _ ↦ measurableSet_singleton _]
    refine Finset.prod_ne_zero_iff.2 fun k hk ↦ ?_
    have hk' := Finset.mem_range.1 hk
    simpa [μ', hk'] using hcharge k hk'
  obtain ⟨ω', hω'C, hω'⟩ : ∃ ω' ∈ (Finset.range n : Set ℕ).pi (fun k ↦ ({ω k} : Set 𝓧)),
      affineWealth Φ {m} l n ω' = F n ω' := by
    by_contra! h
    exact hC (measure_mono_null (fun ω' hω' ↦ h ω' hω') (ae_iff.1 hae))
  have hωω' : ∀ k ∈ Iio n, ω' k = ω k := fun k hk ↦
    hω'C k (Finset.mem_coe.2 (Finset.mem_range.2 hk))
  rw [(hF.adapted n).dependsOn_of_piLT (fun k hk ↦ (hωω' k hk).symm),
    (adapted_affineWealth hΦ (convex_singleton m) hl n).dependsOn_of_piLT
      (fun k hk ↦ (hωω' k hk).symm), hω']

end Singleton

section TreeLaw

variable [MeasurableSingletonClass 𝓧] {Φ : 𝓧 → V} {S : Set V}

omit [InnerProductSpace ℝ V] in
/-- Under the tree law of a finitary strategy that plays probability measures under which `Φ` is
integrable, continued by draws of such a law, every observation of `Φ` is integrable. -/
lemma FinitaryStrategy.integrable_law [MeasurableSpace V] [OpensMeasurableSpace V]
    [SecondCountableTopology V] (hΦ : Measurable Φ) {H : Set (Measure 𝓧)}
    (hH : ∀ μ ∈ H, IsProbabilityMeasure μ) {σ : FinitaryStrategy 𝓧} {k₀ : ℕ}
    (hσ : σ.IsValid H k₀) {ν : Measure 𝓧} [IsProbabilityMeasure ν] (hν : Integrable Φ ν) (m : ℕ)
    {n : ℕ} (hn : k₀ ≤ n) (ω : ℕ → 𝓧) (i : ℕ) :
    Integrable (fun ω' : ℕ → 𝓧 ↦ Φ (ω' i)) (σ.law ν m n ω) := by
  have hpre (n : ℕ) (ω : ℕ → 𝓧) :
      Integrable (fun ω' : ℕ → 𝓧 ↦ Φ (ω' i)) (prefixLaw ω n ν) := by
    refine (integrable_map_measure hΦ.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).1 ?_
    rw [prefixLaw, Measure.infinitePi_map_eval]
    split_ifs
    · exact integrable_dirac eNorm_lt_top
    · exact hν
  induction m generalizing n ω with
  | zero => exact hpre n ω
  | succ m ih =>
    simp only [FinitaryStrategy.law]
    split_ifs
    · exact hpre n ω
    · refine integrable_finsetSum_measure.2 fun y hy ↦ (ih (by omega) _).smul_measure ?_
      have h1 := (hH _ (hσ.stepLaw_mem n hn ω)).measure_univ
      simp only [FinitaryStrategy.stepLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        measure_univ, smul_eq_mul, mul_one] at h1
      exact ne_top_of_le_ne_top ENNReal.one_ne_top
        (h1 ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) hy)

variable [CompleteSpace V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}

/-- The finitary envelope at the root of an e-process for the conditional null is at most `1`: the
tree laws of the finitary strategies that play laws of the null of a mean are members of the
conditional null. -/
lemma finitaryEnvelope_meanNull_zero_le_one (hΦ : Measurable Φ)
    (hE : IsEProcess E Filtration.piLT (condMeanNull Φ S)) (ω : ℕ → 𝓧) :
    finitaryEnvelope (meanNull Φ S) E 0 ω ≤ 1 := by
  have hH : ∀ μ ∈ meanNull Φ S, IsProbabilityMeasure μ := fun μ hμ ↦ hμ.1
  refine iSup₂_le fun σ hσ ↦ iSup_le fun m ↦ ?_
  have hν := hσ.stepLaw_mem 0 le_rfl ω
  have := hH _ hν
  rw [← σ.lintegral_law hH hσ hν (fun n ↦ (hE.adapted n).dependsOn_of_piLT) m le_rfl ω]
  have hQ := σ.law_mem_continuationNull hH hσ hν m le_rfl ω
  rw [continuationNull_zero] at hQ
  have hQ' := mem_condMeanNull_of_mem_sequentialNull hΦ hQ
    fun i ↦ σ.integrable_law hΦ hH hσ hν.2.1 m le_rfl ω i
  simpa using (hE.isEVar_stoppedValue_of_le (σ.isStoppingTime_time hσ.measurableSet_stop m 0)
    (N := m) fun ω' ↦ by simpa using σ.time_le m 0 ω').lintegral_le_one hQ'

end TreeLaw

section Bets

variable {Φ : 𝓧 → V} {S : Set V}

/-- A bound `G - 1 ≤ ⟪λ, Φ y - z⟫` for every `z` of a set whose closure contains the points of `S`
in the affine span of the values of `Φ` on the effective domain bounds the support function by
`1 + ⟪λ, Φ y⟫ - G`. -/
lemma meanSupport_le_of_forall_le_inner {T : Set V}
    (hT : S ∩ (affineSpan ℝ (Φ '' effectiveDomain Φ S) : Set V) ⊆ closure T) {l : V} {y : 𝓧}
    {G : ℝ} (h : ∀ z ∈ T, G - 1 ≤ ⟪l, Φ y - z⟫) :
    meanSupport Φ S l ≤ ((1 + ⟪l, Φ y⟫ - G : ℝ) : EReal) := by
  refine meanSupport_le fun z hzS hzA ↦ EReal.coe_le_coe_iff.2 ?_
  have hclosed : IsClosed {z : V | ⟪l, z⟫ ≤ 1 + ⟪l, Φ y⟫ - G} :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  refine closure_minimal (fun z hz ↦ ?_) hclosed (hT ⟨hzS, hzA⟩)
  have := h z hz
  rw [inner_sub_right] at this
  simp only [mem_ofPred_eq]
  linarith

/-- The bet `0` is always a bet. -/
lemma zero_mem_meanBets : (0 : V) ∈ meanBets Φ S := fun x _ ↦
  meanSupport_le fun y _ _ ↦ by simp

variable [MeasurableSingletonClass 𝓧] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The mean of a member of a nonempty null lies in `S` and in the affine span of the values of `Φ`
on the effective domain, so the support function is not `⊥`. -/
lemma exists_mem_inter_affineSpan (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hne : (meanNull Φ S).Nonempty) :
    (S ∩ (affineSpan ℝ (Φ '' effectiveDomain Φ S) : Set V)).Nonempty := by
  obtain ⟨μ, hμ⟩ := hne
  have := hμ.1
  have hD := ae_mem_effectiveDomain hΦ hS hμ
  exact ⟨_, hμ.2.2, (affineSpan ℝ _).convex.integral_mem
    (AffineSubspace.isClosed_of_finiteDimensional _)
    (hD.mono fun x hx ↦ subset_affineSpan ℝ _ (mem_image_of_mem Φ hx)) hμ.2.1⟩

/-- With a nonempty null, the affine e-variables are finite on the effective domain. -/
lemma affineEVar_ne_top (hΦ : Measurable Φ) (hS : Convex ℝ S) (hne : (meanNull Φ S).Nonempty)
    (l : V) {x : 𝓧} (hx : x ∈ effectiveDomain Φ S) : affineEVar Φ S l x ≠ ∞ := by
  obtain ⟨z, hzS, hzA⟩ := exists_mem_inter_affineSpan hΦ hS hne
  have hσ : ((⟪l, z⟫ : ℝ) : EReal) ≤ meanSupport Φ S l := le_meanSupport hzS hzA
  rw [affineEVar_of_mem hx]
  induction h : meanSupport Φ S l using EReal.rec with
  | bot => rw [h] at hσ; exact absurd hσ (by simp)
  | top => simp
  | coe s =>
    rw [ne_eq, EReal.toENNReal_eq_top_iff, ← EReal.coe_sub]
    exact EReal.coe_ne_top _

end Bets

section CompleteClass

variable [CompleteSpace V] [StandardBorelSpace 𝓧] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {Φ : 𝓧 → V} {S : Set V} {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}

/-- **One step of the Borel domination** [Cle26b, proof of Theorem 1]: given a wealth `w` at time
`k`, measurable for the past and above the finitary envelope, a bet chosen measurably from the past
multiplies it into a wealth above the envelope at time `k + 1`, on the effective domain. The bet is
selected by [Cle26c, Corollary 3] (`MeasureTheory.exists_measurable_le_inner`), applied to the ratio
of the envelope to the wealth, which is upper semi-analytic [Cle26b, Proposition 3]. -/
lemma exists_measurable_le_mul_affineEVar (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hne : (meanNull Φ S).Nonempty) (hE : Adapted Filtration.piLT E) (k : ℕ)
    {w : (ℕ → 𝓧) → ℝ≥0∞} (hw : Measurable[Filtration.piLT k] w)
    (hWw : ∀ ω, finitaryEnvelope (meanNull Φ S) E k ω ≤ w ω) :
    ∃ l : (ℕ → 𝓧) → V, Measurable[Filtration.piLT k] l ∧ (∀ ω, l ω ∈ meanBets Φ S) ∧
      ∀ ω, w ω ≠ ∞ → ω k ∈ effectiveDomain Φ S →
        finitaryEnvelope (meanNull Φ S) E (k + 1) ω ≤ w ω * affineEVar Φ S (l ω) (ω k) := by
  classical
  let := upgradeStandardBorel 𝓧
  set W := finitaryEnvelope (meanNull Φ S) E with hW_def
  set D := effectiveDomain Φ S with hD_def
  have hDm : MeasurableSet D := measurableSet_effectiveDomain hΦ hS
  have hEm : ∀ n, Measurable (E n) := fun n ↦ (hE n).mono (Filtration.piLT.le n) le_rfl
  have hwm : Measurable w := hw.mono (Filtration.piLT.le k) le_rfl
  have hWdep : ∀ n, ∀ ω ω' : ℕ → 𝓧, (∀ i < n, ω i = ω' i) → W n ω = W n ω' := fun n ω ω' h ↦
    finitaryEnvelope_congr (fun n ↦ (hE n).dependsOn_of_piLT) h
  obtain ⟨μ₀, hμ₀⟩ := hne
  have := hμ₀.1
  have : Nonempty 𝓧 := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact IsProbabilityMeasure.ne_zero μ₀ (Measure.eq_zero_of_isEmpty μ₀)
  obtain ⟨x₀⟩ := this
  -- a countable dense subset of the feasible means
  obtain ⟨T, hTsub, hTc, hTd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    (S ∩ (affineSpan ℝ (Φ '' D) : Set V))).exists_countable_dense_subset
  -- the ratio of the envelope after one more observation to the wealth
  set B := {ω : ℕ → 𝓧 | w ω ≠ 0 ∧ w ω ≠ ∞} with hB_def
  have hBm : MeasurableSet B := (hwm (measurableSet_singleton 0).compl).inter
    (hwm (measurableSet_singleton ∞).compl)
  set g : (ℕ → 𝓧) → 𝓧 → ℝ≥0∞ := fun ω y ↦ (w ω)⁻¹ * W (k + 1) (Function.update ω k y)
    with hg_def
  set f : (ℕ → 𝓧) × (𝓧 × V) → EReal := fun q ↦
    if q ∈ B ×ˢ (D ×ˢ T) then (g q.1 q.2.1 : EReal) - (1 : ℝ) else ⊥ with hf_def
  have hf : UpperSemiAnalytic f := by
    refine UpperSemiAnalytic.ite_bot ?_ (hBm.prod (hDm.prod hTc.measurableSet))
    refine UpperSemiAnalytic.sub_const_ereal (UpperSemiAnalytic.coe_ereal ?_) 1
    exact UpperSemiAnalytic.ennreal_mul_left
      ((upperSemiAnalytic_finitaryEnvelope_meanNull hΦ hS ⟨μ₀, hμ₀⟩ hEm (k + 1)).comp_continuous
        (continuous_fst.update k (continuous_fst.comp continuous_snd)))
      (hwm.comp measurable_fst).inv
  -- the bound `f ≤ ⟪γ, Φ y - z⟫` for bets `γ` chosen with no measurability
  have hγ : ∃ γ : (ℕ → 𝓧) → V, ∀ ω (p : 𝓧 × V),
      f (ω, p) ≤ ((⟪γ ω, Φ p.1 - p.2⟫ : ℝ) : EReal) := by
    choose! bet hbet hbetle using fun ω (hω : ω ∈ B) ↦ exists_mem_meanBets_le_affineEVar hS
      (g := g ω) fun μ hμ ⟨t, ht⟩ ↦ by
        calc ∫⁻ y, g ω y ∂μ = (w ω)⁻¹ * ∫⁻ y, W (k + 1) (Function.update ω k y) ∂μ :=
              lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hω.1)
          _ ≤ (w ω)⁻¹ * w ω := by
              gcongr
              exact (lintegral_finitaryEnvelope_update_le hμ ht k ω).trans (hWw ω)
          _ = 1 := ENNReal.inv_mul_cancel hω.1 hω.2
    refine ⟨bet, fun ω ⟨y, z⟩ ↦ ?_⟩
    simp only [hf_def]
    split_ifs with hq
    swap
    · exact bot_le
    obtain ⟨hω, hy, hz⟩ := hq
    have hl := hbet ω hω
    obtain ⟨hzS, hzA⟩ := hTsub hz
    have hσz : ((⟪bet ω, z⟫ : ℝ) : EReal) ≤ meanSupport Φ S (bet ω) := le_meanSupport hzS hzA
    have hσy := hl y hy
    set s := (meanSupport Φ S (bet ω)).toReal
    have hσ : meanSupport Φ S (bet ω) = (s : EReal) :=
      (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hσy)
        (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hσz)).symm
    rw [hσ, EReal.coe_le_coe_iff] at hσz hσy
    have hle := hbetle ω hω y
    rw [affineEVar_of_mem hy, hσ, ← EReal.coe_sub, EReal.real_coe_toENNReal] at hle
    have hgfin : g ω y ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    rw [← EReal.coe_ennreal_toReal hgfin, ← EReal.coe_sub, EReal.coe_le_coe_iff, inner_sub_right]
    have := (ENNReal.toReal_le_toReal hgfin ENNReal.ofReal_ne_top).2 hle
    rw [ENNReal.toReal_ofReal (by linarith)] at this
    linarith
  obtain ⟨γ, hγ⟩ := hγ
  obtain ⟨Γ, hΓm, hΓ⟩ := exists_measurable_le_inner hf
    ((hΦ.comp measurable_fst).sub measurable_snd : Measurable fun p : 𝓧 × V ↦ Φ p.1 - p.2) hγ
  -- the selected bet, at the history truncated before `k`
  set trunc : (ℕ → 𝓧) → ℕ → 𝓧 := fun ω i ↦ if i < k then ω i else x₀ with htrunc_def
  have htrunc : ∀ ω, ∀ i < k, trunc ω i = ω i := fun ω i hi ↦ by simp [htrunc_def, hi]
  have htruncm : Measurable trunc := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    by_cases hi : i < k
    · simp only [htrunc_def, hi, ↓reduceIte]
      exact measurable_pi_apply i
    · simp only [htrunc_def, hi, ↓reduceIte]
      exact measurable_const
  have hwdep : ∀ ω ω' : ℕ → 𝓧, (∀ i < k, ω i = ω' i) → w ω = w ω' := fun ω ω' h ↦
    hw.dependsOn_of_piLT fun i hi ↦ h i hi
  have hgdep : ∀ ω y, g (trunc ω) y = g ω y := fun ω y ↦ by
    simp only [hg_def]
    rw [hwdep (trunc ω) ω (htrunc ω), hWdep (k + 1) _ _ fun i hi ↦ ?_]
    rcases eq_or_ne i k with rfl | hik
    · simp
    · simp only [Function.update_of_ne hik]
      exact htrunc ω i (by omega)
  have hBdep : ∀ ω, trunc ω ∈ B ↔ ω ∈ B := fun ω ↦ by
    simp only [hB_def, mem_ofPred_eq, hwdep (trunc ω) ω (htrunc ω)]
  set l : (ℕ → 𝓧) → V := fun ω ↦ if ω ∈ B then Γ (trunc ω) else 0 with hl_def
  -- the bound at a history in `B`, for every observation of the effective domain
  have hbound : ∀ ω ∈ B, ∀ y ∈ D,
      g ω y ≠ ∞ ∧ meanSupport Φ S (l ω) ≤ ((1 + ⟪l ω, Φ y⟫ - (g ω y).toReal : ℝ) : EReal) := by
    intro ω hω y hy
    have h1 : ∀ z ∈ T, f (trunc ω, (y, z)) = (g ω y : EReal) - (1 : ℝ) := fun z hz ↦ by
      have hq : (trunc ω, (y, z)) ∈ B ×ˢ (D ×ˢ T) := ⟨(hBdep ω).2 hω, hy, hz⟩
      simp only [hf_def, hq, ↓reduceIte, hgdep]
    have hfin : g ω y ≠ ∞ := by
      obtain ⟨z₀, hz₀⟩ := exists_mem_inter_affineSpan hΦ hS ⟨μ₀, hμ₀⟩
      have hz₀T : z₀ ∈ closure T := hTd hz₀
      obtain ⟨z, hz⟩ : T.Nonempty := by
        by_contra hT
        rw [not_nonempty_iff_eq_empty] at hT
        rw [hT, closure_empty] at hz₀T
        exact hz₀T
      intro htop
      have := hΓ (trunc ω) (y, z)
      rw [h1 z hz, htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at this
      exact (EReal.coe_lt_top _).not_ge this
    refine ⟨hfin, ?_⟩
    simp only [hl_def, hω, ↓reduceIte]
    refine meanSupport_le_of_forall_le_inner hTd fun z hz ↦ ?_
    have := hΓ (trunc ω) (y, z)
    rw [h1 z hz, ← EReal.coe_ennreal_toReal hfin, ← EReal.coe_sub, EReal.coe_le_coe_iff] at this
    exact this
  refine ⟨l, ?_, fun ω ↦ ?_, fun ω hwω hωk ↦ ?_⟩
  · -- the bet only depends on the observations before `k`
    refine Filtration.measurable_piLT_of_dependsOn (Measurable.ite hBm
      (hΓm.comp htruncm) measurable_const) fun ω ω' h ↦ ?_
    have h' : ∀ i < k, ω i = ω' i := fun i hi ↦ h i hi
    have htr : trunc ω = trunc ω' := funext fun i ↦ by
      simp only [htrunc_def]
      split_ifs with hi
      · exact h' i hi
      · rfl
    simp only [hl_def, hB_def, mem_ofPred_eq, hwdep ω ω' h', htr]
  · -- it is a bet
    by_cases hω : ω ∈ B
    · intro y hy
      obtain ⟨hfin, hσ⟩ := hbound ω hω y hy
      exact hσ.trans (EReal.coe_le_coe_iff.2 (by linarith [ENNReal.toReal_nonneg (a := g ω y)]))
    · simp only [hl_def, hω, ↓reduceIte]
      exact zero_mem_meanBets
  · -- the envelope after one more observation is below the new wealth
    have hωupd : Function.update ω k (ω k) = ω := Function.update_eq_self k ω
    by_cases hw0 : w ω = 0
    · -- a history of wealth `0` has envelope `0`, and so do its extensions
      have h0 : W k ω = 0 := nonpos_iff_eq_zero.1 ((hWw ω).trans_eq hw0)
      obtain ⟨μ, hμ, ⟨t, ht⟩, hμk⟩ := exists_mem_meanNull_of_mem_effectiveDomain hωk
      have hμt := eq_sum_smul_dirac_of_measure_compl_eq_zero ht
      have hkt : ω k ∈ t := by
        by_contra hkt
        exact hμk (measure_mono_null (singleton_subset_iff.2 (by simpa using hkt)) ht)
      have hz := finitaryEnvelope_update_eq_zero (E := E) h0 (by rwa [hμt] at hμ) hkt hμk
      rw [hωupd] at hz
      exact (le_of_eq hz).trans zero_le
    · have hω : ω ∈ B := ⟨hw0, hwω⟩
      obtain ⟨hfin, hσ⟩ := hbound ω hω (ω k) hωk
      have hgle : g ω (ω k) ≤ affineEVar Φ S (l ω) (ω k) := by
        rw [affineEVar_of_mem hωk, ← ENNReal.ofReal_toReal hfin, ← EReal.toENNReal_coe
          (x := ENNReal.ofReal _), EReal.coe_ennreal_ofReal]
        refine EReal.toENNReal_le_toENNReal ?_
        calc ((max (g ω (ω k)).toReal 0 : ℝ) : EReal) = (((1 + ⟪l ω, Φ (ω k)⟫ : ℝ) -
              (1 + ⟪l ω, Φ (ω k)⟫ - (g ω (ω k)).toReal) : ℝ) : EReal) := by
                rw [max_eq_left ENNReal.toReal_nonneg]
                ring_nf
          _ ≤ ((1 + ⟪l ω, Φ (ω k)⟫ : ℝ) : EReal) - meanSupport Φ S (l ω) := by
                rw [EReal.coe_sub]
                exact EReal.sub_le_sub le_rfl hσ
      calc W (k + 1) ω = w ω * g ω (ω k) := by
            simp only [hg_def, hωupd]
            rw [← mul_assoc, ENNReal.mul_inv_cancel hw0 hwω, one_mul]
        _ ≤ w ω * affineEVar Φ S (l ω) (ω k) := by gcongr

/-- **The complete class theorem for conditional mean constraints** [Cle26b, Theorem 1]: if the
null of a mean in a convex set `S` is nonempty, an adapted process is an e-process for the
conditional null exactly when it is below, everywhere, the wealth of bets chosen measurably from
the past. With an empty null every adapted process is an e-process, while the wealth is `1` at
time `0`, so the nonemptiness is needed. -/
lemma isEProcess_condMeanNull_iff (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hne : (meanNull Φ S).Nonempty) (hE : Adapted Filtration.piLT E) :
    IsEProcess E Filtration.piLT (condMeanNull Φ S) ↔
      ∃ l : ℕ → (ℕ → 𝓧) → V, (∀ k, Measurable[Filtration.piLT k] (l k)) ∧
        (∀ k ω, l k ω ∈ meanBets Φ S) ∧ ∀ n ω, E n ω ≤ affineWealth Φ S l n ω := by
  refine ⟨fun h ↦ ?_, fun ⟨l, hl, hlm, hle⟩ ↦
    (isEProcess_affineWealth hΦ hS hl hlm).mono hE fun n ω ↦ hle n ω⟩
  classical
  let := upgradeStandardBorel 𝓧
  set W := finitaryEnvelope (meanNull Φ S) E with hW_def
  set D := effectiveDomain Φ S with hD_def
  choose! next hnext_meas hnext_bet hnext_le using
    fun k (w : (ℕ → 𝓧) → ℝ≥0∞) (hw : Measurable[Filtration.piLT k] w)
      (hWw : ∀ ω, W k ω ≤ w ω) ↦ exists_measurable_le_mul_affineEVar hΦ hS hne hE k hw hWw
  -- the wealths, round by round, and the bets chosen from them
  let wseq : ℕ → (ℕ → 𝓧) → ℝ≥0∞ := fun n ↦ Nat.rec (motive := fun _ ↦ (ℕ → 𝓧) → ℝ≥0∞)
    (fun _ ↦ 1) (fun k wk ω ↦ if ∀ j < k + 1, ω j ∈ D then
      wk ω * affineEVar Φ S (next k wk ω) (ω k) else ∞) n
  set l : ℕ → (ℕ → 𝓧) → V := fun k ↦ next k (wseq k) with hl_def
  have hw0 : wseq 0 = fun _ ↦ 1 := rfl
  have hwsucc (k : ℕ) : wseq (k + 1) = fun ω ↦ if ∀ j < k + 1, ω j ∈ D then
      wseq k ω * affineEVar Φ S (l k ω) (ω k) else ∞ := rfl
  have hinv (k : ℕ) : Measurable[Filtration.piLT k] (wseq k) ∧ (∀ ω, W k ω ≤ wseq k ω) ∧
      ∀ ω, (∀ j < k, ω j ∈ D) → wseq k ω ≠ ∞ := by
    induction k with
    | zero =>
      refine ⟨by rw [hw0]; exact measurable_const, fun ω ↦ ?_, fun ω _ ↦ by simp [hw0]⟩
      rw [hw0]
      exact finitaryEnvelope_meanNull_zero_le_one hΦ h ω
    | succ k ih =>
      obtain ⟨hm, hle, hfin⟩ := ih
      have hlm : Measurable[Filtration.piLT k] (l k) := hnext_meas k _ hm hle
      have hmono := (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).mono k.le_succ
      refine ⟨?_, fun ω ↦ ?_, fun ω hD ↦ ?_⟩
      · rw [hwsucc]
        have hD : MeasurableSet[Filtration.piLT (k + 1)]
            {ω : ℕ → 𝓧 | ∀ j < k + 1, ω j ∈ D} := by
          simp_rw [Set.ofPred_forall]
          exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦
            Filtration.measurable_piLT_apply hj (measurableSet_effectiveDomain hΦ hS)
        exact Measurable.ite hD ((hm.mono hmono le_rfl).mul
          ((measurable_affineEVar_uncurry hΦ hS).comp ((hlm.mono hmono le_rfl).prodMk
            (Filtration.measurable_piLT_apply k.lt_succ_self)))) measurable_const
      · rw [hwsucc]
        dsimp only
        split_ifs with hD
        · exact hnext_le k _ hm hle ω (hfin ω fun j hj ↦ hD j (by omega))
            (hD k k.lt_succ_self)
        · exact le_top
      · rw [hwsucc]
        dsimp only
        split_ifs
        exact ENNReal.mul_ne_top (hfin ω fun j hj ↦ hD j (by omega))
          (affineEVar_ne_top hΦ hS hne _ (hD k k.lt_succ_self))
  have hwealth (k : ℕ) : wseq k = affineWealth Φ S l k := by
    induction k with
    | zero =>
      funext ω
      simp [hw0]
    | succ k ih =>
      funext ω
      rw [hwsucc]
      dsimp only
      split_ifs with hD
      · rw [ih, affineWealth_succ hD]
      · push Not at hD
        obtain ⟨j, hj, hjD⟩ := hD
        rw [affineWealth_of_notMem hj hjD]
  obtain ⟨s, p, hP⟩ := exists_sum_smul_dirac_mem_meanNull hne
  refine ⟨l, fun k ↦ hnext_meas k _ (hinv k).1 (hinv k).2.1,
    fun k ω ↦ hnext_bet k _ (hinv k).1 (hinv k).2.1 ω, fun n ω ↦ ?_⟩
  calc E n ω ≤ W n ω := le_finitaryEnvelope hP n ω
    _ ≤ wseq n ω := (hinv n).2.1 ω
    _ = affineWealth Φ S l n ω := congrFun (hwealth n) ω

end CompleteClass

end ProbabilityTheory
