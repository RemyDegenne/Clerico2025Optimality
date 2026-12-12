/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Clerico2025Optimality.ForLMLExplore.EValues.MeanNull.Basic
public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.EValues.TestSupermartingale.SequentialNull
public import LMLExplore.Order.Filter.CompleteClass
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The conditional null of a mean in a set, and predictable products of affine e-variables

Observe a sequence `ω : ℕ → 𝓧`, with the filtration `Filtration.piLT` of the past: at time `k` the
observations `ω 0, …, ω (k - 1)` have been made. For a statistic `Φ : 𝓧 → V` and a set `S ⊆ V`,
the conditional null `ProbabilityTheory.condMeanNull Φ S` is the set of probability measures under
which every `Φ (ω k)` is integrable and has its conditional mean given the past in `S`, almost
surely [Cle26b, §2]. For `𝓧 ⊆ [0, 1]`, `Φ` the inclusion and `S = {m}`, it is the null `H_m^∞` of
a constant conditional mean [Cle25, §6.3].

A bettor who chooses, before each round `k`, a bet `λ k ω` from the past multiplies its wealth by
the affine e-variable of that bet (`ProbabilityTheory.affineEVar`). The wealth
`ProbabilityTheory.affineWealth Φ S λ n ω` is the product of the first `n` factors while the path
stays in the effective domain, and `∞` once it leaves it: this is the convention `0 · ∞ = ∞` of
[Cle26b, §4], under which an affine factor `∞` off the effective domain makes the wealth infinite
even after a factor `0`.

Under the conditional null the path stays in the effective domain, where the wealth is the product
of the affine e-variables, so the wealth is a test supermartingale [Cle26b, Lemma 3]. The proof goes
through the sequential null of the one-step null `meanNull Φ S` (LMLExplore's
`ProbabilityTheory.sequentialNull`): on a standard Borel space, the conditional null is the set of
its members under which every `Φ (ω k)` is integrable. The complete class theorem
[Cle26b, Theorem 1] and the maximality for an equality constraint [Cle26b, Corollary 1] are in
`SequentialCompleteClass.lean`.

## Main definitions

* `ProbabilityTheory.condMeanNull Φ S`: the conditional null of a mean of `Φ` in `S`.
* `ProbabilityTheory.affineWealth Φ S λ`: the wealth of the predictable bets `λ`.

## Main statements

* `ProbabilityTheory.condMeanNull_eq_sequentialNull_inter`: on a standard Borel space, the
  conditional null is the set of the members of the sequential null of the null of a mean under
  which every observation of `Φ` is integrable.
* `ProbabilityTheory.isTestSupermartingale_affineWealth`,
  `ProbabilityTheory.isTestSupermartingale_affineWealth_condMeanNull`,
  `ProbabilityTheory.isEProcess_affineWealth`: [Cle26b, Lemma 3], the wealth of predictable bets is
  a test supermartingale and an e-process.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

/-- The conditional null of a mean in a set: the probability measures on `ℕ → 𝓧` under which
every `Φ (ω k)` is integrable with conditional mean in `S` given the observations before `k`,
almost surely [Cle26b, §2]. -/
def condMeanNull (Φ : 𝓧 → V) (S : Set V) : Set (Measure (ℕ → 𝓧)) :=
  {P | IsProbabilityMeasure P ∧ ∀ k, Integrable (fun ω : ℕ → 𝓧 ↦ Φ (ω k)) P ∧
    ∀ᵐ ω ∂P, (P[fun ω' : ℕ → 𝓧 ↦ Φ (ω' k) | Filtration.piLT k]) ω ∈ S}

open Classical in
/-- The wealth of predictable bets `λ` against the null of a mean in a set: the product of the
affine e-variables `affineEVar Φ S (λ k ω) (ω k)` for `k < n` while the path stays in the
effective domain, and `∞` once it leaves it [Cle26b, §4]. -/
noncomputable def affineWealth (Φ : 𝓧 → V) (S : Set V) (l : ℕ → (ℕ → 𝓧) → V) (n : ℕ)
    (ω : ℕ → 𝓧) : ℝ≥0∞ :=
  if ∀ k < n, ω k ∈ effectiveDomain Φ S then
    ∏ k ∈ Finset.range n, affineEVar Φ S (l k ω) (ω k)
  else ∞

section Wealth

omit [CompleteSpace V]

variable {Φ : 𝓧 → V} {S : Set V} {l : ℕ → (ℕ → 𝓧) → V} {n : ℕ} {ω : ℕ → 𝓧}

lemma affineWealth_of_forall_mem (h : ∀ k < n, ω k ∈ effectiveDomain Φ S) :
    affineWealth Φ S l n ω = ∏ k ∈ Finset.range n, affineEVar Φ S (l k ω) (ω k) := by
  unfold affineWealth
  split_ifs
  rfl

lemma affineWealth_of_notMem {k : ℕ} (hk : k < n) (h : ω k ∉ effectiveDomain Φ S) :
    affineWealth Φ S l n ω = ∞ := by
  unfold affineWealth
  split_ifs with h'
  · exact absurd (h' k hk) h
  · rfl

@[simp]
lemma affineWealth_zero : affineWealth Φ S l 0 ω = 1 := by
  simp [affineWealth]

/-- On a path that stays in the effective domain, one more round multiplies the wealth by the
affine e-variable of the bet of that round. -/
lemma affineWealth_succ (h : ∀ k < n + 1, ω k ∈ effectiveDomain Φ S) :
    affineWealth Φ S l (n + 1) ω = affineWealth Φ S l n ω * affineEVar Φ S (l n ω) (ω n) := by
  rw [affineWealth_of_forall_mem h, affineWealth_of_forall_mem fun k hk ↦ h k (by omega),
    Finset.prod_range_succ]

end Wealth

section Measurability

omit [CompleteSpace V]

variable [MeasurableSpace V] [OpensMeasurableSpace V] {Φ : 𝓧 → V} {S : Set V}

/-- The support function is measurable: as a supremum of continuous linear forms, it is lower
semicontinuous. -/
lemma measurable_meanSupport (Φ : 𝓧 → V) (S : Set V) : Measurable (meanSupport Φ S) := by
  have : LowerSemicontinuous fun l ↦ meanSupport Φ S l := by
    simp_rw [meanSupport_def]
    exact lowerSemicontinuous_biSup fun y _ ↦
      (continuous_coe_real_ereal.comp (continuous_id.inner continuous_const)).lowerSemicontinuous
  exact this.measurable

variable [MeasurableSingletonClass 𝓧] [FiniteDimensional ℝ V] [BorelSpace V]

/-- The affine e-variables are jointly measurable in the bet and the observation. -/
lemma measurable_affineEVar_uncurry (hΦ : Measurable Φ) (hS : Convex ℝ S) :
    Measurable fun p : V × 𝓧 ↦ affineEVar Φ S p.1 p.2 := by
  classical
  simp_rw [affineEVar_def, sub_eq_add_neg]
  refine Measurable.ite ((measurableSet_effectiveDomain hΦ hS).preimage measurable_snd) ?_
    measurable_const
  refine measurable_ereal_toENNReal.comp (measurable_add.comp (Measurable.prodMk ?_ ?_))
  · exact (measurable_const.add (measurable_fst.inner (hΦ.comp measurable_snd))).coe_real_ereal
  · exact continuous_neg.measurable.comp ((measurable_meanSupport Φ S).comp measurable_fst)

variable {l : ℕ → (ℕ → 𝓧) → V}

/-- The affine factor of round `k` is measurable at every later time of the filtration of the
past, for bets chosen measurably from the past. -/
lemma measurable_affineEVar_comp (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hl : ∀ k, Measurable[Filtration.piLT k] (l k)) {k n : ℕ} (hkn : k < n) :
    Measurable[Filtration.piLT n] fun ω ↦ affineEVar Φ S (l k ω) (ω k) :=
  (measurable_affineEVar_uncurry hΦ hS).comp
    (((hl k).mono (Filtration.piLT.mono hkn.le) le_rfl).prodMk
      (Filtration.measurable_piLT_apply hkn))

/-- The wealth of bets chosen measurably from the past is adapted to the filtration of the
past. -/
lemma adapted_affineWealth (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hl : ∀ k, Measurable[Filtration.piLT k] (l k)) :
    Adapted Filtration.piLT (affineWealth Φ S l) := by
  intro n
  have hD : MeasurableSet[Filtration.piLT n]
      {ω : ℕ → 𝓧 | ∀ k < n, ω k ∈ effectiveDomain Φ S} := by
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun hk ↦
      Filtration.measurable_piLT_apply hk (measurableSet_effectiveDomain hΦ hS)
  exact Measurable.ite hD (Finset.measurable_prod _ fun k hk ↦
    measurable_affineEVar_comp hΦ hS hl (Finset.mem_range.1 hk)) measurable_const

end Measurability

section TestSupermartingale

omit [CompleteSpace V]

variable [MeasurableSingletonClass 𝓧] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Φ : 𝓧 → V} {S : Set V} {l : ℕ → (ℕ → 𝓧) → V}

/-- Under a member of the sequential null of the null of a mean in a convex set, the observations
stay in the effective domain almost surely, by [Cle26b, Lemma 1] applied to their conditional
laws. -/
lemma ae_forall_mem_effectiveDomain (hΦ : Measurable Φ) (hS : Convex ℝ S) {P : Measure (ℕ → 𝓧)}
    (hP : P ∈ sequentialNull (fun _ _ ↦ meanNull Φ S) (fun k ω ↦ ω k) Filtration.piLT) :
    ∀ᵐ ω ∂P, ∀ k, ω k ∈ effectiveDomain Φ S := by
  refine ae_all_iff.2 fun k ↦ ?_
  obtain ⟨κ, hκ, hκS⟩ := exists_hasCondLaw_of_mem_sequentialNull hP k
  have hD := measurableSet_effectiveDomain hΦ hS
  have hf : Measurable fun x : 𝓧 ↦ (effectiveDomain Φ S)ᶜ.indicator (1 : 𝓧 → ℝ≥0∞) x :=
    measurable_one.indicator hD.compl
  have h := hκ.lintegral_comp (fun _ x ↦ (effectiveDomain Φ S)ᶜ.indicator 1 x)
    (hf.comp measurable_snd)
  have hL : ∫⁻ ω, (effectiveDomain Φ S)ᶜ.indicator (1 : 𝓧 → ℝ≥0∞) (ω k) ∂P = 0 := by
    rw [h, lintegral_congr_ae (g := fun _ ↦ 0) ?_, lintegral_zero]
    filter_upwards [hκS] with ω hω
    rw [lintegral_indicator_one hD.compl]
    exact measure_eq_zero_iff_ae_notMem.2
      ((ae_mem_effectiveDomain hΦ hS hω).mono fun x hx hx' ↦ hx' hx)
  filter_upwards [(lintegral_eq_zero_iff (f := fun ω : ℕ → 𝓧 ↦
    (effectiveDomain Φ S)ᶜ.indicator (1 : 𝓧 → ℝ≥0∞) (ω k))
    (hf.comp (measurable_pi_apply k))).1 hL] with ω hω
  by_contra hωD
  simp [Set.indicator_of_mem (Set.mem_compl hωD)] at hω

/-- **Predictable affine wealths are test supermartingales** [Cle26b, Lemma 3]: for bets chosen
measurably from the past, the wealth `affineWealth Φ S λ` is a test supermartingale for the
sequential null of the null of a mean in a convex set, with the filtration of the past. Under its
members the path stays in the effective domain, where the wealth is the product of the affine
e-variables [Cle26b, Lemma 2]. -/
lemma isTestSupermartingale_affineWealth (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hl : ∀ k, Measurable[Filtration.piLT k] (l k)) (hlm : ∀ k ω, l k ω ∈ meanBets Φ S) :
    IsTestSupermartingale (affineWealth Φ S l) Filtration.piLT
      (sequentialNull (fun _ _ ↦ meanNull Φ S) (fun k ω ↦ ω k) Filtration.piLT) := by
  have hprod := isTestSupermartingale_prod_sequentialNull (S₁ := fun _ _ ↦ meanNull Φ S)
    (X := fun k (ω : ℕ → 𝓧) ↦ ω k) (ℱ := Filtration.piLT)
    (r := fun k ω ↦ affineEVar Φ S (l k ω))
    (fun k ↦ Filtration.measurable_piLT_apply k.lt_succ_self)
    (fun k ↦ (measurable_affineEVar_uncurry hΦ hS).comp
      (((hl k).comp measurable_fst).prodMk measurable_snd))
    (fun k ω ↦ isEVar_affineEVar hΦ hS (hlm k ω))
  refine ⟨hprod.toIsENNSupermartingale.congr (adapted_affineWealth hΦ hS hl) fun n ↦ ?_,
    fun P hP ↦ ?_⟩
  · refine eventually_quasiSure_iff.2 fun P hP ↦ ?_
    filter_upwards [ae_forall_mem_effectiveDomain hΦ hS hP] with ω hω
    exact (affineWealth_of_forall_mem fun k _ ↦ hω k).symm
  · have := isProbabilityMeasure_of_mem_sequentialNull hP
    simp

/-- **Predictable affine wealths are e-processes** for the sequential null of the null of a mean in
a convex set [Cle26b, Lemma 3]. -/
lemma isEProcess_affineWealth_sequentialNull (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hl : ∀ k, Measurable[Filtration.piLT k] (l k)) (hlm : ∀ k ω, l k ω ∈ meanBets Φ S) :
    IsEProcess (affineWealth Φ S l) Filtration.piLT
      (sequentialNull (fun _ _ ↦ meanNull Φ S) (fun k ω ↦ ω k) Filtration.piLT) :=
  (isTestSupermartingale_affineWealth hΦ hS hl hlm).isEProcess

end TestSupermartingale

section CondMeanNull

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Φ : 𝓧 → V} {S : Set V}

/-- A member of the sequential null of the null of a mean under which every observation of `Φ` is
integrable is a member of the conditional null: the conditional expectation of `Φ (ω k)` is the
mean of its conditional law. -/
lemma mem_condMeanNull_of_mem_sequentialNull (hΦ : Measurable Φ) {P : Measure (ℕ → 𝓧)}
    (hP : P ∈ sequentialNull (fun _ _ ↦ meanNull Φ S) (fun k ω ↦ ω k) Filtration.piLT)
    (hint : ∀ k, Integrable (fun ω : ℕ → 𝓧 ↦ Φ (ω k)) P) : P ∈ condMeanNull Φ S := by
  have := isProbabilityMeasure_of_mem_sequentialNull hP
  refine ⟨this, fun k ↦ ⟨hint k, ?_⟩⟩
  obtain ⟨κ, hκ, hκS⟩ := exists_hasCondDistrib_of_mem_sequentialNull hP k
  have := hκ.isSFiniteKernel
  filter_upwards [hκ.condExp_id_ae_eq_integral ((Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).le k)
    hΦ.stronglyMeasurable (hint k), hκS] with ω h₁ h₂
  rw [h₁]
  exact h₂.2.2

/-- On a standard Borel space, the conditional null is contained in the sequential null of the
null of a mean: the conditional distribution of each observation given the past has its mean in
`S`, almost surely. -/
lemma condMeanNull_subset_sequentialNull [StandardBorelSpace 𝓧] (hΦ : Measurable Φ) :
    condMeanNull Φ S ⊆
      sequentialNull (fun _ _ ↦ meanNull Φ S) (fun k ω ↦ ω k) Filtration.piLT := by
  rintro P ⟨hP, hk⟩
  rcases isEmpty_or_nonempty 𝓧 with h𝓧 | h𝓧
  · exact absurd (Measure.eq_zero_of_isEmpty P) (IsProbabilityMeasure.ne_zero P)
  refine mem_sequentialNull_iff.2 ⟨hP, fun k ↦ ⟨_, hasCondDistrib_piLT_condDistrib P k, ?_⟩⟩
  obtain ⟨hint, hmean⟩ := hk k
  have hκ := hasCondDistrib_piLT_condDistrib P k
  have hm := (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).le k
  filter_upwards [hκ.ae_integrable_id hm hΦ.stronglyMeasurable hint,
    hκ.condExp_id_ae_eq_integral hm hΦ.stronglyMeasurable hint, hmean] with ω h₁ h₂ h₃
  exact ⟨inferInstance, h₁, h₂ ▸ h₃⟩

/-- On a standard Borel space, the conditional null is the set of the members of the sequential
null of the null of a mean under which every observation of `Φ` is integrable. -/
lemma condMeanNull_eq_sequentialNull_inter [StandardBorelSpace 𝓧] (hΦ : Measurable Φ) :
    condMeanNull Φ S =
      sequentialNull (fun _ _ ↦ meanNull Φ S) (fun k ω ↦ ω k) Filtration.piLT ∩
        {P | ∀ k, Integrable (fun ω : ℕ → 𝓧 ↦ Φ (ω k)) P} :=
  Set.Subset.antisymm (fun _ hP ↦ ⟨condMeanNull_subset_sequentialNull hΦ hP, fun k ↦ (hP.2 k).1⟩)
    fun _ hP ↦ mem_condMeanNull_of_mem_sequentialNull hΦ hP.1 hP.2

variable [StandardBorelSpace 𝓧] {l : ℕ → (ℕ → 𝓧) → V}

/-- **Predictable affine wealths are test supermartingales for the conditional null**
[Cle26b, Lemma 3]. -/
lemma isTestSupermartingale_affineWealth_condMeanNull (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hl : ∀ k, Measurable[Filtration.piLT k] (l k)) (hlm : ∀ k ω, l k ω ∈ meanBets Φ S) :
    IsTestSupermartingale (affineWealth Φ S l) Filtration.piLT (condMeanNull Φ S) :=
  have h := isTestSupermartingale_affineWealth hΦ hS hl hlm
  ⟨h.toIsENNSupermartingale.anti_set (condMeanNull_subset_sequentialNull hΦ),
    fun P hP ↦ h.lintegral_zero_le P (condMeanNull_subset_sequentialNull hΦ hP)⟩

/-- **Predictable affine wealths are e-processes for the conditional null** [Cle26b, Lemma 3]. -/
lemma isEProcess_affineWealth (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hl : ∀ k, Measurable[Filtration.piLT k] (l k)) (hlm : ∀ k ω, l k ω ∈ meanBets Φ S) :
    IsEProcess (affineWealth Φ S l) Filtration.piLT (condMeanNull Φ S) :=
  (isTestSupermartingale_affineWealth_condMeanNull hΦ hS hl hlm).isEProcess

end CondMeanNull

end ProbabilityTheory
