/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.TestSupermartingale.SequentialNull
public import LMLExplore.Probability.Kernel.CondLaw
public import LMLExplore.Probability.Process.Filtration

/-!
# Continuation nulls, finitary strategies and their tree laws

Observe a sequence `ω : ℕ → 𝓧` with the filtration `Filtration.piLT` of the past, against a one-step
null `H` of laws on `𝓧`. Its sequential null
`sequentialNull (fun _ _ ↦ H) (fun i ω ↦ ω i) Filtration.piLT` is the set of the laws under which
every observation has a conditional distribution given the past in `H`. After a history `ω` of
length `n`, the *continuation null* `ProbabilityTheory.continuationNull H n ω` is the set of the
laws that agree almost surely with `ω` before `n` and whose conditional laws are in `H` from round
`n` on; after the empty history it is the sequential null.

A *finitary strategy* (`ProbabilityTheory.FinitaryStrategy`) chooses at each round, from the past,
a finitely supported law of the next observation, and whether to stop. Its value for a process `E`,
with at most `m` more rounds (`ProbabilityTheory.FinitaryStrategy.value`), is a finite recursion
with no measure on sequences: `E` where it stops, and otherwise the mean, under the law it plays,
of its values after one more observation. This file builds the law of the finite tree that the
strategy describes (`ProbabilityTheory.FinitaryStrategy.law`, continued by independent observations
of a fixed law once it stops), shows that it continues the history in `H` when the strategy plays
laws of `H`, and that the value is the mean of `E` at a bounded stopping time under it. These are
the laws of finite trees of [Cle26b, Lemmas 12–13], for any one-step null, and the finitely
supported continuations over which the envelope of `Envelope.lean` is taken [Cle26b, §4].

## Main definitions

* `ProbabilityTheory.continuationNull H n ω`: the laws that continue the history `ω` of length `n`
  with conditional laws in `H`.
* `ProbabilityTheory.prefixLaw ω n ν`: the law of the sequence equal to `ω` before `n`, with
  independent coordinates of law `ν` from `n` on.
* `ProbabilityTheory.FinitaryStrategy`: the finitary strategies; `FinitaryStrategy.IsValid σ H k`:
  the strategy plays laws of `H` from round `k` on, from the past.
* `ProbabilityTheory.FinitaryStrategy.value`, `ProbabilityTheory.FinitaryStrategy.time`,
  `ProbabilityTheory.FinitaryStrategy.law`: the value of a strategy, its stopping time and its tree
  law.

## Main statements

* `ProbabilityTheory.sum_smul_mem_continuationNull`: a finite mixture, under a law of `H`, of laws
  that continue the history updated with each point of its support, continues the history.
* `ProbabilityTheory.FinitaryStrategy.law_mem_continuationNull`: [Cle26b, Lemmas 12–13], the tree
  law of a valid strategy continues the history in `H`; after the empty history, it is a member of
  the sequential null.
* `ProbabilityTheory.FinitaryStrategy.isStoppingTime_time`,
  `ProbabilityTheory.FinitaryStrategy.lintegral_law`: the time of a valid strategy is a bounded
  stopping time of the past, and its value is the mean of the process at that time under its tree
  law.

## Implementation notes

The conditional distributions of a finite mixture `∑ y ∈ s, p y • Q y` are built round by round:
before round `n`, the Dirac mass at the history; at round `n`, the law `∑ y ∈ s, p y • δ y`; after
round `n`, on the paths through `y`, the kernel of `Q y`, which a finite sum of
`ProbabilityTheory.Kernel.piecewise` makes measurable for the past. The proofs go through the
set-integral form `ProbabilityTheory.HasCondLaw` of conditional laws.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

section ContinuationNull

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {H : Set (Measure 𝓧)} {n : ℕ} {ω : ℕ → 𝓧}

/-- The continuation null of a one-step null `H` after a history `ω` of length `n`: the
probability measures on sequences that agree almost surely with `ω` before `n` and under which,
from round `n` on, every observation has a conditional distribution given the past in `H`. -/
def continuationNull (H : Set (Measure 𝓧)) (n : ℕ) (ω : ℕ → 𝓧) : Set (Measure (ℕ → 𝓧)) :=
  {Q | Q ∈ sequentialNull (fun i _ ↦ {μ | n ≤ i → μ ∈ H}) (fun i ω' ↦ ω' i) Filtration.piLT ∧
    ∀ᵐ ω' ∂Q, ∀ i < n, ω' i = ω i}

/-- After the empty history, the continuation null is the sequential null. -/
lemma continuationNull_zero (ω : ℕ → 𝓧) :
    continuationNull H 0 ω = sequentialNull (fun _ _ ↦ H) (fun i ω' ↦ ω' i) Filtration.piLT := by
  ext Q
  simp [continuationNull]

/-- The members of a continuation null are probability measures. -/
lemma isProbabilityMeasure_of_mem_continuationNull {Q : Measure (ℕ → 𝓧)}
    (hQ : Q ∈ continuationNull H n ω) : IsProbabilityMeasure Q :=
  isProbabilityMeasure_of_mem_sequentialNull hQ.1

/-- The law of the sequence equal to `ω` before `n`, with independent coordinates of law `ν` from
`n` on. -/
noncomputable def prefixLaw (ω : ℕ → 𝓧) (n : ℕ) (ν : Measure 𝓧) : Measure (ℕ → 𝓧) :=
  Measure.infinitePi fun i ↦ if i < n then Measure.dirac (ω i) else ν

instance (ω : ℕ → 𝓧) (n : ℕ) (ν : Measure 𝓧) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (prefixLaw ω n ν) := by
  have : ∀ i, IsProbabilityMeasure (if i < n then Measure.dirac (ω i) else ν) := fun i ↦ by
    split_ifs <;> infer_instance
  unfold prefixLaw
  infer_instance

variable [MeasurableSingletonClass 𝓧]

/-- The sequence equal to `ω` before `n` and with independent coordinates of a law `ν ∈ H` from
`n` on continues `ω` in `H`. -/
lemma prefixLaw_mem_continuationNull {ν : Measure 𝓧} [IsProbabilityMeasure ν] (hν : ν ∈ H) :
    prefixLaw ω n ν ∈ continuationNull H n ω := by
  have : ∀ i, IsProbabilityMeasure (if i < n then Measure.dirac (ω i) else ν) := fun i ↦ by
    split_ifs <;> infer_instance
  refine ⟨infinitePi_mem_sequentialNull fun i ↦ Eventually.of_forall fun _ (hi : n ≤ i) ↦ ?_, ?_⟩
  · simpa [not_lt.2 hi] using hν
  · refine ae_all_iff.2 fun i ↦ ?_
    by_cases hi : i < n
    · have h : ∀ᵐ x ∂(prefixLaw ω n ν).map (fun ω' ↦ ω' i), x = ω i := by
        rw [prefixLaw, Measure.infinitePi_map_eval]
        simp only [hi, ↓reduceIte]
        rw [ae_dirac_eq]
        exact Filter.eventually_pure.2 rfl
      filter_upwards [ae_of_ae_map (measurable_pi_apply i).aemeasurable h] with ω' h' _ using h'
    · exact Eventually.of_forall fun _ h ↦ absurd h hi

/-- **Finite mixtures of continuations.** If `P = ∑ y ∈ s, p y • δ y` is a probability measure in
`H` and, for every `y ∈ s`, `Q y` continues the history `ω` updated with `y` at round `n`, then the
mixture `∑ y ∈ s, p y • Q y` continues `ω` from round `n`: its conditional law at round `n` is `P`,
and after round `n` that of `Q y` on the paths through `y`. -/
lemma sum_smul_mem_continuationNull {s : Finset 𝓧} {p : 𝓧 → ℝ≥0∞}
    (hP : ∑ y ∈ s, p y • Measure.dirac y ∈ H) (hp : ∑ y ∈ s, p y = 1)
    {Q : 𝓧 → Measure (ℕ → 𝓧)}
    (hQ : ∀ y ∈ s, Q y ∈ continuationNull H (n + 1) (Function.update ω n y)) :
    ∑ y ∈ s, p y • Q y ∈ continuationNull H n ω := by
  classical
  have hprob : ∀ y ∈ s, IsProbabilityMeasure (Q y) := fun y hy ↦
    isProbabilityMeasure_of_mem_continuationNull (hQ y hy)
  set R := ∑ y ∈ s, p y • Q y with hR
  have hint (F : (ℕ → 𝓧) → ℝ≥0∞) : ∫⁻ ω', F ω' ∂R = ∑ y ∈ s, p y * ∫⁻ ω', F ω' ∂Q y := by
    rw [hR, lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure, smul_eq_mul]
  have hRprob : IsProbabilityMeasure R := by
    constructor
    have h := hint fun _ ↦ 1
    simp only [lintegral_const, one_mul] at h
    rw [h, ← hp]
    exact Finset.sum_congr rfl fun y hy ↦ by
      have := hprob y hy
      rw [measure_univ, mul_one]
  have hae {F : (ℕ → 𝓧) → Prop} (hF : ∀ y ∈ s, ∀ᵐ ω' ∂Q y, F ω') : ∀ᵐ ω' ∂R, F ω' := by
    rw [hR, ae_finsetSum_measure_iff]
    exact fun y hy ↦ Measure.ae_smul_measure (hF y hy) _
  have hpre : ∀ y ∈ s, ∀ᵐ ω' ∂Q y, (∀ i < n, ω' i = ω i) ∧ ω' n = y := fun y hy ↦
    (hQ y hy).2.mono fun ω' h ↦ ⟨fun i hi ↦ by
      rw [h i (by omega), Function.update_of_ne (by omega)], by
      rw [h n (Nat.lt_succ_self n), Function.update_self]⟩
  have hpreR : ∀ᵐ ω' ∂R, ∀ i < n, ω' i = ω i := hae fun y hy ↦ (hpre y hy).mono fun _ h ↦ h.1
  refine ⟨mem_sequentialNull_iff.2 ⟨hRprob, fun i ↦ ?_⟩, hpreR⟩
  have hm := (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).le i
  have hX : AEMeasurable (fun ω' : ℕ → 𝓧 ↦ ω' i) R := (measurable_pi_apply i).aemeasurable
  rcases lt_trichotomy i n with hi | rfl | hi
  · -- before round `n`, the observation is almost surely `ω i`
    refine ⟨@Kernel.const _ _ (Filtration.piLT i) _ (Measure.dirac (ω i)),
      (hasCondDistrib_id_iff_hasCondLaw hm hX).2 ⟨fun g hg ↦ ?_⟩,
      Eventually.of_forall fun _ (h : n ≤ i) ↦ absurd h (not_le.2 hi)⟩
    simp only [Kernel.const_apply, lintegral_dirac]
    exact lintegral_congr_ae (hpreR.mono fun ω' h ↦ by dsimp only; rw [h i hi])
  · -- at round `i`, the conditional law is `P`
    have : IsProbabilityMeasure (∑ y ∈ s, p y • Measure.dirac y) := ⟨by simp [hp]⟩
    refine ⟨@Kernel.const _ _ (Filtration.piLT i) _ (∑ y ∈ s, p y • Measure.dirac y),
      (hasCondDistrib_id_iff_hasCondLaw hm hX).2 ⟨fun g hg ↦ ?_⟩,
      Eventually.of_forall fun _ _ ↦ hP⟩
    have hdep (y : 𝓧) (ω' : ℕ → 𝓧) (h : ∀ j < i, ω' j = ω j) : g ω' y = g ω y :=
      (hg.comp (measurable_prodMk_right (m := Filtration.piLT i))).dependsOn_of_piLT
        fun j hj ↦ h j hj
    simp only [Kernel.const_apply, lintegral_finsetSum_measure, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul]
    have hR' : ∫⁻ ω', ∑ y ∈ s, p y * g ω' y ∂R = ∑ y ∈ s, p y * g ω y := by
      have : (fun ω' ↦ ∑ y ∈ s, p y * g ω' y) =ᵐ[R] fun _ ↦ ∑ y ∈ s, p y * g ω y :=
        hpreR.mono fun ω' h ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hdep y ω' h]
      rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
    rw [hR', hint]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have := hprob y hy
    have : (fun ω' : ℕ → 𝓧 ↦ g ω' (ω' i)) =ᵐ[Q y] fun _ ↦ g ω y :=
      (hpre y hy).mono fun ω' h ↦ by dsimp only; rw [h.2, hdep y ω' h.1]
    rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
  · -- after round `n`, the conditional law is that of `Q y` on the paths through `y`
    choose! κy hκy hκyH using fun y hy ↦
      exists_hasCondDistrib_of_mem_sequentialNull (hQ y hy).1 i
    have hA (y : 𝓧) : MeasurableSet[Filtration.piLT i] {ω' : ℕ → 𝓧 | ω' n = y} :=
      Filtration.measurable_piLT_apply (X := fun _ : ℕ ↦ 𝓧) hi (measurableSet_singleton y)
    let κ : Kernel[Filtration.piLT i] (ℕ → 𝓧) 𝓧 :=
      Kernel.sum fun y : s ↦ Kernel.piecewise (hA y) (κy y) 0
    have hκs : ∀ y : s, IsSFiniteKernel (Kernel.piecewise (hA y) (κy y) 0) := fun y ↦ by
      have := hprob y y.prop
      have := (hκy y y.prop).isSFiniteKernel
      infer_instance
    have : IsSFiniteKernel κ := Kernel.isSFiniteKernel_sum (hκs := hκs)
    have hκ : ∀ y ∈ s, ∀ ω' : ℕ → 𝓧, ω' n = y → κ ω' = κy y ω' := by
      intro y hy ω' hω'
      rw [Kernel.sum_apply, Measure.sum_fintype, Finset.sum_eq_single ⟨y, hy⟩]
      · simp [Kernel.piecewise_apply, hω']
      · intro b _ hb
        have : ω' n ≠ b := fun h ↦ hb (Subtype.ext (h.symm.trans hω'))
        simp [Kernel.piecewise_apply, this]
      · simp
    refine ⟨κ, (hasCondDistrib_id_iff_hasCondLaw hm hX).2 ⟨fun g hg ↦ ?_⟩,
      hae fun y hy ↦ ?_⟩
    · rw [hint, hint]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have := hprob y hy
      rw [(hκy y hy).hasCondLaw.lintegral_comp g hg]
      congr 1
      exact lintegral_congr_ae ((hpre y hy).mono fun ω' h ↦ by
        dsimp only
        rw [hκ y hy ω' h.2])
    · filter_upwards [hpre y hy, hκyH y hy] with ω' h h' _
      rw [hκ y hy ω' h.2]
      exact h' (by omega)

end ContinuationNull

/-! ### Finitary strategies -/

/-- A finitary strategy on sequences in `𝓧`: at each round `n`, after the history `ω`, the
finitely supported law `∑ y ∈ support n ω, weight n ω y • δ y` of the next observation, and the set
`stop n` of the histories after which it stops. -/
structure FinitaryStrategy (𝓧 : Type*) where
  /-- The support of the law of the next observation. -/
  support : ℕ → (ℕ → 𝓧) → Finset 𝓧
  /-- The weights of the law of the next observation. -/
  weight : ℕ → (ℕ → 𝓧) → 𝓧 → ℝ≥0∞
  /-- The histories after which the strategy stops at round `n`. -/
  stop : ℕ → Set (ℕ → 𝓧)

namespace FinitaryStrategy

section Value

variable {𝓧 : Type*} {σ : FinitaryStrategy 𝓧} {m : ℕ} {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}

open scoped Classical in
/-- The value for a process `E` of a finitary strategy at round `n` after the history `ω`, with at
most `m` more rounds: `E n ω` if it stops there or if `m = 0`, and otherwise the mean, under the
law it plays, of its values after one more observation. -/
noncomputable def value (σ : FinitaryStrategy 𝓧) (E : ℕ → (ℕ → 𝓧) → ℝ≥0∞) :
    ℕ → ℕ → (ℕ → 𝓧) → ℝ≥0∞
  | 0, n, ω => E n ω
  | m + 1, n, ω => if ω ∈ σ.stop n then E n ω else
      ∑ y ∈ σ.support n ω, σ.weight n ω y * value σ E m (n + 1) (Function.update ω n y)

@[simp]
lemma value_zero (n : ℕ) (ω : ℕ → 𝓧) : σ.value E 0 n ω = E n ω := by
  simp [value]

lemma value_succ_of_mem {n : ℕ} {ω : ℕ → 𝓧} (h : ω ∈ σ.stop n) :
    σ.value E (m + 1) n ω = E n ω := by
  simp [value, h]

lemma value_succ_of_notMem {n : ℕ} {ω : ℕ → 𝓧} (h : ω ∉ σ.stop n) :
    σ.value E (m + 1) n ω =
      ∑ y ∈ σ.support n ω, σ.weight n ω y * σ.value E m (n + 1) (Function.update ω n y) := by
  simp [value, h]

open scoped Classical in
/-- The stopping time of a finitary strategy from round `n`, with at most `m` more rounds: the
first round `j ≥ n` at which it stops, or `n + m`. -/
noncomputable def time (σ : FinitaryStrategy 𝓧) : ℕ → ℕ → (ℕ → 𝓧) → ℕ
  | 0, n, _ => n
  | m + 1, n, ω => if ω ∈ σ.stop n then n else time σ m (n + 1) ω

lemma le_time (σ : FinitaryStrategy 𝓧) (m n : ℕ) (ω : ℕ → 𝓧) : n ≤ σ.time m n ω := by
  induction m generalizing n with
  | zero => simp [time]
  | succ m ih =>
    simp only [time]
    split_ifs
    · exact le_rfl
    · exact (Nat.le_succ n).trans (ih (n + 1))

lemma time_le (σ : FinitaryStrategy 𝓧) (m n : ℕ) (ω : ℕ → 𝓧) : σ.time m n ω ≤ n + m := by
  induction m generalizing n with
  | zero => simp [time]
  | succ m ih =>
    simp only [time]
    split_ifs
    · omega
    · have := ih (n + 1)
      omega

end Value

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {H : Set (Measure 𝓧)} {σ : FinitaryStrategy 𝓧}
  {k m : ℕ} {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}

/-- The law of the observation of round `n` that a finitary strategy plays after `ω`. -/
noncomputable def stepLaw (σ : FinitaryStrategy 𝓧) (n : ℕ) (ω : ℕ → 𝓧) : Measure 𝓧 :=
  ∑ y ∈ σ.support n ω, σ.weight n ω y • Measure.dirac y

/-- A finitary strategy is valid for a one-step null `H` from round `k` when its data at round `n`
only depend on the observations before `n`, its stopping sets are measurable for the past, and it
plays laws in `H` from round `k` on. -/
structure IsValid (σ : FinitaryStrategy 𝓧) (H : Set (Measure 𝓧)) (k : ℕ) : Prop where
  /-- The support at round `n` only depends on the observations before `n`. -/
  dependsOn_support : ∀ n, DependsOn (σ.support n) (Iio n)
  /-- The weights at round `n` only depend on the observations before `n`. -/
  dependsOn_weight : ∀ n, DependsOn (σ.weight n) (Iio n)
  /-- The stopping set at round `n` is measurable for the observations before `n`. -/
  measurableSet_stop : ∀ n, MeasurableSet[Filtration.piLT n] (σ.stop n)
  /-- From round `k` on, the strategy plays laws in `H`. -/
  stepLaw_mem : ∀ n, k ≤ n → ∀ ω, σ.stepLaw n ω ∈ H

/-- The time of a strategy whose stopping sets are measurable for the past is a stopping time of
the filtration of the past. -/
lemma isStoppingTime_time (hσ : ∀ n, MeasurableSet[Filtration.piLT n] (σ.stop n)) (m n : ℕ) :
    IsStoppingTime Filtration.piLT fun ω ↦ (σ.time m n ω : WithTop ℕ) := by
  intro j
  simp only [Nat.cast_withTop, WithTop.coe_le_coe]
  induction m generalizing n with
  | zero =>
    simp only [time]
    by_cases h : n ≤ j
    · simp [h]
    · simp [h]
  | succ m ih =>
    by_cases hnj : n ≤ j
    · have heq : {ω : ℕ → 𝓧 | σ.time (m + 1) n ω ≤ j} =
          σ.stop n ∪ ((σ.stop n)ᶜ ∩ {ω | σ.time m (n + 1) ω ≤ j}) := by
        ext ω
        by_cases hω : ω ∈ σ.stop n <;> simp [time, hω, hnj]
      rw [heq]
      exact (Filtration.piLT.mono hnj _ (hσ n)).union
        ((Filtration.piLT.mono hnj _ (hσ n)).compl.inter (ih (n + 1)))
    · have heq : {ω : ℕ → 𝓧 | σ.time (m + 1) n ω ≤ j} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le (not_le.1 hnj) (σ.le_time _ _ ω)
      rw [heq]
      exact @MeasurableSet.empty _ (Filtration.piLT j)

variable [MeasurableSingletonClass 𝓧]

open scoped Classical in
/-- The tree law of a finitary strategy from round `n` after the history `ω`, with at most `m` more
rounds: the law of the sequence equal to `ω` before `n`, whose observations are drawn from the laws
the strategy plays until it stops, and then independently from `ν`. -/
noncomputable def law (σ : FinitaryStrategy 𝓧) (ν : Measure 𝓧) :
    ℕ → ℕ → (ℕ → 𝓧) → Measure (ℕ → 𝓧)
  | 0, n, ω => prefixLaw ω n ν
  | m + 1, n, ω => if ω ∈ σ.stop n then prefixLaw ω n ν else
      ∑ y ∈ σ.support n ω, σ.weight n ω y • law σ ν m (n + 1) (Function.update ω n y)

/-- The tree law of a valid strategy from round `n ≥ k` continues the history in `H`. -/
lemma law_mem_continuationNull (hH : ∀ μ ∈ H, IsProbabilityMeasure μ) (hσ : σ.IsValid H k)
    {ν : Measure 𝓧} [IsProbabilityMeasure ν] (hν : ν ∈ H) (m : ℕ) {n : ℕ} (hn : k ≤ n)
    (ω : ℕ → 𝓧) : σ.law ν m n ω ∈ continuationNull H n ω := by
  induction m generalizing n ω with
  | zero => exact prefixLaw_mem_continuationNull hν
  | succ m ih =>
    simp only [law]
    split_ifs
    · exact prefixLaw_mem_continuationNull hν
    · refine sum_smul_mem_continuationNull (hσ.stepLaw_mem n hn ω) ?_
        fun y _ ↦ ih (by omega) _
      have := (hH _ (hσ.stepLaw_mem n hn ω)).measure_univ
      simpa [stepLaw] using this

/-- The value of a valid strategy is the mean of the process at its stopping time under its tree
law. -/
lemma lintegral_law (hH : ∀ μ ∈ H, IsProbabilityMeasure μ) (hσ : σ.IsValid H k)
    {ν : Measure 𝓧} [IsProbabilityMeasure ν] (hν : ν ∈ H)
    (hE : ∀ n, DependsOn (E n) (Iio n)) (m : ℕ) {n : ℕ} (hn : k ≤ n) (ω : ℕ → 𝓧) :
    ∫⁻ ω', E (σ.time m n ω') ω' ∂(σ.law ν m n ω) = σ.value E m n ω := by
  induction m generalizing n ω with
  | zero =>
    have h := law_mem_continuationNull hH hσ hν 0 hn ω
    have := isProbabilityMeasure_of_mem_continuationNull h
    simp only [time, value_zero]
    rw [lintegral_congr_ae (h.2.mono fun ω' h' ↦ hE n fun j hj ↦ h' j hj)]
    simp
  | succ m ih =>
    have h := law_mem_continuationNull hH hσ hν (m + 1) hn ω
    have := isProbabilityMeasure_of_mem_continuationNull h
    have hstop : ∀ᵐ ω' ∂(σ.law ν (m + 1) n ω), (ω' ∈ σ.stop n ↔ ω ∈ σ.stop n) :=
      h.2.mono fun ω' h' ↦ (hσ.measurableSet_stop n).dependsOn_of_piLT h'
    by_cases hω : ω ∈ σ.stop n
    · have htime : ∀ᵐ ω' ∂(σ.law ν (m + 1) n ω), E (σ.time (m + 1) n ω') ω' = E n ω := by
        filter_upwards [hstop, h.2] with ω' h₁ h₂
        simp only [time, h₁.2 hω, ↓reduceIte]
        exact hE n fun j hj ↦ h₂ j hj
      rw [lintegral_congr_ae htime, value_succ_of_mem hω]
      simp
    · rw [value_succ_of_notMem hω]
      simp only [law, hω, ↓reduceIte, lintegral_finsetSum_measure, lintegral_smul_measure,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hy := law_mem_continuationNull hH hσ hν m (n := n + 1) (by omega)
        (Function.update ω n y)
      rw [← ih (by omega)]
      congr 1
      refine lintegral_congr_ae (hy.2.mono fun ω' h' ↦ ?_)
      have : ω' ∉ σ.stop n := fun h'' ↦ hω (((hσ.measurableSet_stop n).dependsOn_of_piLT
        fun j hj ↦ (h' j (by omega)).trans (Function.update_of_ne (by omega) _ _)).1 h'')
      simp only [time, this, ↓reduceIte]

end FinitaryStrategy

end ProbabilityTheory
