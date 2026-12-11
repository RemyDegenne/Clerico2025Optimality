/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Clerico2025Optimality.ForLMLExplore.EValues.EProcess.TreeLaw
public import LMLExplore.EValues.EProcess.Basic

/-!
# The finitary envelope of a process, and the domination of e-processes by predictable products

Observe a sequence `ω : ℕ → 𝓧` with the filtration `Filtration.piLT` of the past, against a one-step
null `H` of probability measures on `𝓧`. The *finitary envelope*
`ProbabilityTheory.finitaryEnvelope H E k ω` of a process `E` after a history `ω` of length `k` is
the largest value of a finitary strategy that plays laws of `H` from round `k` on
(`EValues/EProcess/TreeLaw.lean`): the largest mean of `E` at a
bounded stopping time under a law that continues `ω` with finitely supported conditional laws in
`H` [Cle26b, §4]. It only depends on the observations before `k`, it dominates `E k`, and at the
root it is at most `1` when `E` has mean at most `1` at every bounded stopping time under the
sequential null of `H`. *Grafting* finitely many strategies below a finitely supported law of `H`
shows that the mean of the envelope after one more observation, under such a law, is at most the
current envelope [Cle26b, proof of Lemma 4].

From there, a one-step complete class gives a sequential one. If every point of `𝓧` is charged by a
finitely supported member of `H` (C), and every function with mean at most `1` under these members
is below a member of a set `G` of finite functions (F), then the ratio of two consecutive envelopes
is below a member of `G`, and every such `E` is dominated, at every time and on every path, by a
product of members of `G` chosen from the past
(`ProbabilityTheory.exists_le_prod_of_forall_lintegral_le_one`). This is the pathwise half of
[Cle26b, Theorem 1], for any one-step null. The members are chosen by the axiom of choice, with no
measurability in the past.

## Main definitions

* `ProbabilityTheory.finitaryEnvelope H E k ω`: the envelope.
* `ProbabilityTheory.FinitaryStrategy.const`: the strategy that always plays one law.
* `ProbabilityTheory.FinitaryStrategy.graft`: the strategy that plays a finitely supported law at
  round `k`, and then a strategy for each point of its support.

## Main statements

* `ProbabilityTheory.finitaryEnvelope_congr`, `ProbabilityTheory.le_finitaryEnvelope`,
  `ProbabilityTheory.finitaryEnvelope_zero_le_one`: the envelope only depends on the past,
  dominates the process, and is at most `1` at the root.
* `ProbabilityTheory.sum_mul_finitaryEnvelope_update_le`: grafting [Cle26b, proof of Lemma 4].
* `ProbabilityTheory.finitaryEnvelope_update_eq_zero`,
  `ProbabilityTheory.sum_mul_finitaryEnvelope_update_div_le_one`: after a history of envelope `0`,
  the envelope stays `0` at the charged points; otherwise, the ratio of consecutive envelopes has
  mean at most `1` under the finitely supported laws of `H`.
* `ProbabilityTheory.exists_le_prod_of_forall_lintegral_le_one`,
  `ProbabilityTheory.IsEProcess.exists_le_prod_of_finitary`: [Cle26b, proof of Theorem 1], the
  domination by predictable products of members of a one-step complete class.

## Implementation notes

The envelope is taken over finitely supported continuations only, as in LMLExplore's
`EValues/SubGaussian/SequentialCompleteClass.lean`, whose private envelope is the case of the
one-sided sub-Gaussian null. It is all the domination uses, so the equality of suprema
[Cle26b, Lemma 14, Corollary 2] is not needed. A strategy is a finite tree given by its data at
each round, not a measure on sequences: its value is a finite sum, and grafting is the combination
of the data of the strategies on the paths through each point of the support, with no measure
theory. The tree laws of `TreeLaw.lean` connect the values to the means of the process under the
sequential null.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

namespace FinitaryStrategy

section Graft

variable {𝓧 : Type*} {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞} {k : ℕ} {s : Finset 𝓧} {p : 𝓧 → ℝ≥0∞}

/-- The strategy that plays the law `∑ y ∈ s, p y • δ y` at every round and never stops. -/
noncomputable def const (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞) : FinitaryStrategy 𝓧 where
  support _ _ := s
  weight _ _ := p
  stop _ := ∅

open scoped Classical in
/-- **Grafting.** The strategy that plays `∑ y ∈ s, p y • δ y` at round `k`, and then, after the
observation `y`, the strategy `σ y` for at most `M y` more rounds; it stops at once after an
observation outside `s`. -/
noncomputable def graft (k : ℕ) (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞) (σ : 𝓧 → FinitaryStrategy 𝓧)
    (M : 𝓧 → ℕ) : FinitaryStrategy 𝓧 where
  support n ω := if n ≤ k then s else (σ (ω k)).support n ω
  weight n ω := if n ≤ k then p else (σ (ω k)).weight n ω
  stop n := {ω | k < n ∧ (ω k ∉ s ∨ ω ∈ (σ (ω k)).stop n ∨ k + 1 + M (ω k) ≤ n)}

/-- On the paths through `y ∈ s` at round `k`, the graft has the value of `σ y`. -/
lemma value_graft_of_apply_eq {σ : 𝓧 → FinitaryStrategy 𝓧} {M : 𝓧 → ℕ} {y : 𝓧} (hy : y ∈ s)
    (j : ℕ) {n : ℕ} {ω : ℕ → 𝓧} (hωk : ω k = y) (hkn : k < n) (hj : n + j = k + 1 + M y)
    {j' : ℕ} (hj' : j ≤ j') :
    (graft k s p σ M).value E j' n ω = (σ y).value E j n ω := by
  have hstop : ∀ {n : ℕ} {ω : ℕ → 𝓧}, ω k = y → k < n →
      (ω ∈ (graft k s p σ M).stop n ↔ ω ∈ (σ y).stop n ∨ k + 1 + M y ≤ n) := by
    intro n ω hωk hkn
    simp [graft, hωk, hkn, hy]
  induction j generalizing n ω j' with
  | zero =>
    have hstop' : ω ∈ (graft k s p σ M).stop n := (hstop hωk hkn).2 (Or.inr (by omega))
    rcases j' with _ | j'
    · simp
    · rw [value_succ_of_mem hstop', value_zero]
  | succ j ih =>
    obtain ⟨j', rfl⟩ : ∃ j'', j' = j'' + 1 := ⟨j' - 1, by omega⟩
    by_cases hω : ω ∈ (σ y).stop n
    · rw [value_succ_of_mem ((hstop hωk hkn).2 (Or.inl hω)), value_succ_of_mem hω]
    · have hω' : ω ∉ (graft k s p σ M).stop n := fun h ↦
        ((hstop hωk hkn).1 h).elim hω (by omega)
      rw [value_succ_of_notMem hω', value_succ_of_notMem hω]
      simp only [graft, not_le.2 hkn, ↓reduceIte, hωk]
      refine Finset.sum_congr rfl fun z _ ↦ congrArg _ ?_
      exact ih (by rw [Function.update_of_ne hkn.ne, hωk]) (by omega) (by omega) (by omega)

/-- The value of the graft at round `k` is the mean, under `∑ y ∈ s, p y • δ y`, of the values of
the strategies `σ y` after `y`. -/
lemma value_graft (σ : 𝓧 → FinitaryStrategy 𝓧) (M : 𝓧 → ℕ) (ω : ℕ → 𝓧) :
    (graft k s p σ M).value E (s.sup M + 1) k ω =
      ∑ y ∈ s, p y * (σ y).value E (M y) (k + 1) (Function.update ω k y) := by
  have hω : ω ∉ (graft k s p σ M).stop k := by simp [graft]
  rw [value_succ_of_notMem hω]
  simp only [graft, le_rfl, ↓reduceIte]
  refine Finset.sum_congr rfl fun y hy ↦ congrArg _ ?_
  exact value_graft_of_apply_eq hy (M y) (Function.update_self _ _ _) (Nat.lt_succ_self k)
    (by omega) (Finset.le_sup hy)

end Graft

end FinitaryStrategy

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {H : Set (Measure 𝓧)} {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
  {k m n : ℕ} {ω ω' : ℕ → 𝓧} {s : Finset 𝓧} {p : 𝓧 → ℝ≥0∞}

namespace FinitaryStrategy

variable {σ : FinitaryStrategy 𝓧}

/-- The value of a valid strategy after a history only depends on the observations before the
current round. -/
lemma value_congr (hσ : σ.IsValid H k) (hE : ∀ n, DependsOn (E n) (Iio n)) (m : ℕ)
    (h : ∀ i < n, ω i = ω' i) : σ.value E m n ω = σ.value E m n ω' := by
  induction m generalizing n ω ω' with
  | zero => exact hE n fun i hi ↦ h i hi
  | succ m ih =>
    have hstop : ω ∈ σ.stop n ↔ ω' ∈ σ.stop n :=
      (hσ.measurableSet_stop n).dependsOn_of_piLT h
    by_cases hω : ω ∈ σ.stop n
    · rw [value_succ_of_mem hω, value_succ_of_mem (hstop.1 hω)]
      exact hE n fun i hi ↦ h i hi
    · rw [value_succ_of_notMem hω, value_succ_of_notMem (mt hstop.2 hω),
        hσ.dependsOn_support n fun i hi ↦ h i hi, hσ.dependsOn_weight n fun i hi ↦ h i hi]
      refine Finset.sum_congr rfl fun y _ ↦ congrArg _ (ih fun i hi ↦ ?_)
      rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
      · rw [Function.update_of_ne hi.ne, Function.update_of_ne hi.ne, h i hi]
      · rw [Function.update_self, Function.update_self]

/-- The constant strategy of a law of `H` is valid from every round. -/
lemma isValid_const (hP : ∑ y ∈ s, p y • Measure.dirac y ∈ H) (k : ℕ) :
    (const s p).IsValid H k where
  dependsOn_support _ := (dependsOn_const _).mono (empty_subset _)
  dependsOn_weight _ := (dependsOn_const _).mono (empty_subset _)
  measurableSet_stop n := @MeasurableSet.empty _ (Filtration.piLT n)
  stepLaw_mem _ _ _ := hP

variable [MeasurableSingletonClass 𝓧]

/-- Grafting strategies valid from round `k + 1` below a law of `H` gives a strategy valid from
round `k`. -/
lemma isValid_graft (hP : ∑ y ∈ s, p y • Measure.dirac y ∈ H) {σ : 𝓧 → FinitaryStrategy 𝓧}
    (hσ : ∀ y, (σ y).IsValid H (k + 1)) (M : 𝓧 → ℕ) : (graft k s p σ M).IsValid H k where
  dependsOn_support n ω ω' h := by
    simp only [graft]
    split_ifs with hn
    · rfl
    · rw [h k (not_le.1 hn)]
      exact (hσ _).dependsOn_support n h
  dependsOn_weight n ω ω' h := by
    simp only [graft]
    split_ifs with hn
    · rfl
    · rw [h k (not_le.1 hn)]
      exact (hσ _).dependsOn_weight n h
  measurableSet_stop n := by
    classical
    by_cases hn : k < n
    · have hk : Measurable[Filtration.piLT n] fun ω : ℕ → 𝓧 ↦ ω k :=
        Filtration.measurable_piLT_apply (X := fun _ : ℕ ↦ 𝓧) hn
      have heq : (graft k s p σ M).stop n = (fun ω : ℕ → 𝓧 ↦ ω k) ⁻¹' (↑s)ᶜ ∪
          ⋃ y ∈ s, (fun ω : ℕ → 𝓧 ↦ ω k) ⁻¹' {y} ∩
            ((σ y).stop n ∪ {_ω | k + 1 + M y ≤ n}) := by
        ext ω
        simp only [graft, mem_ofPred_eq, mem_union, mem_preimage, mem_compl_iff,
          Finset.mem_coe, mem_iUnion, mem_inter_iff, mem_singleton_iff, exists_prop, hn,
          true_and]
        by_cases hω : ω k ∈ s
        · simp only [hω, not_true_eq_false, false_or]
          exact ⟨fun h ↦ ⟨ω k, hω, rfl, h⟩, fun ⟨y, _, hy, h⟩ ↦ hy ▸ h⟩
        · simp [hω]
      rw [heq]
      refine (hk (s.measurableSet.compl)).union (Finset.measurableSet_biUnion _ fun y _ ↦
        (hk (measurableSet_singleton y)).inter ((hσ y).measurableSet_stop n |>.union ?_))
      by_cases h : k + 1 + M y ≤ n
      · simp only [h, ofPred_true]
        exact @MeasurableSet.univ _ (Filtration.piLT n)
      · simp only [h, ofPred_false]
        exact @MeasurableSet.empty _ (Filtration.piLT n)
    · have heq : (graft k s p σ M).stop n = ∅ := by
        ext ω
        simp [graft, hn]
      rw [heq]
      exact @MeasurableSet.empty _ (Filtration.piLT n)
  stepLaw_mem n hn ω := by
    simp only [stepLaw, graft]
    split_ifs with h
    · exact hP
    · exact (hσ _).stepLaw_mem n (by omega) ω

end FinitaryStrategy

/-! ### The finitary envelope -/

/-- The finitary envelope of a process `E` for a one-step null `H` after a history `ω` of length
`k`: the largest value of a finitary strategy valid for `H` from round `k`, that is, the largest
mean of `E` at a bounded stopping time under a law that continues `ω` with finitely supported
conditional laws in `H` [Cle26b, §4]. -/
noncomputable def finitaryEnvelope (H : Set (Measure 𝓧)) (E : ℕ → (ℕ → 𝓧) → ℝ≥0∞) (k : ℕ)
    (ω : ℕ → 𝓧) : ℝ≥0∞ :=
  ⨆ (σ : FinitaryStrategy 𝓧) (_ : σ.IsValid H k) (m : ℕ), σ.value E m k ω

/-- The value of a valid strategy is at most the envelope. -/
lemma FinitaryStrategy.value_le_finitaryEnvelope {σ : FinitaryStrategy 𝓧} (hσ : σ.IsValid H k)
    (m : ℕ) (ω : ℕ → 𝓧) : σ.value E m k ω ≤ finitaryEnvelope H E k ω :=
  le_iSup₂_of_le σ hσ (le_iSup (fun m ↦ σ.value E m k ω) m)

/-- The envelope after a history only depends on the observations before the current round. -/
lemma finitaryEnvelope_congr (hE : ∀ n, DependsOn (E n) (Iio n)) (h : ∀ i < k, ω i = ω' i) :
    finitaryEnvelope H E k ω = finitaryEnvelope H E k ω' := by
  simp only [finitaryEnvelope]
  exact iSup_congr fun σ ↦ iSup_congr fun hσ ↦ iSup_congr fun m ↦ σ.value_congr hσ hE m h

/-- The envelope dominates the process, as soon as `H` has a finitely supported member. -/
lemma le_finitaryEnvelope (hP : ∑ y ∈ s, p y • Measure.dirac y ∈ H) (k : ℕ) (ω : ℕ → 𝓧) :
    E k ω ≤ finitaryEnvelope H E k ω := by
  simpa using (FinitaryStrategy.const s p).value_le_finitaryEnvelope
    (FinitaryStrategy.isValid_const hP k) 0 ω (E := E)

variable [MeasurableSingletonClass 𝓧]

/-- **Grafting** [Cle26b, proof of Lemma 4]: the mean of the envelope after one more observation,
under a finitely supported law `∑ y ∈ s, p y • δ y` of `H`, is at most the current envelope. -/
lemma sum_mul_finitaryEnvelope_update_le (hP : ∑ y ∈ s, p y • Measure.dirac y ∈ H) (k : ℕ)
    (ω : ℕ → 𝓧) :
    ∑ y ∈ s, p y * finitaryEnvelope H E (k + 1) (Function.update ω k y) ≤
      finitaryEnvelope H E k ω := by
  classical
  let St := {q : FinitaryStrategy 𝓧 × ℕ // q.1.IsValid H (k + 1)}
  let val : 𝓧 → St → ℝ≥0∞ := fun y q ↦ q.val.1.value E q.val.2 (k + 1) (Function.update ω k y)
  have hW (y : 𝓧) : p y * finitaryEnvelope H E (k + 1) (Function.update ω k y) =
      ⨆ g : 𝓧 → St, p y * val y (g y) := by
    have : finitaryEnvelope H E (k + 1) (Function.update ω k y) = ⨆ q : St, val y q :=
      le_antisymm (iSup₂_le fun σ hσ ↦ iSup_le fun m ↦ le_iSup_of_le ⟨(σ, m), hσ⟩ le_rfl)
        (iSup_le fun q ↦ q.val.1.value_le_finitaryEnvelope q.property q.val.2 _)
    rw [this, ENNReal.mul_iSup]
    exact le_antisymm (iSup_le fun q ↦ le_iSup_of_le (fun _ ↦ q) le_rfl)
      (iSup_le fun g ↦ le_iSup_of_le (g y) le_rfl)
  simp_rw [hW]
  rw [ENNReal.finsetSum_iSup fun g₁ g₂ ↦ ⟨fun y ↦ if val y (g₁ y) ≤ val y (g₂ y) then g₂ y
    else g₁ y, fun y ↦ by
      dsimp only
      split_ifs with h
      · exact ⟨by gcongr, le_rfl⟩
      · exact ⟨le_rfl, by gcongr; exact le_of_not_ge h⟩⟩]
  refine iSup_le fun g ↦ ?_
  rw [← FinitaryStrategy.value_graft (fun y ↦ (g y).val.1) (fun y ↦ (g y).val.2) ω]
  exact FinitaryStrategy.value_le_finitaryEnvelope
    (FinitaryStrategy.isValid_graft hP (fun y ↦ (g y).property) _) _ ω

/-- After a history whose envelope is `0`, the envelope stays `0` after one more observation of a
point charged by a finitely supported law of `H`. -/
lemma finitaryEnvelope_update_eq_zero (h0 : finitaryEnvelope H E k ω = 0)
    (hP : ∑ y ∈ s, p y • Measure.dirac y ∈ H) {y : 𝓧} (hy : y ∈ s) (hpy : p y ≠ 0) :
    finitaryEnvelope H E (k + 1) (Function.update ω k y) = 0 := by
  have h := (sum_mul_finitaryEnvelope_update_le (E := E) hP k ω).trans_eq h0
  have := (Finset.single_le_sum (f := fun z ↦ p z * finitaryEnvelope H E (k + 1)
    (Function.update ω k z)) (fun z _ ↦ zero_le) hy).trans h
  exact (mul_eq_zero.1 (nonpos_iff_eq_zero.1 this)).resolve_left hpy

/-- **One step of the domination** [Cle26b, proof of Lemma 4]: when the envelope after a history
is neither `0` nor `∞`, the ratio of the envelope after one more observation to the current one has
mean at most `1` under every finitely supported law of `H`. -/
lemma sum_mul_finitaryEnvelope_update_div_le_one (h0 : finitaryEnvelope H E k ω ≠ 0)
    (htop : finitaryEnvelope H E k ω ≠ ∞) (hP : ∑ y ∈ s, p y • Measure.dirac y ∈ H) :
    ∑ y ∈ s, p y * (finitaryEnvelope H E (k + 1) (Function.update ω k y) /
      finitaryEnvelope H E k ω) ≤ 1 := by
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  calc (∑ y ∈ s, p y * finitaryEnvelope H E (k + 1) (Function.update ω k y)) *
        (finitaryEnvelope H E k ω)⁻¹
      ≤ finitaryEnvelope H E k ω * (finitaryEnvelope H E k ω)⁻¹ := by
        gcongr
        exact sum_mul_finitaryEnvelope_update_le hP k ω
    _ = 1 := ENNReal.mul_inv_cancel h0 htop

/-- The envelope of a process at the root is at most `1` when the process has mean at most `1` at
every bounded stopping time under every member of the sequential null of `H`: the tree laws of the
finitary strategies are such members. -/
lemma finitaryEnvelope_zero_le_one (hH : ∀ μ ∈ H, IsProbabilityMeasure μ)
    (hE : ∀ n, DependsOn (E n) (Iio n))
    (hvalid : ∀ Q ∈ sequentialNull (fun _ _ ↦ H) (fun i ω ↦ ω i) Filtration.piLT,
      ∀ τ : (ℕ → 𝓧) → WithTop ℕ, IsStoppingTime Filtration.piLT τ → ∀ N : ℕ,
        (∀ ω, τ ω ≤ N) → ∫⁻ ω, stoppedValue E τ ω ∂Q ≤ 1) (ω : ℕ → 𝓧) :
    finitaryEnvelope H E 0 ω ≤ 1 := by
  refine iSup₂_le fun σ hσ ↦ iSup_le fun m ↦ ?_
  have hν := hσ.stepLaw_mem 0 le_rfl ω
  have := hH _ hν
  rw [← σ.lintegral_law hH hσ hν hE m le_rfl ω]
  have hQ := σ.law_mem_continuationNull hH hσ hν m le_rfl ω
  rw [continuationNull_zero] at hQ
  simpa using hvalid _ hQ _ (σ.isStoppingTime_time hσ.measurableSet_stop m 0) m
    fun ω' ↦ by simpa using σ.time_le m 0 ω'

/-! ### Domination by predictable products -/

/-- **Domination by predictable products** [Cle26b, proof of Theorem 1]. Let `H` be a one-step null
of probability measures on `𝓧` and `G` a set of finite functions on `𝓧`, such that (C) every
point of `𝓧` is charged by a finitely supported member of `H`, and (F) every function with mean at
most `1` under the finitely supported members of `H` is below some member of `G`. Let `E` be a
process on `ℕ → 𝓧` that only depends at time `n` on the `n` observations before `n`, with no
measurability, and whose mean at every bounded stopping time of `Filtration.piLT` is at most `1`
under every member of the sequential null of `H`. Then `E` is dominated, at every time `n` and on
every path `ω`, by a product `∏ k < n, g k ω (ω k)` of members `g k ω ∈ G` that depend only on the
observations before `k`. No measurability of `g k` in the past observations is asserted.

Applied to the finitely supported members of `H`, which have the same (C) and (F), the statement
only uses the validity of `E` under the laws whose conditional laws are finitely supported members
of `H`. -/
lemma exists_le_prod_of_forall_lintegral_le_one
    (hH : ∀ μ ∈ H, IsProbabilityMeasure μ) {G : Set (𝓧 → ℝ≥0∞)} (hG : ∀ g ∈ G, ∀ x, g x ≠ ∞)
    (hC : ∀ x, ∃ (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞),
      ∑ y ∈ s, p y • Measure.dirac y ∈ H ∧ x ∈ s ∧ p x ≠ 0)
    (hF : ∀ f : 𝓧 → ℝ≥0∞, (∀ (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞),
      ∑ y ∈ s, p y • Measure.dirac y ∈ H → ∑ y ∈ s, p y * f y ≤ 1) → ∃ g ∈ G, f ≤ g)
    (hE : ∀ n, DependsOn (E n) (Iio n))
    (hvalid : ∀ Q ∈ sequentialNull (fun _ _ ↦ H) (fun i ω ↦ ω i) Filtration.piLT,
      ∀ τ : (ℕ → 𝓧) → WithTop ℕ, IsStoppingTime Filtration.piLT τ → ∀ N : ℕ,
        (∀ ω, τ ω ≤ N) → ∫⁻ ω, stoppedValue E τ ω ∂Q ≤ 1) :
    ∃ g : ℕ → (ℕ → 𝓧) → 𝓧 → ℝ≥0∞, (∀ k ω, g k ω ∈ G) ∧ (∀ k, DependsOn (g k) (Iio k)) ∧
      ∀ n ω, E n ω ≤ ∏ k ∈ Finset.range n, g k ω (ω k) := by
  classical
  cases isEmpty_or_nonempty 𝓧 with
  | inl _ => exact ⟨fun _ _ _ ↦ 0, fun _ ω ↦ isEmptyElim (ω 0), fun _ _ _ _ ↦ rfl,
      fun _ ω ↦ isEmptyElim (ω 0)⟩
  | inr _ =>
  obtain ⟨x₀⟩ := ‹Nonempty 𝓧›
  obtain ⟨g₀, hg₀, -⟩ := hF 0 fun s p _ ↦ by simp
  set W := finitaryEnvelope H E with hW
  have hstep : ∀ k (ω : ℕ → 𝓧), W k ω ≠ ∞ → ∃ g ∈ G,
      ∀ y, W (k + 1) (Function.update ω k y) ≤ W k ω * g y := by
    intro k ω htop
    by_cases h0 : W k ω = 0
    · refine ⟨g₀, hg₀, fun y ↦ ?_⟩
      obtain ⟨s, p, hP, hy, hpy⟩ := hC y
      exact (le_of_eq (finitaryEnvelope_update_eq_zero h0 hP hy hpy)).trans zero_le
    · obtain ⟨g, hg, hfg⟩ := hF (fun y ↦ W (k + 1) (Function.update ω k y) / W k ω)
        fun s p hP ↦ sum_mul_finitaryEnvelope_update_div_le_one h0 htop hP
      refine ⟨g, hg, fun y ↦ ?_⟩
      rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl htop)]
      exact hfg y
  let ρ : ℕ → (ℕ → 𝓧) → 𝓧 → ℝ≥0∞ := fun k ω ↦
    if h : W k ω ≠ ∞ then (hstep k ω h).choose else g₀
  have hρG : ∀ k ω, ρ k ω ∈ G := fun k ω ↦ by
    simp only [ρ]
    split_ifs with h
    · exact (hstep k ω h).choose_spec.1
    · exact hg₀
  have hρ : ∀ k ω, W k ω ≠ ∞ → ∀ y, W (k + 1) (Function.update ω k y) ≤ W k ω * ρ k ω y :=
    fun k ω h y ↦ by simpa only [ρ, h, ne_eq, not_false_eq_true, dite_true] using
      (hstep k ω h).choose_spec.2 y
  -- the member of `G` of round `k` is the one chosen at the truncated history
  let trunc : ℕ → (ℕ → 𝓧) → ℕ → 𝓧 := fun k ω i ↦ if i < k then ω i else x₀
  have htrunc : ∀ k (ω : ℕ → 𝓧), ∀ i < k, trunc k ω i = ω i := fun k ω i hi ↦ by
    simp [trunc, hi]
  refine ⟨fun k ω ↦ ρ k (trunc k ω), fun k ω ↦ hρG _ _, fun k ω ω' h ↦ ?_, ?_⟩
  · have : trunc k ω = trunc k ω' := funext fun i ↦ by
      simp only [trunc]
      split_ifs with hi
      · exact h i hi
      · rfl
    simp only [this]
  have hmain : ∀ k ω, W k ω ≤ ∏ j ∈ Finset.range k, ρ j (trunc j ω) (ω j) := by
    intro k
    induction k with
    | zero => intro ω; simpa using finitaryEnvelope_zero_le_one hH hE hvalid ω
    | succ k ih =>
      intro ω
      have hfin : W k ω ≠ ∞ := ne_top_of_le_ne_top
        (ENNReal.prod_ne_top fun j _ ↦ hG _ (hρG _ _) _) (ih ω)
      have h1 : W k (trunc k ω) = W k ω :=
        finitaryEnvelope_congr hE fun i hi ↦ htrunc k ω i hi
      have h2 : W (k + 1) (Function.update (trunc k ω) k (ω k)) = W (k + 1) ω := by
        refine finitaryEnvelope_congr hE fun i hi ↦ ?_
        rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi' | rfl
        · rw [Function.update_of_ne hi'.ne, htrunc k ω i hi']
        · rw [Function.update_self]
      calc W (k + 1) ω = W (k + 1) (Function.update (trunc k ω) k (ω k)) := h2.symm
        _ ≤ W k (trunc k ω) * ρ k (trunc k ω) (ω k) := hρ k _ (h1 ▸ hfin) (ω k)
        _ = W k ω * ρ k (trunc k ω) (ω k) := by rw [h1]
        _ ≤ (∏ j ∈ Finset.range k, ρ j (trunc j ω) (ω j)) * ρ k (trunc k ω) (ω k) := by
            gcongr
            exact ih ω
        _ = ∏ j ∈ Finset.range (k + 1), ρ j (trunc j ω) (ω j) :=
            (Finset.prod_range_succ _ _).symm
  intro n ω
  obtain ⟨s, p, hP, -⟩ := hC x₀
  exact (le_finitaryEnvelope hP n ω).trans (hmain n ω)

/-- **Domination of e-processes by predictable products** [Cle26b, proof of Theorem 1]. Let `H` be
a one-step null of probability measures on `𝓧`, and `h : Θ → 𝓧 → ℝ≥0∞` a family of finite
functions such that (C) every point of `𝓧` is charged by a finitely supported member of `H`, and
(F) every function with mean at most `1` under the finitely supported members of `H` is below some
`h θ`. Then every e-process for the sequential null of `H` and the filtration `Filtration.piLT` of
the past is dominated, at every time `n` and on every path, by a product `∏ k < n, h (θ k ω) (ω k)`
whose parameters `θ k ω` depend only on the observations before `k`. No measurability of `θ k` is
asserted. -/
lemma IsEProcess.exists_le_prod_of_finitary {Θ : Type*}
    (hH : ∀ μ ∈ H, IsProbabilityMeasure μ) {h : Θ → 𝓧 → ℝ≥0∞} (hfin : ∀ θ x, h θ x ≠ ∞)
    (hC : ∀ x, ∃ (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞),
      ∑ y ∈ s, p y • Measure.dirac y ∈ H ∧ x ∈ s ∧ p x ≠ 0)
    (hF : ∀ f : 𝓧 → ℝ≥0∞, (∀ (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞),
      ∑ y ∈ s, p y • Measure.dirac y ∈ H → ∑ y ∈ s, p y * f y ≤ 1) → ∃ θ, f ≤ h θ)
    (hEp : IsEProcess E Filtration.piLT
      (sequentialNull (fun _ _ ↦ H) (fun k ω ↦ ω k) Filtration.piLT)) :
    ∃ θ : ℕ → (ℕ → 𝓧) → Θ, (∀ k, DependsOn (θ k) (Iio k)) ∧
      ∀ n ω, E n ω ≤ ∏ k ∈ Finset.range n, h (θ k ω) (ω k) := by
  classical
  obtain ⟨g, hgG, hg, hle⟩ := exists_le_prod_of_forall_lintegral_le_one hH
    (G := range h) (by rintro _ ⟨θ, rfl⟩; exact hfin θ) hC
    (fun f hf ↦ let ⟨θ, hθ⟩ := hF f hf; ⟨h θ, ⟨θ, rfl⟩, hθ⟩)
    (fun n ↦ (hEp.adapted n).dependsOn_of_piLT)
    fun Q hQ τ hτ N hτN ↦ (hEp.isEVar_stoppedValue_of_le hτ hτN).lintegral_le_one hQ
  refine ⟨fun k ω ↦ (hgG k ω).choose, fun k ω ω' hωω' ↦ ?_, fun n ω ↦ ?_⟩
  · simp only [hg k hωω']
  · convert hle n ω using 2 with k _
    exact congrFun (hgG k ω).choose_spec (ω k)

end ProbabilityTheory
