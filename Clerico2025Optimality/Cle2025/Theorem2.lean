/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Lemma2
public import Clerico2025Optimality.Cle2025.RemarkIIDMaximal
public import Clerico2025Optimality.Cle2025.Theorem3

/-!
# Theorem 2: the `T`-round coin-betting e-class is optimal

For a Borel set `X ⊆ [0, 1]` containing `0` and `1`, `μ ∈ (0, 1)` and a horizon `T`, the wealths
after `T` rounds of the coin-betting strategies form the optimal e-class for the null `H_μ^T` of a
constant conditional mean `μ` over `T` rounds [Cle25, Theorem 2].

An e-variable for `H_μ^T` is a function of the first `T` observations. It is stated here on the
sequences `ℕ → X`, as a function measurable for `Filtration.piLT T` (it depends on `ω 0, …,
ω (T - 1)` only), for the null `condMeanNull` of a constant conditional mean at every round: the
laws of the first `T` observations under that null are exactly the members of `H_μ^T`. The paper
assumes `T ≥ 1`; the statement also holds for `T = 0`.

As in the paper, the class majorises by Theorem 3: the process equal to an e-variable `E` at time
`T` and to `0` at other times is an e-process (`ProbabilityTheory.isEProcess_ite_eq`), so a
coin-betting wealth is above it, hence above `E` at time `T`. The wealths are maximal already among
the e-variables for the smaller null of i.i.d. observations (`remark_iid_maximal`), so they are
maximal for `H_μ^T`, and a majorising class of maximal e-variables is optimal, by the argument of
Lemma 2.

## Main statements

* `Clerico2025Optimality.iidNull_subset_condMeanNull`: i.i.d. observations of mean `μ` have the
  constant conditional mean `μ`.
* `Clerico2025Optimality.theorem_2`: [Cle25, Theorem 2].

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

variable {X : Set ℝ} {μ : ℝ}

/-- The laws of i.i.d. observations of mean `μ` on `X ⊆ [0, 1]` have the constant conditional mean
`μ` [Cle25, §6.2]. -/
lemma iidNull_subset_condMeanNull (hX01 : X ⊆ Icc 0 1) :
    iidNull (meanNull (fun x : X ↦ (x : ℝ)) {μ}) ⊆ condMeanNull (fun x : X ↦ (x : ℝ)) {μ} := by
  intro P hP
  have hseq := iidNull_subset_sequentialNull
    (fun Q (hQ : Q ∈ meanNull (fun x : X ↦ (x : ℝ)) {μ}) ↦ hQ.1) hP
  have := isProbabilityMeasure_of_mem_sequentialNull hseq
  refine mem_condMeanNull_of_mem_sequentialNull measurable_subtypeVal hseq fun k ↦ ?_
  exact .of_mem_Icc 0 1 (measurable_subtypeVal.comp (measurable_pi_apply k)).aemeasurable
    (ae_of_all _ fun ω ↦ hX01 (ω k).property)

/-- **The `T`-round coin-betting e-class is optimal** [Cle25, Theorem 2]. -/
theorem theorem_2 (hX : MeasurableSet X) (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    (hμ : μ ∈ Ioo 0 1) (T : ℕ) :
    IsOptimalClass {E : (ℕ → X) → ℝ≥0∞ | Measurable[Filtration.piLT T] E ∧
      IsEVar E (condMeanNull (fun x : X ↦ (x : ℝ)) {μ})} (coinBettingClassT X μ T) := by
  obtain ⟨hcomplete, -⟩ := theorem_3 hX hX01 h0 h1 hμ
  refine isOptimalClass_iff_isMinimalCompleteClass.2
    (IsCompleteClass.isMinimalCompleteClass ⟨?_, ?_⟩ ?_)
  · rintro _ ⟨l, hl, rfl⟩
    have hW := hcomplete.subset ⟨l, hl, rfl⟩
    exact ⟨hW.adapted T, hW.isEVar T⟩
  · rintro E ⟨hEm, hE⟩
    obtain ⟨_, ⟨l, hl, rfl⟩, hle⟩ := hcomplete.exists_eventuallyLE _
      (isEProcess_ite_eq hEm fun P hP ↦ hE.lintegral_le_one hP)
    refine ⟨_, ⟨l, hl, rfl⟩, eventually_top.2 fun ω ↦ ?_⟩
    simpa using eventually_top.1 hle T ω
  · rintro _ ⟨l, hl, rfl⟩
    have hW := hcomplete.subset ⟨l, hl, rfl⟩
    refine ⟨⟨hW.adapted T, hW.isEVar T⟩, fun E hE hle ↦ ?_⟩
    exact (remark_iid_maximal hX hX01 h0 h1 hμ hl).eventuallyLE
      ⟨hE.1, hE.2.anti_set (iidNull_subset_condMeanNull hX01)⟩ hle

end Clerico2025Optimality
