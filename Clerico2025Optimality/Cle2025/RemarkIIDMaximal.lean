/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.CoinBettingWealth

/-!
# The i.i.d. remark: coin betting stays maximal

For a Borel set `X ⊆ [0, 1]` containing `0` and `1`, `μ ∈ (0, 1)` and a horizon `T`, each `T`-round
coin-betting e-variable is a maximal e-variable for the null `Ĥ_μ^T` of i.i.d. observations of
mean `μ` [Cle25, §5.2]. As for Theorem 2, e-variables are functions of the first `T` observations,
stated on the sequences `ℕ → X`, and the null is LMLExplore's `iidNull`.

The proof is the paper's. The first `T` observations of a sequence `ω` are charged by a single law
`Q` of mean `μ` (`exists_mem_meanNull_forall_measure_singleton_ne_zero`), so their cylinder has
positive mass under `Q^⊗ℕ`. The wealth has mean `1` under `Q^⊗ℕ`
(`lintegral_coinBettingWealth_of_mem_indepNull`), so a larger e-variable equals it almost surely,
and on that cylinder, where both are constant.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

variable {X : Set ℝ} {μ : ℝ}

/-- **Coin betting is maximal for the i.i.d. null** [Cle25, §5.2]. The hypothesis `hX` that `X`
is Borel, which the paper makes, is not used: the subtype carries the induced σ-algebra. -/
theorem remark_iid_maximal (hX : MeasurableSet X) (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    (hμ : μ ∈ Ioo 0 1) {T : ℕ} {l : ℕ → (ℕ → X) → ℝ} (hl : IsCoinBettingStrategy μ l) :
    IsAdmissible ⊤ {E : (ℕ → X) → ℝ≥0∞ | Measurable[Filtration.piLT T] E ∧
      IsEVar E (iidNull (meanNull (fun x : X ↦ (x : ℝ)) {μ}))} (coinBettingWealth μ l T) := by
  -- `hX` is not needed: the subtype `X` carries the induced σ-algebra, Borel or not; the frozen
  -- statement keeps it
  have _ : MeasurableSet X := hX
  have hW := isTestMartingale_coinBettingWealth hX01 hμ hl
  have hiid : iidNull (meanNull (fun x : X ↦ (x : ℝ)) {μ}) ⊆ indepNull _ :=
    iidNull_subset_indepNull _
  have hseq := (iidNull_subset_sequentialNull
    (fun Q (hQ : Q ∈ meanNull (fun x : X ↦ (x : ℝ)) {μ}) ↦ hQ.1))
  refine isAdmissible_top_iff.2
    ⟨⟨hW.adapted T, (hW.isTestSupermartingale.isEVar T).anti_set hseq⟩, ?_⟩
  rintro E ⟨hEm, hE⟩ hWE ω
  -- a law of mean `μ` charging the first `T` observations of `ω`
  obtain ⟨Q, hQ, hQω⟩ := exists_mem_meanNull_forall_measure_singleton_ne_zero hX01 h0 h1 hμ
    ((Finset.range T).image ω)
  have := hQ.1
  set P := Measure.infinitePi fun _ : ℕ ↦ Q with hP_def
  have hP : P ∈ iidNull (meanNull (fun x : X ↦ (x : ℝ)) {μ}) := infinitePi_mem_iidNull hQ
  have hW1 := lintegral_coinBettingWealth_of_mem_indepNull hX01 hμ hl (hiid hP) T
  -- the larger e-variable `E` equals the wealth `P`-almost surely
  have hae : coinBettingWealth μ l T =ᵐ[P] E :=
    ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hWE) (by simp [hW1]) hE.measurable.aemeasurable
      (hW1 ▸ hE.lintegral_le_one hP)
  -- both only depend on the first `T` observations, whose values at `ω` have positive mass
  by_contra hlt
  have hcyl : Set.pi (Finset.range T : Set ℕ) (fun k ↦ {ω k}) ⊆
      {ω' | coinBettingWealth μ l T ω' ≠ E ω'} := by
    intro ω' hω'
    have h : ∀ k ∈ Iio T, ω k = ω' k := fun k hk ↦
      (hω' k (by simpa using hk)).symm
    simp only [mem_ofPred_eq, ← (hW.adapted T).dependsOn_of_piLT h, ← hEm.dependsOn_of_piLT h]
    exact (lt_of_not_ge hlt).ne
  have h0 : P (Set.pi (Finset.range T : Set ℕ) fun k ↦ {ω k}) = 0 :=
    measure_mono_null hcyl (ae_iff.1 hae)
  rw [hP_def, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ Q) fun _ _ ↦ measurableSet_singleton _,
    Finset.prod_eq_zero_iff] at h0
  obtain ⟨k, hk, hk0⟩ := h0
  exact hQω (ω k) (Finset.mem_image_of_mem ω hk) hk0

end Clerico2025Optimality
