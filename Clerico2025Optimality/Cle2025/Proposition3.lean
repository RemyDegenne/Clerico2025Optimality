/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Proposition1

/-!
# Proposition 3: confidence sequences from coin betting

For each candidate mean `μ ∈ (0, 1)`, a player picks at each round, measurably from the past, an
e-variable `e μ t ω` for the null `H_μ` of the laws on `X` of mean `μ`. The sets
`S_n = {μ ∈ (0, 1) | ∏ t < n, e μ t ω (ω t) ≤ 1 / δ}` (`confSet`) form a confidence sequence for
the mean `μ⋆ ∈ (0, 1)` of i.i.d. observations: the event `μ⋆ ∈ S_n` depends only on the first `n`
observations, and with probability at least `1 - δ` it holds for every `n` [Cle25, Proposition 3].

At `μ⋆`, the event `μ⋆ ∈ S_n` is the event that the wealth of `e μ⋆` after `n` rounds is at most
`1 / δ`, and the wealth after `n` rounds is a function of the first `n` observations. The bound is
Proposition 1 for the null `H_μ⋆`, which contains the law `P` of the observations.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

variable {X : Set ℝ}

/-- **Confidence sequences from testing by betting** [Cle25, Proposition 3]. -/
theorem proposition_3 {δ : ℝ} (hδ : δ ∈ Ioo 0 1) {𝓔 : ℝ → Set (X → ℝ≥0∞)}
    (h𝓔 : ∀ μ ∈ Ioo 0 1, 𝓔 μ ⊆ {E | IsEVar E (meanNull (fun x : X ↦ (x : ℝ)) {μ})})
    {e : ℝ → ℕ → (ℕ → X) → X → ℝ≥0∞}
    (he : ∀ μ t, Measurable[MeasurableSpace.prod (Filtration.piLT (X := fun _ : ℕ ↦ X) t)
      inferInstance] (Function.uncurry (e μ t)))
    (he𝓔 : ∀ μ t ω, e μ t ω ∈ 𝓔 μ) {μstar : ℝ} (hμstar : μstar ∈ Ioo 0 1) {P : Measure X}
    (hP : P ∈ meanNull (fun x : X ↦ (x : ℝ)) {μstar}) :
    (∀ n, MeasurableSet[Filtration.piLT n] {ω | μstar ∈ confSet e δ n ω}) ∧
      1 - ENNReal.ofReal δ ≤
        Measure.infinitePi (fun _ : ℕ ↦ P) {ω | ∀ n, μstar ∈ confSet e δ n ω} := by
  have hset (n : ℕ) (ω : ℕ → X) : μstar ∈ confSet e δ n ω ↔
      ∏ t ∈ Finset.range n, e μstar t ω (ω t) ≤ ENNReal.ofReal δ⁻¹ :=
    ⟨fun h ↦ h.2, fun h ↦ ⟨hμstar, h⟩⟩
  simp only [hset]
  refine ⟨fun n ↦ ?_, proposition_1
    (H := meanNull (fun x : X ↦ (x : ℝ)) {μstar}) (fun _ hQ ↦ hQ.1) (h𝓔 μstar hμstar) (he μstar)
    (he𝓔 μstar) hP hδ⟩
  have hmeas : Measurable[Filtration.piLT n]
      fun ω : ℕ → X ↦ ∏ t ∈ Finset.range n, e μstar t ω (ω t) :=
    Finset.measurable_prod _ fun t ht ↦ (he μstar t).comp_prodMk_of_le
      (Filtration.piLT.mono (Finset.mem_range.1 ht).le)
      (Filtration.measurable_piLT_apply (Finset.mem_range.1 ht))
  exact measurableSet_le hmeas measurable_const

end Clerico2025Optimality
