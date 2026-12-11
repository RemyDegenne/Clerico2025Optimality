/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Defs
public import LMLExplore.EValues.TestSupermartingale.SequentialNull
public import LMLExplore.Probability.Martingale.ExactVille
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure

/-!
# Proposition 1: testing by betting with single-round e-variables

Observations `Z₀, Z₁, …` are independent draws from a member `P` of a null `H`. Before round `t`
the player picks, measurably from the past observations, an e-variable `e t ω` for `H` from an
e-class `𝓔` [Cle25, Definition 1]. Then, with probability at least `1 - δ`, the wealth
`∏ t < n, e t ω (ω t)` stays at most `1 / δ` for every `n` [Cle25, Proposition 1]: the cumulative
reward `R_n = ∑ t < n, log (e t ω (ω t))` stays at most `log (1 / δ)`.

The observation space is any measurable space, where the paper takes a Borel subset of `ℝ^d`.

The law `Measure.infinitePi (fun _ ↦ P)` of the observations belongs to LMLExplore's sequential
null of the constant one-step null `H`, under which the wealth, a product of e-variables chosen
from the past, is a test supermartingale
(`ProbabilityTheory.isTestSupermartingale_prod_sequentialNull`). Ville's inequality
(`ProbabilityTheory.IsTestSupermartingale.measure_exists_inv_le_le`) bounds by `δ` the probability
that it ever reaches `1 / δ`.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

/-- **Testing by betting** [Cle25, Proposition 1]: if the observations are independent draws from a
member `P` of the null `H`, and the player picks at each round, measurably from the past, an
e-variable for `H`, then the wealth stays at most `1 / δ` forever with probability at least
`1 - δ`. -/
theorem proposition_1 {Z : Type*} [MeasurableSpace Z] {H : Set (Measure Z)}
    (hH : ∀ P ∈ H, IsProbabilityMeasure P) {𝓔 : Set (Z → ℝ≥0∞)}
    (h𝓔 : 𝓔 ⊆ {E | IsEVar E H}) {e : ℕ → (ℕ → Z) → Z → ℝ≥0∞}
    (he : ∀ t, Measurable[MeasurableSpace.prod (Filtration.piLT (X := fun _ : ℕ ↦ Z) t)
      inferInstance] (Function.uncurry (e t)))
    (he𝓔 : ∀ t ω, e t ω ∈ 𝓔) {P : Measure Z} (hP : P ∈ H) {δ : ℝ} (hδ : δ ∈ Ioo 0 1) :
    1 - ENNReal.ofReal δ ≤ Measure.infinitePi (fun _ : ℕ ↦ P)
      {ω | ∀ n, ∏ t ∈ Finset.range n, e t ω (ω t) ≤ ENNReal.ofReal δ⁻¹} := by
  have := hH P hP
  have hM := isTestSupermartingale_prod_sequentialNull (S₁ := fun _ _ ↦ H)
    (fun k ↦ Filtration.measurable_piLT_apply k.lt_succ_self) he fun t ω ↦ h𝓔 (he𝓔 t ω)
  have hPS : Measure.infinitePi (fun _ : ℕ ↦ P) ∈
      sequentialNull (fun _ _ ↦ H) (fun k ω ↦ ω k) Filtration.piLT :=
    infinitePi_mem_sequentialNull fun _ ↦ .of_forall fun _ ↦ hP
  have hV := hM.measure_exists_inv_le_le hPS (ENNReal.ofReal δ)
  rw [← ENNReal.ofReal_inv_of_pos hδ.1] at hV
  set A := {ω : ℕ → Z | ∀ n, ∏ t ∈ Finset.range n, e t ω (ω t) ≤ ENNReal.ofReal δ⁻¹}
  have hAc : Aᶜ ⊆ {ω | ∃ n, ENNReal.ofReal δ⁻¹ ≤ ∏ t ∈ Finset.range n, e t ω (ω t)} := by
    intro ω hω
    obtain ⟨n, hn⟩ := not_forall.1 hω
    exact ⟨n, (not_le.1 hn).le⟩
  rw [tsub_le_iff_right, ← measure_univ (μ := Measure.infinitePi fun _ : ℕ ↦ P)]
  refine (measure_univ_le_add_compl A).trans ?_
  gcongr
  exact (measure_mono hAc).trans hV

end Clerico2025Optimality
