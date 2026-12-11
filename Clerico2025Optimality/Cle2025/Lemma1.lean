/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Defs

/-!
# Lemma 1: a majorising e-class contains every maximal e-variable

For a null `H` on a measurable space, a class `𝓒` of e-variables majorises the e-variables
(`Filter.IsCompleteClass ⊤`: every e-variable is below a member of `𝓒` everywhere) and an
e-variable `E` is maximal (`Filter.IsAdmissible ⊤`: no e-variable is strictly above it). Then
`E ∈ 𝓒` [Cle25, Lemma 1]. The paper's space is a Borel subset of `ℝ^d`.

The proof is LMLExplore's `Filter.IsCompleteClass.exists_eventuallyEq_of_isAdmissible`: a complete
class contains a version of every admissible bet, and for the filter `⊤` a version is the bet
itself.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

/-- **A majorising e-class contains every maximal e-variable** [Cle25, Lemma 1]. -/
theorem lemma_1 {Z : Type*} [MeasurableSpace Z] (H : Set (Measure Z)) {𝓒 : Set (Z → ℝ≥0∞)}
    (h𝓒 : IsCompleteClass ⊤ {E | IsEVar E H} 𝓒) {E : Z → ℝ≥0∞}
    (hE : IsAdmissible ⊤ {E | IsEVar E H} E) : E ∈ 𝓒 := by
  obtain ⟨g, hg, hgE⟩ := h𝓒.exists_eventuallyEq_of_isAdmissible hE
  rwa [← funext fun x ↦ eventually_top.1 hgE x]

end Clerico2025Optimality
