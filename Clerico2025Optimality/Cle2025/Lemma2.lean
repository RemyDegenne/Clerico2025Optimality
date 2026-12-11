/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Defs

/-!
# Lemma 2: existence and uniqueness of the optimal e-class

For a null `H` on a measurable space, an optimal e-class (`IsOptimalClass`: majorising, and
contained in every majorising class) exists exactly when the maximal e-variables form a majorising
class. Then every optimal e-class is the set of maximal e-variables, and it is the only majorising
class whose members are all maximal [Cle25, Lemma 2]. The paper's space is a Borel subset of
`ℝ^d`.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

/-- **The optimal e-class** [Cle25, Lemma 2]: it exists exactly when the maximal e-variables form
a majorising class; it is then the set of maximal e-variables, and the only majorising class of
maximal e-variables. -/
theorem lemma_2 {Z : Type*} [MeasurableSpace Z] (H : Set (Measure Z)) :
    ((∃ 𝓒, IsOptimalClass {E | IsEVar E H} 𝓒) ↔
        IsCompleteClass ⊤ {E | IsEVar E H} {E | IsAdmissible ⊤ {E | IsEVar E H} E}) ∧
      ∀ 𝓒, IsOptimalClass {E | IsEVar E H} 𝓒 →
        𝓒 = {E | IsAdmissible ⊤ {E | IsEVar E H} E} ∧
          ∀ 𝓒', IsCompleteClass ⊤ {E | IsEVar E H} 𝓒' →
            (∀ E ∈ 𝓒', IsAdmissible ⊤ {E | IsEVar E H} E) → 𝓒' = 𝓒 := by
  sorry

end Clerico2025Optimality
