/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Defs

/-!
# Lemma 3: the majorant `F_μ`

For `X ⊆ [0, 1]` containing `0` and `1` and `μ ∈ (0, 1)`, every point `x` of `X` carries mass
`1 / F_μ (x)` under some law on `X` of mean `μ`, and `F_μ` majorises every e-variable for the
null `H_μ` of the laws of mean `μ` [Cle25, Lemma 3].

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

variable {X : Set ℝ} {μ : ℝ}

/-- **The majorant `F_μ`** [Cle25, Lemma 3]: every point `x` has mass `1 / F_μ (x)` under some law
of mean `μ`, and every e-variable for the laws of mean `μ` is at most `F_μ`. -/
theorem lemma_3 (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X) (hμ : μ ∈ Ioo 0 1) :
    (∀ x : X, ∃ P ∈ meanNull (fun y : X ↦ (y : ℝ)) {μ}, P {x} = (meanMajorant μ x)⁻¹) ∧
      ∀ E : X → ℝ≥0∞, IsEVar E (meanNull (fun y : X ↦ (y : ℝ)) {μ}) →
        ∀ x, E x ≤ meanMajorant μ x := by
  sorry

end Clerico2025Optimality
