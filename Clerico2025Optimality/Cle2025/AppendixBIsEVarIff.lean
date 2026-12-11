/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Appendix B: the e-variables for two i.i.d. observations on three points

Take `X = {0, 1/2, 1}`, indexed by `Fin 3` through `![0, 1/2, 1]`, `μ = 1/2` and `T = 2`. A
function `E` of two observations is an e-variable for the null `Ĥ_{1/2}^2` of two i.i.d.
observations of mean `1/2` exactly when `ξ₀ ≤ 1`, `ξ₂ ≤ 1` and `ξ₁ ≤ 1 + √((1 - ξ₀)(1 - ξ₂))`,
where `ξ₀ = E (1/2, 1/2)`, `ξ₁` is the average of `E` at the four pairs with exactly one
coordinate `1/2`, and `ξ₂` the average at the four pairs in `{0, 1}²` [Cle25, Appendix B]. The
paper's intermediate computation has two typos; see `notes/paper-errata.md`, E3.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

/-- **The e-variables for two i.i.d. observations of mean `1/2` on `{0, 1/2, 1}`**
[Cle25, Appendix B]. -/
theorem appendix_b_isEVar_iff (E : Fin 3 × Fin 3 → ℝ≥0∞) :
    IsEVar E ((fun Q : Measure (Fin 3) ↦ Q.prod Q) '' meanNull ![(0 : ℝ), 1 / 2, 1] {1 / 2}) ↔
      E (1, 1) ≤ 1 ∧ (E (2, 2) + E (2, 0) + E (0, 2) + E (0, 0)) / 4 ≤ 1 ∧
        (E (2, 1) + E (1, 2) + E (1, 0) + E (0, 1)) / 4 ≤
          1 + ENNReal.ofReal (√((1 - (E (1, 1)).toReal) *
            (1 - ((E (2, 2) + E (2, 0) + E (0, 2) + E (0, 0)) / 4).toReal))) := by
  sorry

end Clerico2025Optimality
