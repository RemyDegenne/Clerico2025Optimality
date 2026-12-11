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
# Appendix B: an i.i.d. e-variable that is not a conditional one

On `X = {0, 1/2, 1}`, indexed by `Fin 3` through `![0, 1/2, 1]`, the function equal to `4` at the
pair `(1, 1/2)` and to `0` elsewhere is an e-variable for the null `Ĥ_{1/2}^2` of two i.i.d.
observations of mean `1/2`, and not an e-variable for the null `H_{1/2}^2` of a constant
conditional mean `1/2` over two rounds [Cle25, §5.2]. The latter null is written on the finite
space: the first observation has mean `1/2`, and so has the second one given each value of the
first.

The paper calls this function maximal. It is not: adding `4` at the pair `(1/2, 1)` gives a larger
e-variable for `Ĥ_{1/2}^2`. By the characterization of Appendix B, the function equal to `8` at
`(1, 1/2)` and to `0` elsewhere is maximal, and it is not an e-variable for `H_{1/2}^2` either: the
statement below is the corrected example, see `notes/paper-errata.md`, E4.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

/-- **An i.i.d. e-variable that is not a conditional e-variable** [Cle25, §5.2], corrected: the
function `4 · 𝟙{(1, 1/2)}` of the paper is an e-variable for the i.i.d. null, not for the
conditional null, and not maximal; the function `8 · 𝟙{(1, 1/2)}` is a maximal e-variable for the
i.i.d. null and not an e-variable for the conditional null. -/
theorem appendix_b_example :
    let Hiid : Set (Measure (Fin 3 × Fin 3)) :=
      (fun Q : Measure (Fin 3) ↦ Q.prod Q) '' meanNull ![(0 : ℝ), 1 / 2, 1] {1 / 2}
    let Hcond : Set (Measure (Fin 3 × Fin 3)) :=
      {P | IsProbabilityMeasure P ∧
        ∑ i, (P ({i} ×ˢ univ)).toReal * ![(0 : ℝ), 1 / 2, 1] i = 1 / 2 ∧
        ∀ i, ∑ j, (P {(i, j)}).toReal * ![(0 : ℝ), 1 / 2, 1] j =
          1 / 2 * (P ({i} ×ˢ univ)).toReal}
    let E (c : ℝ≥0∞) : Fin 3 × Fin 3 → ℝ≥0∞ := fun p ↦ if p = (2, 1) then c else 0
    (IsEVar (E 4) Hiid ∧ ¬ IsAdmissible ⊤ {E | IsEVar E Hiid} (E 4) ∧ ¬ IsEVar (E 4) Hcond) ∧
      IsAdmissible ⊤ {E | IsEVar E Hiid} (E 8) ∧ ¬ IsEVar (E 8) Hcond := by
  sorry

end Clerico2025Optimality
