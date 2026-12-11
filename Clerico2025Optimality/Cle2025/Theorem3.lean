/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Defs

/-!
# Theorem 3: the coin-betting e-processes form the optimal class of e-processes

For a Borel set `X ⊆ [0, 1]` containing `0` and `1` and `μ ∈ (0, 1)`, the wealth processes of the
coin-betting strategies majorise every e-process for the null `H_μ^∞` of a constant conditional
mean `μ`, and each of them is a maximal e-process [Cle25, Theorem 3]: they form the optimal
e-process class, in the sense of [Cle25, §5.3] (majorising, with maximal elements).

E-processes are LMLExplore's `IsEProcess` for the filtration `Filtration.piLT` of the past: adapted
processes with values in `[0, ∞]` whose stopped values at bounded stopping times are e-variables.
The paper asks for finite values and for every finite stopping time; under `H_μ^∞` the two
definitions agree.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

variable {X : Set ℝ} {μ : ℝ}

/-- **The coin-betting e-processes form the optimal e-process class** [Cle25, Theorem 3]: they
majorise every e-process for a constant conditional mean, and each of them is maximal. -/
theorem theorem_3 (hX : MeasurableSet X) (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    (hμ : μ ∈ Ioo 0 1) :
    IsCompleteClass ⊤ {E | IsEProcess E Filtration.piLT (condMeanNull (fun x : X ↦ (x : ℝ)) {μ})}
        (coinBettingProcesses X μ) ∧
      ∀ E ∈ coinBettingProcesses X μ,
        IsAdmissible ⊤ {E | IsEProcess E Filtration.piLT (condMeanNull (fun x : X ↦ (x : ℝ)) {μ})}
          E := by
  sorry

end Clerico2025Optimality
