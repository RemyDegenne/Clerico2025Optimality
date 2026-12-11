/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.EReal.Operations

/-!
# Nulls of a mean of a statistic in a convex set

Let `Φ : 𝓧 → V` be a statistic with values in a real inner product space `V` and `S ⊆ V` a set,
convex in the results that follow. The one-step null `ProbabilityTheory.meanNull Φ S` is the set of
probability measures under which `Φ` is integrable with mean in `S` [Cle26b, §2]. This file defines
it and the objects of its complete class [Cle26b, §3]:

* the points charged by some member of a set of measures, `ProbabilityTheory.chargedSet`, and the
  *effective domain* `ProbabilityTheory.effectiveDomain Φ S`, the points charged by a member of
  `meanNull Φ S`: off it, a dominating e-variable may be infinite;
* the support function `ProbabilityTheory.meanSupport Φ S λ` of `S` restricted to the affine span of
  the values of `Φ` on the effective domain: the largest value of `⟪λ, y⟫` at a feasible mean `y`;
* the bets `ProbabilityTheory.meanBets Φ S`, the `λ` for which `1 + ⟪λ, Φ x⟫ - meanSupport Φ S λ`
  is nonnegative on the effective domain;
* the affine e-variables `ProbabilityTheory.affineEVar Φ S λ`, equal to
  `1 + ⟪λ, Φ x⟫ - meanSupport Φ S λ` on the effective domain and to `∞` off it.

For `𝓧 ⊆ [0, 1]` containing `0` and `1`, `Φ` the inclusion and `S = {m}`, the effective domain is
`𝓧`, the support function is `λ ↦ λ m`, the bets are `[-1 / (1 - m), 1 / m]` and the affine
e-variables are the coin bets `1 + λ (x - m)` [Cle25, Definition 2].

## Main definitions

* `ProbabilityTheory.meanNull Φ S`: the probability measures under which `Φ` is integrable with
  mean in `S`.
* `ProbabilityTheory.chargedSet N`: the points `x` with `μ {x} ≠ 0` for some `μ ∈ N`.
* `ProbabilityTheory.effectiveDomain Φ S`: `chargedSet (meanNull Φ S)`.
* `ProbabilityTheory.meanSupport Φ S`: the support function of `S ∩ affineSpan ℝ (Φ '' D)`.
* `ProbabilityTheory.meanBets Φ S`: the bets.
* `ProbabilityTheory.affineEVar Φ S λ`: the affine e-variable of the bet `λ`.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The one-step null of a mean in a set: the probability measures under which `Φ` is integrable
with mean in `S` [Cle26b, §2]. -/
def meanNull (Φ : 𝓧 → V) (S : Set V) : Set (Measure 𝓧) :=
  {μ | IsProbabilityMeasure μ ∧ Integrable Φ μ ∧ ∫ x, Φ x ∂μ ∈ S}

/-- The points charged by some member of a set of measures. -/
def chargedSet (N : Set (Measure 𝓧)) : Set 𝓧 :=
  {x | ∃ μ ∈ N, μ {x} ≠ 0}

/-- The effective domain of the null of a mean in a set: the points charged by some member
[Cle26b, §3]. -/
def effectiveDomain (Φ : 𝓧 → V) (S : Set V) : Set 𝓧 :=
  chargedSet (meanNull Φ S)

/-- The support function of `S` restricted to the affine span of the values of `Φ` on the
effective domain: the largest value of `⟪λ, y⟫` at a feasible mean `y` [Cle26b, §3]. -/
noncomputable def meanSupport (Φ : 𝓧 → V) (S : Set V) (l : V) : EReal :=
  ⨆ y ∈ S ∩ (affineSpan ℝ (Φ '' effectiveDomain Φ S) : Set V), ((⟪l, y⟫ : ℝ) : EReal)

/-- The bets of the null of a mean in a set: the `λ` with `meanSupport Φ S λ ≤ 1 + ⟪λ, Φ x⟫` on
the effective domain [Cle26b, §3]. -/
def meanBets (Φ : 𝓧 → V) (S : Set V) : Set V :=
  {l | ∀ x ∈ effectiveDomain Φ S, meanSupport Φ S l ≤ ((1 + ⟪l, Φ x⟫ : ℝ) : EReal)}

open Classical in
/-- The affine e-variable of a bet `λ`: `1 + ⟪λ, Φ x⟫ - meanSupport Φ S λ` on the effective
domain, and `∞` off it [Cle26b, §3]. -/
noncomputable def affineEVar (Φ : 𝓧 → V) (S : Set V) (l : V) (x : 𝓧) : ℝ≥0∞ :=
  if x ∈ effectiveDomain Φ S then (((1 + ⟪l, Φ x⟫ : ℝ) : EReal) - meanSupport Φ S l).toENNReal
  else ∞

end ProbabilityTheory
