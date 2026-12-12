/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.ForLMLExplore.EValues.MeanNull.Sequential
public import LMLExplore.EValues.Null.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The objects of the paper

Fix a set `X ⊆ ℝ`, in the results a Borel subset of `[0, 1]` containing `0` and `1`, and a
candidate mean `μ ∈ (0, 1)` [Cle25, §2.2]. The observations are points of `X`, seen as the subtype
`↥X`.

* `betInterval μ` is the interval `I_μ = [-1 / (1 - μ), 1 / μ]` of the bets [Cle25, Definition 2].
* `coinBet μ λ` is the coin-betting e-variable `x ↦ 1 + λ (x - μ)` [Cle25, (2)], and
  `coinBettingClass X μ` the coin-betting e-class `{coinBet μ λ | λ ∈ I_μ}`.
* `hoeffdingEVar μ α` is the e-variable `x ↦ exp (α (x - μ) - α ^ 2 / 8)` of the Hoeffding e-class
  [Cle25, §2.2.2].
* `meanMajorant μ` is the function `F_μ` of [Cle25, Lemma 3], `x / μ` above `μ` and
  `(1 - x) / (1 - μ)` below, written as the maximum of the two.
* `IsOptimalClass 𝓑 𝓒` says that `𝓒` majorises `𝓑` and is contained in every class that majorises
  `𝓑` [Cle25, Definitions 4–5], for the pointwise order. A majorising class is LMLExplore's
  `Filter.IsCompleteClass ⊤`, and a maximal element `Filter.IsAdmissible ⊤`
  [Cle25, Definition 3].
* `IsCoinBettingStrategy μ λ` says that the bet `λ k ω` of round `k` lies in `I_μ` and is a Borel
  function of the observations before `k`; `coinBettingWealth μ λ n ω` is the wealth
  `∏ k < n, (1 + λ k ω (ω k - μ))`; `coinBettingClassT X μ T` is the `T`-round coin-betting e-class
  [Cle25, §6.1], and `coinBettingProcesses X μ` the coin-betting e-process class [Cle25, §6.3].
* `confSet e δ n ω` is the set `S_n` of [Cle25, Proposition 3]: the candidate means `μ ∈ (0, 1)`
  at which the wealth of the strategy `e μ` stays at most `1 / δ` after `n` rounds.

Numerals larger than `1` in definitions are written as casts of natural numbers, so that the
comparator challenges reproduce the definitions exactly.

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

/-- The interval of bets `I_μ = [-1 / (1 - μ), 1 / μ]` [Cle25, Definition 2]. -/
noncomputable def betInterval (μ : ℝ) : Set ℝ :=
  Icc (-(1 - μ)⁻¹) μ⁻¹

/-- The coin-betting e-variable `x ↦ 1 + λ (x - μ)` [Cle25, (2)]. -/
noncomputable def coinBet {X : Set ℝ} (μ l : ℝ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + l * ((x : ℝ) - μ))

/-- The coin-betting e-class `{x ↦ 1 + λ (x - μ) | λ ∈ I_μ}` [Cle25, (2)]. -/
def coinBettingClass (X : Set ℝ) (μ : ℝ) : Set (X → ℝ≥0∞) :=
  {E | ∃ l ∈ betInterval μ, E = coinBet μ l}

/-- The e-variable `x ↦ exp (α (x - μ) - α ^ 2 / 8)` of the Hoeffding e-class
[Cle25, §2.2.2]. -/
noncomputable def hoeffdingEVar {X : Set ℝ} (μ α : ℝ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (α * ((x : ℝ) - μ) - α ^ 2 / ((8 : ℕ) : ℝ)))

/-- The function `F_μ` of [Cle25, Lemma 3]: `1 + (x - μ) / μ = x / μ` for `x ≥ μ` and
`1 + (x - μ) / (μ - 1) = (1 - x) / (1 - μ)` for `x < μ`, which is the larger of the two. -/
noncomputable def meanMajorant {X : Set ℝ} (μ : ℝ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (max ((x : ℝ) / μ) ((1 - (x : ℝ)) / (1 - μ)))

/-- An optimal class: a class `𝓒` that majorises the class `𝓑`, everywhere, and is contained in
every class that majorises `𝓑` [Cle25, Definitions 4–5]. -/
def IsOptimalClass {α β : Type*} [Preorder β] (𝓑 𝓒 : Set (α → β)) : Prop :=
  IsCompleteClass ⊤ 𝓑 𝓒 ∧ ∀ 𝓒', IsCompleteClass ⊤ 𝓑 𝓒' → 𝓒 ⊆ 𝓒'

/-- A coin-betting strategy: the bet `λ k ω` of round `k` lies in `I_μ` and is a Borel function of
the observations `ω 0, …, ω (k - 1)` [Cle25, §6.1]. -/
def IsCoinBettingStrategy {X : Set ℝ} (μ : ℝ) (l : ℕ → (ℕ → X) → ℝ) : Prop :=
  (∀ k, Measurable[Filtration.piLT k] (l k)) ∧ ∀ k ω, l k ω ∈ betInterval μ

/-- The wealth `∏ k < n, (1 + λ k ω (ω k - μ))` of a coin-betting strategy [Cle25, §6.1]. -/
noncomputable def coinBettingWealth {X : Set ℝ} (μ : ℝ) (l : ℕ → (ℕ → X) → ℝ) (n : ℕ)
    (ω : ℕ → X) : ℝ≥0∞ :=
  ∏ k ∈ Finset.range n, coinBet μ (l k ω) (ω k)

/-- The `T`-round coin-betting e-class: the wealths after `T` rounds of the coin-betting strategies
[Cle25, §6.1]. -/
def coinBettingClassT (X : Set ℝ) (μ : ℝ) (T : ℕ) : Set ((ℕ → X) → ℝ≥0∞) :=
  {E | ∃ l, IsCoinBettingStrategy μ l ∧ E = coinBettingWealth μ l T}

/-- The coin-betting e-process class: the wealth processes of the coin-betting strategies
[Cle25, §6.3]. -/
def coinBettingProcesses (X : Set ℝ) (μ : ℝ) : Set (ℕ → (ℕ → X) → ℝ≥0∞) :=
  {E | ∃ l, IsCoinBettingStrategy μ l ∧ E = coinBettingWealth μ l}

/-- The set `S_n` of [Cle25, Proposition 3]: the candidate means `μ ∈ (0, 1)` at which the wealth
`∏ t < n, e μ t ω (ω t)` of the strategy `e μ` is at most `1 / δ`, that is, at which the
cumulative reward `R_n (μ)` is at most `log (1 / δ)`. -/
def confSet {X : Type*} (e : ℝ → ℕ → (ℕ → X) → X → ℝ≥0∞) (δ : ℝ) (n : ℕ) (ω : ℕ → X) :
    Set ℝ :=
  {μ | μ ∈ Ioo 0 1 ∧ ∏ t ∈ Finset.range n, e μ t ω (ω t) ≤ ENNReal.ofReal δ⁻¹}

end Clerico2025Optimality
