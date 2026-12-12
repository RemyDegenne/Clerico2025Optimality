/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Theorem1
public import Clerico2025Optimality.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass

/-!
# Theorem 3: the coin-betting e-processes form the optimal class of e-processes

For a Borel set `X ⊆ [0, 1]` containing `0` and `1` and `μ ∈ (0, 1)`, the wealth processes of the
coin-betting strategies majorise every e-process for the null `H_μ^∞` of a constant conditional
mean `μ`, and each of them is a maximal e-process [Cle25, Theorem 3]: they form the optimal
e-process class, in the sense of [Cle25, §6.3] (majorising, with maximal elements).

E-processes are LMLExplore's `IsEProcess` for the filtration `Filtration.piLT` of the past: adapted
processes with values in `[0, ∞]` whose stopped values at bounded stopping times are e-variables.
The paper asks for finite values and for every finite stopping time; under `H_μ^∞` the two
definitions agree.

The theorem is the case of the inclusion `Φ = (↑)` of `X` in `ℝ` and `S = {μ}` of two general
results: the complete class theorem for a conditional mean in a convex set
(`ProbabilityTheory.isEProcess_condMeanNull_iff`, Theorem 1 of [Cle26b]) and the maximality for an
equality constraint (`ProbabilityTheory.isAdmissible_affineWealth_singleton`, Corollary 1 of
[Cle26b]). Every point of `X` is in the effective domain and the support function is `λ ↦ λ μ`, so
the bets are the points of `I_μ` (`meanBets_subtypeVal_singleton`), the affine e-variables are the
coin bets (`affineEVar_subtypeVal_singleton`), and the predictable affine wealths are the
coin-betting wealths (`affineWealth_subtypeVal_singleton`). The proof does not use Lemmas 4–7,
Theorem 4 and Proposition 4 of [Cle25], which these general results replace.

## Main statements

* `Clerico2025Optimality.setOf_affineWealth_subtypeVal_singleton`: the wealth processes of the
  predictable bets of the null of a mean equal to `μ` are the coin-betting processes.
* `Clerico2025Optimality.theorem_3`: [Cle25, Theorem 3].

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace ComplexConjugate

namespace Clerico2025Optimality

variable {X : Set ℝ} {μ : ℝ}

/-- The support function of the null of a mean equal to `μ` on `X` is `λ ↦ λ μ`. -/
lemma meanSupport_subtypeVal_singleton (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    (hμ : μ ∈ Ioo 0 1) (l : ℝ) :
    meanSupport (fun x : X ↦ (x : ℝ)) {μ} l = ((l * μ : ℝ) : EReal) := by
  obtain ⟨Q, hQ, -⟩ := mem_effectiveDomain_subtypeVal hX01 h0 h1 hμ ⟨0, h0⟩
  rw [meanSupport_singleton measurable_subtypeVal ⟨Q, hQ⟩ l]
  simp [mul_comm]

/-- The bets of the null of a mean equal to `μ` on `X` are the points of `I_μ`. -/
lemma meanBets_subtypeVal_singleton (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    (hμ : μ ∈ Ioo 0 1) : meanBets (fun x : X ↦ (x : ℝ)) {μ} = betInterval μ := by
  ext l
  simp only [mem_meanBets, meanSupport_subtypeVal_singleton hX01 h0 h1 hμ, EReal.coe_le_coe_iff,
    RCLike.inner_apply, conj_trivial]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun hl x _ ↦ ?_⟩
  · have := h ⟨1, h1⟩ (mem_effectiveDomain_subtypeVal hX01 h0 h1 hμ _)
    rw [neg_le, inv_eq_one_div, le_div_iff₀ (sub_pos.2 hμ.2)]
    simp only at this
    linarith
  · have := h ⟨0, h0⟩ (mem_effectiveDomain_subtypeVal hX01 h0 h1 hμ _)
    rw [inv_eq_one_div, le_div_iff₀ hμ.1]
    simpa using this
  · linarith [one_add_mul_sub_nonneg hμ hl (hX01 x.property)]

/-- The affine e-variable of the bet `λ` for the null of a mean equal to `μ` on `X` is the coin bet
`1 + λ (x - μ)`. -/
lemma affineEVar_subtypeVal_singleton (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    (hμ : μ ∈ Ioo 0 1) (l : ℝ) :
    affineEVar (fun x : X ↦ (x : ℝ)) {μ} l = coinBet μ l := by
  funext x
  rw [affineEVar_of_mem (mem_effectiveDomain_subtypeVal hX01 h0 h1 hμ x),
    meanSupport_subtypeVal_singleton hX01 h0 h1 hμ, ← EReal.coe_sub, EReal.real_coe_toENNReal,
    coinBet]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The wealth of predictable bets for the null of a mean equal to `μ` on `X` is the coin-betting
wealth. -/
lemma affineWealth_subtypeVal_singleton (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    (hμ : μ ∈ Ioo 0 1) (l : ℕ → (ℕ → X) → ℝ) :
    affineWealth (fun x : X ↦ (x : ℝ)) {μ} l = coinBettingWealth μ l := by
  funext n ω
  rw [affineWealth_of_forall_mem fun k _ ↦ mem_effectiveDomain_subtypeVal hX01 h0 h1 hμ (ω k),
    coinBettingWealth]
  simp only [affineEVar_subtypeVal_singleton hX01 h0 h1 hμ]

/-- **The predictable affine wealths are the coin-betting processes**: for the null of a mean equal
to `μ` on `X`, the predictable bets are the coin-betting strategies, and their wealths are the
coin-betting wealths. -/
lemma setOf_affineWealth_subtypeVal_singleton (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    (hμ : μ ∈ Ioo 0 1) :
    {E | ∃ l : ℕ → (ℕ → X) → ℝ, (∀ k, Measurable[Filtration.piLT k] (l k)) ∧
      (∀ k ω, l k ω ∈ meanBets (fun x : X ↦ (x : ℝ)) {μ}) ∧
        E = affineWealth (fun x : X ↦ (x : ℝ)) {μ} l} = coinBettingProcesses X μ := by
  simp only [coinBettingProcesses, IsCoinBettingStrategy, and_assoc,
    meanBets_subtypeVal_singleton hX01 h0 h1 hμ, affineWealth_subtypeVal_singleton hX01 h0 h1 hμ]

/-- **The coin-betting e-processes form the optimal e-process class** [Cle25, Theorem 3]: they
majorise every e-process for a constant conditional mean, and each of them is maximal. -/
theorem theorem_3 (hX : MeasurableSet X) (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    (hμ : μ ∈ Ioo 0 1) :
    IsCompleteClass ⊤ {E | IsEProcess E Filtration.piLT (condMeanNull (fun x : X ↦ (x : ℝ)) {μ})}
        (coinBettingProcesses X μ) ∧
      ∀ E ∈ coinBettingProcesses X μ,
        IsAdmissible ⊤ {E | IsEProcess E Filtration.piLT (condMeanNull (fun x : X ↦ (x : ℝ)) {μ})}
          E := by
  have : StandardBorelSpace X := hX.standardBorel
  have hΦ : Measurable fun x : X ↦ (x : ℝ) := measurable_subtypeVal
  have hne : (meanNull (fun x : X ↦ (x : ℝ)) {μ}).Nonempty := by
    obtain ⟨Q, hQ, -⟩ := mem_effectiveDomain_subtypeVal hX01 h0 h1 hμ ⟨0, h0⟩
    exact ⟨Q, hQ⟩
  rw [← setOf_affineWealth_subtypeVal_singleton hX01 h0 h1 hμ]
  refine ⟨⟨?_, fun E hE ↦ ?_⟩, ?_⟩
  · rintro _ ⟨l, hl, hlm, rfl⟩
    exact isEProcess_affineWealth hΦ (convex_singleton μ) hl hlm
  · obtain ⟨l, hl, hlm, hle⟩ :=
      (isEProcess_condMeanNull_iff hΦ (convex_singleton μ) hne hE.adapted).1 hE
    exact ⟨_, ⟨l, hl, hlm, rfl⟩, eventually_top.2 hle⟩
  · rintro _ ⟨l, hl, hlm, rfl⟩
    exact isAdmissible_affineWealth_singleton hΦ hne hl hlm

end Clerico2025Optimality
