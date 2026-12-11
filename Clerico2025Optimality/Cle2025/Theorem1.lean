/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.CoinBettingWealth
public import Clerico2025Optimality.Cle2025.Lemma1
public import Clerico2025Optimality.ForLMLExplore.EValues.MeanNull.CompleteClass

/-!
# Theorem 1: the coin-betting e-class is optimal

For a Borel set `X ⊆ [0, 1]` containing `0` and `1` and `μ ∈ (0, 1)`, the coin-betting e-class
`{x ↦ 1 + λ (x - μ) | λ ∈ I_μ}` is the optimal e-class for the null `H_μ` of the laws on `X` of
mean `μ` [Cle25, Theorem 1].

The proof is the one-step complete class for a mean in a convex set
(`ProbabilityTheory.exists_mem_meanBets_le_affineEVar`, [Cle26b, Proposition 1]) for the inclusion
`Φ = (↑)` of `X` in `ℝ` and `S = {μ}`. Every point of `X` is charged by a law of mean `μ`, so the
effective domain is `X`, and `0, 1 ∈ X` put `μ` in the affine span of `X`. So the support
function at a bet `λ` is at least `λ μ`, the bets lie in `I_μ`, and each affine e-variable is below
the coin bet of the same `λ`: the coin bets majorise the e-variables
(`exists_mem_betInterval_le_coinBet`). Each coin bet has mean `1` under every law of mean `μ`, and
every point is charged, so it is maximal (`isAdmissible_coinBet`). Lemma 1 then puts it in every
majorising class.

## Main statements

* `Clerico2025Optimality.exists_mem_betInterval_le_coinBet`: every e-variable for `H_μ` is below a
  coin bet.
* `Clerico2025Optimality.isAdmissible_coinBet`: the coin bets are maximal e-variables for `H_μ`.
* `Clerico2025Optimality.theorem_1`: [Cle25, Theorem 1].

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

/-- Every point of `X` is in the effective domain of `H_μ`: it is charged by a law of mean `μ`. -/
lemma mem_effectiveDomain_subtypeVal (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    (hμ : μ ∈ Ioo 0 1) (x : X) : x ∈ effectiveDomain (fun y : X ↦ (y : ℝ)) {μ} :=
  Clerico2025Optimality.exists_mem_meanNull_measure_singleton_ne_zero hX01 h0 h1 hμ x

/-- The mean `μ` is in the affine span of the effective domain of `H_μ`, which contains `0` and
`1`. -/
lemma mem_affineSpan_subtypeVal (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    (hμ : μ ∈ Ioo 0 1) :
    μ ∈ affineSpan ℝ ((fun y : X ↦ (y : ℝ)) '' effectiveDomain (fun y : X ↦ (y : ℝ)) {μ}) := by
  have h := AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) μ (0 : ℝ) 1
  rw [show AffineMap.lineMap (0 : ℝ) 1 μ = μ by simp [AffineMap.lineMap_apply]] at h
  refine affineSpan_mono ℝ ?_ h
  rintro y (rfl | rfl)
  · exact ⟨⟨0, h0⟩, mem_effectiveDomain_subtypeVal hX01 h0 h1 hμ _, rfl⟩
  · exact ⟨⟨1, h1⟩, mem_effectiveDomain_subtypeVal hX01 h0 h1 hμ _, rfl⟩

/-- **Coin betting majorises the e-variables** [Cle25, proof of Theorem 1]: every e-variable for
`H_μ` is below a coin bet, by the one-step complete class [Cle26b, Proposition 1]. The proof does
not use the measurability of `X`. -/
lemma exists_mem_betInterval_le_coinBet (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    (hμ : μ ∈ Ioo 0 1) {E : X → ℝ≥0∞} (hE : IsEVar E (meanNull (fun x : X ↦ (x : ℝ)) {μ})) :
    ∃ l ∈ betInterval μ, ∀ x, E x ≤ coinBet μ l x := by
  have hD := mem_effectiveDomain_subtypeVal hX01 h0 h1 hμ
  obtain ⟨hμ0, hμ1⟩ := hμ
  obtain ⟨l, hl, hEl⟩ := exists_mem_meanBets_le_affineEVar (Φ := fun x : X ↦ (x : ℝ))
    (convex_singleton μ) fun Q hQ _ ↦ hE.lintegral_le_one hQ
  have hs := le_meanSupport (l := l) (mem_singleton μ)
    (mem_affineSpan_subtypeVal hX01 h0 h1 ⟨hμ0, hμ1⟩)
  have hb (x : X) : l * μ ≤ 1 + l * x := by
    have h := hs.trans ((mem_meanBets.1 hl) x (hD x))
    rw [EReal.coe_le_coe_iff] at h
    simp only [RCLike.inner_apply, conj_trivial] at h
    linarith
  refine ⟨l, ⟨?_, ?_⟩, fun x ↦ (hEl x).trans ?_⟩
  · have h := hb ⟨1, h1⟩
    rw [neg_le, inv_eq_one_div, le_div_iff₀ (sub_pos.2 hμ1)]
    simp only at h
    nlinarith
  · have h := hb ⟨0, h0⟩
    rw [inv_eq_one_div, le_div_iff₀ hμ0]
    simp only [mul_zero, add_zero] at h
    exact h
  · rw [affineEVar_of_mem (hD x), coinBet,
      show 1 + l * ((x : ℝ) - μ) = (1 + ⟪l, (x : ℝ)⟫) - ⟪l, μ⟫ by
        simp only [RCLike.inner_apply, conj_trivial]; ring,
      ← EReal.real_coe_toENNReal, EReal.coe_sub]
    exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl hs)

/-- **The coin bets are maximal e-variables** [Cle25, proof of Theorem 1]: a coin bet has mean `1`
under every law of mean `μ`, and every point is charged by one of them, so an e-variable above it
is equal to it. -/
lemma isAdmissible_coinBet (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X) (hμ : μ ∈ Ioo 0 1)
    {l : ℝ} (hl : l ∈ betInterval μ) :
    IsAdmissible ⊤ {E | IsEVar E (meanNull (fun x : X ↦ (x : ℝ)) {μ})} (coinBet μ l) := by
  have hc := isExactEVar_coinBet hX01 hμ hl
  refine ⟨hc.toIsEVar, fun E hE hle ↦ ?_⟩
  rw [EventuallyLE, eventually_top] at hle ⊢
  intro x
  obtain ⟨Q, hQ, hQx⟩ :=
    Clerico2025Optimality.exists_mem_meanNull_measure_singleton_ne_zero hX01 h0 h1 hμ x
  have hae := ae_eq_of_ae_le_of_lintegral_le (ae_of_all Q hle)
    (by rw [hc.lintegral_eq_one hQ]; exact ENNReal.one_ne_top) hE.measurable.aemeasurable
    (by rw [hc.lintegral_eq_one hQ]; exact hE.lintegral_le_one hQ)
  by_contra hne
  refine hQx (measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 hae))
  rw [mem_singleton_iff.1 hy]
  exact fun h ↦ hne h.symm.le

-- the hypothesis `hX` is part of the frozen statement, and the proof does not need it
set_option linter.unusedVariables false in
/-- **The coin-betting e-class is optimal** [Cle25, Theorem 1]. The proof does not use the
measurability of `X`, which the statement keeps as frozen at the end of phase 1. -/
@[nolint unusedArguments]
theorem theorem_1 (hX : MeasurableSet X) (hX01 : X ⊆ Icc 0 1) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    (hμ : μ ∈ Ioo 0 1) :
    IsOptimalClass {E | IsEVar E (meanNull (fun x : X ↦ (x : ℝ)) {μ})} (coinBettingClass X μ) := by
  have hcoin : coinBettingClass X μ ⊆ {E | IsEVar E (meanNull (fun x : X ↦ (x : ℝ)) {μ})} := by
    rintro _ ⟨l, hl, rfl⟩
    exact (isExactEVar_coinBet hX01 hμ hl).toIsEVar
  refine ⟨⟨hcoin, fun E hE ↦ ?_⟩, fun 𝓒 h𝓒 E hE ↦ ?_⟩
  · obtain ⟨l, hl, hEl⟩ := exists_mem_betInterval_le_coinBet hX01 h0 h1 hμ hE
    exact ⟨coinBet μ l, ⟨l, hl, rfl⟩, eventually_top.2 hEl⟩
  · obtain ⟨l, hl, rfl⟩ := hE
    exact lemma_1 _ h𝓒 (isAdmissible_coinBet hX01 h0 h1 hμ hl)

end Clerico2025Optimality
