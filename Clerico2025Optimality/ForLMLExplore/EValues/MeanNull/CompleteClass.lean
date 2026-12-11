/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Clerico2025Optimality.ForLMLExplore.EValues.MeanNull.Basic
public import LMLExplore.EValues.ConstraintNull.UnitInterval
public import LMLExplore.Order.Filter.CompleteClass
import LMLExplore.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Convex.Extreme

/-!
# The complete class for a mean in a convex set

Let `Φ : 𝓧 → V` be a measurable statistic with values in a finite-dimensional real inner product
space, on a measurable space with measurable singletons, and `S ⊆ V` a convex set. The e-variables
for the null `ProbabilityTheory.meanNull Φ S` of the laws under which `Φ` has its mean in `S` are
exactly the measurable functions dominated, everywhere, by an affine e-variable
`ProbabilityTheory.affineEVar Φ S λ` with `λ` a bet [Cle26b, Proposition 1]: the affine
e-variables form a complete class.

The domination needs only the finitely supported members of the null: a function whose mean is at
most `1` under each of them is below an affine e-variable
(`ProbabilityTheory.exists_mem_meanBets_le_affineEVar`). This is the one-step half of
[Cle26b, Lemma 4], from which the sequential complete class is also built.

## Main statements

* `ProbabilityTheory.exists_mem_meanBets_le_affineEVar`: a function of mean at most `1` under the
  finitely supported members of the null is dominated by an affine e-variable, the one-step half
  of [Cle26b, Lemma 4].
* `ProbabilityTheory.isEVar_meanNull_iff`: the e-variables for the null of a mean in a convex set
  are the measurable functions dominated by an affine e-variable [Cle26b, Proposition 1].
* `ProbabilityTheory.isCompleteClass_affineEVar`: the affine e-variables form a complete class.
* `ProbabilityTheory.meanNull_subtypeVal_singleton`: on `[0, 1]`, the null of a mean equal to `m`
  is `ProbabilityTheory.meanEqNull m`, for which `ProbabilityTheory.isEVar_meanEqNull_iff` is the
  case of `ProbabilityTheory.isEVar_meanNull_iff`.

## Implementation notes

[Cle26b] derives Proposition 1 from the sequential complete class, [Cle26b, Theorem 1]. Here it is
proved directly, by separating the convex hull of the graph of the function over the effective
domain from `S × (1, ∞)` (`Convex.exists_forall_le_one_add_map_sub`). No standard Borel assumption
on `𝓧` is needed: measurable singletons suffice.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Φ : 𝓧 → V} {S : Set V}

/-- **One-step domination**: if a function `g` has mean at most `1` under every finitely
supported member of the null of a mean in a convex set `S`, there is a bet `λ` whose affine
e-variable dominates `g` everywhere. This is the one-step half of [Cle26b, Lemma 4]. -/
lemma exists_mem_meanBets_le_affineEVar (hS : Convex ℝ S) {g : 𝓧 → ℝ≥0∞}
    (hg : ∀ μ ∈ meanNull Φ S, (∃ t : Finset 𝓧, μ (↑t)ᶜ = 0) → ∫⁻ x, g x ∂μ ≤ 1) :
    ∃ l ∈ meanBets Φ S, ∀ x, g x ≤ affineEVar Φ S l x := by
  classical
  by_cases hne : (convexHull ℝ (range Φ) ∩ S).Nonempty
  swap
  · have hD := effectiveDomain_eq_empty (Φ := Φ) hne
    exact ⟨0, fun x hx ↦ by simp [hD] at hx, fun x ↦ by simp [hD]⟩
  obtain ⟨y₀, hy₀S, hy₀C, hmax, heq⟩ := exists_effectiveDomain_eq hS hne
  set D := effectiveDomain Φ S with hD_def
  have hC := convex_convexHull ℝ (range Φ)
  set Fd := hC.faceDirection hy₀C with hFd_def
  -- Step 1: `g` is finite on the effective domain.
  have hgfin : ∀ x ∈ D, g x ≠ ∞ := by
    intro x hx htop
    obtain ⟨μ, hμ, hfin, hμx⟩ := exists_mem_meanNull_of_mem_effectiveDomain hx
    have h1 : g x * μ {x} ≤ 1 :=
      (lintegral_singleton g x ▸ setLIntegral_le_lintegral {x} g).trans (hg μ hμ hfin)
    rw [htop, ENNReal.top_mul hμx] at h1
    simp at h1
  -- Step 2: the convex hull of the graph of `g` over `D` lies at height at most `1` above `S`.
  set Φ' : D → V := fun x ↦ Φ x with hΦ'_def
  have hrange : range Φ' = Φ '' D := by
    ext y
    simp [hΦ'_def]
  have hgS : ∀ p ∈ convexHull ℝ (range fun i : D ↦ (Φ' i, (g i).toReal)), p.1 ∈ S → p.2 ≤ 1 := by
    intro p hp hpS
    rw [convexHull_range_eq_exists_affineCombination, mem_ofPred_eq] at hp
    obtain ⟨t, w, hw₀, hw₁, rfl⟩ := hp
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁] at hpS ⊢
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hpS ⊢
    have hμ := sum_ofReal_smul_dirac_mem_meanNull (x := fun i : D ↦ (i : 𝓧)) hw₀ hw₁ hpS
    have h := hg _ hμ ⟨_, sum_ofReal_smul_dirac_compl_image⟩
    rw [lintegral_sum_ofReal_smul_dirac] at h
    have hsum : ∑ i ∈ t, w i * (g i).toReal = (∑ i ∈ t, ENNReal.ofReal (w i) * g i).toReal := by
      rw [ENNReal.toReal_sum fun i _ ↦
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hgfin _ i.property)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw₀ i hi)]
    rw [hsum]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  -- Step 3: `y₀` lies in the convex hull of the values on `D`, and every direction of that hull
  -- can be followed from `y₀`.
  have hFC : ∀ y ∈ convexHull ℝ (range Φ), y - y₀ ∈ Fd → y ∈ convexHull ℝ (range Φ') := by
    intro y hyC hyF
    have hF := hC.isExtreme_setOf_sub_mem_faceDirection hy₀C
    refine convexHull_mono ?_ (hF.convexHull_inter_subset subset_rfl ⟨hyC, hyC, hyF⟩)
    rintro _ ⟨⟨x, rfl⟩, -, hx⟩
    exact ⟨⟨x, heq ▸ hx⟩, rfl⟩
  have hC'F : ∀ y ∈ convexHull ℝ (range Φ'), y ∈ convexHull ℝ (range Φ) ∧ y - y₀ ∈ Fd := by
    have hconvF : Convex ℝ {y : V | y - y₀ ∈ Fd} := by
      intro a ha b hb s t _ _ hst
      have h : s • a + t • b - y₀ = s • (a - y₀) + t • (b - y₀) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
      rw [mem_ofPred_eq, h]
      exact Fd.add_mem (Fd.smul_mem s ha) (Fd.smul_mem t hb)
    refine fun y hy ↦ convexHull_min ?_ (hC.inter hconvF) hy
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    rw [heq, mem_ofPred_eq] at hx
    exact ⟨subset_convexHull ℝ _ (mem_range_self x), hx⟩
  have hy₀' : y₀ ∈ convexHull ℝ (range Φ') := hFC y₀ hy₀C (by simp)
  have hcore : ∀ y ∈ convexHull ℝ (range Φ'),
      ∃ ε : ℝ, 0 < ε ∧ y₀ + ε • (y₀ - y) ∈ convexHull ℝ (range Φ') := by
    intro y hy
    obtain ⟨hyC, hyF⟩ := hC'F y hy
    obtain ⟨ε, hε, hw⟩ := (hC.sub_mem_faceDirection_iff hy₀C hyC).1 hyF
    refine ⟨ε, hε, hFC _ hw ?_⟩
    rw [add_sub_cancel_left, ← neg_sub, smul_neg]
    exact Fd.neg_mem (Fd.smul_mem ε hyF)
  -- Step 4: separate, and read the bet off the separating functional.
  obtain ⟨φ, hφ⟩ := hS.exists_forall_le_one_add_map_sub (fun _ ↦ ENNReal.toReal_nonneg) hgS hy₀S
    hy₀' hcore
  set l := (InnerProductSpace.toDual ℝ V).symm φ with hl_def
  have hl : ∀ v, ⟪l, v⟫ = φ v := fun v ↦ InnerProductSpace.toDual_symm_apply
  have hσ : ∀ x ∈ D, meanSupport Φ S l ≤ ((1 + ⟪l, Φ x⟫ - (g x).toReal : ℝ) : EReal) := by
    intro x hx
    refine meanSupport_le fun y hyS hyA ↦ EReal.coe_le_coe_iff.2 ?_
    have := hφ ⟨x, hx⟩ y ⟨hyS, hrange ▸ hyA⟩
    rw [map_sub] at this
    rw [hl, hl]
    linarith
  refine ⟨l, fun x hx ↦ (hσ x hx).trans (EReal.coe_le_coe_iff.2 (by
    linarith [ENNReal.toReal_nonneg (a := g x)])), fun x ↦ ?_⟩
  by_cases hx : x ∈ D
  · rw [affineEVar_of_mem hx, ← ENNReal.ofReal_toReal (hgfin x hx),
      ← EReal.real_coe_toENNReal]
    refine EReal.toENNReal_le_toENNReal ?_
    calc (((g x).toReal : ℝ) : EReal)
        = ((1 + ⟪l, Φ x⟫ : ℝ) : EReal) - ((1 + ⟪l, Φ x⟫ - (g x).toReal : ℝ) : EReal) := by
          rw [← EReal.coe_sub, sub_sub_cancel]
      _ ≤ ((1 + ⟪l, Φ x⟫ : ℝ) : EReal) - meanSupport Φ S l := EReal.sub_le_sub le_rfl (hσ x hx)
  · rw [affineEVar_of_notMem hx]
    exact le_top

variable [MeasurableSpace V] [BorelSpace V]

/-- **The e-variables for a mean in a convex set** [Cle26b, Proposition 1]: for a measurable
statistic `Φ` and a convex set `S`, a measurable function `E` is an e-variable for the null of a
mean of `Φ` in `S` exactly when it is dominated everywhere by the affine e-variable of some bet. -/
lemma isEVar_meanNull_iff (hΦ : Measurable Φ) (hS : Convex ℝ S) {E : 𝓧 → ℝ≥0∞}
    (hE : Measurable E) :
    IsEVar E (meanNull Φ S) ↔ ∃ l ∈ meanBets Φ S, ∀ x, E x ≤ affineEVar Φ S l x := by
  refine ⟨fun h ↦ exists_mem_meanBets_le_affineEVar hS fun μ hμ _ ↦ h.lintegral_le_one hμ, ?_⟩
  rintro ⟨l, hl, hle⟩
  exact (isEVar_affineEVar hΦ hS hl).mono hE hle

/-- The affine e-variables of the bets form a complete class among the e-variables for the null
of a mean of a measurable statistic in a convex set: every e-variable is dominated by one of
them, everywhere. -/
lemma isCompleteClass_affineEVar (hΦ : Measurable Φ) (hS : Convex ℝ S) :
    IsCompleteClass ⊤ {E | IsEVar E (meanNull Φ S)} (affineEVar Φ S '' meanBets Φ S) where
  subset := by
    rintro _ ⟨l, hl, rfl⟩
    exact isEVar_affineEVar hΦ hS hl
  exists_eventuallyLE E hE := by
    obtain ⟨l, hl, hle⟩ := exists_mem_meanBets_le_affineEVar hS fun μ hμ _ ↦
      hE.lintegral_le_one hμ
    exact ⟨_, ⟨l, hl, rfl⟩, Eventually.of_forall hle⟩

/-- On `[0, 1]`, the null of a mean of the inclusion equal to `m` is the null `meanEqNull m` of
the laws with mean `m`. -/
lemma meanNull_subtypeVal_singleton (m : ℝ) :
    meanNull (fun x : unitInterval ↦ (x : ℝ)) {m} = meanEqNull m := by
  ext μ
  rw [mem_meanNull, mem_meanEqNull_iff, mem_singleton_iff]
  exact ⟨fun ⟨hμ, _, h⟩ ↦ ⟨hμ, h⟩, fun ⟨hμ, h⟩ ↦ ⟨hμ, unitInterval.integrable_subtypeVal μ, h⟩⟩

end ProbabilityTheory
