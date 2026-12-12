/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Clerico2025Optimality.ForLMLExplore.EValues.EProcess.Envelope
public import Clerico2025Optimality.ForLMLExplore.MeasureTheory.Constructions.Polish.SemiAnalytic

/-!
# The finitary envelope as a backward induction, and its upper semi-analyticity

Observe a sequence `ω : ℕ → 𝓧` against a one-step null `H` of measures on `𝓧`. The finitary
envelope `ProbabilityTheory.finitaryEnvelope H E k ω` of a process `E` (`Envelope.lean`) is the
supremum of the values of the finitary strategies that play laws of `H` from round `k` on. This file
computes it by backward induction: with at most `m` more rounds, the value is
`ProbabilityTheory.finitarySnell H E m k ω`, the maximum of `E k ω` and of the largest mean, under a
finitely supported member of `H`, of the value with one round less after one more observation
(`ProbabilityTheory.finitaryStep`). The envelope is the supremum over `m` of these values.

The one-step supremum is a supremum over the weights and locations of finitely many atoms. When `𝓧`
is Polish and, for every number of atoms, the weights and locations of the members of `H` form an
analytic set, each `finitarySnell H E m k` is upper semi-analytic for a Borel process `E`, and so
is the envelope, a countable supremum of them [Cle26b, Proposition 3].

## Main definitions

* `ProbabilityTheory.finitaryStep H u`: the largest mean of `u` under a finitely supported member
  of `H`.
* `ProbabilityTheory.finitarySnell H E m k ω`: the backward induction with at most `m` more rounds.

## Main statements

* `ProbabilityTheory.finitaryEnvelope_eq_iSup_finitarySnell`: the envelope is the supremum of the
  backward inductions, when `H` has a finitely supported member.
* `ProbabilityTheory.upperSemiAnalytic_finitarySnell`,
  `ProbabilityTheory.upperSemiAnalytic_finitaryEnvelope`: [Cle26b, Proposition 3], the
  upper semi-analyticity of the envelope.

## Implementation notes

[Cle26b, §4] proves Proposition 3 by parametrizing finite trees of laws, with the masks of
[Cle26b, Lemma 15] for the stopping times ([Cle26b, Lemmas 12–13, 15]). The backward induction only
parametrizes one finitely supported law at a time, so it needs neither trees nor masks.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {H : Set (Measure 𝓧)} {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
  {u v : 𝓧 → ℝ≥0∞} {μ : Measure 𝓧}

/-! ### The one-step supremum -/

/-- The largest mean of `u` under a finitely supported member of `H`. -/
noncomputable def finitaryStep (H : Set (Measure 𝓧)) (u : 𝓧 → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (μ : Measure 𝓧) (_ : μ ∈ H) (_ : ∃ t : Finset 𝓧, μ (↑t)ᶜ = 0), ∫⁻ x, u x ∂μ

lemma le_finitaryStep (hμ : μ ∈ H) {t : Finset 𝓧} (ht : μ (↑t)ᶜ = 0) :
    ∫⁻ x, u x ∂μ ≤ finitaryStep H u :=
  le_iSup₂_of_le (f := fun μ (_ : μ ∈ H) ↦ ⨆ (_ : ∃ t : Finset 𝓧, μ (↑t)ᶜ = 0),
    ∫⁻ x, u x ∂μ) μ hμ (le_iSup_of_le ⟨t, ht⟩ le_rfl)

lemma finitaryStep_le {c : ℝ≥0∞}
    (h : ∀ μ ∈ H, (∃ t : Finset 𝓧, μ (↑t)ᶜ = 0) → ∫⁻ x, u x ∂μ ≤ c) : finitaryStep H u ≤ c :=
  iSup₂_le fun μ hμ ↦ iSup_le fun ht ↦ h μ hμ ht

lemma finitaryStep_mono (huv : u ≤ v) : finitaryStep H u ≤ finitaryStep H v :=
  finitaryStep_le fun _ hμ ⟨_, ht⟩ ↦ (lintegral_mono huv).trans (le_finitaryStep hμ ht)

/-! ### The backward induction -/

/-- The finitary backward induction of a process `E` for a one-step null `H`, at round `k` after
the history `ω`, with at most `m` more rounds: `E k ω` if `m = 0`, and otherwise the maximum of
`E k ω` and of the largest mean, under a finitely supported member of `H`, of the backward
induction with one round less after one more observation. -/
noncomputable def finitarySnell (H : Set (Measure 𝓧)) (E : ℕ → (ℕ → 𝓧) → ℝ≥0∞) :
    ℕ → ℕ → (ℕ → 𝓧) → ℝ≥0∞
  | 0, k, ω => E k ω
  | m + 1, k, ω => max (E k ω)
      (finitaryStep H fun y ↦ finitarySnell H E m (k + 1) (Function.update ω k y))

@[simp]
lemma finitarySnell_zero (k : ℕ) (ω : ℕ → 𝓧) : finitarySnell H E 0 k ω = E k ω :=
  rfl

lemma finitarySnell_succ (m k : ℕ) (ω : ℕ → 𝓧) :
    finitarySnell H E (m + 1) k ω = max (E k ω)
      (finitaryStep H fun y ↦ finitarySnell H E m (k + 1) (Function.update ω k y)) :=
  rfl

/-- The backward induction dominates the process. -/
lemma le_finitarySnell (m k : ℕ) (ω : ℕ → 𝓧) : E k ω ≤ finitarySnell H E m k ω := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact le_max_left _ _

lemma finitarySnell_le_succ (m k : ℕ) (ω : ℕ → 𝓧) :
    finitarySnell H E m k ω ≤ finitarySnell H E (m + 1) k ω := by
  induction m generalizing k ω with
  | zero => exact le_max_left _ _
  | succ m ih => exact max_le_max le_rfl (finitaryStep_mono fun y ↦ ih _ _)

/-- The backward induction grows with the number of rounds. -/
lemma monotone_finitarySnell (k : ℕ) (ω : ℕ → 𝓧) :
    Monotone fun m ↦ finitarySnell H E m k ω :=
  monotone_nat_of_le_succ fun m ↦ finitarySnell_le_succ m k ω

/-- The mean of the backward induction after one more observation, under a finitely supported
member of `H`, is at most the backward induction with one more round. -/
lemma lintegral_finitarySnell_update_le (hμ : μ ∈ H) {t : Finset 𝓧} (ht : μ (↑t)ᶜ = 0)
    (m k : ℕ) (ω : ℕ → 𝓧) :
    ∫⁻ y, finitarySnell H E m (k + 1) (Function.update ω k y) ∂μ ≤
      finitarySnell H E (m + 1) k ω :=
  (le_finitaryStep hμ ht).trans (le_max_right _ _)

section Finite

variable [MeasurableSingletonClass 𝓧]

/-- The mean of a function under a finite combination of Dirac masses. -/
lemma lintegral_sum_smul_dirac {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0∞) (z : ι → 𝓧) :
    ∫⁻ x, u x ∂(∑ i ∈ s, w i • Measure.dirac (z i)) = ∑ i ∈ s, w i * u (z i) := by
  simp [lintegral_finsetSum_measure, lintegral_smul_measure]

/-- A measure carried by a finite set is the combination of the Dirac masses at its points, with
the masses of these points as weights. -/
lemma eq_sum_smul_dirac_of_measure_compl_eq_zero {t : Finset 𝓧} (ht : μ (↑t)ᶜ = 0) :
    μ = ∑ y ∈ t, μ {y} • Measure.dirac y := by
  classical
  ext s hs
  have h1 : μ s = μ (s ∩ ↑t) := by
    refine (measure_inter_add_sdiff₀ (μ := μ) s (t.finite_toSet.measurableSet.nullMeasurableSet)
      ).symm.trans ?_
    rw [measure_mono_null (fun x (hx : x ∈ s \ ↑t) ↦ hx.2) ht, add_zero]
  have h2 : s ∩ ↑t = ↑(t.filter (· ∈ s)) := by
    ext
    simp [and_comm]
  rw [h1, h2, ← sum_measure_singleton, Finset.sum_filter, FunLike.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ s <;> simp [hy, Measure.dirac_apply' _ hs]

/-- The one-step supremum, over finitely supported members of `H`, is a supremum over the weights
and locations of finitely many atoms. -/
lemma finitaryStep_eq_iSup (u : 𝓧 → ℝ≥0∞) :
    finitaryStep H u = ⨆ (N : ℕ) (p : (Fin N → ℝ≥0∞) × (Fin N → 𝓧))
      (_ : ∑ i, p.1 i • Measure.dirac (p.2 i) ∈ H), ∑ i, p.1 i * u (p.2 i) := by
  classical
  refine le_antisymm (finitaryStep_le fun μ hμ ⟨t, ht⟩ ↦ ?_)
    (iSup_le fun N ↦ iSup₂_le fun p hp ↦ ?_)
  · -- enumerate the support
    let e := t.equivFin.symm
    have hμ' : μ = ∑ i, μ {(e i : 𝓧)} • Measure.dirac (e i : 𝓧) := by
      rw [Equiv.sum_comp e (fun y : t ↦ μ {(y : 𝓧)} • Measure.dirac (y : 𝓧)),
        Finset.sum_coe_sort t (fun y ↦ μ {y} • Measure.dirac y)]
      exact eq_sum_smul_dirac_of_measure_compl_eq_zero ht
    refine le_iSup_of_le t.card (le_iSup₂_of_le (f := fun (p : (Fin t.card → ℝ≥0∞) ×
      (Fin t.card → 𝓧)) (_ : ∑ i, p.1 i • Measure.dirac (p.2 i) ∈ H) ↦ ∑ i, p.1 i * u (p.2 i))
      (fun i ↦ μ {(e i : 𝓧)}, fun i ↦ e i) (hμ' ▸ hμ) (le_of_eq ?_))
    conv_lhs => rw [hμ']
    exact lintegral_sum_smul_dirac _ _ _
  · refine (le_of_eq (lintegral_sum_smul_dirac Finset.univ p.1 p.2).symm).trans
      (le_finitaryStep hp (t := Finset.univ.image p.2) ?_)
    simp

/-- The value of a strategy valid from round `k₀` is at most the backward induction, from every
round `k ≥ k₀`. -/
lemma FinitaryStrategy.value_le_finitarySnell {σ : FinitaryStrategy 𝓧} {k₀ : ℕ}
    (hσ : σ.IsValid H k₀) (m : ℕ) {k : ℕ} (hk : k₀ ≤ k) (ω : ℕ → 𝓧) :
    σ.value E m k ω ≤ finitarySnell H E m k ω := by
  induction m generalizing k ω with
  | zero => simp
  | succ m ih =>
    by_cases hω : ω ∈ σ.stop k
    · rw [FinitaryStrategy.value_succ_of_mem hω]
      exact le_max_left _ _
    · rw [FinitaryStrategy.value_succ_of_notMem hω]
      have hsupp : σ.stepLaw k ω (↑(σ.support k ω))ᶜ = 0 := by
        simp only [FinitaryStrategy.stepLaw]
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun y hy ↦ by simp [hy]
      calc ∑ y ∈ σ.support k ω, σ.weight k ω y * σ.value E m (k + 1) (Function.update ω k y)
          ≤ ∑ y ∈ σ.support k ω, σ.weight k ω y *
              finitarySnell H E m (k + 1) (Function.update ω k y) :=
            Finset.sum_le_sum fun y _ ↦ by gcongr; exact ih (k := k + 1) (by omega) _
        _ = ∫⁻ y, finitarySnell H E m (k + 1) (Function.update ω k y) ∂(σ.stepLaw k ω) :=
            (lintegral_sum_smul_dirac
              (u := fun y ↦ finitarySnell H E m (k + 1) (Function.update ω k y)) _ _ id).symm
        _ ≤ finitarySnell H E (m + 1) k ω :=
            lintegral_finitarySnell_update_le (hσ.stepLaw_mem k hk ω) hsupp m k ω

/-- **Grafting**, for a finitely supported member `μ` of `H`: the mean under `μ` of the envelope
after one more observation is at most the current envelope. -/
lemma lintegral_finitaryEnvelope_update_le (hμ : μ ∈ H) {t : Finset 𝓧} (ht : μ (↑t)ᶜ = 0)
    (k : ℕ) (ω : ℕ → 𝓧) :
    ∫⁻ y, finitaryEnvelope H E (k + 1) (Function.update ω k y) ∂μ ≤ finitaryEnvelope H E k ω := by
  have hμt := eq_sum_smul_dirac_of_measure_compl_eq_zero ht
  calc ∫⁻ y, finitaryEnvelope H E (k + 1) (Function.update ω k y) ∂μ
      = ∑ y ∈ t, μ {y} * finitaryEnvelope H E (k + 1) (Function.update ω k y) := by
        conv_lhs => rw [hμt]
        exact lintegral_sum_smul_dirac _ _ id
    _ ≤ finitaryEnvelope H E k ω := sum_mul_finitaryEnvelope_update_le (by rwa [hμt] at hμ) k ω

/-- The backward induction is at most the finitary envelope, as soon as `H` has a finitely
supported member. -/
lemma finitarySnell_le_finitaryEnvelope {s : Finset 𝓧} {p : 𝓧 → ℝ≥0∞}
    (hP : ∑ y ∈ s, p y • Measure.dirac y ∈ H) (m k : ℕ) (ω : ℕ → 𝓧) :
    finitarySnell H E m k ω ≤ finitaryEnvelope H E k ω := by
  induction m generalizing k ω with
  | zero => exact le_finitaryEnvelope hP k ω
  | succ m ih =>
    exact max_le (le_finitaryEnvelope hP k ω) (finitaryStep_le fun μ hμ ⟨t, ht⟩ ↦
      (lintegral_mono fun y ↦ ih _ _).trans (lintegral_finitaryEnvelope_update_le hμ ht k ω))

/-- **The envelope by backward induction**: as soon as `H` has a finitely supported member, the
finitary envelope is the supremum over `m` of the backward inductions with at most `m` rounds. -/
lemma finitaryEnvelope_eq_iSup_finitarySnell {s : Finset 𝓧} {p : 𝓧 → ℝ≥0∞}
    (hP : ∑ y ∈ s, p y • Measure.dirac y ∈ H) (k : ℕ) (ω : ℕ → 𝓧) :
    finitaryEnvelope H E k ω = ⨆ m, finitarySnell H E m k ω :=
  le_antisymm (iSup₂_le fun σ hσ ↦ iSup_le fun m ↦ (σ.value_le_finitarySnell hσ m le_rfl ω).trans
      (le_iSup (fun m ↦ finitarySnell H E m k ω) m))
    (iSup_le fun m ↦ finitarySnell_le_finitaryEnvelope hP m k ω)

end Finite

/-! ### Upper semi-analyticity -/

section SemiAnalytic

variable [TopologicalSpace 𝓧] [PolishSpace 𝓧] [BorelSpace 𝓧]

/-- **The backward inductions are upper semi-analytic** [Cle26b, Proposition 3]: on a Polish space,
if for every `N` the weights and locations of `N` atoms whose combination is in `H` form an
analytic set, the backward induction of a Borel process is upper semi-analytic. -/
lemma upperSemiAnalytic_finitarySnell (hE : ∀ n, Measurable (E n))
    (hH : ∀ N : ℕ, AnalyticSet
      {p : (Fin N → ℝ≥0∞) × (Fin N → 𝓧) | ∑ i, p.1 i • Measure.dirac (p.2 i) ∈ H})
    (m k : ℕ) : UpperSemiAnalytic (finitarySnell H E m k) := by
  induction m generalizing k with
  | zero => exact (hE k).upperSemiAnalytic
  | succ m ih =>
    have hstep : UpperSemiAnalytic fun ω : ℕ → 𝓧 ↦
        finitaryStep H fun y ↦ finitarySnell H E m (k + 1) (Function.update ω k y) := by
      simp_rw [finitaryStep_eq_iSup]
      refine UpperSemiAnalytic.iSup fun N ↦ ?_
      have hF : UpperSemiAnalytic fun q : (ℕ → 𝓧) × ((Fin N → ℝ≥0∞) × (Fin N → 𝓧)) ↦
          ∑ i, q.2.1 i * finitarySnell H E m (k + 1) (Function.update q.1 k (q.2.2 i)) :=
        UpperSemiAnalytic.ennreal_finsetSum fun i _ ↦ UpperSemiAnalytic.ennreal_mul_left
          ((ih (k + 1)).comp_continuous (continuous_fst.update k
            ((continuous_apply i).comp (continuous_snd.comp continuous_snd))))
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
      exact hF.biSup_right (hH N)
    exact (hE k).upperSemiAnalytic.sup hstep

/-- **The finitary envelope is upper semi-analytic** [Cle26b, Proposition 3]: on a Polish space,
if `H` has a finitely supported member and for every `N` the weights and locations of `N` atoms
whose combination is in `H` form an analytic set, the finitary envelope of a Borel process is upper
semi-analytic, as the countable supremum of the backward inductions. -/
lemma upperSemiAnalytic_finitaryEnvelope (hE : ∀ n, Measurable (E n))
    (hH : ∀ N : ℕ, AnalyticSet
      {p : (Fin N → ℝ≥0∞) × (Fin N → 𝓧) | ∑ i, p.1 i • Measure.dirac (p.2 i) ∈ H})
    {s : Finset 𝓧} {p : 𝓧 → ℝ≥0∞} (hP : ∑ y ∈ s, p y • Measure.dirac y ∈ H) (k : ℕ) :
    UpperSemiAnalytic (finitaryEnvelope H E k) := by
  rw [show finitaryEnvelope H E k = fun ω ↦ ⨆ m, finitarySnell H E m k ω from
    funext (finitaryEnvelope_eq_iSup_finitarySnell hP k)]
  exact UpperSemiAnalytic.iSup fun m ↦ upperSemiAnalytic_finitarySnell hE hH m k

end SemiAnalytic

end ProbabilityTheory
