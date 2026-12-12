/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2025Optimality.Cle2025.Lemma1

/-!
# Lemma 2: existence and uniqueness of the optimal e-class

For a null `H` on a measurable space, an optimal e-class (`IsOptimalClass`: majorising, and
contained in every majorising class) exists exactly when the maximal e-variables form a majorising
class. Then every optimal e-class is the set of maximal e-variables, and it is the only majorising
class whose members are all maximal [Cle25, Lemma 2]. The paper's space is a Borel subset of
`ℝ^d`.

The members of an optimal class are maximal (`IsOptimalClass.isAdmissible`): replacing a member by
a strictly larger bet would give a majorising class that misses it. So an optimal class is a
complete class of admissible bets, the minimal complete class of LMLExplore's
`Filter.isMinimalCompleteClass_iff` (`isOptimalClass_iff_isMinimalCompleteClass`), and it is the
set of admissible bets by Lemma 1.

## Main statements

* `Clerico2025Optimality.IsOptimalClass.isAdmissible`: the members of an optimal class are maximal.
* `Clerico2025Optimality.IsOptimalClass.eq_setOf_isAdmissible`: an optimal class is the set of
  maximal bets.
* `Clerico2025Optimality.isOptimalClass_iff_isMinimalCompleteClass`: the optimal classes are the
  minimal complete classes for the pointwise order.
* `Clerico2025Optimality.lemma_2`: [Cle25, Lemma 2].

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Clerico2025Optimality

section IsOptimalClass

variable {α β : Type*} [PartialOrder β] {𝓑 𝓒 : Set (α → β)} {g : α → β}

/-- For the filter `⊤`, the eventual order is the pointwise order. -/
private lemma eventuallyLE_top_iff {f g : α → β} : f ≤ᶠ[⊤] g ↔ f ≤ g := by
  simp only [EventuallyLE, eventually_top, Pi.le_def]

/-- **The members of an optimal class are maximal** [Cle25, proof of Lemma 2]: if a bet `f` of `𝓑`
were strictly above a member `g`, then the class with `f` in place of `g` would majorise `𝓑`, so
it would contain `g`. -/
lemma IsOptimalClass.isAdmissible (h𝓒 : IsOptimalClass 𝓑 𝓒) (hg : g ∈ 𝓒) :
    IsAdmissible ⊤ 𝓑 g := by
  refine ⟨h𝓒.1.subset hg, fun f hf hgf ↦ ?_⟩
  rw [eventuallyLE_top_iff] at hgf ⊢
  by_contra hfg
  have hne : f ≠ g := fun h ↦ hfg h.le
  have h𝓒' : IsCompleteClass ⊤ 𝓑 (insert f (𝓒 \ {g})) := by
    refine ⟨insert_subset hf (sdiff_subset.trans h𝓒.1.subset), fun e he ↦ ?_⟩
    obtain ⟨k, hk, hek⟩ := h𝓒.1.exists_eventuallyLE e he
    by_cases hkg : k = g
    · subst hkg
      exact ⟨f, mem_insert f _, eventuallyLE_top_iff.2 ((eventuallyLE_top_iff.1 hek).trans hgf)⟩
    · exact ⟨k, mem_insert_of_mem f ⟨hk, hkg⟩, hek⟩
  rcases h𝓒.2 _ h𝓒' hg with h | ⟨-, h⟩
  · exact hne h.symm
  · exact h rfl

/-- **An optimal class is the set of maximal bets** [Cle25, Lemma 2]. -/
lemma IsOptimalClass.eq_setOf_isAdmissible (h𝓒 : IsOptimalClass 𝓑 𝓒) :
    𝓒 = {f | IsAdmissible ⊤ 𝓑 f} := by
  refine subset_antisymm (fun g hg ↦ h𝓒.isAdmissible hg) fun f hf ↦ ?_
  obtain ⟨g, hg, hgf⟩ := h𝓒.1.exists_eventuallyEq_of_isAdmissible hf
  rwa [← funext fun x ↦ eventually_top.1 hgf x]

/-- **The optimal classes are the minimal complete classes** for the pointwise order, that is, the
majorising classes whose members are all maximal. -/
lemma isOptimalClass_iff_isMinimalCompleteClass :
    IsOptimalClass 𝓑 𝓒 ↔ IsMinimalCompleteClass ⊤ 𝓑 𝓒 := by
  refine ⟨fun h𝓒 ↦ h𝓒.1.isMinimalCompleteClass fun _ hg ↦ h𝓒.isAdmissible hg,
    fun h𝓒 ↦ ⟨h𝓒.toIsCompleteClass, fun 𝓒' h𝓒' f hf ↦ ?_⟩⟩
  obtain ⟨g, hg, hgf⟩ := h𝓒'.exists_eventuallyEq_of_isAdmissible (h𝓒.isAdmissible hf)
  rwa [← funext fun x ↦ eventually_top.1 hgf x]

end IsOptimalClass

/-- **The optimal e-class** [Cle25, Lemma 2]: it exists exactly when the maximal e-variables form
a majorising class; it is then the set of maximal e-variables, and the only majorising class of
maximal e-variables. -/
theorem lemma_2 {Z : Type*} [MeasurableSpace Z] (H : Set (Measure Z)) :
    ((∃ 𝓒, IsOptimalClass {E | IsEVar E H} 𝓒) ↔
        IsCompleteClass ⊤ {E | IsEVar E H} {E | IsAdmissible ⊤ {E | IsEVar E H} E}) ∧
      ∀ 𝓒, IsOptimalClass {E | IsEVar E H} 𝓒 →
        𝓒 = {E | IsAdmissible ⊤ {E | IsEVar E H} E} ∧
          ∀ 𝓒', IsCompleteClass ⊤ {E | IsEVar E H} 𝓒' →
            (∀ E ∈ 𝓒', IsAdmissible ⊤ {E | IsEVar E H} E) → 𝓒' = 𝓒 := by
  have hsub {𝓒'} (h𝓒' : IsCompleteClass ⊤ {E | IsEVar E H} 𝓒') :
      {E | IsAdmissible ⊤ {E | IsEVar E H} E} ⊆ 𝓒' := fun _ hE ↦ lemma_1 H h𝓒' hE
  refine ⟨⟨fun ⟨𝓒, h𝓒⟩ ↦ h𝓒.eq_setOf_isAdmissible ▸ h𝓒.1, fun h ↦ ⟨_, h, fun _ ↦ hsub⟩⟩,
    fun 𝓒 h𝓒 ↦ ⟨h𝓒.eq_setOf_isAdmissible, fun 𝓒' h𝓒' hadm ↦ ?_⟩⟩
  rw [h𝓒.eq_setOf_isAdmissible]
  exact subset_antisymm hadm (hsub h𝓒')

end Clerico2025Optimality
