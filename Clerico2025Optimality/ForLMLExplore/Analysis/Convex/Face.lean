/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# The smallest face of a convex set through a point

For a point `x` of a convex set `s`, the directions in which `x` can move both ways inside `s`, the
`v` with `x + ε • v ∈ s` and `x - ε • v ∈ s` for some `ε > 0`, form a submodule
`Convex.faceDirection`. The points `y` of `s` with `y - x` in it are those for which the ray from
`y` through `x` goes on in `s` beyond `x` (`Convex.sub_mem_faceDirection_iff`), and they form an
extreme subset of `s`: the smallest face of `s` containing `x`
(`Convex.isExtreme_setOf_sub_mem_faceDirection`).

In finite dimension, a nonempty convex subset `t` of `s` has a point whose face direction
contains the face direction of every point of `t`, and the differences of the points of `t` with
it (`Convex.exists_forall_faceDirection_le`): the smallest face of `s` containing `t` is the face
of that point. This replaces the relative interiors and minimal faces of the proofs of
[Cle26b, Lemmas 8, 10] with purely algebraic arguments.

## Main definitions

* `Convex.faceDirection`: the directions in which a point of a convex set can move both ways.

## Main statements

* `Convex.sub_mem_faceDirection_iff`: `y - x` is a face direction of `x` exactly when the ray from
  `y` through `x` goes on in `s` beyond `x`.
* `Convex.isExtreme_setOf_sub_mem_faceDirection`: the smallest face of `s` through `x` is an
  extreme subset of `s`.
* `Convex.exists_forall_faceDirection_le`: a convex subset of `s` has a point whose face contains
  the faces of all its points.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open Set

namespace LMLExplore

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {x z : E}

/-- A point `x` lies in the open segment from `z` to the point `x + ε • (x - z)` beyond `x` on the
ray from `z`, for `ε > 0`. -/
lemma mem_openSegment_add_smul_sub {ε : 𝕜} (hε : 0 < ε) :
    x ∈ openSegment 𝕜 z (x + ε • (x - z)) := by
  refine ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by field_simp; ring, ?_⟩
  have h1 : (1 + ε) ≠ 0 := by positivity
  match_scalars
  · field_simp
    ring
  · field_simp

end LMLExplore

namespace Convex

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {s : Set E} {x y z v : E}

/-- If `x` and `x + ε • v` lie in a convex set, so does `x + δ • v` for `0 ≤ δ ≤ ε`. -/
lemma add_smul_mem_of_le (hs : Convex 𝕜 s) (hx : x ∈ s) {ε δ : 𝕜} (hε : 0 < ε)
    (hv : x + ε • v ∈ s) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) : x + δ • v ∈ s := by
  have h := hs.add_smul_mem hx hv (t := δ / ε) ⟨div_nonneg hδ hε.le, div_le_one_of_le₀ hδε hε.le⟩
  rwa [smul_smul, div_mul_cancel₀ _ hε.ne'] at h

/-- The directions in which a point `x` of a convex set `s` can move both ways inside `s`: the
`v` with `x + ε • v ∈ s` and `x - ε • v ∈ s` for some `ε > 0`. It is the direction of the
smallest face of `s` containing `x`. -/
def faceDirection (hs : Convex 𝕜 s) (hx : x ∈ s) : Submodule 𝕜 E where
  carrier := {v | ∃ ε : 𝕜, 0 < ε ∧ x + ε • v ∈ s ∧ x - ε • v ∈ s}
  zero_mem' := ⟨1, one_pos, by simpa using hx, by simpa using hx⟩
  add_mem' := by
    rintro v w ⟨ε, hε, hv₁, hv₂⟩ ⟨δ, hδ, hw₁, hw₂⟩
    have hη : 0 < min ε δ := lt_min hε hδ
    rw [sub_eq_add_neg, ← smul_neg] at hv₂ hw₂
    have hmid : ∀ a b : E, a ∈ s → b ∈ s → (1 / 2 : 𝕜) • a + (1 / 2 : 𝕜) • b ∈ s :=
      fun a b ha hb ↦ hs ha hb (by norm_num) (by norm_num) (by norm_num)
    refine ⟨min ε δ / 2, by positivity, ?_, ?_⟩
    · convert hmid _ _ (hs.add_smul_mem_of_le hx hε hv₁ hη.le (min_le_left _ _))
        (hs.add_smul_mem_of_le hx hδ hw₁ hη.le (min_le_right _ _)) using 1
      module
    · convert hmid _ _ (hs.add_smul_mem_of_le hx hε hv₂ hη.le (min_le_left _ _))
        (hs.add_smul_mem_of_le hx hδ hw₂ hη.le (min_le_right _ _)) using 1
      module
  smul_mem' := by
    rintro c v ⟨ε, hε, hv₁, hv₂⟩
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have h : ε / -c * c = -ε := by field_simp; rw [div_self hc.ne]
      refine ⟨ε / -c, div_pos hε (neg_pos.2 hc), ?_, ?_⟩
      · rwa [smul_smul, h, neg_smul, ← sub_eq_add_neg]
      · rwa [smul_smul, h, neg_smul, sub_neg_eq_add]
    · exact ⟨1, one_pos, by simpa using hx, by simpa using hx⟩
    · have h : ε / c * c = ε := by field_simp
      exact ⟨ε / c, div_pos hε hc, by rwa [smul_smul, h], by rwa [smul_smul, h]⟩

@[simp]
lemma mem_faceDirection (hs : Convex 𝕜 s) (hx : x ∈ s) :
    v ∈ hs.faceDirection hx ↔ ∃ ε : 𝕜, 0 < ε ∧ x + ε • v ∈ s ∧ x - ε • v ∈ s :=
  Iff.rfl

/-- A point `y` of `s` differs from `x` by a face direction of `x` exactly when the ray from `y`
through `x` goes on in `s` beyond `x`. -/
lemma sub_mem_faceDirection_iff (hs : Convex 𝕜 s) (hx : x ∈ s) (hy : y ∈ s) :
    y - x ∈ hs.faceDirection hx ↔ ∃ ε : 𝕜, 0 < ε ∧ x + ε • (x - y) ∈ s := by
  constructor
  · rintro ⟨ε, hε, -, h⟩
    exact ⟨ε, hε, by rwa [← neg_sub, smul_neg, ← sub_eq_add_neg]⟩
  · rintro ⟨ε, hε, h⟩
    have hη : 0 < min ε 1 := lt_min hε one_pos
    refine ⟨min ε 1, hη, hs.add_smul_mem_of_le hx one_pos (by simpa using hy) hη.le
      (min_le_right _ _), ?_⟩
    rw [sub_eq_add_neg, ← smul_neg, neg_sub]
    exact hs.add_smul_mem_of_le hx hε h hη.le (min_le_left _ _)

/-- The face direction of an end of an open segment through `x` is contained in that of `x`. -/
lemma faceDirection_le_of_mem_openSegment (hs : Convex 𝕜 s) (hx : x ∈ s) (hy : y ∈ s)
    (hz : z ∈ s) (h : x ∈ openSegment 𝕜 y z) : hs.faceDirection hy ≤ hs.faceDirection hx := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  rintro v ⟨ε, hε, h₁, h₂⟩
  refine ⟨a * ε, mul_pos ha hε, ?_, ?_⟩
  · convert hs h₁ hz ha.le hb.le hab using 1
    module
  · convert hs h₂ hz ha.le hb.le hab using 1
    module

/-- If `x` lies in an open segment between two points `y` and `z` of `s`, then `y - x` is a face
direction of `x`. -/
lemma sub_mem_faceDirection_of_mem_openSegment (hs : Convex 𝕜 s) (hx : x ∈ s) (hy : y ∈ s)
    (hz : z ∈ s) (h : x ∈ openSegment 𝕜 y z) : y - x ∈ hs.faceDirection hx := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
  rw [hs.sub_mem_faceDirection_iff hx hy]
  refine ⟨(1 - b) / b, div_pos ha hb, ?_⟩
  have hxy : (1 - b) • y + b • z - y = b • (z - y) := by module
  rw [hxy, smul_smul, div_mul_cancel₀ _ hb.ne']
  convert hz using 1
  module

/-- If `y - x` is a face direction of `x`, the face direction of `y` is contained in that of
`x`. -/
lemma faceDirection_le_of_sub_mem (hs : Convex 𝕜 s) (hx : x ∈ s) (hy : y ∈ s)
    (h : y - x ∈ hs.faceDirection hx) : hs.faceDirection hy ≤ hs.faceDirection hx := by
  obtain ⟨ε, hε, hw⟩ := (hs.sub_mem_faceDirection_iff hx hy).1 h
  exact hs.faceDirection_le_of_mem_openSegment hx hy hw
    (LMLExplore.mem_openSegment_add_smul_sub hε)

/-- If `z ∈ s` and the point `x + ε • (x - z)` beyond `x` on the ray from `z` lies in `s`, for some
`ε > 0`, then `x ∈ s`. -/
lemma mem_of_add_smul_sub_mem (hs : Convex 𝕜 s) (hz : z ∈ s) {ε : 𝕜} (hε : 0 < ε)
    (h : x + ε • (x - z) ∈ s) : x ∈ s :=
  hs.openSegment_subset hz h (LMLExplore.mem_openSegment_add_smul_sub hε)

/-- The points `y` of `s` such that `y - x` is a face direction of `x` form an extreme subset of
`s`: the smallest face of `s` containing `x`. -/
lemma isExtreme_setOf_sub_mem_faceDirection (hs : Convex 𝕜 s) (hx : x ∈ s) :
    IsExtreme 𝕜 s {y | y ∈ s ∧ y - x ∈ hs.faceDirection hx} := by
  refine ⟨fun y ⟨hy, _⟩ ↦ hy, fun y₁ hy₁ y₂ hy₂ y hyB hseg ↦ ?_⟩
  obtain ⟨hy, hyx⟩ := hyB
  rw [Set.mem_ofPred_eq]
  exact ⟨hy₁, by simpa using add_mem (hs.faceDirection_le_of_sub_mem hx hy hyx
    (hs.sub_mem_faceDirection_of_mem_openSegment hy hy₁ hy₂ hseg)) hyx⟩

/-- In finite dimension, a nonempty convex subset `t` of a convex set `s` has a point `x` whose
face direction in `s` contains the face direction of every point `y` of `t`, and `y - x`. -/
lemma exists_forall_faceDirection_le [FiniteDimensional 𝕜 E] (hs : Convex 𝕜 s) {t : Set E}
    (ht : Convex 𝕜 t) (hts : t ⊆ s) (htne : t.Nonempty) :
    ∃ x, ∃ hx : x ∈ t, ∀ y (hy : y ∈ t), hs.faceDirection (hts hy) ≤ hs.faceDirection (hts hx) ∧
      y - x ∈ hs.faceDirection (hts hx) := by
  set f : t → ℕ := fun y ↦ Module.finrank 𝕜 (hs.faceDirection (hts y.property))
  obtain ⟨⟨x, hx⟩, hmax⟩ : ∃ p : t, ∀ q : t, f q ≤ f p := by
    have hbdd : BddAbove (range f) :=
      ⟨Module.finrank 𝕜 E, by rintro _ ⟨q, rfl⟩; exact Submodule.finrank_le _⟩
    obtain ⟨p, hp⟩ := Nat.sSup_mem ⟨_, Set.mem_range_self (⟨_, htne.some_mem⟩ : t)⟩ hbdd
    exact ⟨p, fun q ↦ hp ▸ le_csSup hbdd ⟨q, rfl⟩⟩
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  have hm : (1 / 2 : 𝕜) • x + (1 / 2 : 𝕜) • y ∈ t :=
    ht hx hy (by norm_num) (by norm_num) (by norm_num)
  have hseg : (1 / 2 : 𝕜) • x + (1 / 2 : 𝕜) • y ∈ openSegment 𝕜 x y :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hseg' := openSegment_symm 𝕜 x y ▸ hseg
  have heq : hs.faceDirection (hts hx) = hs.faceDirection (hts hm) :=
    Submodule.eq_of_le_of_finrank_le
      (hs.faceDirection_le_of_mem_openSegment (hts hm) (hts hx) (hts hy) hseg) (hmax ⟨_, hm⟩)
  rw [heq]
  refine ⟨hs.faceDirection_le_of_mem_openSegment (hts hm) (hts hy) (hts hx) hseg', ?_⟩
  simpa using sub_mem (hs.sub_mem_faceDirection_of_mem_openSegment (hts hm) (hts hy) (hts hx)
    hseg') (hs.sub_mem_faceDirection_of_mem_openSegment (hts hm) (hts hx) (hts hy) hseg)

end Convex
