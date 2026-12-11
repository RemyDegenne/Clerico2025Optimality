/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Clerico2025Optimality.ForLMLExplore.MeasureTheory.Constructions.Polish.Novikov
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Borel selection of dominating hyperplanes

Let `X` be a Polish space with its Borel σ-algebra and `f : X × ℝⁿ → [-∞, ∞]` upper
semi-analytic. If every section `f (x, ·)` lies below some affine function
`y ↦ b x ⬝ᵥ y + c x`, then `b` and `c` can be chosen Borel [Cle26c, Theorem 1]. The coefficients
may be chosen linear when the bound is linear [Cle26c, Corollary 2], and the result transfers to
a Borel feature map `φ : Y → V` into a finite-dimensional real inner product space: an upper
semi-analytic `f : X × Y → [-∞, ∞]` below `⟪γ x, φ y⟫` lies below `⟪Γ x, φ y⟫` for a Borel `Γ`
[Cle26c, Corollary 3].

The functions take values in `EReal`, and may be `⊥`. So a function on `X × Y`, for an analytic
`Y ⊆ ℝⁿ`, is covered by extending it by `⊥` off `Y`, which is [Cle26c, Corollary 1].

## Main results

* `MeasureTheory.exists_measurable_le_dotProduct_add`: [Cle26c, Theorem 1, Corollary 1], the
  Borel selection of a dominating affine function.
* `MeasureTheory.exists_measurable_le_dotProduct`: [Cle26c, Corollary 2], the Borel selection of
  a dominating linear function.
* `MeasureTheory.exists_measurable_le_inner`, `MeasureTheory.exists_measurable_le_inner_real`:
  [Cle26c, Corollary 3], the Borel selection of a dominating linear function of a feature map.

## Implementation notes

The proof of [Cle26c, Theorem 1] is an induction on `n`, on `Fin n → ℝ` with the dot product. The
case `n = 0` is the Borel majorant of `MeasureTheory.UpperSemiAnalytic.exists_measurable_ge`. For
`n + 1`, write `t = y (Fin.last n)`. For `y`, `y'` with `t' ≤ 0 ≤ t`, not both zero, the segment
between them crosses the hyperplane `t = 0` at a point `crossing y y'`, and the weighted average
`(t f (x, y') - t' f (x, y)) / (t - t')` lies below any affine bound at that point. The supremum
`F` of these averages above each point of the hyperplane is upper semi-analytic and real, and
contains `f` on the hyperplane. The induction hypothesis bounds it by a Borel affine function
`B x ⬝ᵥ z + C x`. The last coefficient must then lie above the slopes on the side `t > 0` and below
those on the side `t < 0`, and the analytic separation of
`MeasureTheory.exists_measurable_rat_le_le_of_analyticSet` chooses it Borel. Unlike [Cle26c], the
function is first made real by `max f (-y ⬝ᵥ y)` and the hyperplane is covered by the averages with
`t = 0`, so no separate maximum with `f` is needed.

## References

* [Cle26c] E. Clerico, *Borel selection of dominating hyperplanes*, arXiv:2603.19973v2.
-/

@[expose] public section

open Set Function
open scoped RealInnerProductSpace

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

section Induction

variable {n : ℕ}

/-- The point where the segment between `y'` and `y` crosses the hyperplane `{y (Fin.last n) = 0}`,
in the first `n` coordinates. -/
private noncomputable def crossing (y y' : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  (y (Fin.last n) - y' (Fin.last n))⁻¹ •
    (y (Fin.last n) • Fin.init y' - y' (Fin.last n) • Fin.init y)

private lemma dotProduct_eq_init (v w : Fin (n + 1) → ℝ) :
    v ⬝ᵥ w = Fin.init v ⬝ᵥ Fin.init w + v (Fin.last n) * w (Fin.last n) := by
  simp [dotProduct, Fin.sum_univ_castSucc, Fin.init]

/-- The weighted average of an affine function at `y` and `y'` is its value at the crossing. -/
private lemma crossing_affine (a : Fin n → ℝ) (α κ : ℝ) {y y' : Fin (n + 1) → ℝ}
    (h : y' (Fin.last n) < y (Fin.last n)) :
    (y (Fin.last n) * (a ⬝ᵥ Fin.init y' + α * y' (Fin.last n) + κ) -
      y' (Fin.last n) * (a ⬝ᵥ Fin.init y + α * y (Fin.last n) + κ)) /
      (y (Fin.last n) - y' (Fin.last n)) = a ⬝ᵥ crossing y y' + κ := by
  have hne : y (Fin.last n) - y' (Fin.last n) ≠ 0 := sub_ne_zero.2 h.ne'
  simp only [crossing, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  field_simp
  ring

/-- The induction step of [Cle26c, Theorem 1], for real functions. -/
private lemma exists_measurable_le_dotProduct_add_real_succ
    (ih : ∀ {f : X × (Fin n → ℝ) → ℝ}, UpperSemiAnalytic f → ∀ {b : X → Fin n → ℝ} {c : X → ℝ},
      (∀ x y, f (x, y) ≤ b x ⬝ᵥ y + c x) → ∃ B : X → Fin n → ℝ, ∃ C : X → ℝ,
        Measurable B ∧ Measurable C ∧ ∀ x y, f (x, y) ≤ B x ⬝ᵥ y + C x)
    {f : X × (Fin (n + 1) → ℝ) → ℝ} (hf : UpperSemiAnalytic f) {b : X → Fin (n + 1) → ℝ}
    {c : X → ℝ} (hfb : ∀ x y, f (x, y) ≤ b x ⬝ᵥ y + c x) :
    ∃ B : X → Fin (n + 1) → ℝ, ∃ C : X → ℝ, Measurable B ∧ Measurable C ∧
      ∀ x y, f (x, y) ≤ B x ⬝ᵥ y + C x := by
  -- the pairs on both sides of the hyperplane, and the weighted averages of `f` at them
  let Γ : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
    {p | 0 ≤ p.1 (Fin.last n) ∧ p.2 (Fin.last n) ≤ 0 ∧ p.2 (Fin.last n) < p.1 (Fin.last n)}
  let g : X → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ := fun x p ↦
    (p.1 (Fin.last n) * f (x, p.2) - p.2 (Fin.last n) * f (x, p.1)) /
      (p.1 (Fin.last n) - p.2 (Fin.last n))
  have hg_le : ∀ x, ∀ p ∈ Γ, g x p ≤ Fin.init (b x) ⬝ᵥ crossing p.1 p.2 + c x := by
    rintro x ⟨y, y'⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    rw [← crossing_affine (Fin.init (b x)) (b x (Fin.last n)) (c x) h3]
    refine div_le_div_of_nonneg_right ?_ (sub_pos.2 h3).le
    have e1 := hfb x y
    have e2 := hfb x y'
    rw [dotProduct_eq_init] at e1 e2
    nlinarith [mul_le_mul_of_nonneg_left e2 h1, mul_le_mul_of_nonpos_left e1 h2]
  have hΓ_mem : ∀ z : Fin n → ℝ, ((Fin.snoc z 0 : Fin (n + 1) → ℝ),
      (Fin.snoc z (-1) : Fin (n + 1) → ℝ)) ∈ Γ ∧
      crossing (Fin.snoc z 0 : Fin (n + 1) → ℝ) (Fin.snoc z (-1)) = z := fun z ↦
    ⟨⟨by simp, by simp, by simp⟩, by simp [crossing]⟩
  -- `F x z` is the supremum of the averages above the point `z` of the hyperplane
  let V : X → (Fin n → ℝ) → Set ℝ := fun x z ↦ g x '' {p ∈ Γ | crossing p.1 p.2 = z}
  have hV_ne : ∀ x z, (V x z).Nonempty := fun x z ↦ ⟨_, mem_image_of_mem _ (hΓ_mem z)⟩
  have hV_bdd : ∀ x z, BddAbove (V x z) := fun x z ↦ ⟨Fin.init (b x) ⬝ᵥ z + c x, by
    rintro _ ⟨p, ⟨hp, rfl⟩, rfl⟩
    exact hg_le x p hp⟩
  let F : X × (Fin n → ℝ) → ℝ := fun q ↦ sSup (V q.1 q.2)
  have hgF : ∀ x, ∀ p ∈ Γ, g x p ≤ F (x, crossing p.1 p.2) := fun x p hp ↦
    le_csSup (hV_bdd _ _) ⟨p, ⟨hp, rfl⟩, rfl⟩
  have hFb : ∀ x z, F (x, z) ≤ Fin.init (b x) ⬝ᵥ z + c x := fun x z ↦
    csSup_le (hV_ne x z) (by rintro _ ⟨p, ⟨hp, rfl⟩, rfl⟩; exact hg_le x p hp)
  have hF : UpperSemiAnalytic F := by
    intro c₀
    let H : X × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ := fun q ↦
      max (q.2.1 (Fin.last n)) 0 * f (q.1, q.2.2) + max (-q.2.2 (Fin.last n)) 0 * f (q.1, q.2.1)
    have hH : UpperSemiAnalytic H := by
      have h1 := (hf.comp_continuous (g := fun q : X × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
        (q.1, q.2.2)) (by fun_prop)).mul_left_of_nonneg
        (w := fun q ↦ max (q.2.1 (Fin.last n)) 0) (by fun_prop) (fun q ↦ le_max_right _ _)
      have h2 := (hf.comp_continuous (g := fun q : X × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
        (q.1, q.2.1)) (by fun_prop)).mul_left_of_nonneg
        (w := fun q ↦ max (-q.2.2 (Fin.last n)) 0) (by fun_prop) (fun q ↦ le_max_right _ _)
      exact h1.add h2
    let S : Set (X × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
      {q | c₀ * (q.2.1 (Fin.last n) - q.2.2 (Fin.last n)) < H q} ∩
        ({q | 0 ≤ q.2.1 (Fin.last n)} ∩ {q | q.2.2 (Fin.last n) ≤ 0} ∩
          {q | q.2.2 (Fin.last n) < q.2.1 (Fin.last n)})
    have hS : AnalyticSet S := (hH.analyticSet_lt (by fun_prop)).inter_measurableSet
      (((measurableSet_le measurable_const (by fun_prop)).inter
        (measurableSet_le (by fun_prop) measurable_const)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop)))
    have hcont : ContinuousOn (fun q : X × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
        (q.1, crossing q.2.1 q.2.2)) S := by
      intro q hq
      have hne : q.2.1 (Fin.last n) - q.2.2 (Fin.last n) ≠ 0 := sub_ne_zero.2 hq.2.2.ne'
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun q : X × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
          (q.2.1 (Fin.last n) - q.2.2 (Fin.last n))⁻¹) q :=
        ContinuousAt.inv₀ (f := fun q : X × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
          q.2.1 (Fin.last n) - q.2.2 (Fin.last n)) (by fun_prop) hne
      have h2 : Continuous fun q : X × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
          q.2.1 (Fin.last n) • Fin.init q.2.2 - q.2.2 (Fin.last n) • Fin.init q.2.1 := by
        unfold Fin.init
        fun_prop
      exact continuousAt_fst.prodMk (h1.smul h2.continuousAt)
    convert hS.image_of_continuousOn hcont using 1
    ext ⟨x, z⟩
    simp only [mem_ofPred_eq, mem_image, Prod.mk.injEq]
    constructor
    · intro hxz
      obtain ⟨_, ⟨p, ⟨hp, rfl⟩, rfl⟩, hlt⟩ := (lt_csSup_iff (hV_bdd x z) (hV_ne x z)).1 hxz
      obtain ⟨h1, h2, h3⟩ := hp
      refine ⟨(x, p.1, p.2), ⟨?_, ⟨h1, h2⟩, h3⟩, rfl, rfl⟩
      have hpos : 0 < p.1 (Fin.last n) - p.2 (Fin.last n) := sub_pos.2 h3
      simp only [H, mem_ofPred_eq, max_eq_left h1, max_eq_left (neg_nonneg.2 h2)]
      have := (lt_div_iff₀ hpos).1 hlt
      linarith
    · rintro ⟨⟨x', y, y'⟩, ⟨hlt, ⟨h1, h2⟩, h3⟩, rfl, rfl⟩
      simp only [mem_ofPred_eq] at h1 h2 h3 hlt
      refine lt_of_lt_of_le ?_ (hgF x' (y, y') ⟨h1, h2, h3⟩)
      have hpos : 0 < y (Fin.last n) - y' (Fin.last n) := sub_pos.2 h3
      simp only [H, max_eq_left h1, max_eq_left (neg_nonneg.2 h2)] at hlt
      change c₀ < (y (Fin.last n) * f (x', y') - y' (Fin.last n) * f (x', y)) /
        (y (Fin.last n) - y' (Fin.last n))
      exact (lt_div_iff₀ hpos).2 (by linarith)
  obtain ⟨B', C, hB', hC, hFB⟩ := ih hF hFb
  have key : ∀ x, ∀ p ∈ Γ, g x p ≤ B' x ⬝ᵥ crossing p.1 p.2 + C x := fun x p hp ↦
    (hgF x p hp).trans (hFB x _)
  -- the last coefficient lies above the slopes for `t > 0` and below those for `t < 0`
  let G : ℚ → X × (Fin (n + 1) → ℝ) → ℝ := fun q p ↦
    B' p.1 ⬝ᵥ Fin.init p.2 + q * p.2 (Fin.last n) + C p.1
  have hG : ∀ q, Measurable (G q) := fun q ↦ by
    simp only [G, dotProduct, Fin.init]
    fun_prop
  let P : ℚ → Set X := fun q ↦ {x | ∃ y, 0 < y (Fin.last n) ∧ G q (x, y) < f (x, y)}
  let N : ℚ → Set X := fun q ↦ {x | ∃ y, y (Fin.last n) < 0 ∧ G q (x, y) < f (x, y)}
  have hP : ∀ q, AnalyticSet (P q) := fun q ↦ by
    convert ((hf.analyticSet_lt (hG q)).inter_measurableSet
      (measurableSet_lt (f := fun _ : X × (Fin (n + 1) → ℝ) ↦ (0 : ℝ))
        (g := fun p ↦ p.2 (Fin.last n)) measurable_const (by fun_prop))).image_of_continuous
      continuous_fst using 1
    ext x
    simp [P, and_comm]
  have hN : ∀ q, AnalyticSet (N q) := fun q ↦ by
    convert ((hf.analyticSet_lt (hG q)).inter_measurableSet
      (measurableSet_lt (f := fun p : X × (Fin (n + 1) → ℝ) ↦ p.2 (Fin.last n))
        (g := fun _ ↦ (0 : ℝ)) (by fun_prop) measurable_const)).image_of_continuous
      continuous_fst using 1
    ext x
    simp [N, and_comm]
  have hPN : ∀ q, Disjoint (P q) (N q) := by
    intro q
    refine disjoint_left.2 fun x ⟨y, hy, hfy⟩ ⟨y', hy', hfy'⟩ ↦ ?_
    have h3 : y' (Fin.last n) < y (Fin.last n) := hy'.trans hy
    have := key x (y, y') ⟨hy.le, hy'.le, h3⟩
    dsimp only at this
    rw [← crossing_affine (B' x) q (C x) h3] at this
    simp only [g] at this
    rw [div_le_div_iff_of_pos_right (sub_pos.2 h3)] at this
    simp only [G] at hfy hfy'
    nlinarith [mul_lt_mul_of_pos_left hfy' hy, mul_lt_mul_of_neg_left hfy hy']
  have hN_mono : Monotone N := by
    rintro q q' hqq' x ⟨y, hy, hfy⟩
    refine ⟨y, hy, lt_of_le_of_lt ?_ hfy⟩
    simp only [G]
    have : (q' : ℝ) * y (Fin.last n) ≤ q * y (Fin.last n) :=
      mul_le_mul_of_nonpos_right (Rat.cast_le.2 hqq') hy.le
    linarith
  have hP_ex : ∀ x, ∃ q, x ∈ P q := by
    intro x
    obtain ⟨q, hq⟩ := exists_rat_lt (f (x, Fin.snoc 0 1) - C x)
    exact ⟨q, Fin.snoc 0 1, by simp, by simp only [G]; simp; linarith⟩
  have hN_ex : ∀ x, ∃ q, x ∈ N q := by
    intro x
    obtain ⟨q, hq⟩ := exists_rat_gt (C x - f (x, Fin.snoc 0 (-1)))
    exact ⟨q, Fin.snoc 0 (-1), by simp, by simp only [G]; simp; linarith⟩
  obtain ⟨s, hs, hPs, hNs⟩ :=
    exists_measurable_rat_le_le_of_analyticSet hP hN hPN hN_mono hP_ex hN_ex
  refine ⟨fun x ↦ Fin.snoc (B' x) (s x), C, ?_, hC, fun x y ↦ ?_⟩
  · refine measurable_pi_iff.2 fun i ↦ ?_
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact hs
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp hB'
  rw [dotProduct_eq_init]
  simp only [Fin.init_snoc, Fin.snoc_last]
  rcases lt_trichotomy (y (Fin.last n)) 0 with hy | hy | hy
  · by_contra! H
    set t := y (Fin.last n)
    set δ := (f (x, y) - (B' x ⬝ᵥ Fin.init y + s x * t + C x)) / -t
    have hδ : 0 < δ := div_pos (by linarith) (by linarith)
    have hδt : δ * -t = f (x, y) - (B' x ⬝ᵥ Fin.init y + s x * t + C x) :=
      div_mul_cancel₀ _ (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s x - δ < s x by linarith)
    have hxN : x ∈ N q := ⟨y, hy, by
      simp only [G]
      nlinarith [mul_neg_of_pos_of_neg (show (0 : ℝ) < q - s x + δ by linarith) hy]⟩
    exact (hNs q x hxN).not_gt hq2
  · have := key x (y, Fin.snoc (Fin.init y) (-1)) ⟨hy.ge, by simp, by simp [hy]⟩
    simpa [g, crossing, hy] using this
  · by_contra! H
    set t := y (Fin.last n)
    set δ := (f (x, y) - (B' x ⬝ᵥ Fin.init y + s x * t + C x)) / t
    have hδ : 0 < δ := div_pos (by linarith) hy
    have hδt : δ * t = f (x, y) - (B' x ⬝ᵥ Fin.init y + s x * t + C x) :=
      div_mul_cancel₀ _ hy.ne'
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s x < s x + δ by linarith)
    have hxP : x ∈ P q := ⟨y, hy, by
      simp only [G]
      nlinarith [mul_pos (show (0 : ℝ) < s x + δ - q by linarith) hy]⟩
    exact (hPs q x hxP).not_gt hq1

/-- [Cle26c, Theorem 1] for real functions on the whole space. -/
private lemma exists_measurable_le_dotProduct_add_real (n : ℕ) {f : X × (Fin n → ℝ) → ℝ}
    (hf : UpperSemiAnalytic f) {b : X → Fin n → ℝ} {c : X → ℝ}
    (hfb : ∀ x y, f (x, y) ≤ b x ⬝ᵥ y + c x) :
    ∃ B : X → Fin n → ℝ, ∃ C : X → ℝ, Measurable B ∧ Measurable C ∧
      ∀ x y, f (x, y) ≤ B x ⬝ᵥ y + C x := by
  induction n generalizing c with
  | zero =>
    obtain ⟨C, hC, hfC⟩ := (hf.comp_continuous (g := fun x : X ↦ (x, (0 : Fin 0 → ℝ)))
      (by fun_prop)).exists_measurable_ge
    refine ⟨0, C, measurable_const, hC, fun x y ↦ ?_⟩
    rw [Subsingleton.elim y 0]
    simpa using hfC x
  | succ n ih => exact exists_measurable_le_dotProduct_add_real_succ ih hf hfb

end Induction

/-- **Hyperplane selection** [Cle26c, Theorem 1, Corollary 1]: let `X` be Polish and
`f : X × ℝⁿ → [-∞, ∞]` upper semi-analytic. If `f (x, y) ≤ b x ⬝ᵥ y + c x` for some maps `b`, `c`,
then the same holds for some Borel maps `B`, `C`. For a real function on `X × Y` with `Y ⊆ ℝⁿ`
Borel, or analytic, extend it by `⊥` off `Y`. -/
theorem exists_measurable_le_dotProduct_add {n : ℕ} {f : X × (Fin n → ℝ) → EReal}
    (hf : UpperSemiAnalytic f) {b : X → Fin n → ℝ} {c : X → ℝ}
    (hfb : ∀ x y, f (x, y) ≤ ((b x ⬝ᵥ y + c x : ℝ) : EReal)) :
    ∃ B : X → Fin n → ℝ, ∃ C : X → ℝ, Measurable B ∧ Measurable C ∧
      ∀ x y, f (x, y) ≤ ((B x ⬝ᵥ y + C x : ℝ) : EReal) := by
  -- make `f` real: `max f (-y ⬝ᵥ y)` keeps an affine bound
  let m : X × (Fin n → ℝ) → EReal := fun p ↦ max (f p) ((-(p.2 ⬝ᵥ p.2) : ℝ) : EReal)
  have hq : ∀ (x : X) (y : Fin n → ℝ), -(y ⬝ᵥ y) ≤ b x ⬝ᵥ y + b x ⬝ᵥ b x / 4 := by
    intro x y
    simp only [dotProduct, ← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (y i + b x i / 2)]
  have hm_le : ∀ x y, m (x, y) ≤ ((b x ⬝ᵥ y + max (c x) (b x ⬝ᵥ b x / 4) : ℝ) : EReal) := by
    intro x y
    refine max_le ((hfb x y).trans (EReal.coe_le_coe_iff.2 ?_)) (EReal.coe_le_coe_iff.2 ?_)
    · linarith [le_max_left (c x) (b x ⬝ᵥ b x / 4)]
    · linarith [hq x y, le_max_right (c x) (b x ⬝ᵥ b x / 4)]
  have hm_ne_bot : ∀ p, m p ≠ ⊥ := fun p ↦
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_max_right _ _)
  have hm_ne_top : ∀ p, m p ≠ ⊤ := fun p ↦
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hm_le p.1 p.2)
  have hm : UpperSemiAnalytic m := by
    have hmeas : Measurable fun p : X × (Fin n → ℝ) ↦ ((-(p.2 ⬝ᵥ p.2) : ℝ) : EReal) := by
      refine Measurable.coe_real_ereal ?_
      simp only [dotProduct]
      fun_prop
    exact hf.sup hmeas.upperSemiAnalytic
  have hmr : UpperSemiAnalytic fun p ↦ (m p).toReal := by
    rw [← upperSemiAnalytic_coe_ereal_iff]
    convert hm using 1
    funext p
    exact EReal.coe_toReal (hm_ne_top p) (hm_ne_bot p)
  obtain ⟨B, C, hB, hC, hBC⟩ := exists_measurable_le_dotProduct_add_real n hmr
    (b := b) (c := fun x ↦ max (c x) (b x ⬝ᵥ b x / 4)) fun x y ↦ by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hm_ne_top _) (hm_ne_bot _)]
      exact hm_le x y
  refine ⟨B, C, hB, hC, fun x y ↦ ?_⟩
  have h1 : f (x, y) ≤ m (x, y) := le_max_left _ _
  rw [← EReal.coe_toReal (hm_ne_top (x, y)) (hm_ne_bot (x, y))] at h1
  exact h1.trans (EReal.coe_le_coe_iff.2 (hBC x y))

private lemma coe_lt_coe_mul_iff {c t : ℝ} (ht : 0 < t) {e : EReal} :
    (c : EReal) < (t : EReal) * e ↔ ((c / t : ℝ) : EReal) < e := by
  induction e using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos ht]
  | top => simp [EReal.coe_mul_top_of_pos ht]
  | coe r => rw [← EReal.coe_mul, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, div_lt_iff₀' ht]

private lemma coe_mul_le_coe_mul {t r : ℝ} (ht : 0 < t) {e : EReal} (he : e ≤ r) :
    (t : EReal) * e ≤ ((t * r : ℝ) : EReal) := by
  induction e using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos ht]
  | top => simp at he
  | coe s =>
    rw [← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 he) ht.le)

/-- **Linear functional selection** [Cle26c, Corollary 2]: let `X` be Polish and
`f : X × ℝⁿ → [-∞, ∞]` upper semi-analytic. If `f (x, y) ≤ a x ⬝ᵥ y` for some map `a`, then the
same holds for some Borel map `A`. -/
lemma exists_measurable_le_dotProduct {n : ℕ} {f : X × (Fin n → ℝ) → EReal}
    (hf : UpperSemiAnalytic f) {a : X → Fin n → ℝ}
    (hfa : ∀ x y, f (x, y) ≤ ((a x ⬝ᵥ y : ℝ) : EReal)) :
    ∃ A : X → Fin n → ℝ, Measurable A ∧ ∀ x y, f (x, y) ≤ ((A x ⬝ᵥ y : ℝ) : EReal) := by
  -- the supremum of `f` over the ray through `z`, rescaled: a positively homogeneous function
  let h : X × (Fin n → ℝ) → EReal := fun p ↦
    ⨆ t : ℝ, ⨆ (_ : 0 < t), (t : EReal) * f (p.1, t⁻¹ • p.2)
  have hh : UpperSemiAnalytic h := by
    refine upperSemiAnalytic_iff_forall_coe.2 fun c ↦ ?_
    have hS : AnalyticSet ({q : (X × (Fin n → ℝ)) × ℝ |
        ((c / q.2 : ℝ) : EReal) < f (q.1.1, q.2⁻¹ • q.1.2)} ∩ {q | 0 < q.2}) :=
      ((hf.comp_measurable (g := fun q : (X × (Fin n → ℝ)) × ℝ ↦ (q.1.1, q.2⁻¹ • q.1.2))
        (by fun_prop)).analyticSet_lt (by fun_prop)).inter_measurableSet
        (measurableSet_lt measurable_const measurable_snd)
    convert hS.image_of_continuous continuous_fst using 1
    ext ⟨x, z⟩
    simp only [h, mem_ofPred_eq, lt_iSup_iff, mem_image, mem_inter_iff]
    constructor
    · rintro ⟨t, ht, hlt⟩
      exact ⟨((x, z), t), ⟨(coe_lt_coe_mul_iff ht).1 hlt, ht⟩, rfl⟩
    · rintro ⟨⟨⟨x', z'⟩, t⟩, ⟨hlt, ht⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨t, ht, (coe_lt_coe_mul_iff ht).2 hlt⟩
  have hha : ∀ x z, h (x, z) ≤ ((a x ⬝ᵥ z + 0 : ℝ) : EReal) := by
    intro x z
    refine iSup₂_le fun t ht ↦ ?_
    refine (coe_mul_le_coe_mul ht (hfa _ _)).trans_eq ?_
    rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, add_zero]
  obtain ⟨B, C, hB, -, hBC⟩ := exists_measurable_le_dotProduct_add hh hha
  refine ⟨B, hB, fun x y ↦ ?_⟩
  have key : ∀ t : ℝ, 0 < t → (t : EReal) * f (x, y) ≤ ((t * (B x ⬝ᵥ y) + C x : ℝ) : EReal) := by
    intro t ht
    have h1 : (t : EReal) * f (x, y) ≤ h (x, t • y) := by
      refine le_iSup₂_of_le t ht ?_
      rw [inv_smul_smul₀ ht.ne']
    refine h1.trans ((hBC x (t • y)).trans_eq ?_)
    rw [dotProduct_smul, smul_eq_mul]
  have hfa' := hfa x y
  generalize f (x, y) = e at key hfa'
  induction e using EReal.rec with
  | bot => exact bot_le
  | top => simp at hfa'
  | coe r =>
    refine EReal.coe_le_coe_iff.2 (le_of_not_gt fun H ↦ ?_)
    have ht : 0 < (|C x| + 1) / (r - B x ⬝ᵥ y) := div_pos (by positivity) (sub_pos.2 H)
    have := key _ ht
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at this
    have he : (|C x| + 1) / (r - B x ⬝ᵥ y) * (r - B x ⬝ᵥ y) = |C x| + 1 :=
      div_mul_cancel₀ _ (sub_pos.2 H).ne'
    nlinarith [le_abs_self (C x)]

variable {Y V : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- **Feature selection** [Cle26c, Corollary 3]: let `X`, `Y` be Polish, `f : X × Y → [-∞, ∞]` upper
semi-analytic and `φ : Y → V` Borel, with `V` a finite-dimensional real inner product space. If
`f (x, y) ≤ ⟪γ x, φ y⟫` for some map `γ`, then the same holds for some Borel map `Γ`. -/
lemma exists_measurable_le_inner {f : X × Y → EReal} (hf : UpperSemiAnalytic f) {φ : Y → V}
    (hφ : Measurable φ) {γ : X → V} (hfγ : ∀ x y, f (x, y) ≤ ((⟪γ x, φ y⟫ : ℝ) : EReal)) :
    ∃ Γ : X → V, Measurable Γ ∧ ∀ x y, f (x, y) ≤ ((⟪Γ x, φ y⟫ : ℝ) : EReal) := by
  -- coordinates in an orthonormal basis
  let e := stdOrthonormalBasis ℝ V
  let κ : V → Fin (Module.finrank ℝ V) → ℝ := fun v i ↦ ⟪e i, v⟫
  have hκ : Continuous κ := continuous_pi fun i ↦ continuous_const.inner continuous_id
  have hinner : ∀ u v, ⟪u, v⟫ = κ u ⬝ᵥ κ v := fun u v ↦ by
    rw [← e.sum_inner_mul_inner u v]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
  -- the supremum of `f` over the points with given features
  let g : X × (Fin (Module.finrank ℝ V) → ℝ) → EReal := fun p ↦
    ⨆ y, ⨆ (_ : κ (φ y) = p.2), f (p.1, y)
  have hg : UpperSemiAnalytic g := by
    intro c
    convert (hf c).image_of_measurable (g := fun p : X × Y ↦ (p.1, κ (φ p.2)))
      (measurable_fst.prodMk (hκ.measurable.comp (hφ.comp measurable_snd))) using 1
    ext ⟨x, z⟩
    simp only [g, mem_ofPred_eq, lt_iSup_iff, mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨y, rfl, hy⟩
      exact ⟨x, y, hy, rfl, rfl⟩
    · rintro ⟨x', y, hy, rfl, rfl⟩
      exact ⟨y, rfl, hy⟩
  have hgγ : ∀ x z, g (x, z) ≤ ((κ (γ x) ⬝ᵥ z : ℝ) : EReal) := fun x z ↦
    iSup₂_le fun y hy ↦ by
      dsimp only at hy ⊢
      rw [← hy, ← hinner]
      exact hfγ x y
  obtain ⟨A, hA, hgA⟩ := exists_measurable_le_dotProduct hg hgγ
  refine ⟨fun x ↦ ∑ i, A x i • e i, ?_, fun x y ↦ ?_⟩
  · exact Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hA).smul_const (e i)
  · have : ⟪∑ i, A x i • e i, φ y⟫ = A x ⬝ᵥ κ (φ y) := by
      simp [sum_inner, real_inner_smul_left, dotProduct, κ]
    rw [this]
    have hfg : f (x, y) ≤ g (x, κ (φ y)) :=
      le_iSup₂_of_le (f := fun y' (_ : κ (φ y') = κ (φ y)) ↦ f (x, y')) y rfl le_rfl
    exact hfg.trans (hgA x _)

/-- **Feature selection** [Cle26c, Corollary 3], for real functions: let `X`, `Y` be Polish,
`f : X × Y → ℝ` upper semi-analytic and `φ : Y → V` Borel. If `f (x, y) ≤ ⟪γ x, φ y⟫` for some map
`γ`, then the same holds for some Borel map `Γ`. -/
lemma exists_measurable_le_inner_real {f : X × Y → ℝ} (hf : UpperSemiAnalytic f) {φ : Y → V}
    (hφ : Measurable φ) {γ : X → V} (hfγ : ∀ x y, f (x, y) ≤ ⟪γ x, φ y⟫) :
    ∃ Γ : X → V, Measurable Γ ∧ ∀ x y, f (x, y) ≤ ⟪Γ x, φ y⟫ := by
  obtain ⟨Γ, hΓ, h⟩ := exists_measurable_le_inner (f := fun p ↦ (f p : EReal))
    (upperSemiAnalytic_coe_ereal_iff.2 hf) hφ fun x y ↦ EReal.coe_le_coe_iff.2 (hfγ x y)
  exact ⟨Γ, hΓ, fun x y ↦ EReal.coe_le_coe_iff.1 (h x y)⟩

end MeasureTheory
