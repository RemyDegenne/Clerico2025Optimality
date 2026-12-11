/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Extreme

/-!
# Means of a vector statistic and the convex hull of its range

Let `f : α → E` be integrable for a probability measure `μ`, with `E` a finite-dimensional real
normed space. If `f` takes its values almost surely in a set `T`, its mean lies in the convex hull
of `T` (`MeasureTheory.integral_mem_convexHull`), even when that hull is not closed, as
`Convex.integral_mem` would need [Cle26b, Lemma 7]. Conversely, every point of the convex hull of
the range of `f` is the mean of a finite combination of Dirac masses
(`MeasureTheory.integral_sum_ofReal_smul_dirac`). An extreme subset of the convex hull that
contains the mean contains `f` almost surely (`MeasureTheory.ae_mem_of_integral_mem_of_isExtreme`).

The second part is the separation step behind the complete class for a mean in a convex set
[Cle26b, proof of Lemma 4]. Given `Φ : ι → V` and `g : ι → ℝ`, if the convex hull of the graph
`(Φ i, g i)` stays at height at most `1` above a convex set `S`, and `S` contains a point of the
convex hull of the range of `Φ` from which one can move in every direction of that hull, then an
affine function `1 + φ (· - y)` dominates `g`, for every `y ∈ S` in the affine span of the range of
`Φ` (`Convex.exists_forall_le_one_add_map_sub`).

## Main statements

* `MeasureTheory.integral_mem_convexHull`: the mean of a function with values almost surely in `T`
  lies in the convex hull of `T` [Cle26b, Lemma 7].
* `MeasureTheory.ae_mem_of_integral_mem_of_isExtreme`: a face of the convex hull containing the
  mean contains the function almost surely.
* `MeasureTheory.integral_sum_ofReal_smul_dirac`: the mean under a finite combination of Dirac
  masses is the convex combination of the values.
* `Convex.exists_forall_le_one_add_map_sub`: affine domination of a function whose convex
  combinations above `S` stay below `1`, the separation step of [Cle26b, proof of Lemma 4].

## Implementation notes

`MeasureTheory.integral_mem_convexHull` is proved by strong induction on the dimension of the
direction of `T`: if the mean were outside the convex hull, a nonzero functional would separate
them, inside the affine span of `T` thickened by a complement of its direction; the function then
lives almost surely on a hyperplane, which lowers the dimension. The same thickening makes the
separation of `Convex.exists_forall_le_one_add_map_sub` proper.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open Set
open scoped Pointwise ENNReal

namespace MeasureTheory

variable {α E : Type*} {mα : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → E} {T : Set E}

/-- The mean of an integrable function with values almost surely in a set `T`, under a probability
measure, lies in the convex hull of `T`: one direction of [Cle26b, Lemma 7], where `T` is the
range of the function. -/
lemma integral_mem_convexHull (hf : Integrable f μ) (hT : ∀ᵐ x ∂μ, f x ∈ T) :
    ∫ x, f x ∂μ ∈ convexHull ℝ T := by
  induction hn : Module.finrank ℝ (vectorSpan ℝ T) using Nat.strong_induction_on
    generalizing T with
  | _ n ih =>
  by_contra hm
  set m := ∫ x, f x ∂μ with hm_def
  obtain ⟨t, ht⟩ : T.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    simp only [hne, mem_empty_iff_false, Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hT
    exact IsProbabilityMeasure.ne_zero μ hT
  have hmA : m ∈ affineSpan ℝ T :=
    (affineSpan ℝ T).convex.integral_mem (AffineSubspace.isClosed_of_finiteDimensional _)
      (hT.mono fun x hx ↦ subset_affineSpan ℝ T hx) hf
  obtain ⟨W, hW⟩ := (vectorSpan ℝ T).exists_isCompl
  set A := convexHull ℝ T + (W : Set E) with hA_def
  have hAconv : Convex ℝ A := (convex_convexHull ℝ T).add W.convex
  have hTA : T ⊆ A := fun y hy ↦ ⟨y, subset_convexHull ℝ T hy, 0, W.zero_mem, add_zero y⟩
  have hmA' : m ∉ A := by
    intro h
    obtain ⟨c, hc, w, hw, hcw⟩ := Set.mem_add.1 h
    have hwT : w ∈ vectorSpan ℝ T := by
      rw [← direction_affineSpan]
      have := AffineSubspace.vsub_mem_direction hmA (convexHull_subset_affineSpan T hc)
      rwa [vsub_eq_sub, ← hcw, add_sub_cancel_left] at this
    have hw0 : w = 0 := (Submodule.disjoint_def.1 hW.disjoint) w hwT hw
    rw [hw0, add_zero] at hcw
    exact hm (hcw ▸ hc)
  have hAint : (interior A).Nonempty := by
    rw [hAconv.interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E ⟨t, hTA ht⟩,
      eq_top_iff, ← hW.sup_eq_top, sup_le_iff]
    refine ⟨vectorSpan_mono ℝ hTA, fun w hw ↦ ?_⟩
    have : (t + w) -ᵥ t ∈ vectorSpan ℝ A :=
      vsub_mem_vectorSpan ℝ ⟨t, subset_convexHull ℝ T ht, w, hw, rfl⟩ (hTA ht)
    rwa [vsub_eq_sub, add_sub_cancel_left] at this
  obtain ⟨L, hL0, hL⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hAconv (fun h ↦ hmA' (interior_subset h))
      hAint
  -- Step 1: `L` vanishes on the complement `W`, hence not on the direction of `T`.
  have hLW : ∀ w ∈ W, L w = 0 := by
    intro w hw
    have key : ∀ r : ℝ, L t + r * L w ≤ L m := fun r ↦ by
      have := hL (t + r • w) ⟨t, subset_convexHull ℝ T ht, r • w, W.smul_mem r hw, rfl⟩
      simpa [map_add, map_smul] using this
    by_contra hne
    have := key ((L m - L t + 1) / L w)
    rw [div_mul_cancel₀ _ hne] at this
    linarith
  obtain ⟨v, hvT, hv⟩ : ∃ v ∈ vectorSpan ℝ T, L v ≠ 0 := by
    by_contra! h
    refine hL0 (ContinuousLinearMap.ext fun e ↦ ?_)
    have he : e ∈ vectorSpan ℝ T ⊔ W := hW.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 he
    simp [h v hv, hLW w hw]
  -- Step 2: `L ∘ f` is almost surely equal to its mean `L m`.
  have hLf : ∀ᵐ x ∂μ, L (f x) = L m := by
    have hle : ∀ᵐ x ∂μ, L (f x) ≤ L m := hT.mono fun x hx ↦ hL _ (hTA hx)
    have hint : ∫ x, (L m - L (f x)) ∂μ = 0 := by
      rw [integral_sub (integrable_const _) (L.integrable_comp hf), L.integral_comp_comm hf]
      simp [hm_def]
    have := (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun x hx ↦ sub_nonneg.2 hx)
      ((integrable_const _).sub (L.integrable_comp hf))).1 hint
    filter_upwards [this] with x hx
    rw [Pi.zero_apply, sub_eq_zero] at hx
    exact hx.symm
  -- Step 3: induction on the dimension of the direction of `T ∩ {L = L m}`.
  set T' := T ∩ {y | L y = L m}
  have hT' : ∀ᵐ x ∂μ, f x ∈ T' := by
    filter_upwards [hT, hLf] with x hx hx' using ⟨hx, hx'⟩
  have hspan : vectorSpan ℝ T' < vectorSpan ℝ T := by
    refine lt_of_le_of_ne (vectorSpan_mono ℝ inter_subset_left) fun h ↦ hv ?_
    have hvT' : v ∈ vectorSpan ℝ T' := h ▸ hvT
    rw [vectorSpan_def] at hvT'
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
      (fun r x _ hx ↦ by simp [hx]) hvT'
    rintro _ ⟨a, ⟨-, ha⟩, b, ⟨-, hb⟩, rfl⟩
    rw [Set.mem_ofPred_eq] at ha hb
    simp [ha, hb]
  have hlt := Submodule.finrank_lt_finrank_of_lt hspan
  exact hm (convexHull_mono inter_subset_left (ih _ (hn ▸ hlt) hT' rfl))

omit [IsProbabilityMeasure μ] in
/-- The average of an integrable function with values almost surely in a set `T`, under a nonzero
finite measure, lies in the convex hull of `T`. -/
lemma average_mem_convexHull [IsFiniteMeasure μ] [NeZero μ] (hf : Integrable f μ)
    (hT : ∀ᵐ x ∂μ, f x ∈ T) : ⨍ x, f x ∂μ ∈ convexHull ℝ T :=
  integral_mem_convexHull hf.to_average (Measure.smul_absolutelyContinuous.ae_le hT)

omit [IsProbabilityMeasure μ] in
/-- The average of an integrable function on a set `s` of positive finite measure, with values
almost everywhere on `s` in a set `T`, lies in the convex hull of `T`. -/
lemma setAverage_mem_convexHull {s : Set α} (h0 : μ s ≠ 0) (ht : μ s ≠ ∞)
    (hf : IntegrableOn f s μ) (hT : ∀ᵐ x ∂μ.restrict s, f x ∈ T) :
    ⨍ x in s, f x ∂μ ∈ convexHull ℝ T :=
  have := Fact.mk ht.lt_top
  have := NeZero.mk h0
  average_mem_convexHull hf hT

/-- If the mean of `f` lies in an extreme subset `F` of the convex hull of a set `T` containing
`f` almost surely, and `{x | f x ∈ F}` is measurable, then `f` lies in `F` almost surely. -/
lemma ae_mem_of_integral_mem_of_isExtreme (hf : Integrable f μ) (hT : ∀ᵐ x ∂μ, f x ∈ T)
    {F : Set E} (hF : IsExtreme ℝ (convexHull ℝ T) F) (hFm : MeasurableSet {x | f x ∈ F})
    (hm : ∫ x, f x ∂μ ∈ F) : ∀ᵐ x ∂μ, f x ∈ F := by
  set s := {x | f x ∈ F} with hs_def
  by_contra h
  have hsc : μ sᶜ ≠ 0 := by rwa [ae_iff] at h
  have hm₁ : ⨍ x in sᶜ, f x ∂μ ∈ convexHull ℝ (T \ F) := by
    refine setAverage_mem_convexHull hsc (measure_ne_top μ _) hf.integrableOn ?_
    rw [ae_restrict_iff' hFm.compl]
    filter_upwards [hT] with x hx hxs using ⟨hx, hxs⟩
  have hm₁F : ⨍ x in sᶜ, f x ∂μ ∈ F := by
    by_cases hs0 : μ s = 0
    · rwa [Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hs0),
        average_eq_integral]
    have hm₂ : ⨍ x in s, f x ∂μ ∈ convexHull ℝ T :=
      setAverage_mem_convexHull hs0 (measure_ne_top μ _) hf.integrableOn (ae_restrict_of_ae hT)
    have hpos : 0 < μ.real s := ENNReal.toReal_pos hs0 (measure_ne_top μ _)
    have hposc : 0 < μ.real sᶜ := ENNReal.toReal_pos hsc (measure_ne_top μ _)
    refine hF.left_mem_of_mem_openSegment (convexHull_mono sdiff_subset hm₁) hm₂ hm
      ⟨μ.real sᶜ, μ.real s, hposc, hpos, by rw [add_comm, probReal_add_probReal_compl hFm], ?_⟩
    rw [setAverage_eq, setAverage_eq, smul_smul, smul_smul, mul_inv_cancel₀ hposc.ne',
      mul_inv_cancel₀ hpos.ne', one_smul, one_smul, add_comm, integral_add_compl hFm hf]
  simpa using hF.convexHull_inter_subset (convexHull_mono sdiff_subset) ⟨hm₁, hm₁F⟩


section DiracCombination

variable {ι : Type*} {t : Finset ι} {w : ι → ℝ} {x : ι → α}

/-- A finite combination of Dirac masses with nonnegative weights of sum `1` is a probability
measure. -/
lemma isProbabilityMeasure_sum_ofReal_smul_dirac (hw : ∀ i ∈ t, 0 ≤ w i)
    (hw₁ : ∑ i ∈ t, w i = 1) :
    IsProbabilityMeasure (∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac (x i)) := by
  constructor
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hw, hw₁, ENNReal.ofReal_one]

variable [MeasurableSingletonClass α]

/-- A finite combination of Dirac masses gives mass `0` to the complement of the set of its
atoms. -/
lemma sum_ofReal_smul_dirac_compl_image [DecidableEq α] :
    (∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac (x i)) (↑(t.image x))ᶜ = 0 := by
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Measure.dirac_apply, Set.indicator_of_notMem (by simpa using ⟨i, hi, rfl⟩), mul_zero]


omit [FiniteDimensional ℝ E] in
/-- The integral against a finite combination of Dirac masses with nonnegative weights: the other
direction of [Cle26b, Lemma 7]. -/
lemma integral_sum_ofReal_smul_dirac [CompleteSpace E] (hw : ∀ i ∈ t, 0 ≤ w i) (f : α → E) :
    ∫ y, f y ∂(∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac (x i)) =
      ∑ i ∈ t, w i • f (x i) := by
  rw [integral_finsetSum_measure fun i _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i hi)]

/-- The lower integral against a finite combination of Dirac masses. -/
lemma lintegral_sum_ofReal_smul_dirac (g : α → ℝ≥0∞) :
    ∫⁻ y, g y ∂(∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac (x i)) =
      ∑ i ∈ t, ENNReal.ofReal (w i) * g (x i) := by
  simp [lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac]

end DiracCombination

end MeasureTheory

section AffineDomination

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Affine domination of a finitary e-variable**. Let `Φ : ι → V` and `g : ι → ℝ` nonnegative,
and let `S` be a convex set such that the points of the convex hull of the graph `(Φ i, g i)` lying
above `S` have height at most `1`. If `S` contains a point `y₀` of the convex hull `C` of the range
of `Φ` such that, for every `y ∈ C`, the ray from `y` through `y₀` goes on in `C` beyond `y₀`, then
there is a continuous linear functional `φ` with `g i ≤ 1 + φ (Φ i - y)` for every `i` and every
`y ∈ S` in the affine span of the range of `Φ`. -/
lemma Convex.exists_forall_le_one_add_map_sub {S : Set V} (hS : Convex ℝ S) {Φ : ι → V}
    {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hgS : ∀ p ∈ convexHull ℝ (range fun i ↦ (Φ i, g i)), p.1 ∈ S → p.2 ≤ 1) {y₀ : V}
    (hy₀S : y₀ ∈ S) (hy₀ : y₀ ∈ convexHull ℝ (range Φ))
    (hcore : ∀ y ∈ convexHull ℝ (range Φ),
      ∃ ε : ℝ, 0 < ε ∧ y₀ + ε • (y₀ - y) ∈ convexHull ℝ (range Φ)) :
    ∃ φ : StrongDual ℝ V, ∀ i, ∀ y ∈ S ∩ affineSpan ℝ (range Φ), g i ≤ 1 + φ (Φ i - y) := by
  set C := convexHull ℝ (range Φ) with hC_def
  set G := convexHull ℝ (range fun i ↦ (Φ i, g i)) with hG_def
  set Y := S ∩ (affineSpan ℝ (range Φ) : Set V) with hY_def
  obtain ⟨W, hW⟩ := (vectorSpan ℝ (range Φ)).exists_isCompl
  set A : Set (V × ℝ) := G - Y ×ˢ Ioi 1 + (W : Set V) ×ˢ {0} with hA_def
  -- Step 1: the points of the convex hull of the graph lie above `C`, at nonnegative heights.
  have hfst : Prod.fst '' G = C := by
    rw [hG_def, ← LinearMap.coe_fst (R := ℝ) (M := V) (M₂ := ℝ),
      LinearMap.image_convexHull, ← range_comp]
    rfl
  have hGfst : ∀ y ∈ C, ∃ q ∈ G, q.1 = y := fun y hy ↦ (mem_image _ _ _).1 (hfst ▸ hy)
  have hGsnd : ∀ q ∈ G, 0 ≤ q.2 := by
    have : G ⊆ {q : V × ℝ | 0 ≤ q.2} := convexHull_min (by rintro _ ⟨i, rfl⟩; exact hg i)
      (convex_halfSpace_ge (LinearMap.snd ℝ V ℝ).isLinear 0)
    exact fun q hq ↦ this hq
  have hAmem : ∀ q ∈ G, ∀ y ∈ Y, ∀ e ∈ W, ∀ r : ℝ, 1 < r → (q.1 - y + e, q.2 - r) ∈ A := by
    intro q hq y hy e he r hr
    refine Set.mem_add.2 ⟨q - (y, r), Set.mem_sub.2 ⟨q, hq, (y, r), ⟨hy, hr⟩, rfl⟩, (e, 0),
      ⟨he, rfl⟩, ?_⟩
    ext <;> simp [sub_add_eq_add_sub]
  have hy₀Y : y₀ ∈ Y := ⟨hy₀S, convexHull_subset_affineSpan _ hy₀⟩
  -- Step 2: `A` is convex, does not contain `0` and has nonempty interior.
  have hAconv : Convex ℝ A :=
    ((convex_convexHull ℝ _).sub ((hS.inter (affineSpan ℝ _).convex).prod (convex_Ioi 1))).add
      (W.convex.prod (convex_singleton 0))
  have h0A : (0 : V × ℝ) ∉ A := by
    intro h
    obtain ⟨_, hqp, ⟨e, z⟩, ⟨he, hz⟩, h0⟩ := Set.mem_add.1 h
    obtain ⟨q, hq, ⟨y, r⟩, ⟨hy, hr⟩, rfl⟩ := Set.mem_sub.1 hqp
    obtain rfl : z = 0 := hz
    simp only [Prod.ext_iff, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub,
      Prod.fst_zero, Prod.snd_zero, add_zero] at h0
    have hq₁ : q.1 ∈ C := hfst ▸ mem_image_of_mem _ hq
    have he' : e ∈ vectorSpan ℝ (range Φ) := by
      rw [← direction_affineSpan]
      have := AffineSubspace.vsub_mem_direction hy.2 (convexHull_subset_affineSpan _ hq₁)
      rwa [vsub_eq_sub, ← neg_sub, ← eq_neg_of_add_eq_zero_right h0.1] at this
    have he0 : e = 0 := Submodule.disjoint_def.1 hW.disjoint e he' he
    rw [he0, add_zero, sub_eq_zero] at h0
    simp only [mem_Ioi] at hr
    linarith [hgS q hq (h0.1 ▸ hy.1), sub_eq_zero.1 h0.2]
  have hAint : (interior A).Nonempty := by
    set T : Set V := C - {y₀} + (W : Set V) with hT_def
    have hTconv : Convex ℝ T := ((convex_convexHull ℝ _).sub (convex_singleton y₀)).add W.convex
    have hTA : T ×ˢ Iio (-1) ⊆ A := by
      rintro ⟨v, s⟩ ⟨hv, hs⟩
      obtain ⟨_, hyv, e, he, rfl⟩ := Set.mem_add.1 hv
      obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_sub.1 hyv
      rw [mem_singleton_iff] at hz
      rw [hz]
      obtain ⟨q, hq, rfl⟩ := hGfst y hy
      have := hAmem q hq y₀ hy₀Y e he (q.2 - s) (by linarith [hGsnd q hq, mem_Iio.1 hs])
      rwa [sub_sub_cancel] at this
    have h0C : (0 : V) ∈ C - {y₀} := Set.mem_sub.2 ⟨y₀, hy₀, y₀, rfl, sub_self y₀⟩
    have h0T : (0 : V) ∈ T := Set.mem_add.2 ⟨0, h0C, 0, W.zero_mem, add_zero 0⟩
    have hTint : (interior T).Nonempty := by
      rw [hTconv.interior_nonempty_iff_affineSpan_eq_top,
        AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ V V ⟨0, h0T⟩,
        eq_top_iff, ← hW.sup_eq_top, sup_le_iff]
      constructor
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
        have hmem : ∀ k, Φ k - y₀ ∈ T := fun k ↦
          Set.mem_add.2 ⟨Φ k - y₀, Set.mem_sub.2 ⟨Φ k, subset_convexHull ℝ _ (mem_range_self k),
            y₀, rfl, rfl⟩, 0, W.zero_mem, add_zero _⟩
        simpa using vsub_mem_vectorSpan ℝ (hmem i) (hmem j)
      · intro e he
        have := vsub_mem_vectorSpan ℝ (Set.mem_add.2 ⟨0, h0C, e, he, zero_add e⟩) h0T
        rwa [vsub_eq_sub, sub_zero] at this
    obtain ⟨t, ht⟩ := hTint
    refine ⟨(t, -2), interior_mono hTA ?_⟩
    rw [interior_prod_eq, isOpen_Iio.interior_eq]
    exact ⟨ht, by norm_num⟩
  -- Step 3: a functional `f (v, s) = φ v + s * b` separates `A` from `0`.
  obtain ⟨f, hf0, hf⟩ := geometric_hahn_banach_of_nonempty_interior_point hAconv
    (fun h ↦ h0A (interior_subset h)) hAint
  set φ : StrongDual ℝ V := f.comp (ContinuousLinearMap.inl ℝ V ℝ) with hφ_def
  set b := f ((0 : V), (1 : ℝ)) with hb_def
  have hfvs : ∀ v s, f (v, s) = φ v + s * b := by
    intro v s
    have : ((v, s) : V × ℝ) = (v, 0) + s • ((0 : V), (1 : ℝ)) := by ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
    rfl
  have hle : ∀ q ∈ G, ∀ y ∈ Y, ∀ e ∈ W, ∀ r : ℝ, 1 < r → φ (q.1 - y + e) + (q.2 - r) * b ≤ 0 :=
    fun q hq y hy e he r hr ↦ by
      simpa [hfvs] using hf _ (hAmem q hq y hy e he r hr)
  obtain ⟨q₀, hq₀, hq₀1⟩ := hGfst y₀ hy₀
  -- Step 4: `φ` vanishes on `W`, and `b > 0`.
  have hφW : ∀ e ∈ W, φ e = 0 := by
    intro e he
    by_contra hne
    have := hle q₀ hq₀ y₀ hy₀Y (((2 * |b| + 1) / φ e) • e) (W.smul_mem _ he) (q₀.2 + 2)
      (by linarith [hGsnd q₀ hq₀])
    rw [hq₀1, sub_self, zero_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith [le_abs_self b, neg_abs_le b]
  have hb : 0 < b := by
    have hb0 : 0 ≤ b := by
      have := hle q₀ hq₀ y₀ hy₀Y 0 W.zero_mem (q₀.2 + 2) (by linarith [hGsnd q₀ hq₀])
      rw [hq₀1, sub_self, zero_add, map_zero] at this
      linarith
    refine hb0.lt_of_ne fun hb0' ↦ hf0 ?_
    have hφC : ∀ y ∈ C, φ (y - y₀) ≤ 0 := by
      intro y hy
      obtain ⟨q, hq, rfl⟩ := hGfst y hy
      have := hle q hq y₀ hy₀Y 0 W.zero_mem (q.2 + 2) (by linarith [hGsnd q hq])
      rwa [add_zero, ← hb0', mul_zero, add_zero] at this
    have hφC' : ∀ y ∈ C, φ (y - y₀) = 0 := by
      intro y hy
      obtain ⟨ε, hε, hyε⟩ := hcore y hy
      have := hφC _ hyε
      rw [add_sub_cancel_left, map_smul, smul_eq_mul, ← neg_sub, map_neg] at this
      have h2 : -φ (y - y₀) ≤ 0 := by nlinarith
      linarith [hφC y hy]
    have hφD : vectorSpan ℝ (range Φ) ≤ LinearMap.ker (φ : V →ₗ[ℝ] ℝ) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ⟨i, rfl⟩, c, ⟨j, rfl⟩, rfl⟩
      have hi := hφC' _ (subset_convexHull ℝ _ (mem_range_self i))
      have hj := hφC' _ (subset_convexHull ℝ _ (mem_range_self j))
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub]
      rw [← sub_sub_sub_cancel_right _ _ y₀, map_sub, hi, hj, sub_zero]
    refine ContinuousLinearMap.ext fun ⟨v, s⟩ ↦ ?_
    have hv : v ∈ vectorSpan ℝ (range Φ) ⊔ W := hW.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv
    rw [hfvs, ← hb0', mul_zero, add_zero, map_add, hφW v₂ hv₂, add_zero]
    exact hφD hv₁
  -- Step 5: the functional `-b⁻¹ • φ` dominates.
  refine ⟨-b⁻¹ • φ, fun i y hy ↦ ?_⟩
  have key : φ (Φ i - y) + (g i - 1) * b ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have := hle (Φ i, g i) (subset_convexHull ℝ _ (mem_range_self i)) y hy 0 W.zero_mem
      (1 + ε / b) (by linarith [div_pos hε hb])
    rw [add_zero] at this
    have hεb : ε / b * b = ε := div_mul_cancel₀ _ hb.ne'
    nlinarith
  have h : (-b⁻¹ • φ) (Φ i - y) = -(b⁻¹ * φ (Φ i - y)) := by simp
  have h' : b⁻¹ * φ (Φ i - y) ≤ 1 - g i := by
    rw [inv_mul_eq_div, div_le_iff₀ hb]
    linarith
  linarith

end AffineDomination
