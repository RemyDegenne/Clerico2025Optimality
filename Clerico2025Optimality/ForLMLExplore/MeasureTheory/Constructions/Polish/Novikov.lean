/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Clerico2025Optimality.ForLMLExplore.MeasureTheory.Constructions.Polish.SemiAnalytic

/-!
# Novikov's separation theorem and Borel majorants

Lusin's separation theorem (`MeasureTheory.AnalyticSet.measurablySeparable`) puts two disjoint
analytic sets in disjoint Borel sets. Novikov's separation theorem does the same for countably many
analytic sets `A n` with empty intersection: there are Borel sets `B n ⊇ A n` with empty
intersection [Kec95, Theorem 28.5]. As a consequence, a real upper semi-analytic function has a
real Borel majorant [Cle26c, Lemma 2]: the sets `{u > n}` are analytic with empty intersection.

## Main results

* `MeasureTheory.exists_measurableSet_superset_iInter_eq_empty`: Novikov's separation theorem
  [Kec95, Theorem 28.5].
* `MeasureTheory.UpperSemiAnalytic.exists_measurable_ge`: [Cle26c, Lemma 2], a real upper
  semi-analytic function has a real Borel majorant.

## Implementation notes

The proof follows Mathlib's proof of Lusin's separation theorem
(`MeasureTheory.measurablySeparable_range_of_disjoint`). Write `A n` as the range of a continuous
`f n : (ℕ → ℕ) → α`. A single sequence `z : ℕ → ℕ` codes one point of the Baire space for each
`n`, `k ↦ z (Nat.pair n k)`, and its first `m` values fix a cylinder around each of them. If the
family `A` is not separable, one of the countably many ways to fix the next value keeps the family
of images of these cylinders non-separable, since separability is preserved by countable unions in
one coordinate. In the limit, the points `f n (k ↦ z (Nat.pair n k))` are not all equal since
`⋂ n, A n = ∅`, and disjoint neighbourhoods of two of them separate the images of long enough
cylinders: a contradiction.

## References

* [Kec95] A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995.
* [Cle26c] E. Clerico, *Borel selection of dominating hyperplanes*, arXiv:2603.19973v2.
-/

@[expose] public section

open Set Function

namespace MeasureTheory

variable {α : Type*} [TopologicalSpace α]

/-- A nonempty analytic set is the range of a continuous map from the Baire space. -/
lemma AnalyticSet.exists_continuous_range_eq {s : Set α} (hs : AnalyticSet s)
    (hne : s.Nonempty) : ∃ f : (ℕ → ℕ) → α, Continuous f ∧ range f = s := by
  obtain ⟨β, _, _, f, hf, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 hs
  have : Nonempty β := hne.elim fun _ ⟨b, _⟩ ↦ ⟨b⟩
  obtain ⟨g, hg, hgs⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  exact ⟨f ∘ g, hf.comp hg, by rw [range_comp, hgs.range_eq, image_univ]⟩

section Novikov

variable [MeasurableSpace α]

/-- A family of sets is separable if it has measurable supersets with empty intersection. -/
private def Separable (C : ℕ → Set α) : Prop :=
  ∃ B : ℕ → Set α, (∀ n, C n ⊆ B n) ∧ (∀ n, MeasurableSet (B n)) ∧ ⋂ n, B n = ∅

omit [TopologicalSpace α] in
/-- Separability is preserved by countable unions in one coordinate. -/
private lemma Separable.of_iUnion {C : ℕ → Set α} {a : ℕ} {D : ℕ → Set α}
    (hC : C a = ⋃ j, D j) (hD : ∀ j, Separable (update C a (D j))) : Separable C := by
  choose B hCB hB hBe using hD
  classical
  refine ⟨fun n ↦ if n = a then ⋃ j, B j a else ⋂ j, B j n, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with hn
    · subst hn
      rw [hC]
      exact iUnion_mono fun j ↦ by simpa using hCB j n
    · exact subset_iInter fun j ↦ by simpa [hn] using hCB j n
  · dsimp only
    split_ifs
    exacts [.iUnion fun j ↦ hB j a, .iInter fun j ↦ hB j n]
  · refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    rw [mem_iInter] at hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (by simpa using hx a)
    have : x ∈ ⋂ n, B j n := mem_iInter.2 fun n ↦ by
      by_cases hn : n = a
      · exact hn ▸ hj
      · simpa [hn] using mem_iInter.1 (by simpa [hn] using hx n) j
    simp [hBe j] at this

/-- The points of the Baire space whose `k`-th value is `z (Nat.pair n k)` whenever
`Nat.pair n k < m`. -/
private def cyl (n : ℕ) (z : ℕ → ℕ) (m : ℕ) : Set (ℕ → ℕ) :=
  {x | ∀ k, Nat.pair n k < m → x k = z (Nat.pair n k)}

private lemma cyl_zero (n : ℕ) (z : ℕ → ℕ) : cyl n z 0 = univ := by
  ext x
  simp [cyl]

private lemma cyl_congr {n : ℕ} {z z' : ℕ → ℕ} {m : ℕ} (h : ∀ i < m, z i = z' i) :
    cyl n z m = cyl n z' m := by
  ext x
  simp only [cyl, mem_ofPred_eq]
  exact forall_congr' fun k ↦ forall_congr' fun hk ↦ by rw [h _ hk]

private lemma cyl_update_of_ne {n : ℕ} {z : ℕ → ℕ} {m j : ℕ} (hn : n ≠ (Nat.unpair m).1) :
    cyl n (update z m j) (m + 1) = cyl n z m := by
  have hne : ∀ k, Nat.pair n k ≠ m := fun k hk ↦ hn (by rw [← hk, Nat.unpair_pair])
  ext x
  simp only [cyl, mem_ofPred_eq]
  refine forall_congr' fun k ↦ ?_
  rw [update_of_ne (hne k), Nat.lt_succ_iff_lt_or_eq, or_iff_left (hne k)]

private lemma cyl_eq_iUnion {z : ℕ → ℕ} {m : ℕ} :
    cyl (Nat.unpair m).1 z m = ⋃ j, cyl (Nat.unpair m).1 (update z m j) (m + 1) := by
  set a := (Nat.unpair m).1
  set k₀ := (Nat.unpair m).2
  have hm : Nat.pair a k₀ = m := Nat.pair_unpair m
  ext x
  simp only [cyl, mem_ofPred_eq, mem_iUnion]
  constructor
  · intro hx
    refine ⟨x k₀, fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
    · rw [update_of_ne hk.ne, hx k hk]
    · obtain rfl : k = k₀ := by
        have := congrArg Nat.unpair (hk.trans hm.symm)
        simpa using this
      rw [hk, update_self]
  · rintro ⟨j, hj⟩ k hk
    rw [hj k (hk.trans (Nat.lt_succ_self m)), update_of_ne hk.ne]

/-- **Novikov's separation theorem** [Kec95, Theorem 28.5]: countably many analytic sets with empty
intersection have Borel supersets with empty intersection. -/
theorem exists_measurableSet_superset_iInter_eq_empty [T2Space α] [OpensMeasurableSpace α]
    {A : ℕ → Set α} (hA : ∀ n, AnalyticSet (A n)) (h : ⋂ n, A n = ∅) :
    ∃ B : ℕ → Set α, (∀ n, A n ⊆ B n) ∧ (∀ n, MeasurableSet (B n)) ∧ ⋂ n, B n = ∅ := by
  classical
  by_cases hemp : ∃ n, A n = ∅
  · obtain ⟨n, hn⟩ := hemp
    refine ⟨fun m ↦ if m = n then ∅ else univ, fun m ↦ ?_, fun m ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hm
      · rw [hm, hn]
      · exact subset_univ _
    · dsimp only
      split_ifs <;> simp
    · exact eq_empty_of_subset_empty (iInter_subset_of_subset n (by simp))
  push Not at hemp
  choose f hf hfA using fun n ↦ (hA n).exists_continuous_range_eq (hemp n)
  -- the family of images of the cylinders coded by `z` at depth `m`
  let fam : (ℕ → ℕ) → ℕ → ℕ → Set α := fun z m n ↦ f n '' cyl n z m
  have fam_zero : ∀ z, fam z 0 = A := fun z ↦ funext fun n ↦ by
    simp [fam, cyl_zero, ← hfA n]
  have step : ∀ z m, ¬Separable (fam z m) → ∃ j, ¬Separable (fam (update z m j) (m + 1)) := by
    intro z m hzm
    by_contra! H
    refine hzm (Separable.of_iUnion (a := (Nat.unpair m).1)
      (D := fun j ↦ fam (update z m j) (m + 1) (Nat.unpair m).1) ?_ fun j ↦ ?_)
    · simp only [fam]
      rw [cyl_eq_iUnion, image_iUnion]
    · convert H j using 1
      funext n
      by_cases hn : n = (Nat.unpair m).1
      · subst hn
        simp
      · simp [fam, update_of_ne hn, cyl_update_of_ne hn]
  -- the non-separable stages, and the refinement step between them
  let T := {p : (ℕ → ℕ) × ℕ // ¬Separable (fam p.1 p.2)}
  choose J hJ using fun p : T ↦ step p.val.1 p.val.2 p.property
  let F : T → T := fun p ↦ ⟨(update p.val.1 p.val.2 (J p), p.val.2 + 1), hJ p⟩
  by_contra hsep
  have hfam0 : ¬Separable (fam (fun _ ↦ 0) 0) := by
    rw [fam_zero]
    exact hsep
  let p : ℕ → T := fun k ↦ F^[k] ⟨(fun _ ↦ 0, 0), hfam0⟩
  have prec : ∀ k, p (k + 1) = F (p k) := fun k ↦ by
    simp only [p, iterate_succ_apply']
  have p_snd : ∀ k, (p k).val.2 = k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [prec]; simp [F, ih]
  -- the limit sequence
  let z : ℕ → ℕ := fun i ↦ (p (i + 1)).val.1 i
  have hz : ∀ i m, i < m → (p m).val.1 i = z i := by
    intro i m him
    induction m, him using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [prec]
      simp only [F]
      rw [update_of_ne (by rw [p_snd]; omega), ih]
  have hnsep : ∀ m, ¬Separable (fam z m) := fun m ↦ by
    have := (p m).property
    rw [p_snd] at this
    convert this using 2
    funext n
    simp only [fam]
    rw [cyl_congr fun i hi ↦ (hz i m hi).symm]
  -- two of the limit points differ
  let y : ℕ → α := fun n ↦ f n fun k ↦ z (Nat.pair n k)
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ y 0 := by
    by_contra! H
    have : y 0 ∈ ⋂ n, A n := mem_iInter.2 fun n ↦ by
      rw [← H n, ← hfA n]
      exact mem_range_self _
    simp [h] at this
  obtain ⟨U, V, hU, hV, hyU, hyV, hUV⟩ := t2_separation hj.symm
  let _ : MetricSpace (ℕ → ℕ) := PiNat.metricSpaceNatNat
  have near : ∀ n {W : Set α}, IsOpen W → y n ∈ W →
      ∃ d, PiNat.cylinder (fun k ↦ z (Nat.pair n k)) d ⊆ f n ⁻¹' W := by
    intro n W hW hyW
    obtain ⟨ε, εpos, hε⟩ := Metric.mem_nhds_iff.1
      ((hf n).continuousAt.preimage_mem_nhds (hW.mem_nhds hyW))
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (1 / 2 : ℝ) ^ d < ε := exists_pow_lt_of_lt_one εpos (by norm_num)
    exact ⟨d, fun x hx ↦ hε ((PiNat.mem_cylinder_iff_dist_le.1 hx).trans_lt hd)⟩
  obtain ⟨d₀, hd₀⟩ := near 0 hU hyU
  obtain ⟨d₁, hd₁⟩ := near j hV hyV
  set m := Nat.pair 0 (max d₀ d₁) + Nat.pair j (max d₀ d₁)
  have hcyl : ∀ n d, d ≤ max d₀ d₁ → Nat.pair n (max d₀ d₁) ≤ m →
      cyl n z m ⊆ PiNat.cylinder (fun k ↦ z (Nat.pair n k)) d := by
    intro n d hd hm x hx
    refine PiNat.mem_cylinder_iff.2 fun i hi ↦ hx i ?_
    exact (Nat.pair_lt_pair_right n (hi.trans_le hd)).trans_le hm
  refine hnsep m ⟨fun n ↦ if n = 0 then U else if n = j then V else univ, fun n ↦ ?_,
    fun n ↦ ?_, ?_⟩
  · simp only [fam]
    split_ifs with h0 hj'
    · subst h0
      exact image_subset_iff.2 ((hcyl 0 d₀ (le_max_left _ _) (Nat.le_add_right _ _)).trans hd₀)
    · subst hj'
      exact image_subset_iff.2 ((hcyl _ d₁ (le_max_right _ _) (Nat.le_add_left _ _)).trans hd₁)
    · exact subset_univ _
  · dsimp only
    split_ifs
    exacts [hU.measurableSet, hV.measurableSet, .univ]
  · have hj0 : j ≠ 0 := fun h0 ↦ hj (by rw [h0])
    refine eq_empty_of_subset_empty fun x hx ↦ ?_
    rw [mem_iInter] at hx
    have h0 := hx 0
    have h1 := hx j
    simp only [↓reduceIte, hj0] at h0 h1
    exact hUV.ne_of_mem h0 h1 rfl

end Novikov

/-- A real upper semi-analytic function has a real Borel majorant [Cle26c, Lemma 2]. -/
lemma UpperSemiAnalytic.exists_measurable_ge [T2Space α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {u : α → ℝ} (hu : UpperSemiAnalytic u) :
    ∃ f : α → ℝ, Measurable f ∧ u ≤ f := by
  classical
  obtain ⟨B, hAB, hB, hBe⟩ := exists_measurableSet_superset_iInter_eq_empty
    (A := fun n : ℕ ↦ {x | (n : ℝ) < u x}) (fun n ↦ hu _) <| eq_empty_of_forall_notMem
      fun x hx ↦ by
        obtain ⟨n, hn⟩ := exists_nat_ge (u x)
        exact (mem_iInter.1 hx n).not_ge hn
  have hex : ∀ x, ∃ n, x ∉ B n := fun x ↦ by
    by_contra! H
    simpa [hBe] using mem_iInter.2 H
  refine ⟨fun x ↦ (Nat.find (hex x) : ℝ), measurable_from_nat.comp
    (measurable_find hex fun n ↦ (hB n).compl), fun x ↦ ?_⟩
  by_contra! H
  exact Nat.find_spec (hex x) (hAB _ H)

end MeasureTheory
