/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.Analysis.ConstantSpeed
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# One-dimensional Hausdorff measure of curves

We compare the `1`-dimensional Hausdorff measure of the image of a curve `f : ℝ → E` with its
length, i.e. its variation `eVariationOn f s`.

## Main results

* `MeasureTheory.edist_le_hausdorffMeasure_of_isPreconnected`: a preconnected set containing `x`
  and `y` has `1`-dimensional Hausdorff measure at least `edist x y`.
* `MeasureTheory.hausdorffMeasure_image_le_eVariationOn`: `μH[1] (f '' s) ≤ eVariationOn f s`
  for every curve `f` and every set `s ⊆ ℝ`.
* `MeasureTheory.eVariationOn_le_hausdorffMeasure_image`: for `f` continuous and injective on
  `[a, b]`, `eVariationOn f [a, b] ≤ μH[1] (f '' [a, b])`.
* `MeasureTheory.hausdorffMeasure_image_Icc_eq_eVariationOn`: for a simple arc, the
  `1`-dimensional Hausdorff measure of the image equals the length of the arc.

## Implementation notes

The upper bound reparametrizes `f` by arc length (`naturalParameterization`): the reparametrized
curve is `1`-Lipschitz on the set of arc-length parameters, and this set has diameter at most the
variation of `f`. The lower bound splits `[a, b]` along a partition; by injectivity the images of
consecutive pieces meet in at most one point, and each piece has Hausdorff measure at least the
distance of its endpoints, by projecting it onto `ℝ` with the `1`-Lipschitz map `dist · x`.
-/

open Set Metric
open scoped ENNReal

namespace MeasureTheory

open Measure

/-- A preconnected set containing `x` and `y` has `1`-dimensional Hausdorff measure at least
`edist x y`. -/
theorem edist_le_hausdorffMeasure_of_isPreconnected {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {K : Set X} (hK : IsPreconnected K) {x y : X}
    (hx : x ∈ K) (hy : y ∈ K) : edist x y ≤ μH[1] K := by
  have hlip : LipschitzWith 1 (dist · x) := LipschitzWith.dist_left x
  have hsub : Icc 0 (dist y x) ⊆ (dist · x) '' K :=
    (hK.image _ hlip.continuous.continuousOn).Icc_subset ⟨x, hx, dist_self x⟩ ⟨y, hy, rfl⟩
  calc edist x y = volume (Icc 0 (dist y x)) := by
        rw [Real.volume_Icc, sub_zero, edist_dist, dist_comm]
    _ ≤ μH[1] ((dist · x) '' K) := by rw [hausdorffMeasure_real]; exact measure_mono hsub
    _ ≤ μH[1] K := by simpa using hlip.hausdorffMeasure_image_le zero_le_one K

variable {E : Type*}

/-- The `1`-dimensional Hausdorff measure of `f '' s` is at most the variation of `f` on `s`. -/
theorem hausdorffMeasure_image_le_eVariationOn [EMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (f : ℝ → E) (s : Set ℝ) : μH[1] (f '' s) ≤ eVariationOn f s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, as⟩
  · simp
  by_cases hV : eVariationOn f s = ∞
  · simp [hV]
  have hf : LocallyBoundedVariationOn f s := BoundedVariationOn.locallyBoundedVariationOn hV
  set φ := variationOnFromTo f s a
  set g := naturalParameterization f s a
  have himage : f '' s = g '' (φ '' s) := by
    rw [image_image]
    exact image_congr fun b bs =>
      (edist_eq_zero.1 (edist_naturalParameterization_eq_zero hf as bs)).symm
  -- `g` has unit speed, hence is `1`-Lipschitz, on the set of arc-length parameters.
  have hlip : LipschitzOnWith 1 g (φ '' s) := by
    have hg := has_unit_speed_naturalParameterization f hf as
    have key : ∀ x ∈ φ '' s, ∀ y ∈ φ '' s, x ≤ y → edist (g x) (g y) ≤ edist x y := by
      intro x hx y hy hxy
      calc edist (g x) (g y) ≤ eVariationOn g (φ '' s ∩ Icc x y) :=
            eVariationOn.edist_le g ⟨hx, left_mem_Icc.2 hxy⟩ ⟨hy, right_mem_Icc.2 hxy⟩
        _ = edist x y := by
          rw [hg hx hy, NNReal.coe_one, one_mul, edist_dist, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.2 hxy)]
    intro x hx y hy
    rw [ENNReal.coe_one, one_mul]
    rcases le_total x y with hxy | hyx
    · exact key x hx y hy hxy
    · rw [edist_comm, edist_comm x]
      exact key y hy x hx hyx
  -- The set of arc-length parameters has diameter at most `eVariationOn f s`.
  have hdiam : ediam (φ '' s) ≤ eVariationOn f s := by
    refine ediam_le ?_
    rintro _ ⟨b, bs, rfl⟩ _ ⟨c, cs, rfl⟩
    rw [edist_dist, Real.dist_eq, variationOnFromTo.sub_right hf as bs cs,
      ← ENNReal.ofReal_toReal hV]
    exact ENNReal.ofReal_le_ofReal (variationOnFromTo.abs_le_eVariationOn hV)
  calc μH[1] (f '' s) = μH[1] (g '' (φ '' s)) := by rw [himage]
    _ ≤ μH[1] (φ '' s) := by simpa using hlip.hausdorffMeasure_image_le zero_le_one
    _ = volume (φ '' s) := by rw [hausdorffMeasure_real]
    _ ≤ ediam (φ '' s) := Real.volume_le_diam _
    _ ≤ eVariationOn f s := hdiam

variable [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- For a map that is continuous and injective on `[a, b]`, the variation on `[a, b]` is at most
the `1`-dimensional Hausdorff measure of the image. -/
theorem eVariationOn_le_hausdorffMeasure_image {f : ℝ → E} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hinj : InjOn f (Icc a b)) :
    eVariationOn f (Icc a b) ≤ μH[1] (f '' Icc a b) := by
  have := nullSingletonClass_hausdorff E one_pos
  refine iSup_le fun ⟨n, u, hu, us⟩ => ?_
  set A : ℕ → Set E := fun i => f '' Icc (u i) (u (i + 1))
  have hIcc : ∀ i, Icc (u i) (u (i + 1)) ⊆ Icc a b := fun i =>
    Icc_subset_Icc (us i).1 (us (i + 1)).2
  -- Images of non-consecutive pieces are disjoint, consecutive ones share one point.
  have hdisj : ∀ i j, i < j → AEDisjoint μH[1] (A i) (A j) := by
    intro i j hij
    refine measure_mono_null ?_ (measure_singleton (f (u (i + 1))))
    rw [← hinj.image_inter (hIcc i) (hIcc j)]
    rintro _ ⟨t, ⟨⟨-, hti⟩, ⟨htj, -⟩⟩, rfl⟩
    rw [le_antisymm hti (le_trans (hu hij) htj)]
    rfl
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n, μH[1] (A i) := Finset.sum_le_sum fun i _ => by
        rw [edist_comm]
        exact edist_le_hausdorffMeasure_of_isPreconnected
          (isPreconnected_Icc.image f (hf.mono (hIcc i)))
          (mem_image_of_mem f (left_mem_Icc.2 (hu i.le_succ)))
          (mem_image_of_mem f (right_mem_Icc.2 (hu i.le_succ)))
    _ = μH[1] (⋃ i ∈ Finset.range n, A i) := by
        refine (measure_biUnion_finset₀ (fun i _ j _ hij => ?_) fun i _ => ?_).symm
        · rcases hij.lt_or_gt with h | h
          · exact hdisj i j h
          · exact (hdisj j i h).symm
        · exact (isCompact_Icc.image_of_continuousOn
            (hf.mono (hIcc i))).isClosed.measurableSet.nullMeasurableSet
    _ ≤ μH[1] (f '' Icc a b) := measure_mono (iUnion₂_subset fun i _ => image_mono (hIcc i))

/-- For a simple arc, i.e. a map that is continuous and injective on `[a, b]`, the
`1`-dimensional Hausdorff measure of the image equals the variation (length) on `[a, b]`. -/
theorem hausdorffMeasure_image_Icc_eq_eVariationOn {f : ℝ → E} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hinj : InjOn f (Icc a b)) :
    μH[1] (f '' Icc a b) = eVariationOn f (Icc a b) :=
  le_antisymm (hausdorffMeasure_image_le_eVariationOn f _)
    (eVariationOn_le_hausdorffMeasure_image hf hinj)

end MeasureTheory
