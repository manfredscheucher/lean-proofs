/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Lipschitz curves are null sets in the plane

A set covered by finitely many Lipschitz images of `[0, 1]` has Lebesgue measure zero in `ℝ × ℝ`.
Proof: `μH[2] = volume` on `ℝ × ℝ`, Lipschitz maps do not increase `μH[2]` by more than a constant
factor, and `μH[2] [0, 1] = 0` in `ℝ` since `μH[1] [0, 1] = 1 < ∞` gives `dimH [0, 1] ≤ 1 < 2`.
(The metric on `ℝ × ℝ` is the sup metric; Euclidean Lipschitz maps are Lipschitz for it.)
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KHoles

/-- The unit interval has zero 2-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_two_Icc_zero_one : (μH[2] (Icc (0 : ℝ) 1)) = 0 := by
  have h1 : (μH[((1 : ℝ≥0) : ℝ)] (Icc (0 : ℝ) 1)) ≠ ∞ := by
    simp [Real.volume_Icc, hausdorffMeasure_real]
  have hd : dimH (Icc (0 : ℝ) 1) < ((2 : ℝ≥0) : ℝ≥0∞) :=
    (dimH_le_of_hausdorffMeasure_ne_top h1).trans_lt (by norm_num)
  simpa using hausdorffMeasure_of_dimH_lt hd

/-- The image of `[0, 1]` under a Lipschitz map into `ℝ × ℝ` is a null set. -/
theorem volume_image_Icc_eq_zero {γ : ℝ → ℝ × ℝ} {L : ℝ≥0}
    (hγ : LipschitzOnWith L γ (Icc 0 1)) : volume (γ '' Icc 0 1) = 0 := by
  rw [← hausdorffMeasure_prod_real]
  refine le_antisymm ?_ (zero_le)
  calc μH[2] (γ '' Icc 0 1) ≤ (L : ℝ≥0∞) ^ (2 : ℝ) * μH[2] (Icc (0 : ℝ) 1) :=
        hγ.hausdorffMeasure_image_le (by norm_num)
    _ = 0 := by rw [hausdorffMeasure_two_Icc_zero_one, mul_zero]

/-- A set covered by finitely many Lipschitz curves `γ i : [0, 1] → ℝ × ℝ` is a null set. -/
theorem volume_eq_zero_of_subset_lipschitz {ι : Type*} [Fintype ι] (γ : ι → ℝ → ℝ × ℝ)
    (L : ι → NNReal) (hγ : ∀ i, LipschitzOnWith (L i) (γ i) (Set.Icc 0 1))
    {S : Set (ℝ × ℝ)} (hS : S ⊆ ⋃ i, γ i '' Set.Icc 0 1) : MeasureTheory.volume S = 0 :=
  measure_mono_null hS <| measure_iUnion_null fun i => volume_image_Icc_eq_zero (hγ i)

end KHoles
