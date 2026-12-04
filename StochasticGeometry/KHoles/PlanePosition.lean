/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.AffineInvHoles
import KHoles.DiamBox
import Mathlib.Analysis.Convex.Measure

/-!
# Normal position for the error term

Used for the error-term theorem of the follow-up paper on holes in random point sets (in
preparation). A convex `K` of unit area (no measurability assumed) is replaced by the interior of
its image under the determinant-one map of `exists_diamLE_two` (`DiamBox.lean`): an open (hence
measurable) convex set of unit area and Euclidean diameter at most `2`, with the same `EH`
(`EH_linear`, `EH_interior`) and hence the same `Dfct`.

* `DiamLE.mono`, `volume_interior_eq`, `EH_interior` (as in `Theorem7.lean`),
* `exists_open_diamLE_two`, `exists_open_diamLE_two_Dfct`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

theorem DiamLE.mono {K K' : Set (ℝ × ℝ)} {Δ : ℝ} (hK : DiamLE K Δ) (h : K' ⊆ K) :
    DiamLE K' Δ :=
  fun a ha b hb => hK a (h ha) b (h hb)

theorem volume_interior_eq {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) :
    volume (interior K) = volume K :=
  measure_congr (interior_ae_eq_of_null_frontier (hK.addHaar_frontier volume))

theorem EH_interior {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (n k : ℕ) :
    EH (interior K) n k = EH K n k := by
  simp only [EH, ptLaw,
    Measure.restrict_congr_set (interior_ae_eq_of_null_frontier (hK.addHaar_frontier volume))]

/-- Normal position: every convex `K` of unit area has, after a linear map of determinant `1`
and passing to the interior, an open convex representative of unit area and Euclidean diameter
at most `2` with the same expected numbers of holes. -/
theorem exists_open_diamLE_two {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hK1 : volume K = 1) :
    ∃ K' : Set (ℝ × ℝ), Convex ℝ K' ∧ IsOpen K' ∧ MeasurableSet K' ∧ volume K' = 1 ∧
      DiamLE K' 2 ∧ ∀ n k, EH K' n k = EH K n k := by
  obtain ⟨L, hdet, hdiam⟩ := exists_diamLE_two hK hK1
  have hL : |LinearMap.det L| = 1 := by rw [hdet, abs_one]
  have hcv : Convex ℝ (L '' K) := hK.linear_image L
  refine ⟨interior (L '' K), hcv.interior, isOpen_interior, isOpen_interior.measurableSet, ?_,
    hdiam.mono interior_subset, fun n k => ?_⟩
  · rw [volume_interior_eq hcv, volume_linear_image L hL, hK1]
  · rw [EH_interior hcv, EH_linear L hL]

theorem exists_open_diamLE_two_Dfct {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hK1 : volume K = 1) :
    ∃ K' : Set (ℝ × ℝ), Convex ℝ K' ∧ IsOpen K' ∧ MeasurableSet K' ∧ volume K' = 1 ∧
      DiamLE K' 2 ∧ ∀ n, Dfct K' n = Dfct K n := by
  obtain ⟨K', h1, h2, h3, h4, h5, h6⟩ := exists_open_diamLE_two hK hK1
  exact ⟨K', h1, h2, h3, h4, h5, fun n => by simp only [Dfct, h6 n 3]⟩

end KHoles
