/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ErrDefs
import KHoles.ConvexInvariance
import KHoles.ChainArea
import KHoles.ChainConvex
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Area of a triangle

For three points `q 0, q 1, q 2` the hull area is `|triDet| / 2` (`hullArea_fin3`), and a nonzero
`triDet` means convex position (`convexIndependent_of_triDet_ne_zero`). In the normalised
coordinates of a pair, `triDet p₁ p₂ (pairMap p₁ p₂ 1 w) = L w.2` (`triDet_pairMap`), so the
triangle `p₁ p₂ p` has area `L |w.2| / 2` (`hullArea_tri3_pairMap`), `L = sqDist 1 p₁ p₂`.

Proof: `q = q 0 + triLin q ∘ baseTri`, where `baseTri = (0,0), (1,0), (1/2, 1)` has area `1/2`
(`hullArea_eq_areaUnder`) and is in convex position (`convexIndependent_iff_admissible`), and
`det (triLin q) = triDet (q 0) (q 1) (q 2)`. The degenerate case needs no separate treatment:
`hullArea_affine` holds for every linear map.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-- The base triangle `(0,0), (1,0), (1/2, 1)`. -/
noncomputable def baseTri : Fin 3 → ℝ × ℝ := baseCfg (zip2 ![(1 / 2 : ℝ)] ![1])

@[simp] lemma baseTri_zero : baseTri 0 = (0, 0) := rfl

@[simp] lemma baseTri_one : baseTri 1 = (1, 0) := rfl

@[simp] lemma baseTri_two : baseTri 2 = (1 / 2, 1) := rfl

private lemma admissible_baseTri : (![1] : Fin 1 → ℝ) ∈ Admissible ![(1 / 2 : ℝ)] := by
  intro i
  fin_cases i
  simp [slope, xpad, ypad, xNat]
  norm_num

private lemma strictMono_half : StrictMono (![(1 / 2 : ℝ)] : Fin 1 → ℝ) :=
  fun i j h => absurd h (by fin_cases i; fin_cases j; decide)

theorem hullArea_baseTri : hullArea baseTri = ENNReal.ofReal (1 / 2) := by
  rw [baseTri, hullArea_eq_areaUnder strictMono_half (by norm_num) (by norm_num)
    admissible_baseTri]
  congr 1
  simp [areaUnder, Finset.sum_range_succ, xpad, ypad, xNat]
  norm_num

theorem convexIndependent_baseTri : ConvexIndependent ℝ baseTri :=
  (convexIndependent_iff_admissible strictMono_half (by norm_num) (by norm_num)
    (fun i => by fin_cases i; norm_num)).mpr admissible_baseTri

/-- The linear map sending `(1, 0) ↦ q 1 - q 0` and `(1/2, 1) ↦ q 2 - q 0`. -/
noncomputable def triLin (q : Fin 3 → ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight (q 1 - q 0) +
    (LinearMap.snd ℝ ℝ ℝ).smulRight (q 2 - q 0 - (1 / 2 : ℝ) • (q 1 - q 0))

lemma triLin_apply (q : Fin 3 → ℝ × ℝ) (w : ℝ × ℝ) :
    triLin q w = w.1 • (q 1 - q 0) + w.2 • (q 2 - q 0 - (1 / 2 : ℝ) • (q 1 - q 0)) := rfl

theorem det_triLin (q : Fin 3 → ℝ × ℝ) :
    LinearMap.det (triLin q) = triDet (q 0) (q 1) (q 2) := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, triLin_apply, triDet]
  ring

theorem eq_add_triLin_baseTri (q : Fin 3 → ℝ × ℝ) :
    q = fun i => q 0 + triLin q (baseTri i) := by
  funext i
  fin_cases i <;> simp [triLin_apply]

theorem hullArea_fin3 (q : Fin 3 → ℝ × ℝ) :
    hullArea q = ENNReal.ofReal (|triDet (q 0) (q 1) (q 2)| / 2) := by
  conv_lhs => rw [eq_add_triLin_baseTri q]
  rw [hullArea_affine, hullArea_baseTri, det_triLin, ← ENNReal.ofReal_mul (abs_nonneg _)]
  ring_nf

theorem convexIndependent_of_triDet_ne_zero {q : Fin 3 → ℝ × ℝ}
    (h : triDet (q 0) (q 1) (q 2) ≠ 0) : ConvexIndependent ℝ q := by
  have hL : Function.Injective (triLin q) := by
    rw [← det_triLin] at h
    exact (LinearMap.equivOfDetNeZero _ h).injective
  rw [eq_add_triLin_baseTri q]
  exact (convexIndependent_affine_iff _ hL _ _).mpr convexIndependent_baseTri

theorem triDet_pairMap (p₁ p₂ w : ℝ × ℝ) :
    triDet p₁ p₂ (pairMap p₁ p₂ 1 w) = sqDist 1 p₁ p₂ * w.2 := by
  simp [triDet, pairMap, perp, sqDist]
  ring

theorem hullArea_tri3_pairMap (p₁ p₂ w : ℝ × ℝ) :
    hullArea (tri3 p₁ p₂ (pairMap p₁ p₂ 1 w)) =
      ENNReal.ofReal (sqDist 1 p₁ p₂ * |w.2| / 2) := by
  have hL : 0 ≤ sqDist 1 p₁ p₂ := by unfold sqDist; positivity
  rw [hullArea_fin3, tri3_zero, tri3_one, tri3_two, triDet_pairMap, abs_mul, abs_of_nonneg hL]

end KHoles
