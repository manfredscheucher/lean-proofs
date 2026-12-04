/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.FFun
import KHoles.ExactRep
import KHoles.AnnulusBasic
import Mathlib.Analysis.Convex.Measure

/-!
# Segments in a convex body minus a disk: `F ≤ 4` and `c(C \ U) ≤ 4`

Shared helper for parts (b) and (c) of the theorem on non-convex regions in the follow-up paper
on holes in random point sets (in preparation), see `doc/kholes/kholes.md`.

For a convex `C`, points `p₁, p₂ ∈ C` and an open disk `U = eucBall z r`, the parameter set of the
segment in `C \ U` is `[0, 1] \ J`, where `J = {s | p₁ + s (p₂ - p₁) ∈ U}` is an interval (the
preimage of the convex disk under an affine map). Hence `F(E(p₁, p₂)) ≤ 4` by
`Ffun_diff_le_four`, a.e. for the pair law of `C \ U`, and `c(C \ U) ≤ 4` if `C \ U` has area one.

* `convex_eucBall`, `ordConnected_segBall`, `segSet_diff_ball`,
* `Ffun_segSet_diff_ball_le_four`, `ae_Ffun_segSet_diff_ball_le_four`, `cK_diff_ball_le_four`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-- The open Euclidean disk is convex. -/
lemma convex_eucBall (z : ℝ × ℝ) (r : ℝ) : Convex ℝ (eucBall z r) := by
  intro a ha b hb s t hs ht hst
  simp only [mem_eucBall] at ha hb ⊢
  have e : sqDist 1 (s • a + t • b) z =
      s * sqDist 1 a z + t * sqDist 1 b z - s * t * sqDist 1 a b := by
    obtain rfl : t = 1 - s := by linarith
    simp only [sqDist, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]
  have hst' : 0 < s ∨ 0 < t := by
    rcases hs.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hd := mul_nonneg (mul_nonneg hs ht) (sqDist_nonneg zero_le_one a b)
  rcases hst' with h | h
  · nlinarith [mul_lt_mul_of_pos_left ha h, mul_le_mul_of_nonneg_left hb.le ht]
  · nlinarith [mul_le_mul_of_nonneg_left ha.le hs, mul_lt_mul_of_pos_left hb h]

/-- The parameters of the line through `p₁, p₂` inside an open disk form an interval. -/
lemma ordConnected_segBall (p₁ p₂ z : ℝ × ℝ) (r : ℝ) :
    OrdConnected {s : ℝ | p₁ + s • (p₂ - p₁) ∈ eucBall z r} := by
  have h := (convex_eucBall z r).affine_preimage (AffineMap.lineMap (k := ℝ) p₁ p₂)
  have he : (AffineMap.lineMap (k := ℝ) p₁ p₂) ⁻¹' eucBall z r =
      {s : ℝ | p₁ + s • (p₂ - p₁) ∈ eucBall z r} := by
    ext s
    simp only [mem_preimage, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, mem_ofPred_eq,
      add_comm]
  rw [he] at h
  exact h.ordConnected

/-- For `p₁, p₂` in a convex `C`: `E(p₁, p₂)` for `C \ U` is `[0, 1] \ J`, `J` the parameters
in the disk `U`. -/
theorem segSet_diff_ball {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {p₁ p₂ : ℝ × ℝ} (h₁ : p₁ ∈ C)
    (h₂ : p₂ ∈ C) (z : ℝ × ℝ) (r : ℝ) :
    segSet (C \ eucBall z r) p₁ p₂ = Icc 0 1 \ {s : ℝ | p₁ + s • (p₂ - p₁) ∈ eucBall z r} := by
  ext s
  simp only [mem_segSet, mem_sdiff, mem_ofPred_eq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hC.add_smul_sub_mem h₁ h₂ h.1, h.2⟩⟩

/-- `F(E(p₁, p₂)) ≤ 4` for `C \ U` and `p₁, p₂ ∈ C`. -/
theorem Ffun_segSet_diff_ball_le_four {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {p₁ p₂ : ℝ × ℝ}
    (h₁ : p₁ ∈ C) (h₂ : p₂ ∈ C) (z : ℝ × ℝ) (r : ℝ) :
    Ffun (segSet (C \ eucBall z r) p₁ p₂) ≤ 4 := by
  rw [segSet_diff_ball hC h₁ h₂]
  exact Ffun_diff_le_four (ordConnected_segBall p₁ p₂ z r)

/-- `F(E(p₁, p₂)) ≤ 4` for a.e. pair of points of `C \ U`. -/
theorem ae_Ffun_segSet_diff_ball_le_four {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (z : ℝ × ℝ)
    (r : ℝ) : ∀ᵐ p ∂pairLaw (C \ eucBall z r), Ffun (segSet (C \ eucBall z r) p.1 p.2) ≤ 4 := by
  have hK : NullMeasurableSet (C \ eucBall z r) :=
    (hC.nullMeasurableSet (μ := volume)).diff (measurableSet_eucBall z r).nullMeasurableSet
  have hmem : ∀ᵐ p ∂pairLaw (C \ eucBall z r),
      p ∈ (C \ eucBall z r) ×ˢ (C \ eucBall z r) := by
    rw [pairLaw_def, Measure.prod_restrict]
    exact ae_restrict_mem₀ (hK.prod hK)
  filter_upwards [hmem] with p hp
  exact Ffun_segSet_diff_ball_le_four hC hp.1.1 hp.2.1 z r

/-- `c(C \ U) ≤ 4` when `C \ U` has area one. -/
theorem cK_diff_ball_le_four {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {z : ℝ × ℝ} {r : ℝ}
    (hK1 : volume (C \ eucBall z r) = 1) : cK (C \ eucBall z r) ≤ 4 := by
  calc cK (C \ eucBall z r) ≤ ∫⁻ _, 4 ∂pairLaw (C \ eucBall z r) :=
        lintegral_mono_ae (ae_Ffun_segSet_diff_ball_le_four hC z r)
    _ = 4 := by rw [lintegral_const, pairLaw_univ hK1, mul_one]

end KHoles
