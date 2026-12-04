/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ErrDefs
import KHoles.ExactRep
import KHoles.ThreeTies
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The law of the squared distance of the pair (Lemma "distance", part 1)

For the pair law `pairLaw K = (volume|K) ⊗ (volume|K)` and `L = sqDist 1 p₁ p₂`:

* `pairLaw_sqDist_eq`: every level set `{L = a}` is null;
* `pairLaw_le_le`: `P(L ≤ s²) ≤ π s²` (for `volume K = 1`);
* `pairLaw_ge_diam`: `P(L ≤ s²) ≥ min 1 (s²/Δ²)` for convex `K` of Euclidean diameter `≤ Δ`.

All three go through `Measure.prod_apply`, i.e. `pairLaw K S = ∫⁻ p₁ in K, (volume|K) S_{p₁}`
with the slice `S_{p₁} = {p₂ | (p₁, p₂) ∈ S}`. A slice of a level set is a Euclidean circle,
hence null (`volume_quad_eq_zero`). A slice of `{L ≤ s²}` is the closed Euclidean disk of
radius `|s|` about `p₁`; its volume is `π s²` (`volume_sqDist_le`, transferred from the closed
ball of `ℂ`, since the norm on `ℝ × ℝ` is the sup norm). For the lower bound, if `s ≥ |Δ|` the
slice contains `K`; otherwise, with `r = s / |Δ| < 1`, the slice contains the homothetic copy
`homothety p₁ r '' K ⊆ K` (convexity), of volume `r² = s²/Δ²`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-- The closed Euclidean disk `{p | sqDist 1 c p ≤ s²}` has volume `π s²`. -/
lemma volume_sqDist_le (c : ℝ × ℝ) (s : ℝ) :
    volume {p : ℝ × ℝ | sqDist 1 c p ≤ s ^ 2} = ENNReal.ofReal (Real.pi * s ^ 2) := by
  have hm : MeasurableSet {p : ℝ × ℝ | sqDist 1 c p ≤ s ^ 2} :=
    (isClosed_le (by unfold sqDist; fun_prop) continuous_const).measurableSet
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet]
  have hpre : Complex.measurableEquivRealProd ⁻¹' {p : ℝ × ℝ | sqDist 1 c p ≤ s ^ 2} =
      Metric.closedBall (⟨c.1, c.2⟩ : ℂ) |s| := by
    ext z
    have h : Complex.normSq (z - ⟨c.1, c.2⟩) = sqDist 1 c (z.re, z.im) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sqDist]
      ring
    rw [mem_preimage, mem_ofPred_eq, Complex.measurableEquivRealProd_apply, Metric.mem_closedBall,
      Complex.dist_eq, ← sq_le_sq₀ (norm_nonneg _) (abs_nonneg s), sq_abs, Complex.sq_norm, h]
  rw [hpre, Complex.volume_closedBall, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

lemma measurableSet_sqDist_le_pair (t : ℝ) :
    MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | sqDist 1 p.1 p.2 ≤ t} :=
  measurableSet_le measurable_sqDist_pair measurable_const

theorem pairLaw_sqDist_eq (K : Set (ℝ × ℝ)) (a : ℝ) :
    pairLaw K {p | sqDist 1 p.1 p.2 = a} = 0 := by
  have hS : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | sqDist 1 p.1 p.2 = a} :=
    measurable_sqDist_pair (measurableSet_singleton a)
  rw [pairLaw_def, Measure.prod_apply hS]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x => ?_)
  refine Measure.absolutelyContinuous_of_le Measure.restrict_le_self <| measure_mono_null (fun y hy => ?_) (volume_quad_eq_zero (A := 1) (B := -2 * x.1)
    (C := -2 * x.2) (D := x.1 ^ 2 + x.2 ^ 2 - a) (Or.inl one_ne_zero))
  simp only [mem_preimage, mem_ofPred_eq, sqDist] at hy ⊢
  linear_combination hy

theorem pairLaw_le_le {K : Set (ℝ × ℝ)} (hK1 : volume K = 1) (s : ℝ) :
    pairLaw K {p | sqDist 1 p.1 p.2 ≤ s ^ 2} ≤ ENNReal.ofReal (Real.pi * s ^ 2) := by
  rw [pairLaw_def, Measure.prod_apply (measurableSet_sqDist_le_pair _)]
  calc _ ≤ ∫⁻ _ in K, ENNReal.ofReal (Real.pi * s ^ 2) :=
        lintegral_mono fun x => (Measure.restrict_apply_le _ _).trans (volume_sqDist_le x s).le
    _ = _ := by rw [setLIntegral_const, hK1, mul_one]

theorem pairLaw_ge_diam {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK1 : volume K = 1) {Δ : ℝ} (hΔ : DiamLE K Δ) {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (min 1 (s ^ 2 / Δ ^ 2)) ≤ pairLaw K {p | sqDist 1 p.1 p.2 ≤ s ^ 2} := by
  rw [pairLaw_def, Measure.prod_apply (measurableSet_sqDist_le_pair _)]
  calc ENNReal.ofReal (min 1 (s ^ 2 / Δ ^ 2))
        = ∫⁻ _ in K, ENNReal.ofReal (min 1 (s ^ 2 / Δ ^ 2)) := by
          rw [setLIntegral_const, hK1, mul_one]
    _ ≤ _ := setLIntegral_mono' hKm fun x hx => ?_
  by_cases hsΔ : Δ ^ 2 ≤ s ^ 2
  · calc ENNReal.ofReal (min 1 (s ^ 2 / Δ ^ 2)) ≤ 1 := ENNReal.ofReal_le_one.2 (min_le_left _ _)
      _ = volume.restrict K K := by rw [Measure.restrict_apply_self, hK1]
      _ ≤ _ := measure_mono fun y hy => (hΔ x hx y hy).trans hsΔ
  · push Not at hsΔ
    have hΔ2 : 0 < Δ ^ 2 := (sq_nonneg s).trans_lt hsΔ
    have hΔa : 0 < |Δ| := abs_pos.2 fun h => by simp [h] at hΔ2
    set r := s / |Δ| with hr
    have hr0 : 0 ≤ r := div_nonneg hs hΔa.le
    have hr1 : r ≤ 1 := (div_le_one hΔa).2 ((le_abs_self s).trans (sq_lt_sq.1 hsΔ).le)
    have hr2 : r ^ 2 = s ^ 2 / Δ ^ 2 := by rw [hr, div_pow, sq_abs]
    have hsub : AffineMap.homothety x r '' K ⊆ K := by
      rintro _ ⟨y, hy, rfl⟩
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
      exact hK.add_smul_sub_mem hx hy ⟨hr0, hr1⟩
    calc ENNReal.ofReal (min 1 (s ^ 2 / Δ ^ 2)) ≤ ENNReal.ofReal (r ^ 2) :=
          ENNReal.ofReal_le_ofReal (hr2 ▸ min_le_right _ _)
      _ = volume (AffineMap.homothety x r '' K) := by
          rw [Measure.addHaar_image_homothety, hK1, mul_one, Module.finrank_prod,
            Module.finrank_self, abs_of_nonneg (pow_nonneg hr0 _)]
      _ = volume.restrict K (AffineMap.homothety x r '' K) := by
          rw [Measure.restrict_apply' hKm, inter_eq_left.2 hsub]
      _ ≤ _ := measure_mono ?_
    rintro _ ⟨y, hy, rfl⟩
    simp only [mem_preimage, mem_ofPred_eq]
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    have key : sqDist 1 x (r • (y - x) + x) = r ^ 2 * sqDist 1 x y := by
      simp only [sqDist, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul]
      ring
    rw [key]
    calc r ^ 2 * sqDist 1 x y ≤ r ^ 2 * Δ ^ 2 := mul_le_mul_of_nonneg_left (hΔ x hx y hy) (sq_nonneg r)
      _ = s ^ 2 := by rw [hr2, div_mul_cancel₀ _ hΔ2.ne']

end KHoles
