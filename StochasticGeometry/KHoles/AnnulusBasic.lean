/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.NcDefs
import KHoles.DistLaw
import KHoles.Layer
import KHoles.Sandwich

/-!
# Basic facts about disks, annuli and the constant `c(K)`

Basic facts used in the proof of part (c) of the theorem on non-convex regions of the follow-up
paper on holes in random point sets (in preparation).

* Disks and annuli: `volume_eucBall` (`π r²`), `volume_eucCBall`, `volume_annulus`
  (`π (R² - r²)`), `annulus_eq_diff`, measurability, openness and compactness (convexity of
  `eucCBall` is `convex_eucCBall` from `KHoles.Sandwich`).
* `cK_translate`: `c(K - v) = c(K)`; `cK_smul`: `c(t K) = t⁴ c(K)` for `t > 0`, where `t K` is
  written as the preimage `(t⁻¹ • ·)⁻¹' K`. Both follow from `cK_preimage_equiv`: if
  `e` is a measurable equivalence with `volume.map e = c • volume`, `K = e⁻¹' K'` and `e` maps
  segments to segments with the same parameter (`segSet K' (e p₁) (e p₂) = segSet K p₁ p₂`), then
  `c² c(K') = c(K)` (the pair law of `K'` is `c⁻²` times the image of the pair law of `K`).
* `annR_pos`, `pi_mul_annR_sq`: `π annR(σ)² (1 - σ²) = 1`.
* `cK_annulus_eq`: an annulus of area one with radii `r < R` has `c = cAnn (r / R)`;
  `cAnn_eq_smul`: `cAnn σ = annR(σ)⁴ · c(annulus 0 σ 1)`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-! ### Disks and annuli -/

lemma isOpen_eucBall (z : ℝ × ℝ) (r : ℝ) : IsOpen (eucBall z r) :=
  isOpen_lt (by unfold sqDist; fun_prop) continuous_const

lemma isClosed_eucCBall (z : ℝ × ℝ) (R : ℝ) : IsClosed (eucCBall z R) :=
  isClosed_le (by unfold sqDist; fun_prop) continuous_const

lemma measurableSet_eucBall (z : ℝ × ℝ) (r : ℝ) : MeasurableSet (eucBall z r) :=
  (isOpen_eucBall z r).measurableSet

lemma measurableSet_eucCBall (z : ℝ × ℝ) (R : ℝ) : MeasurableSet (eucCBall z R) :=
  (isClosed_eucCBall z R).measurableSet

lemma annulus_eq_diff (z : ℝ × ℝ) (r R : ℝ) : annulus z r R = eucCBall z R \ eucBall z r := by
  ext p
  simp only [mem_annulus, eucCBall, eucBall, mem_sdiff, mem_ofPred_eq, not_lt]
  exact and_comm

lemma measurableSet_annulus (z : ℝ × ℝ) (r R : ℝ) : MeasurableSet (annulus z r R) := by
  rw [annulus_eq_diff]
  exact (measurableSet_eucCBall z R).diff (measurableSet_eucBall z r)

lemma eucBall_subset_eucCBall (z : ℝ × ℝ) {r R : ℝ} (h : r ^ 2 ≤ R ^ 2) :
    eucBall z r ⊆ eucCBall z R :=
  fun _ hp => (le_of_lt hp).trans h

lemma isCompact_eucCBall (z : ℝ × ℝ) (R : ℝ) : IsCompact (eucCBall z R) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eucCBall z R) ?_
  refine (Metric.isBounded_closedBall (x := z) (r := |R|)).subset fun p hp => ?_
  simp only [eucCBall, mem_ofPred_eq, sqDist, one_mul] at hp
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff,
    ← sq_le_sq, ← sq_le_sq]
  constructor <;> nlinarith [sq_nonneg (p.1 - z.1), sq_nonneg (p.2 - z.2)]

/-- The closed disk has area `π R²`. -/
lemma volume_eucCBall (z : ℝ × ℝ) (R : ℝ) :
    volume (eucCBall z R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [← volume_sqDist_le z R]
  congr 1
  ext p
  simp only [eucCBall, mem_ofPred_eq, sqDist_comm]

/-- The open disk has area `π r²` (the circle is a null set). The hypothesis `0 ≤ r` is not
needed for the proof. -/
lemma volume_eucBall (z : ℝ × ℝ) {r : ℝ} (_hr : 0 ≤ r) :
    volume (eucBall z r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hnull := volume_quad_eq_zero (A := 1) (B := -2 * z.1) (C := -2 * z.2)
    (D := z.1 ^ 2 + z.2 ^ 2 - r ^ 2) (Or.inl one_ne_zero)
  have heq : eucCBall z r \ {c : ℝ × ℝ | 1 * (c.1 ^ 2 + c.2 ^ 2) + (-2 * z.1) * c.1 +
      (-2 * z.2) * c.2 + (z.1 ^ 2 + z.2 ^ 2 - r ^ 2) = 0} = eucBall z r := by
    ext p
    simp only [eucCBall, eucBall, mem_sdiff, mem_ofPred_eq, sqDist]
    constructor
    · rintro ⟨h1, h2⟩
      refine lt_of_le_of_ne h1 fun h => h2 ?_
      linear_combination h
    · intro h
      refine ⟨h.le, fun h' => ?_⟩
      have : 1 * ((p.1 - z.1) ^ 2 + (p.2 - z.2) ^ 2) = r ^ 2 := by linear_combination h'
      linarith
  rw [← heq, measure_sdiff_null hnull, volume_eucCBall]

/-- The closed annulus `r ≤ |p - z| ≤ R` has area `π (R² - r²)`. -/
lemma volume_annulus (z : ℝ × ℝ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    volume (annulus z r R) = ENNReal.ofReal (Real.pi * (R ^ 2 - r ^ 2)) := by
  have hsq : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr hrR 2
  rw [annulus_eq_diff, measure_sdiff (eucBall_subset_eucCBall z hsq)
    (measurableSet_eucBall z r).nullMeasurableSet (by rw [volume_eucBall z hr]; simp),
    volume_eucCBall, volume_eucBall z hr, ← ENNReal.ofReal_sub _ (by positivity), mul_sub]

/-! ### Transformations of `c(K)` -/

/-- Transfer of `c(K)` along a measurable equivalence `e` with `volume.map e = c • volume`
that preserves segment parameters: `c² c(K') = c(K)` for `K = e⁻¹' K'`. -/
theorem cK_preimage_equiv (e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) {c : ℝ≥0∞}
    (he : volume.map e = c • volume) {K K' : Set (ℝ × ℝ)} (hKK : e ⁻¹' K' = K)
    (hseg : ∀ p₁ p₂, segSet K' (e p₁) (e p₂) = segSet K p₁ p₂) :
    c ^ 2 * cK K' = cK K := by
  have hres : c • volume.restrict K' = (volume.restrict K).map e := by
    rw [← Measure.restrict_smul, ← he, e.measurableEmbedding.restrict_map, hKK]
  have hpair : c ^ 2 • pairLaw K' = (pairLaw K).map (Prod.map e e) := by
    rw [pairLaw, pairLaw, ← Measure.map_prod_map _ _ e.measurable e.measurable, ← hres,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, sq]
  have hpe : (Prod.map e e : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)) = e.prodCongr e := rfl
  rw [cK, cK, ← smul_eq_mul, ← lintegral_smul_measure, hpair, hpe, lintegral_map_equiv]
  exact lintegral_congr fun p => congrArg Ffun (hseg p.1 p.2)

/-- `c(K)` is translation invariant: `c(K - v) = c(K)`. -/
theorem cK_translate (K : Set (ℝ × ℝ)) (v : ℝ × ℝ) :
    cK ((fun p => p + v) ⁻¹' K) = cK K := by
  have h := cK_preimage_equiv (MeasurableEquiv.addRight (-v)) (c := 1)
    (K := K) (K' := (fun p => p + v) ⁻¹' K)
    (by rw [one_smul]; exact map_add_right_eq_self volume (-v))
    (by ext p; simp)
    (fun p₁ p₂ => by
      ext s
      simp only [mem_segSet, MeasurableEquiv.coe_addRight, mem_preimage]
      rw [add_sub_add_right_eq_sub, add_right_comm, neg_add_cancel_right])
  rwa [one_pow, one_mul] at h

/-- Scaling: `c(t K) = t⁴ c(K)` for `t > 0`; the dilate `t K` is written as the preimage
`(t⁻¹ • ·)⁻¹' K`. -/
theorem cK_smul (K : Set (ℝ × ℝ)) {t : ℝ} (ht : 0 < t) :
    cK ((fun p => t⁻¹ • p) ⁻¹' K) = ENNReal.ofReal (t ^ 4) * cK K := by
  have hne : t ≠ 0 := ht.ne'
  have hmap : volume.map (MeasurableEquiv.smul₀ (α := ℝ × ℝ) t hne) =
      ENNReal.ofReal (t ^ 2)⁻¹ • volume := by
    rw [MeasurableEquiv.coe_smul₀, Measure.map_addHaar_smul volume hne]
    simp [Module.finrank_prod, abs_of_pos ht]
  have h := cK_preimage_equiv (MeasurableEquiv.smul₀ t hne) hmap
    (K := K) (K' := (fun p => t⁻¹ • p) ⁻¹' K)
    (by ext p; simp [smul_smul, inv_mul_cancel₀ hne])
    (fun p₁ p₂ => by
      ext s
      simp only [mem_segSet, MeasurableEquiv.coe_smul₀, mem_preimage]
      rw [← smul_sub, smul_comm s t, ← smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul])
  rw [← h, ← mul_assoc, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul
    (by positivity), show t ^ 4 * ((t ^ 2)⁻¹) ^ 2 = 1 by field_simp,
    ENNReal.ofReal_one, one_mul]

/-! ### The unit-area annulus -/

lemma annR_pos {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) : 0 < annR σ := by
  have : 0 < 1 - σ ^ 2 := by nlinarith
  unfold annR
  positivity

/-- `π annR(σ)² (1 - σ²) = 1`. -/
lemma pi_mul_annR_sq {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    Real.pi * annR σ ^ 2 * (1 - σ ^ 2) = 1 := by
  have h : 0 < Real.pi * (1 - σ ^ 2) := mul_pos Real.pi_pos (by nlinarith)
  have h1 : 1 - σ ^ 2 ≠ 0 := by nlinarith
  rw [annR, div_pow, Real.sq_sqrt h.le]
  field_simp

/-- The radius ratio determines the unit-area annulus: if `π (R² - r²) = 1` and `0 < r < R`, then
`annR (r / R) = R`. -/
lemma annR_div_eq {r R : ℝ} (hr : 0 < r) (hrR : r < R) (h : Real.pi * (R ^ 2 - r ^ 2) = 1) :
    annR (r / R) = R := by
  have hR : 0 < R := hr.trans hrR
  have hσ1 : r / R < 1 := (div_lt_one hR).mpr hrR
  have h1 := pi_mul_annR_sq (div_nonneg hr.le hR.le) hσ1
  have hsq : annR (r / R) ^ 2 = R ^ 2 := by
    have hR2 : R ^ 2 ≠ 0 := by positivity
    rw [div_pow] at h1
    field_simp at h1
    nlinarith
  exact (pow_left_inj₀ (annR_pos (div_nonneg hr.le hR.le) hσ1).le hR.le two_ne_zero).mp hsq

/-- `annulus z r R` is the translate by `z` of `annulus 0 r R`. -/
lemma annulus_eq_preimage_add (z : ℝ × ℝ) (r R : ℝ) :
    annulus z r R = (fun p => p + -z) ⁻¹' annulus 0 r R := by
  ext p
  simp only [mem_annulus, mem_preimage, sqDist, ← sub_eq_add_neg, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_zero, Prod.snd_zero, sub_zero]

/-- Part (c) of the theorem on non-convex regions, the reduction: an annulus of area one with
radii `0 < r < R` has `c(K) = cAnn (r / R)`. -/
theorem cK_annulus_eq {z : ℝ × ℝ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hK1 : volume (annulus z r R) = 1) : cK (annulus z r R) = cAnn (r / R) := by
  have hR : 0 < R := hr.trans hrR
  rw [volume_annulus z hr.le hrR.le, ENNReal.ofReal_eq_one] at hK1
  have hA := annR_div_eq hr hrR hK1
  rw [cAnn, hA, div_mul_cancel₀ r hR.ne', annulus_eq_preimage_add, cK_translate]

/-- `annulus 0 (σ R) R = R • annulus 0 σ 1` for `R > 0`. -/
lemma annulus_eq_preimage_smul {σ R : ℝ} (hR : 0 < R) :
    annulus 0 (σ * R) R = (fun p => R⁻¹ • p) ⁻¹' annulus 0 σ 1 := by
  ext p
  have hR2 : 0 < R ^ 2 := by positivity
  have hs : sqDist 1 (R⁻¹ • p) 0 = sqDist 1 p 0 / R ^ 2 := by
    simp only [sqDist, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
      sub_zero]
    field_simp
  simp only [mem_annulus, mem_preimage, hs, le_div_iff₀ hR2, div_le_iff₀ hR2, one_pow, one_mul,
    mul_pow]

/-- Scaling of the annulus constant: `cAnn σ = annR(σ)⁴ · c(annulus 0 σ 1)`. -/
theorem cAnn_eq_smul {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    cAnn σ = ENNReal.ofReal (annR σ ^ 4) * cK (annulus 0 σ 1) := by
  rw [cAnn, annulus_eq_preimage_smul (annR_pos hσ0.le hσ1), cK_smul _ (annR_pos hσ0.le hσ1)]

end KHoles
