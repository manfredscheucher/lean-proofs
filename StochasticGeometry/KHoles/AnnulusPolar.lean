/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.SegDiffBall
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Polar representation of the annulus constant

For the proof of part (c) of the theorem on non-convex regions of the follow-up paper on holes
in random point sets (in preparation), subsection "The annulus".

* `measurable_Ffun_segSet`: for measurable `K`, `(p₁, p₂) ↦ F(E(p₁, p₂))` is measurable (needed
  for dominated convergence; `segGraph K` is the measurable set of all `((p₁, p₂), s)` with
  `s ∈ E(p₁, p₂)`).
* Polar parametrisation of `annulus 0 σ 1` (`0 < σ < 1`) by `(t, θ) ∈ annT = [0, 1] × (-π, π)`:
  `annPt σ (t, θ) = ρ (cos θ, sin θ)` with `ρ = annRho σ t = σ + (1 - σ) t`; the Jacobian is
  `(1 - σ) ρ` (`lintegral_annulus_eq_polar`), so the uniform measure on the annulus is the image
  of `(1 - σ) ρ dt dθ` (`restrict_annulus_eq_map`).
* `cAnn_eq_polar`: `cAnn σ = ∫ ρ₁ ρ₂ / (π² (1 + σ)²) · F(E(P₁, P₂))` over pairs of parameters,
  `Pᵢ = annPt σ qᵢ`, with respect to `pairLaw annT` (`dt₁ dθ₁ dt₂ dθ₂` on `annT²`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-! ### Measurability of `F(E(p₁, p₂))` -/

/-- The tent `tent x s` is jointly measurable in `(x, s)`. -/
lemma measurable_tent : Measurable (fun z : ℝ × ℝ => tent z.1 z.2) := by
  simp only [tent_def]
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst) (by fun_prop) (by fun_prop)

/-- All `((p₁, p₂), s)` with `s ∈ E(p₁, p₂)`. -/
def segGraph (K : Set (ℝ × ℝ)) : Set (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) :=
  {z | z.2 ∈ segSet K z.1.1 z.1.2}

lemma measurableSet_segGraph {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) :
    MeasurableSet (segGraph K) := by
  have h : segGraph K = Prod.snd ⁻¹' Icc (0 : ℝ) 1 ∩
      (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => z.1.1 + z.2 • (z.1.2 - z.1.1)) ⁻¹' K := rfl
  rw [h]
  exact (measurableSet_Icc.preimage measurable_snd).inter
    (hK.preimage (by fun_prop : Continuous _).measurable)

/-- `(p₁, p₂) ↦ F(E(p₁, p₂))` is measurable for measurable `K`. -/
theorem measurable_Ffun_segSet {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Ffun (segSet K p.1 p.2)) := by
  have hS := measurableSet_segGraph hK
  have hseg : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), MeasurableSet (segSet K p.1 p.2) :=
    fun p => measurable_prodMk_left hS
  have ha : Measurable (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => aE (segSet K z.1.1 z.1.2) z.2) := by
    have hf : Measurable (fun w : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × ℝ =>
        ((fun w : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × ℝ => (w.1.1, w.2)) ⁻¹' segGraph K).indicator
          (fun w => ENNReal.ofReal (tent w.1.2 w.2)) w) :=
      (ENNReal.measurable_ofReal.comp (measurable_tent.comp
        (measurable_fst.snd.prodMk measurable_snd))).indicator
        (hS.preimage (measurable_fst.fst.prodMk measurable_snd))
    convert hf.lintegral_prod_right' (ν := (volume : Measure ℝ)) using 1
    funext z
    rw [aE, ← lintegral_indicator (hseg z.1)]
    rfl
  convert (ha.inv.indicator hS).lintegral_prod_right' (ν := (volume : Measure ℝ)) using 1
  funext p
  rw [Ffun, ← lintegral_indicator (hseg p)]
  rfl

/-! ### Polar parametrisation of the annulus -/

/-- The radius `σ + (1 - σ) t` (`t ∈ [0, 1]` ↦ `[σ, 1]`). -/
def annRho (σ t : ℝ) : ℝ := σ + (1 - σ) * t

/-- The point of `annulus 0 σ 1` with parameters `q = (t, θ)`: radius `annRho σ t`, angle `θ`. -/
noncomputable def annPt (σ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (annRho σ q.1 * Real.cos q.2, annRho σ q.1 * Real.sin q.2)

/-- The parameter domain `[0, 1] × (-π, π)`. -/
def annT : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ioo (-Real.pi) Real.pi

/-- The density `(1 - σ) ρ` of the polar parametrisation. -/
noncomputable def annW (σ : ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - σ) * annRho σ q.1)

lemma measurableSet_annT : MeasurableSet annT :=
  measurableSet_Icc.prod measurableSet_Ioo

lemma continuous_annPt (σ : ℝ) : Continuous (annPt σ) := by
  unfold annPt annRho
  fun_prop

lemma measurable_annW (σ : ℝ) : Measurable (annW σ) := by
  unfold annW annRho
  fun_prop

lemma volume_annT : volume annT = ENNReal.ofReal (2 * Real.pi) := by
  rw [annT, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo]
  norm_num [two_mul]

lemma annRho_mem {σ t : ℝ} (hσ1 : σ ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    σ ≤ annRho σ t ∧ annRho σ t ≤ 1 := by
  unfold annRho
  constructor <;> nlinarith [ht.1, ht.2]

/-- `|annPt σ q|² = ρ²`. -/
lemma sqDist_annPt (σ : ℝ) (q : ℝ × ℝ) : sqDist 1 (annPt σ q) 0 = annRho σ q.1 ^ 2 := by
  simp only [sqDist, annPt, Prod.fst_zero, Prod.snd_zero, sub_zero, one_mul]
  linear_combination annRho σ q.1 ^ 2 * Real.sin_sq_add_cos_sq q.2

lemma annPt_mem_eucCBall {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {q : ℝ × ℝ} (hq : q ∈ annT) :
    annPt σ q ∈ eucCBall 0 1 := by
  have h := annRho_mem hσ1 hq.1
  show sqDist 1 (annPt σ q) 0 ≤ 1 ^ 2
  rw [sqDist_annPt]
  nlinarith

/-- The radial substitution `(t, θ) ↦ (σ + (1 - σ) t, θ)`. -/
def annAff (σ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (annRho σ q.1, q.2)

lemma hasFDerivAt_annAff (σ : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (annAff σ) (LinearMap.toContinuousLinearMap
      (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![1 - σ, 0; 0, 1])) q := by
  have hL : ((1 - σ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      ((1 - σ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    simp
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap, hL]
  exact HasFDerivAt.prodMk (𝕜 := ℝ)
    ((hasFDerivAt_fst (p := q)).const_mul (1 - σ) |>.const_add σ) (hasFDerivAt_snd (p := q))

lemma image_annAff {σ : ℝ} (hσ1 : σ < 1) :
    annAff σ '' annT = Icc σ 1 ×ˢ Ioo (-Real.pi) Real.pi := by
  have h1 : 0 < 1 - σ := by linarith
  ext ⟨ρ, θ⟩
  simp only [annAff, annT, annRho, mem_image, mem_prod, mem_Icc, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨t, θ', ⟨⟨ht0, ht1⟩, hθ⟩, rfl, rfl⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩, hθ⟩
  · rintro ⟨⟨hρ0, hρ1⟩, hθ⟩
    refine ⟨(ρ - σ) / (1 - σ), θ, ⟨⟨div_nonneg (by linarith) h1.le, ?_⟩, hθ⟩, ?_, rfl⟩
    · rw [div_le_one h1]; linarith
    · field_simp; ring

lemma injective_annAff {σ : ℝ} (hσ1 : σ < 1) : Function.Injective (annAff σ) := by
  intro a b h
  simp only [annAff, annRho, Prod.mk.injEq] at h
  have h1 : (1 - σ) ≠ 0 := by linarith
  exact Prod.ext (mul_left_cancel₀ h1 (by linarith [h.1])) h.2

lemma annPt_eq (σ : ℝ) (q : ℝ × ℝ) : annPt σ q = polarCoord.symm (annAff σ q) := rfl

/-- For `q` in the target of `polarCoord`: `q ↦ (q.1 cos q.2, q.1 sin q.2)` lies in
`annulus 0 σ 1` iff `σ ≤ q.1 ≤ 1`. -/
lemma polarCoord_symm_mem_annulus {σ : ℝ} (hσ0 : 0 ≤ σ) {q : ℝ × ℝ}
    (hq : q ∈ polarCoord.target) :
    polarCoord.symm q ∈ annulus 0 σ 1 ↔ q ∈ Icc σ 1 ×ˢ Ioo (-Real.pi) Real.pi := by
  have hq1 : 0 < q.1 := hq.1
  have hs : sqDist 1 (polarCoord.symm q) 0 = q.1 ^ 2 := by
    simp only [sqDist, polarCoord_symm_apply, Prod.fst_zero, Prod.snd_zero, sub_zero, one_mul]
    linear_combination q.1 ^ 2 * Real.sin_sq_add_cos_sq q.2
  rw [mem_annulus, hs, mem_prod, mem_Icc, sq_le_sq₀ hσ0 hq1.le, sq_le_sq₀ hq1.le zero_le_one]
  exact ⟨fun h => ⟨h, hq.2⟩, fun h => h.1⟩

/-- Polar coordinates on `annulus 0 σ 1`: `∫_A g = ∫_{annT} (1 - σ) ρ g(annPt σ q) dq`
(any `g`, no measurability needed). -/
theorem lintegral_annulus_eq_polar {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p in annulus 0 σ 1, g p = ∫⁻ q in annT, annW σ q * g (annPt σ q) := by
  set S : Set (ℝ × ℝ) := Icc σ 1 ×ˢ Ioo (-Real.pi) Real.pi with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Ioo
  have hST : S ⊆ polarCoord.target := fun q hq => ⟨lt_of_lt_of_le hσ0 hq.1.1, hq.2⟩
  -- polar coordinates
  have h1 : ∫⁻ p in annulus 0 σ 1, g p =
      ∫⁻ q in S, ENNReal.ofReal q.1 * g (polarCoord.symm q) := by
    rw [← lintegral_indicator (measurableSet_annulus 0 σ 1), ← lintegral_comp_polarCoord_symm]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet (fun q hq => (by
      by_cases h : q ∈ S
      · rw [indicator_of_mem h, indicator_of_mem
          ((polarCoord_symm_mem_annulus hσ0.le hq).2 h), smul_eq_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem
          (fun h' => h ((polarCoord_symm_mem_annulus hσ0.le hq).1 h')), smul_zero] :
      ENNReal.ofReal q.1 • (annulus 0 σ 1).indicator g (polarCoord.symm q) =
        S.indicator (fun q => ENNReal.ofReal q.1 * g (polarCoord.symm q)) q))]
    rw [lintegral_indicator hSm, Measure.restrict_restrict hSm, inter_eq_left.2 hST]
  -- the radial substitution
  rw [h1, hS, ← image_annAff hσ1, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    measurableSet_annT (fun q _ => (hasFDerivAt_annAff σ q).hasFDerivWithinAt)
    (injective_annAff hσ1).injOn]
  refine lintegral_congr fun q => ?_
  have hdet : (LinearMap.toContinuousLinearMap
      (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![1 - σ, 0; 0, (1 : ℝ)])).det = 1 - σ := by
    simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
    ring
  rw [hdet, abs_of_pos (by linarith), annW, ENNReal.ofReal_mul (by linarith), mul_assoc, annPt_eq]
  rfl

/-- The uniform measure on `annulus 0 σ 1` is the image of `(1 - σ) ρ dt dθ` on `annT`. -/
theorem restrict_annulus_eq_map {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    volume.restrict (annulus 0 σ 1) =
      ((volume.restrict annT).withDensity (annW σ)).map (annPt σ) := by
  have hΨ := (continuous_annPt σ).measurable
  ext B hB
  rw [Measure.map_apply hΨ hB, withDensity_apply _ (hΨ hB), ← lintegral_indicator (hΨ hB),
    ← lintegral_indicator_one hB, lintegral_annulus_eq_polar hσ0 hσ1]
  refine lintegral_congr fun q => ?_
  by_cases h : annPt σ q ∈ B
  · rw [indicator_of_mem h, indicator_of_mem (show q ∈ annPt σ ⁻¹' B from h), Pi.one_apply,
      mul_one]
  · rw [indicator_of_notMem h, indicator_of_notMem (show q ∉ annPt σ ⁻¹' B from h), mul_zero]

/-- `F(E(P₁, P₂))` for the parametrised points is measurable in the parameters. -/
lemma measurable_Ffun_annPt (σ : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      Ffun (segSet (annulus 0 σ 1) (annPt σ q.1) (annPt σ q.2))) := by
  have h := (measurable_Ffun_segSet (measurableSet_annulus 0 σ 1)).comp
    ((continuous_annPt σ).measurable.prodMap (continuous_annPt σ).measurable)
  exact h

/-- `c(annulus 0 σ 1)` in polar parameters. -/
theorem cK_annulus_eq_polar {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    cK (annulus 0 σ 1) = ∫⁻ q, annW σ q.1 * annW σ q.2 *
      Ffun (segSet (annulus 0 σ 1) (annPt σ q.1) (annPt σ q.2)) ∂pairLaw annT := by
  have hΨ := (continuous_annPt σ).measurable
  have hw := measurable_annW σ
  set ν := (volume.restrict annT).withDensity (annW σ) with hν
  have : SigmaFinite ν := SigmaFinite.withDensity_ofReal _
  have hpair : pairLaw (annulus 0 σ 1) = (ν.prod ν).map (Prod.map (annPt σ) (annPt σ)) := by
    rw [pairLaw, restrict_annulus_eq_map hσ0 hσ1, Measure.map_prod_map _ _ hΨ hΨ]
  have hprod : ν.prod ν =
      (pairLaw annT).withDensity ((annW σ ∘ Prod.snd) * (annW σ ∘ Prod.fst)) := by
    rw [hν, prod_withDensity_left hw, prod_withDensity_right hw, pairLaw,
      withDensity_mul _ (hw.comp measurable_snd) (hw.comp measurable_fst)]
    rfl
  rw [cK, hpair, lintegral_map (measurable_Ffun_segSet (measurableSet_annulus 0 σ 1))
    (hΨ.prodMap hΨ), hprod]
  simp only [Prod.map_fst, Prod.map_snd]
  rw [lintegral_withDensity_eq_lintegral_mul _
    ((hw.comp measurable_snd).mul (hw.comp measurable_fst)) (measurable_Ffun_annPt σ)]
  refine lintegral_congr fun q => ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  ring

/-- Polar representation: `cAnn σ = ∫ ρ₁ ρ₂ / (π² (1 + σ)²) · F(E(P₁, P₂))`, the integral
over `(t₁, θ₁), (t₂, θ₂) ∈ [0, 1] × (-π, π)`, `ρᵢ = σ + (1 - σ) tᵢ`, `Pᵢ = ρᵢ (cos θᵢ, sin θᵢ)`. -/
theorem cAnn_eq_polar {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    cAnn σ = ∫⁻ q, ENNReal.ofReal (annRho σ q.1.1 * annRho σ q.2.1 /
      (Real.pi ^ 2 * (1 + σ) ^ 2)) *
      Ffun (segSet (annulus 0 σ 1) (annPt σ q.1) (annPt σ q.2)) ∂pairLaw annT := by
  rw [cAnn_eq_smul hσ0 hσ1, cK_annulus_eq_polar hσ0 hσ1, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pairLaw_mem measurableSet_annT] with q hq
  have h1 : 0 < 1 - σ := by linarith
  have hρ₁ := (annRho_mem hσ1.le hq.1.1).1
  have hR := pi_mul_annR_sq hσ0.le hσ1
  have hR4 : annR σ ^ 4 * ((1 - σ) * annRho σ q.1.1 * ((1 - σ) * annRho σ q.2.1)) =
      annRho σ q.1.1 * annRho σ q.2.1 / (Real.pi ^ 2 * (1 + σ) ^ 2) := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hm : 1 - σ ≠ 0 := h1.ne'
    have hp : 1 + σ ≠ 0 := by linarith
    have h2 : annR σ ^ 2 = 1 / (Real.pi * ((1 - σ) * (1 + σ))) := by
      rw [eq_div_iff (by positivity)]
      linear_combination hR
    rw [show annR σ ^ 4 = (annR σ ^ 2) ^ 2 by ring, h2]
    field_simp
  rw [annW, annW, ← ENNReal.ofReal_mul (by nlinarith), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), hR4]

end KHoles
