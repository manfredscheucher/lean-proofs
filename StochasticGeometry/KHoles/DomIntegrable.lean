/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.NcDefs
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Non-convex regions, part (b): the dominating function is integrable

For a compact `C`, a disk `eucBall z r` (`r > 0`) and `K = C \ eucBall z r`, the dominating
function of the proof of part (b) of the theorem on non-convex regions of the follow-up paper on
holes in random point sets (in preparation),
`1 + |p₁ - p₂|^{-3/2} + (δ(p₁) δ(p₂))^{-3/4}` with `δ(p) = |p - z| - r`, has finite integral
with respect to `pairLaw K` (`lintegral_dom_lt_top`).

* The constant term: `pairLaw K` is a finite measure.
* `|v|^{-3/2} ≤ |v₁|^{-3/4} |v₂|^{-3/4}` (`ofReal_sqrt_rpow_le`); the right-hand side is integrated
  over a box containing `C` and factorises into one-dimensional integrals of `|t|^{-3/4}`
  (`setLIntegral_absPowQ_Icc_lt_top`, `setLIntegral_absPowQ_sub_le`).
* `(δ₁ δ₂)^{-3/4}` factorises (`ofReal_mul_rpow_le`), and `∫_K δ^{-3/4}` is finite by polar
  coordinates around `z` (`setLIntegral_distPow_lt_top`): `∫_r^R ρ (ρ - r)^{-3/4} dρ < ∞`.

The power `|t|^{-3/4}` is taken in `ℝ≥0∞` (`absPowQ`), where it is `⊤` at `t = 0`; this makes the
pointwise bounds hold everywhere, without a.e. arguments.
-/

open MeasureTheory Set
open scoped ENNReal Real

namespace KHoles

/-! ### The one-dimensional power `|t|^{-3/4}` -/

/-- `|t|^{-3/4}` in `ℝ≥0∞` (equal to `⊤` at `t = 0`). -/
noncomputable def absPowQ (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |t| ^ (-(3 / 4 : ℝ))

lemma measurable_absPowQ : Measurable absPowQ :=
  (ENNReal.measurable_ofReal.comp continuous_abs.measurable).pow_const _

lemma absPowQ_neg (t : ℝ) : absPowQ (-t) = absPowQ t := by
  simp [absPowQ]

lemma absPowQ_zero : absPowQ 0 = ⊤ := by
  rw [absPowQ, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num)]

lemma absPowQ_of_ne {t : ℝ} (ht : t ≠ 0) : absPowQ t = ENNReal.ofReal (|t| ^ (-(3 / 4 : ℝ))) :=
  ENNReal.ofReal_rpow_of_pos (abs_pos.mpr ht)

/-- A negative power of a real number (as an element of `ℝ≥0∞`) never vanishes. -/
lemma ofReal_rpow_neg_ne_zero (c : ℝ) : ENNReal.ofReal c ^ (-(3 / 4 : ℝ)) ≠ 0 := by
  rw [Ne, ENNReal.rpow_eq_zero_iff]
  rintro (⟨-, h⟩ | ⟨h, -⟩)
  · norm_num at h
  · exact ENNReal.ofReal_ne_top h

lemma absPowQ_ne_zero (t : ℝ) : absPowQ t ≠ 0 :=
  ofReal_rpow_neg_ne_zero _

/-- `∫_0^L t^{-3/4} dt < ∞`. -/
lemma setLIntegral_absPowQ_Ioc_lt_top (L : ℝ) : ∫⁻ t in Ioc 0 L, absPowQ t < ⊤ := by
  rcases le_or_gt L 0 with hL | hL
  · simp [Ioc_eq_empty (not_lt.mpr hL)]
  have hint : IntegrableOn (fun t : ℝ => t ^ (-(3 / 4 : ℝ))) (Ioc 0 L) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  calc ∫⁻ t in Ioc 0 L, absPowQ t = ∫⁻ t in Ioc 0 L, ENNReal.ofReal (t ^ (-(3 / 4 : ℝ))) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [absPowQ_of_ne ht.1.ne', abs_of_pos ht.1]
    _ < ⊤ := hint.setLIntegral_lt_top

/-- `∫_{-L}^L |t|^{-3/4} dt < ∞`. -/
lemma setLIntegral_absPowQ_Icc_lt_top (L : ℝ) : ∫⁻ t in Icc (-L) L, absPowQ t < ⊤ := by
  set f := (Ioc 0 L).indicator absPowQ with hf_def
  have hf : Measurable f := measurable_absPowQ.indicator measurableSet_Ioc
  have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
    simp [ae_iff, measure_singleton]
  have hae : ∀ᵐ t ∂(volume.restrict (Icc (-L) L)), absPowQ t ≤ f t + f (-t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h0] with t ht ht0
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · have hmem : -t ∈ Ioc 0 L := ⟨by linarith, by linarith [ht.1]⟩
      rw [hf_def, indicator_of_mem hmem, absPowQ_neg]
      exact le_add_self
    · rw [hf_def, indicator_of_mem (show t ∈ Ioc 0 L from ⟨hpos, ht.2⟩) absPowQ]
      exact le_self_add
  calc ∫⁻ t in Icc (-L) L, absPowQ t ≤ ∫⁻ t in Icc (-L) L, (f t + f (-t)) :=
        lintegral_mono_ae hae
    _ ≤ ∫⁻ t, (f t + f (-t)) := setLIntegral_le_lintegral _ _
    _ = (∫⁻ t, f t) + ∫⁻ t, f (-t) :=
        lintegral_add_left hf fun t => f (-t)
    _ = 2 * ∫⁻ t in Ioc 0 L, absPowQ t := by
        rw [lintegral_neg_eq_self f, ← two_mul, hf_def, lintegral_indicator measurableSet_Ioc]
    _ < ⊤ := ENNReal.mul_lt_top (by simp) (setLIntegral_absPowQ_Ioc_lt_top L)

/-- Translation: if `u - a ∈ [-L, L]` for `u ∈ s`, then `∫_s |u - a|^{-3/4} du` is at most
`∫_{-L}^L |t|^{-3/4} dt`. -/
lemma setLIntegral_absPowQ_sub_le {s : Set ℝ} (hs : MeasurableSet s) (a L : ℝ)
    (h : ∀ u ∈ s, u - a ∈ Icc (-L) L) :
    ∫⁻ u in s, absPowQ (u - a) ≤ ∫⁻ t in Icc (-L) L, absPowQ t := by
  calc ∫⁻ u in s, absPowQ (u - a) = ∫⁻ u in s, (Icc (-L) L).indicator absPowQ (u - a) :=
        setLIntegral_congr_fun hs fun u hu => (indicator_of_mem (h u hu) _).symm
    _ ≤ ∫⁻ u, (Icc (-L) L).indicator absPowQ (u - a) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ t in Icc (-L) L, absPowQ t := by
        rw [lintegral_sub_right_eq_self ((Icc (-L) L).indicator absPowQ) a,
          lintegral_indicator measurableSet_Icc]

/-! ### Pointwise bounds -/

/-- `|v|^{-3/2} ≤ |v₁|^{-3/4} |v₂|^{-3/4}` (in `ℝ≥0∞`; the right-hand side is `⊤` if a
coordinate vanishes). -/
lemma ofReal_sqrt_rpow_le (x y : ℝ) :
    ENNReal.ofReal (Real.sqrt (x ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ))) ≤ absPowQ x * absPowQ y := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [absPowQ_zero, ENNReal.top_mul (absPowQ_ne_zero y)]
    exact le_top
  rcases eq_or_ne y 0 with rfl | hy
  · rw [absPowQ_zero, ENNReal.mul_top (absPowQ_ne_zero x)]
    exact le_top
  rw [absPowQ_of_ne hx, absPowQ_of_ne hy, ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow (abs_nonneg x) (abs_nonneg y)]
  apply ENNReal.ofReal_le_ofReal
  have hxy : 0 < |x| * |y| := mul_pos (abs_pos.mpr hx) (abs_pos.mpr hy)
  have hle : |x| * |y| ≤ x ^ 2 + y ^ 2 := by
    nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x| - |y|)]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * (-(3 / 2)) = -(3 / 4) by norm_num]
  exact Real.rpow_le_rpow_of_nonpos hxy hle (by norm_num)

/-- `(ab)^{-3/4} ≤ a^{-3/4} b^{-3/4}` (in `ℝ≥0∞`; the right-hand side is `⊤` if `a ≤ 0` or
`b ≤ 0`). -/
lemma ofReal_mul_rpow_le (a b : ℝ) :
    ENNReal.ofReal ((a * b) ^ (-(3 / 4 : ℝ))) ≤
      ENNReal.ofReal a ^ (-(3 / 4 : ℝ)) * ENNReal.ofReal b ^ (-(3 / 4 : ℝ)) := by
  rcases le_or_gt a 0 with ha | ha
  · rw [ENNReal.ofReal_of_nonpos ha, ENNReal.zero_rpow_of_neg (by norm_num),
      ENNReal.top_mul (ofReal_rpow_neg_ne_zero b)]
    exact le_top
  rcases le_or_gt b 0 with hb | hb
  · rw [ENNReal.ofReal_of_nonpos hb, ENNReal.zero_rpow_of_neg (by norm_num),
      ENNReal.mul_top (ofReal_rpow_neg_ne_zero a)]
    exact le_top
  rw [ENNReal.ofReal_rpow_of_pos ha, ENNReal.ofReal_rpow_of_pos hb,
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow ha.le hb.le]

/-! ### The distance term via polar coordinates -/

/-- If every point of `K` has distance in `[r, R]` from `z`, then
`∫_K (|p - z| - r)^{-3/4} dp < ∞` (polar coordinates around `z`). -/
lemma setLIntegral_distPow_lt_top {K : Set (ℝ × ℝ)} (z : ℝ × ℝ) {r R : ℝ} (hr : 0 < r)
    (hR : 0 ≤ R) (hK : ∀ p ∈ K, r ^ 2 ≤ sqDist 1 p z ∧ sqDist 1 p z ≤ R ^ 2) :
    ∫⁻ p in K, ENNReal.ofReal (Real.sqrt (sqDist 1 p z) - r) ^ (-(3 / 4 : ℝ)) < ⊤ := by
  set h : ℝ → ℝ≥0∞ := (Icc r R).indicator fun ρ => absPowQ (ρ - r) with h_def
  have hh : Measurable h :=
    (measurable_absPowQ.comp (measurable_id.sub_const r)).indicator measurableSet_Icc
  set F : ℝ × ℝ → ℝ≥0∞ := fun q => h (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) with F_def
  have hF : Measurable F := hh.comp (by fun_prop)
  have hpolar : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • F (polarCoord.symm p) ≤ ENNReal.ofReal R * h p.1 := by
    rintro ⟨ρ, θ⟩ hp
    have hρ : 0 < ρ := by
      rw [polarCoord_target] at hp
      exact hp.1
    have hsq : Real.sqrt ((ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2) = ρ := by
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hρ.le]
    simp only [polarCoord_symm_apply, F_def, hsq, smul_eq_mul]
    by_cases hmem : ρ ∈ Icc r R
    · gcongr
      exact hmem.2
    · simp [h_def, indicator_of_notMem hmem]
  have hsub : polarCoord.target ⊆ univ ×ˢ Ioo (-π) π := by
    rw [polarCoord_target]
    exact prod_mono (subset_univ _) subset_rfl
  have hint : ∫⁻ ρ, h ρ < ⊤ := by
    rw [h_def, lintegral_indicator measurableSet_Icc]
    refine lt_of_le_of_lt (setLIntegral_absPowQ_sub_le measurableSet_Icc r R fun u hu => ?_)
      (setLIntegral_absPowQ_Icc_lt_top R)
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  calc ∫⁻ p in K, ENNReal.ofReal (Real.sqrt (sqDist 1 p z) - r) ^ (-(3 / 4 : ℝ))
        ≤ ∫⁻ p in K, F (p - z) := by
          refine setLIntegral_mono (hF.comp (measurable_id.sub_const z)) fun p hp => le_of_eq ?_
          have hd : sqDist 1 p z = (p - z).1 ^ 2 + (p - z).2 ^ 2 := by
            simp [sqDist]
          obtain ⟨h1, h2⟩ := hK p hp
          have hlo : r ≤ Real.sqrt (sqDist 1 p z) := Real.le_sqrt_of_sq_le h1
          have hhi : Real.sqrt (sqDist 1 p z) ≤ R :=
            (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq hR)
          show _ = h (Real.sqrt ((p - z).1 ^ 2 + (p - z).2 ^ 2))
          rw [← hd, h_def, indicator_of_mem (show Real.sqrt (sqDist 1 p z) ∈ Icc r R from ⟨hlo, hhi⟩),
            absPowQ, abs_of_nonneg (sub_nonneg.mpr hlo)]
    _ ≤ ∫⁻ p, F (p - z) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ q, F q := lintegral_sub_right_eq_self F z
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • F (polarCoord.symm p) :=
        (lintegral_comp_polarCoord_symm F).symm
    _ ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal R * h p.1 :=
        setLIntegral_mono (measurable_const.mul (hh.comp measurable_fst)) hpolar
    _ ≤ ∫⁻ p in univ ×ˢ Ioo (-π) π, ENNReal.ofReal R * h p.1 :=
        lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    _ = ENNReal.ofReal R * (∫⁻ ρ, h ρ) * volume (Ioo (-π) π) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
          lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal R * h p.1)
            (measurable_const.mul (hh.comp measurable_fst)).aemeasurable]
        simp only [lintegral_const, Measure.restrict_apply_univ]
        rw [lintegral_mul_const _ (hh.const_mul _), lintegral_const_mul _ hh]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint)
        measure_Ioo_lt_top

/-! ### The main estimate -/

lemma pairLaw_mono {K S : Set (ℝ × ℝ)} (h : K ⊆ S) : pairLaw K ≤ pairLaw S := by
  unfold pairLaw
  rw [Measure.prod_restrict, Measure.prod_restrict]
  exact Measure.restrict_mono (prod_mono h h) le_rfl

/-- A compact set lies in a box `[-M, M]²`. -/
lemma exists_box_of_isCompact {C : Set (ℝ × ℝ)} (hCc : IsCompact C) :
    ∃ M, 0 ≤ M ∧ ∀ p ∈ C, |p.1| ≤ M ∧ |p.2| ≤ M := by
  obtain ⟨M, hM⟩ := hCc.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max M 0, le_max_right _ _, fun p hp => ?_⟩
  have hp' : ‖p‖ ≤ M := mem_closedBall_zero_iff.mp (hM hp)
  have h1 : |p.1| ≤ ‖p‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le p
  have h2 : |p.2| ≤ ‖p‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le p
  exact ⟨(h1.trans hp').trans (le_max_left _ _), (h2.trans hp').trans (le_max_left _ _)⟩

/-- The dominating function `1 + |p₁ - p₂|^{-3/2} + (δ(p₁) δ(p₂))^{-3/4}`,
`δ(p) = |p - z| - r`, of the proof of part (b) is integrable on `(C \ eucBall z r)²`. -/
theorem lintegral_dom_lt_top {C : Set (ℝ × ℝ)} (hCc : IsCompact C) {z : ℝ × ℝ} {r : ℝ}
    (hr : 0 < r) :
    ∫⁻ p, ENNReal.ofReal (1 + eucDist p.1 p.2 ^ (-(3/2:ℝ)) +
        ((Real.sqrt (sqDist 1 p.1 z) - r) * (Real.sqrt (sqDist 1 p.2 z) - r)) ^ (-(3/4:ℝ)))
      ∂pairLaw (C \ eucBall z r) < ⊤ := by
  set K := C \ eucBall z r with K_def
  set G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ :=
    fun p => absPowQ (p.2.1 - p.1.1) * absPowQ (p.2.2 - p.1.2) with G_def
  set ψ : ℝ × ℝ → ℝ≥0∞ :=
    fun q => ENNReal.ofReal (Real.sqrt (sqDist 1 q z) - r) ^ (-(3 / 4 : ℝ)) with ψ_def
  have hG : Measurable G :=
    (measurable_absPowQ.comp (by fun_prop)).mul (measurable_absPowQ.comp (by fun_prop))
  have hψ : Measurable ψ := by
    refine (ENNReal.measurable_ofReal.comp ?_).pow_const _
    unfold sqDist
    fun_prop
  -- pointwise bound by `1 + G + ψ ⊗ ψ`
  have hpt : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      ENNReal.ofReal (1 + eucDist p.1 p.2 ^ (-(3/2:ℝ)) +
        ((Real.sqrt (sqDist 1 p.1 z) - r) * (Real.sqrt (sqDist 1 p.2 z) - r)) ^ (-(3/4:ℝ)))
        ≤ 1 + G p + ψ p.1 * ψ p.2 := by
    intro p
    refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans ?_)
      (ofReal_mul_rpow_le _ _))
    rw [ENNReal.ofReal_one]
    refine add_le_add le_rfl ?_
    have he : eucDist p.1 p.2 = Real.sqrt ((p.2.1 - p.1.1) ^ 2 + (p.2.2 - p.1.2) ^ 2) := by
      unfold eucDist sqDist
      congr 1
      ring
    rw [he]
    exact ofReal_sqrt_rpow_le _ _
  -- the box `S = [-M, M]²` containing `C`
  obtain ⟨M, hM0, hM⟩ := exists_box_of_isCompact hCc
  set S : Set (ℝ × ℝ) := Icc (-M) M ×ˢ Icc (-M) M with S_def
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hSfin : volume S < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hKS : K ⊆ S := fun p hp =>
    ⟨abs_le.mp (hM p hp.1).1, abs_le.mp (hM p hp.1).2⟩
  -- the constant term
  have h1 : pairLaw K univ < ⊤ := by
    rw [pairLaw, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
    have hK : volume K < ⊤ := (measure_mono sdiff_subset).trans_lt hCc.measure_lt_top
    exact ENNReal.mul_lt_top hK hK
  -- the term `|p₁ - p₂|^{-3/2}`
  set I := ∫⁻ t in Icc (-(2 * M)) (2 * M), absPowQ t with I_def
  have hI : I < ⊤ := setLIntegral_absPowQ_Icc_lt_top _
  have hinner : ∀ p₁ ∈ S, ∫⁻ p₂ in S, G (p₁, p₂) ≤ I * I := by
    intro p₁ hp₁
    have hsh : ∀ a ∈ Icc (-M) M, ∀ u ∈ Icc (-M) M, u - a ∈ Icc (-(2 * M)) (2 * M) :=
      fun a ha u hu => ⟨by linarith [ha.2, hu.1], by linarith [ha.1, hu.2]⟩
    calc ∫⁻ p₂ in S, G (p₁, p₂)
        = (∫⁻ u in Icc (-M) M, absPowQ (u - p₁.1)) * ∫⁻ u in Icc (-M) M, absPowQ (u - p₁.2) := by
          rw [S_def, Measure.volume_eq_prod,
            ← Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))]
          exact lintegral_prod_mul (μ := volume.restrict (Icc (-M) M))
            (ν := volume.restrict (Icc (-M) M)) (f := fun u => absPowQ (u - p₁.1))
            (g := fun u => absPowQ (u - p₁.2))
            (measurable_absPowQ.comp (measurable_id.sub_const p₁.1)).aemeasurable
            (measurable_absPowQ.comp (measurable_id.sub_const p₁.2)).aemeasurable
      _ ≤ I * I := by
          gcongr
          · exact setLIntegral_absPowQ_sub_le measurableSet_Icc _ _ (hsh _ hp₁.1)
          · exact setLIntegral_absPowQ_sub_le measurableSet_Icc _ _ (hsh _ hp₁.2)
  have h2 : ∫⁻ p, G p ∂pairLaw K < ⊤ := by
    calc ∫⁻ p, G p ∂pairLaw K ≤ ∫⁻ p, G p ∂pairLaw S := lintegral_mono' (pairLaw_mono hKS) le_rfl
      _ = ∫⁻ p₁ in S, ∫⁻ p₂ in S, G (p₁, p₂) := by
          rw [pairLaw]
          exact lintegral_prod _ hG.aemeasurable
      _ ≤ ∫⁻ _ in S, I * I := setLIntegral_mono' hS hinner
      _ = I * I * volume S := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hI hI) hSfin
  -- the term `(δ(p₁) δ(p₂))^{-3/4}`
  have hJ : ∫⁻ q in K, ψ q < ⊤ := by
    set T := M + |z.1| + |z.2|
    refine setLIntegral_distPow_lt_top z hr (by positivity : (0 : ℝ) ≤ 2 * T) fun p hp => ?_
    refine ⟨not_lt.mp hp.2, ?_⟩
    have ha : |p.1 - z.1| ≤ T := by
      linarith [abs_sub p.1 z.1, (hM p hp.1).1, abs_nonneg z.2]
    have hb : |p.2 - z.2| ≤ T := by
      linarith [abs_sub p.2 z.2, (hM p hp.1).2, abs_nonneg z.1]
    unfold sqDist
    nlinarith [sq_abs (p.1 - z.1), sq_abs (p.2 - z.2), abs_nonneg (p.1 - z.1),
      abs_nonneg (p.2 - z.2)]
  have h3 : ∫⁻ p, ψ p.1 * ψ p.2 ∂pairLaw K < ⊤ := by
    rw [pairLaw, lintegral_prod_mul hψ.aemeasurable hψ.aemeasurable]
    exact ENNReal.mul_lt_top hJ hJ
  calc _ ≤ ∫⁻ p, (1 + G p + ψ p.1 * ψ p.2) ∂pairLaw K := lintegral_mono hpt
    _ = pairLaw K univ + (∫⁻ p, G p ∂pairLaw K) + ∫⁻ p, ψ p.1 * ψ p.2 ∂pairLaw K := by
        rw [lintegral_add_left (f := fun p => 1 + G p) (measurable_const.add hG),
          lintegral_add_left (f := fun _ => (1 : ℝ≥0∞)) measurable_const, lintegral_const, one_mul]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨h1, h2⟩, h3⟩

end KHoles
