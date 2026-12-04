/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.AnnulusPolar
import KHoles.AeSegment

/-!
# The annulus constant: limits `σ → 0` and `σ → 1`

Part (c) of the theorem on non-convex regions of the follow-up paper on holes in random point
sets (in preparation), subsection "The annulus":
`cAnn σ → 2` as `σ → 0⁺` and `cAnn σ → 4 ln 2` as `σ → 1⁻`. Both by dominated convergence with
the bound `F ≤ 4` (`Ffun_segSet_annulus_le_four`, from `SegDiffBall`).

* `σ → 0` (`tendsto_cAnn_zero`): `c(annulus 0 σ 1)` is an integral over pairs of the closed unit
  disk (`cK_annulus_eq_indicator`). If `det(p₁, p₂) ≠ 0` (a.e., `ae_det_ne_zero`), then
  `|p₁ + s (p₂ - p₁)|² ≥ det² / 4` on the segment (`det_sq_le_four_mul`), so for small `σ` both
  points lie in the annulus and the segment misses the hole: `F = F([0,1]) = 2`. Together with
  `annR σ⁴ → 1/π²` and `pairLaw (disk) = π²` this gives `2`.
* `σ → 1` (`tendsto_cAnn_one`): polar representation `cAnn_eq_polar`. For fixed parameters
  `(tᵢ, θᵢ)` with `tᵢ > 0`, `θ₁ ≠ θ₂` (a.e.), the segment `P₁ P₂` crosses the hole and
  `E(P₁, P₂) = [0, u] ∪ [1 - u', 1]` with the explicit roots `u = (1 - σ) U(σ)`,
  `u' = (1 - σ) U'(σ)` of the quadratic `|P₁ + s (P₂ - P₁)|² = σ²`
  (`quad_neg_iff`, `segSet_annulus_eq_gap`); `U → t₁ / (1 - cos Θ)`, `U' → t₂ / (1 - cos Θ)`
  (`annU`, `annU'`), so `u, u' → 0⁺`, `u / u' → t₁ / t₂ > 0` and `F = Fgap u (1 - u') → 4 ln 2`
  (`tendsto_Fgap`). The weight `ρ₁ ρ₂ / (π² (1 + σ)²) → 1 / (4 π²)` and `annT` has area `2π`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KHoles

/-! ### Common facts -/

lemma pairLaw_univ_eq (K : Set (ℝ × ℝ)) : pairLaw K univ = volume K ^ 2 := by
  rw [pairLaw_def, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, sq]

/-- `F ≤ 4` for segments of the closed unit disk and the annulus `σ ≤ |p| ≤ 1`. -/
lemma Ffun_segSet_annulus_le_four {σ : ℝ} {p₁ p₂ : ℝ × ℝ} (h₁ : p₁ ∈ eucCBall 0 1)
    (h₂ : p₂ ∈ eucCBall 0 1) : Ffun (segSet (annulus 0 σ 1) p₁ p₂) ≤ 4 := by
  rw [annulus_eq_diff]
  exact Ffun_segSet_diff_ball_le_four (convex_eucCBall 0 1) h₁ h₂ 0 σ

/-! ### The limit `σ → 0` -/

lemma annulus_subset_eucCBall (σ : ℝ) : annulus 0 σ 1 ⊆ eucCBall 0 1 := by
  rw [annulus_eq_diff]
  exact sdiff_subset

/-- `c(annulus 0 σ 1)` as an integral over pairs of the closed unit disk. -/
lemma cK_annulus_eq_indicator (σ : ℝ) :
    cK (annulus 0 σ 1) = ∫⁻ p, (annulus 0 σ 1 ×ˢ annulus 0 σ 1).indicator
      (fun p => Ffun (segSet (annulus 0 σ 1) p.1 p.2)) p ∂pairLaw (eucCBall 0 1) := by
  have hA := measurableSet_annulus 0 σ 1
  have hsub : volume.restrict (annulus 0 σ 1) =
      (volume.restrict (eucCBall 0 1)).restrict (annulus 0 σ 1) := by
    rw [Measure.restrict_restrict hA, inter_eq_left.2 (annulus_subset_eucCBall σ)]
  rw [lintegral_indicator (hA.prod hA), pairLaw_def, ← Measure.prod_restrict, ← hsub, cK,
    pairLaw_def]

/-- Squared distance of a segment point from the origin, bounded below by the determinant. -/
lemma det_sq_le_four_mul {p₁ p₂ : ℝ × ℝ} (h₁ : p₁ ∈ eucCBall 0 1) (h₂ : p₂ ∈ eucCBall 0 1)
    (s : ℝ) : (p₁.1 * p₂.2 - p₁.2 * p₂.1) ^ 2 ≤ 4 * sqDist 1 (p₁ + s • (p₂ - p₁)) 0 := by
  simp only [eucCBall, mem_ofPred_eq, sqDist, Prod.fst_zero, Prod.snd_zero, sub_zero,
    one_mul, one_pow] at h₁ h₂
  simp only [sqDist, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, sub_zero, one_mul]
  set a₁ := p₁.1 + s * (p₂.1 - p₁.1)
  set a₂ := p₁.2 + s * (p₂.2 - p₁.2)
  have hdet : p₁.1 * p₂.2 - p₁.2 * p₂.1 = a₁ * (p₂.2 - p₁.2) - a₂ * (p₂.1 - p₁.1) := by
    simp only [a₁, a₂]; ring
  have hb : (p₂.1 - p₁.1) ^ 2 + (p₂.2 - p₁.2) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (p₁.1 + p₂.1), sq_nonneg (p₁.2 + p₂.2)]
  rw [hdet]
  nlinarith [sq_nonneg (a₁ * (p₂.1 - p₁.1) + a₂ * (p₂.2 - p₁.2)), sq_nonneg a₁, sq_nonneg a₂]

/-- If `4 σ² ≤ det(p₁, p₂)²`, the segment of the unit disk misses the hole: `E = [0, 1]`. -/
lemma segSet_annulus_eq_Icc {σ : ℝ} {p₁ p₂ : ℝ × ℝ} (h₁ : p₁ ∈ eucCBall 0 1)
    (h₂ : p₂ ∈ eucCBall 0 1) (h : 4 * σ ^ 2 ≤ (p₁.1 * p₂.2 - p₁.2 * p₂.1) ^ 2) :
    segSet (annulus 0 σ 1) p₁ p₂ = Icc 0 1 := by
  ext s
  rw [mem_segSet, annulus_eq_diff]
  refine ⟨fun hs => hs.1, fun hs => ⟨hs, (convex_eucCBall 0 1).add_smul_sub_mem h₁ h₂ hs, ?_⟩⟩
  simp only [mem_eucBall, not_lt]
  linarith [det_sq_le_four_mul h₁ h₂ s]

lemma mem_annulus_of_det {σ : ℝ} {p₁ p₂ : ℝ × ℝ} (h₁ : p₁ ∈ eucCBall 0 1)
    (h₂ : p₂ ∈ eucCBall 0 1) (h : 4 * σ ^ 2 ≤ (p₁.1 * p₂.2 - p₁.2 * p₂.1) ^ 2) :
    p₁ ∈ annulus 0 σ 1 ∧ p₂ ∈ annulus 0 σ 1 := by
  have hI : (0 : ℝ) ∈ segSet (annulus 0 σ 1) p₁ p₂ ∧ (1 : ℝ) ∈ segSet (annulus 0 σ 1) p₁ p₂ := by
    rw [segSet_annulus_eq_Icc h₁ h₂ h]
    exact ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
  refine ⟨?_, ?_⟩
  · simpa using hI.1.2
  · simpa using hI.2.2

/-- A.e. pair (for the pair law of any set) has `det(p₁, p₂) ≠ 0`. -/
lemma ae_det_ne_zero (K : Set (ℝ × ℝ)) :
    ∀ᵐ p ∂pairLaw K, p.1.1 * p.2.2 - p.1.2 * p.2.1 ≠ 0 := by
  have hm : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 * p.2.2 - p.1.2 * p.2.1 = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have h0 : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton, measure_singleton]
  have h : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(volume : Measure (ℝ × ℝ)).prod volume,
      p.1.1 * p.2.2 - p.1.2 * p.2.1 ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [Measure.measure_prod_null hm]
    filter_upwards [h0] with x hx
    refine measure_mono_null (fun y hy => ?_) (volume_quad_eq_zero (A := 0) (B := -x.2)
      (C := x.1) (D := 0) (Or.inr ?_))
    · simp only [mem_preimage, mem_ofPred_eq] at hy ⊢
      linarith
    · by_contra hc
      simp only [ne_eq, not_or, not_not, neg_eq_zero] at hc
      exact hx (Prod.ext hc.2 hc.1)
  exact (pairLaw_absolutelyContinuous K).ae_le h

lemma tendsto_annR_pow_zero :
    Tendsto (fun σ => ENNReal.ofReal (annR σ ^ 4)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (annR 0 ^ 4))) := by
  have hc : Continuous (fun σ : ℝ => Real.sqrt (Real.pi * (1 - σ ^ 2))) := by fun_prop
  have hne : Real.sqrt (Real.pi * (1 - 0 ^ 2)) ≠ 0 := by
    simp [Real.sqrt_eq_zero', Real.pi_pos]
  have hA : ContinuousAt annR 0 := continuousAt_const.div hc.continuousAt hne
  exact ((ENNReal.continuous_ofReal.tendsto _).comp ((hA.pow 4).tendsto)).mono_left
    nhdsWithin_le_nhds

/-- Part (c) of the theorem on non-convex regions, `σ → 0`: `cAnn σ → 2`. -/
theorem tendsto_cAnn_zero : Tendsto cAnn (𝓝[>] 0) (𝓝 2) := by
  set D := eucCBall (0 : ℝ × ℝ) 1
  have hD : volume D = ENNReal.ofReal Real.pi := by
    rw [volume_eucCBall]; simp
  -- dominated convergence for `c(annulus 0 σ 1)`
  have hK : Tendsto (fun σ => cK (annulus 0 σ 1)) (𝓝[>] 0)
      (𝓝 (∫⁻ _, 2 ∂pairLaw D)) := by
    simp_rw [cK_annulus_eq_indicator]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 4)
      (Eventually.of_forall fun σ => (measurable_Ffun_segSet (measurableSet_annulus 0 σ 1)).indicator
        ((measurableSet_annulus 0 σ 1).prod (measurableSet_annulus 0 σ 1)))
      (Eventually.of_forall fun σ => Eventually.of_forall fun p => ?_) ?_ ?_
    · by_cases hp : p ∈ annulus 0 σ 1 ×ˢ annulus 0 σ 1
      · rw [indicator_of_mem hp]
        exact Ffun_segSet_annulus_le_four (annulus_subset_eucCBall σ hp.1)
          (annulus_subset_eucCBall σ hp.2)
      · rw [indicator_of_notMem hp]
        exact zero_le
    · rw [lintegral_const, pairLaw_univ_eq, hD]
      exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    · filter_upwards [ae_pairLaw_mem (measurableSet_eucCBall 0 1), ae_det_ne_zero D]
        with p hpD hdet
      have hpos : 0 < (p.1.1 * p.2.2 - p.1.2 * p.2.1) ^ 2 := by positivity
      have hσ : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 4 * σ ^ 2 ≤ (p.1.1 * p.2.2 - p.1.2 * p.2.1) ^ 2 := by
        have ht : Tendsto (fun σ : ℝ => 4 * σ ^ 2) (𝓝[>] 0) (𝓝 0) := by
          have h : Tendsto (fun σ : ℝ => 4 * σ ^ 2) (𝓝 0) (𝓝 (4 * 0 ^ 2)) :=
            (continuous_const.mul (continuous_pow 2)).tendsto 0
          simpa using h.mono_left nhdsWithin_le_nhds
        exact (ht.eventually (gt_mem_nhds hpos)).mono fun σ h => h.le
      refine tendsto_const_nhds.congr' (hσ.mono fun σ h => ?_)
      dsimp only
      rw [indicator_of_mem (show p ∈ annulus 0 σ 1 ×ˢ annulus 0 σ 1 from
        mem_annulus_of_det hpD.1 hpD.2 h),
        segSet_annulus_eq_Icc hpD.1 hpD.2 h, Ffun_Icc]
  have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (annR σ ^ 4) * cK (annulus 0 σ 1) = cAnn σ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with σ hσ
    rw [cAnn_eq_smul hσ.1 hσ.2]
  have hlim := ENNReal.Tendsto.mul tendsto_annR_pow_zero
    (Or.inr (by rw [lintegral_const, pairLaw_univ_eq, hD]
                exact ENNReal.mul_ne_top (by norm_num)
                  (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))) hK
    (Or.inr ENNReal.ofReal_ne_top)
  have hval : ENNReal.ofReal (annR 0 ^ 4) * ∫⁻ _, (2 : ℝ≥0∞) ∂pairLaw D = 2 := by
    rw [lintegral_const, pairLaw_univ_eq, hD, ← ENNReal.ofReal_pow Real.pi_pos.le,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h := pi_mul_annR_sq (le_refl (0 : ℝ)) one_pos
    linear_combination (2 * (Real.pi * annR 0 ^ 2 + 1)) * h
  rw [← hval]
  exact hlim.congr' hev

/-! ### The limit `σ → 1`: the gap of a crossing segment -/

/-- A quadratic `L s² + 2 B s + E` with `L > 0` and positive discriminant `D = B² - L E` is
negative exactly between its roots, written as `E / (√D - B)` and `1 - (E + L + 2B) / (√D + L + B)`
(these forms show that the roots tend to `0` and `1` when `E` and `E + L + 2B` do). -/
lemma quad_neg_iff {L B E : ℝ} (hL : 0 < L) (hD : 0 < B ^ 2 - L * E)
    (h₁ : 0 < Real.sqrt (B ^ 2 - L * E) - B) (h₂ : 0 < Real.sqrt (B ^ 2 - L * E) + L + B)
    (s : ℝ) :
    L * s ^ 2 + 2 * B * s + E < 0 ↔
      E / (Real.sqrt (B ^ 2 - L * E) - B) < s ∧
        s < 1 - (E + L + 2 * B) / (Real.sqrt (B ^ 2 - L * E) + L + B) := by
  set r := Real.sqrt (B ^ 2 - L * E) with hr
  have hr2 : r ^ 2 = B ^ 2 - L * E := Real.sq_sqrt hD.le
  have e₁ : E / (r - B) = (-B - r) / L := by
    rw [div_eq_div_iff h₁.ne' hL.ne']
    nlinarith
  have e₂ : 1 - (E + L + 2 * B) / (r + L + B) = (-B + r) / L := by
    rw [one_sub_div h₂.ne', div_eq_div_iff h₂.ne' hL.ne']
    nlinarith
  have hf : L * s ^ 2 + 2 * B * s + E = L * (s - (-B - r) / L) * (s - (-B + r) / L) := by
    have h : L * (s - (-B - r) / L) * (s - (-B + r) / L) = ((L * s + B) ^ 2 - r ^ 2) / L := by
      field_simp
      ring
    rw [h, hr2]
    field_simp
    ring
  rw [e₁, e₂, hf]
  have hlt : (-B - r) / L < (-B + r) / L := by
    have hr0 : 0 < r := Real.sqrt_pos.2 hD
    exact div_lt_div_of_pos_right (by linarith) hL
  constructor
  · intro h
    constructor
    · by_contra hs
      have hs : s - (-B - r) / L ≤ 0 := by linarith [not_lt.1 hs]
      nlinarith [mul_nonneg (mul_nonneg hL.le (neg_nonneg.2 hs))
        (by linarith : (0 : ℝ) ≤ (-B + r) / L - s)]
    · by_contra hs
      have hs : 0 ≤ s - (-B + r) / L := by linarith [not_lt.1 hs]
      nlinarith [mul_nonneg (mul_nonneg hL.le (by linarith : (0 : ℝ) ≤ s - (-B - r) / L)) hs]
  · rintro ⟨h₁, h₂⟩
    exact mul_neg_of_pos_of_neg (mul_pos hL (by linarith)) (by linarith)

/-- `L` of the quadratic `|P₁ + s (P₂ - P₁)|² - σ² = L s² + 2 B s + E`, `Pᵢ = annPt σ (tᵢ, θᵢ)`,
`c = cos (θ₁ - θ₂)`. -/
noncomputable def annL (σ t₁ t₂ c : ℝ) : ℝ :=
  annRho σ t₁ ^ 2 + annRho σ t₂ ^ 2 - 2 * annRho σ t₁ * annRho σ t₂ * c

/-- `B` of the quadratic (see `annL`). -/
noncomputable def annB (σ t₁ t₂ c : ℝ) : ℝ :=
  annRho σ t₁ * annRho σ t₂ * c - annRho σ t₁ ^ 2

/-- The discriminant `B² - L E`, `E = ρ₁² - σ²`. -/
noncomputable def annD (σ t₁ t₂ c : ℝ) : ℝ :=
  annB σ t₁ t₂ c ^ 2 - annL σ t₁ t₂ c * (annRho σ t₁ ^ 2 - σ ^ 2)

/-- The left end of the gap is `u = (1 - σ) annU`. -/
noncomputable def annU (σ t₁ t₂ c : ℝ) : ℝ :=
  t₁ * (2 * σ + (1 - σ) * t₁) / (Real.sqrt (annD σ t₁ t₂ c) - annB σ t₁ t₂ c)

/-- The right end of the gap is `1 - u'`, `u' = (1 - σ) annU'`. -/
noncomputable def annU' (σ t₁ t₂ c : ℝ) : ℝ :=
  t₂ * (2 * σ + (1 - σ) * t₂) /
    (Real.sqrt (annD σ t₁ t₂ c) + annL σ t₁ t₂ c + annB σ t₁ t₂ c)

/-- `|P₁ + s (P₂ - P₁)|² - σ² = L s² + 2 B s + (ρ₁² - σ²)`. -/
lemma sqDist_annPt_seg (σ s : ℝ) (q₁ q₂ : ℝ × ℝ) :
    sqDist 1 (annPt σ q₁ + s • (annPt σ q₂ - annPt σ q₁)) 0 - σ ^ 2 =
      annL σ q₁.1 q₂.1 (Real.cos (q₁.2 - q₂.2)) * s ^ 2 +
        2 * annB σ q₁.1 q₂.1 (Real.cos (q₁.2 - q₂.2)) * s + (annRho σ q₁.1 ^ 2 - σ ^ 2) := by
  simp only [sqDist, annPt, annL, annB, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
    sub_zero, one_mul, Real.cos_sub]
  linear_combination ((1 - s) ^ 2 * annRho σ q₁.1 ^ 2) * Real.sin_sq_add_cos_sq q₁.2 +
    (s ^ 2 * annRho σ q₂.1 ^ 2) * Real.sin_sq_add_cos_sq q₂.2

/-- A crossing segment: if the quadratic has two roots in the right position, then
`E(P₁, P₂) = [0, u] ∪ [1 - u', 1]` with `0 < u < 1 - u' < 1`. -/
lemma segSet_annulus_eq_gap {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {q₁ q₂ : ℝ × ℝ}
    (hq₁ : q₁ ∈ annT) (hq₂ : q₂ ∈ annT) (ht₁ : 0 < q₁.1) (ht₂ : 0 < q₂.1)
    (hL : 0 < annL σ q₁.1 q₂.1 (Real.cos (q₁.2 - q₂.2)))
    (hD : 0 < annD σ q₁.1 q₂.1 (Real.cos (q₁.2 - q₂.2)))
    (h₁ : 0 < Real.sqrt (annD σ q₁.1 q₂.1 (Real.cos (q₁.2 - q₂.2))) -
      annB σ q₁.1 q₂.1 (Real.cos (q₁.2 - q₂.2)))
    (h₂ : 0 < Real.sqrt (annD σ q₁.1 q₂.1 (Real.cos (q₁.2 - q₂.2))) +
      annL σ q₁.1 q₂.1 (Real.cos (q₁.2 - q₂.2)) + annB σ q₁.1 q₂.1 (Real.cos (q₁.2 - q₂.2))) :
    0 < (1 - σ) * annU σ q₁.1 q₂.1 (Real.cos (q₁.2 - q₂.2)) ∧
      (1 - σ) * annU σ q₁.1 q₂.1 (Real.cos (q₁.2 - q₂.2)) <
        1 - (1 - σ) * annU' σ q₁.1 q₂.1 (Real.cos (q₁.2 - q₂.2)) ∧
      1 - (1 - σ) * annU' σ q₁.1 q₂.1 (Real.cos (q₁.2 - q₂.2)) < 1 ∧
      segSet (annulus 0 σ 1) (annPt σ q₁) (annPt σ q₂) =
        Icc 0 ((1 - σ) * annU σ q₁.1 q₂.1 (Real.cos (q₁.2 - q₂.2))) ∪
          Icc (1 - (1 - σ) * annU' σ q₁.1 q₂.1 (Real.cos (q₁.2 - q₂.2))) 1 := by
  set c := Real.cos (q₁.2 - q₂.2)
  set L := annL σ q₁.1 q₂.1 c
  set B := annB σ q₁.1 q₂.1 c
  set E := annRho σ q₁.1 ^ 2 - σ ^ 2 with hEdef
  have hDE : annD σ q₁.1 q₂.1 c = B ^ 2 - L * E := rfl
  rw [hDE] at hD h₁ h₂
  have hq := quad_neg_iff hL hD h₁ h₂
  have hσ' : 0 < 1 - σ := by linarith
  have hE₁ : E = (1 - σ) * (q₁.1 * (2 * σ + (1 - σ) * q₁.1)) := by
    simp only [E, annRho]; ring
  have hE₂ : E + L + 2 * B = (1 - σ) * (q₂.1 * (2 * σ + (1 - σ) * q₂.1)) := by
    simp only [E, L, B, annL, annB, annRho]; ring
  have hu : E / (Real.sqrt (B ^ 2 - L * E) - B) = (1 - σ) * annU σ q₁.1 q₂.1 c := by
    rw [annU, hDE, ← mul_div_assoc, ← hE₁]
  have hu' : (E + L + 2 * B) / (Real.sqrt (B ^ 2 - L * E) + L + B) =
      (1 - σ) * annU' σ q₁.1 q₂.1 c := by
    rw [annU', hDE, ← mul_div_assoc, ← hE₂]
  rw [hu, hu'] at hq
  have hU : 0 < annU σ q₁.1 q₂.1 c := by
    rw [annU, hDE]; exact div_pos (by positivity) h₁
  have hU' : 0 < annU' σ q₁.1 q₂.1 c := by
    rw [annU', hDE]; exact div_pos (by positivity) h₂
  -- the vertex `-B / L` lies in the gap, so the gap is nonempty
  have hv : L * (-B / L) ^ 2 + 2 * B * (-B / L) + E < 0 := by
    have h : L * (-B / L) ^ 2 + 2 * B * (-B / L) + E = -(B ^ 2 - L * E) / L := by
      field_simp
      ring
    rw [h]
    exact div_neg_of_neg_of_pos (by linarith) hL
  have hgap := (hq (-B / L)).1 hv
  refine ⟨mul_pos hσ' hU, hgap.1.trans hgap.2, by nlinarith, ?_⟩
  have hseg := segSet_diff_ball (convex_eucCBall 0 1)
    (annPt_mem_eucCBall hσ0.le hσ1.le hq₁) (annPt_mem_eucCBall hσ0.le hσ1.le hq₂) 0 σ
  rw [annulus_eq_diff, hseg]
  have hJ : {s : ℝ | annPt σ q₁ + s • (annPt σ q₂ - annPt σ q₁) ∈ eucBall 0 σ} =
      Ioo ((1 - σ) * annU σ q₁.1 q₂.1 c) (1 - (1 - σ) * annU' σ q₁.1 q₂.1 c) := by
    ext s
    rw [mem_ofPred_eq, mem_eucBall, mem_Ioo, ← hq s, ← sub_neg, sqDist_annPt_seg]
  rw [hJ]
  have hu0 := mul_pos hσ' hU
  have hu'0 := mul_pos hσ' hU'
  have hlt := hgap.1.trans hgap.2
  ext s
  simp only [Set.mem_sdiff, mem_Icc, mem_Ioo, mem_union, not_and_or, not_lt]
  constructor
  · rintro ⟨⟨h0, h1⟩, h | h⟩
    · exact Or.inl ⟨h0, h⟩
    · exact Or.inr ⟨h, h1⟩
  · rintro (⟨h0, h⟩ | ⟨h, h1⟩)
    · exact ⟨⟨h0, by linarith⟩, Or.inl h⟩
    · exact ⟨⟨by linarith, h1⟩, Or.inr h⟩

/-! ### The limit `σ → 1`: pointwise convergence -/

lemma annRho_one (t : ℝ) : annRho 1 t = 1 := by
  simp [annRho]

lemma continuous_annRho (t : ℝ) : Continuous (fun σ => annRho σ t) := by
  unfold annRho; fun_prop

lemma continuous_annL (t₁ t₂ c : ℝ) : Continuous (fun σ => annL σ t₁ t₂ c) := by
  unfold annL annRho; fun_prop

lemma continuous_annB (t₁ t₂ c : ℝ) : Continuous (fun σ => annB σ t₁ t₂ c) := by
  unfold annB annRho; fun_prop

lemma continuous_annD (t₁ t₂ c : ℝ) : Continuous (fun σ => annD σ t₁ t₂ c) := by
  unfold annD annL annB annRho; fun_prop

lemma annL_one (t₁ t₂ c : ℝ) : annL 1 t₁ t₂ c = 2 * (1 - c) := by
  simp only [annL, annRho_one]; ring

lemma annB_one (t₁ t₂ c : ℝ) : annB 1 t₁ t₂ c = -(1 - c) := by
  simp only [annB, annRho_one]; ring

lemma sqrt_annD_one {t₁ t₂ c : ℝ} (hc : c < 1) : Real.sqrt (annD 1 t₁ t₂ c) = 1 - c := by
  rw [show annD 1 t₁ t₂ c = (1 - c) ^ 2 by simp only [annD, annL, annB, annRho_one]; ring,
    Real.sqrt_sq (by linarith)]

/-- `annU → t₁ / (1 - c)` as `σ → 1`. -/
lemma tendsto_annU {t₁ t₂ c : ℝ} (hc : c < 1) :
    Tendsto (fun σ => annU σ t₁ t₂ c) (𝓝 1) (𝓝 (t₁ / (1 - c))) := by
  have hnum : Tendsto (fun σ : ℝ => t₁ * (2 * σ + (1 - σ) * t₁)) (𝓝 1)
      (𝓝 (t₁ * (2 * 1 + (1 - 1) * t₁))) := (by fun_prop : Continuous _).tendsto 1
  have hden : Tendsto (fun σ => Real.sqrt (annD σ t₁ t₂ c) - annB σ t₁ t₂ c) (𝓝 1)
      (𝓝 (Real.sqrt (annD 1 t₁ t₂ c) - annB 1 t₁ t₂ c)) :=
    ((Real.continuous_sqrt.comp (continuous_annD t₁ t₂ c)).sub
      (continuous_annB t₁ t₂ c)).tendsto 1
  rw [sqrt_annD_one hc, annB_one] at hden
  have h := hnum.div hden (by linarith)
  have hv : t₁ * (2 * 1 + (1 - 1) * t₁) / (1 - c - -(1 - c)) = t₁ / (1 - c) := by
    have : (1 - c) ≠ 0 := by linarith
    field_simp
    ring
  rw [hv] at h
  exact h

/-- `annU' → t₂ / (1 - c)` as `σ → 1`. -/
lemma tendsto_annU' {t₁ t₂ c : ℝ} (hc : c < 1) :
    Tendsto (fun σ => annU' σ t₁ t₂ c) (𝓝 1) (𝓝 (t₂ / (1 - c))) := by
  have hnum : Tendsto (fun σ : ℝ => t₂ * (2 * σ + (1 - σ) * t₂)) (𝓝 1)
      (𝓝 (t₂ * (2 * 1 + (1 - 1) * t₂))) := (by fun_prop : Continuous _).tendsto 1
  have hden : Tendsto (fun σ => Real.sqrt (annD σ t₁ t₂ c) + annL σ t₁ t₂ c + annB σ t₁ t₂ c)
      (𝓝 1) (𝓝 (Real.sqrt (annD 1 t₁ t₂ c) + annL 1 t₁ t₂ c + annB 1 t₁ t₂ c)) :=
    (((Real.continuous_sqrt.comp (continuous_annD t₁ t₂ c)).add
      (continuous_annL t₁ t₂ c)).add (continuous_annB t₁ t₂ c)).tendsto 1
  rw [sqrt_annD_one hc, annL_one, annB_one] at hden
  have h := hnum.div hden (by linarith)
  have hv : t₂ * (2 * 1 + (1 - 1) * t₂) / (1 - c + 2 * (1 - c) + -(1 - c)) = t₂ / (1 - c) := by
    have : (1 - c) ≠ 0 := by linarith
    field_simp
    ring
  rw [hv] at h
  exact h

/-- Distinct angles in `(-π, π)` give `cos (θ₁ - θ₂) < 1`. -/
lemma cos_sub_lt_one {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Ioo (-Real.pi) Real.pi)
    (h₂ : θ₂ ∈ Ioo (-Real.pi) Real.pi) (hne : θ₁ ≠ θ₂) : Real.cos (θ₁ - θ₂) < 1 := by
  rw [Real.cos_sub]
  by_contra hc
  have hc := not_lt.1 hc
  have hcos : (Real.cos θ₁ - Real.cos θ₂) ^ 2 = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂,
      sq_nonneg (Real.cos θ₁ - Real.cos θ₂), sq_nonneg (Real.sin θ₁ - Real.sin θ₂)]
  have hsin : (Real.sin θ₁ - Real.sin θ₂) ^ 2 = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂,
      sq_nonneg (Real.cos θ₁ - Real.cos θ₂), sq_nonneg (Real.sin θ₁ - Real.sin θ₂)]
  have hcos' := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hcos)
  have hsin' := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsin)
  have hm₁ : ((1 : ℝ), θ₁) ∈ polarCoord.symm.source := by
    rw [OpenPartialHomeomorph.symm_source]; exact ⟨mem_Ioi.2 one_pos, h₁⟩
  have hm₂ : ((1 : ℝ), θ₂) ∈ polarCoord.symm.source := by
    rw [OpenPartialHomeomorph.symm_source]; exact ⟨mem_Ioi.2 one_pos, h₂⟩
  have h := polarCoord.symm.injOn hm₁ hm₂ (by simp [polarCoord_symm_apply, hcos', hsin'])
  exact hne (Prod.ext_iff.1 h).2

/-- Pointwise limit for `σ → 1`: `F(E(P₁, P₂)) → 4 ln 2` if `t₁, t₂ > 0` and `θ₁ ≠ θ₂`. -/
theorem tendsto_Ffun_annPt_one {q₁ q₂ : ℝ × ℝ} (hq₁ : q₁ ∈ annT) (hq₂ : q₂ ∈ annT)
    (ht₁ : q₁.1 ≠ 0) (ht₂ : q₂.1 ≠ 0) (hθ : q₁.2 ≠ q₂.2) :
    Tendsto (fun σ => Ffun (segSet (annulus 0 σ 1) (annPt σ q₁) (annPt σ q₂))) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (4 * Real.log 2))) := by
  set c := Real.cos (q₁.2 - q₂.2) with hcdef
  have hc : c < 1 := cos_sub_lt_one hq₁.2 hq₂.2 hθ
  have hc' : 0 < 1 - c := by linarith
  have ht₁' : 0 < q₁.1 := lt_of_le_of_ne hq₁.1.1 (Ne.symm ht₁)
  have ht₂' : 0 < q₂.1 := lt_of_le_of_ne hq₂.1.1 (Ne.symm ht₂)
  have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝 1 := nhdsWithin_le_nhds
  -- eventual positivity of the coefficients
  have hL : ∀ᶠ σ in 𝓝 (1 : ℝ), 0 < annL σ q₁.1 q₂.1 c := by
    have h := (continuous_annL q₁.1 q₂.1 c).tendsto 1
    rw [annL_one] at h
    exact h.eventually (lt_mem_nhds (by positivity))
  have hD : ∀ᶠ σ in 𝓝 (1 : ℝ), 0 < annD σ q₁.1 q₂.1 c := by
    have h := (continuous_annD q₁.1 q₂.1 c).tendsto 1
    have h1 : annD 1 q₁.1 q₂.1 c = (1 - c) ^ 2 := by
      simp only [annD, annL, annB, annRho_one]; ring
    rw [h1] at h
    exact h.eventually (lt_mem_nhds (by positivity))
  have h₁ : ∀ᶠ σ in 𝓝 (1 : ℝ),
      0 < Real.sqrt (annD σ q₁.1 q₂.1 c) - annB σ q₁.1 q₂.1 c := by
    have h : Tendsto (fun σ => Real.sqrt (annD σ q₁.1 q₂.1 c) - annB σ q₁.1 q₂.1 c) (𝓝 1)
        (𝓝 (Real.sqrt (annD 1 q₁.1 q₂.1 c) - annB 1 q₁.1 q₂.1 c)) :=
      ((Real.continuous_sqrt.comp (continuous_annD q₁.1 q₂.1 c)).sub
        (continuous_annB q₁.1 q₂.1 c)).tendsto 1
    rw [sqrt_annD_one hc, annB_one] at h
    exact h.eventually (lt_mem_nhds (by linarith))
  have h₂ : ∀ᶠ σ in 𝓝 (1 : ℝ), 0 < Real.sqrt (annD σ q₁.1 q₂.1 c) + annL σ q₁.1 q₂.1 c +
      annB σ q₁.1 q₂.1 c := by
    have h : Tendsto (fun σ => Real.sqrt (annD σ q₁.1 q₂.1 c) + annL σ q₁.1 q₂.1 c +
        annB σ q₁.1 q₂.1 c) (𝓝 1) (𝓝 (Real.sqrt (annD 1 q₁.1 q₂.1 c) + annL 1 q₁.1 q₂.1 c +
        annB 1 q₁.1 q₂.1 c)) :=
      (((Real.continuous_sqrt.comp (continuous_annD q₁.1 q₂.1 c)).add
        (continuous_annL q₁.1 q₂.1 c)).add (continuous_annB q₁.1 q₂.1 c)).tendsto 1
    rw [sqrt_annD_one hc, annL_one, annB_one] at h
    exact h.eventually (lt_mem_nhds (by linarith))
  have hev : ∀ᶠ σ in 𝓝[<] (1 : ℝ), 0 < σ ∧ σ < 1 ∧ 0 < annL σ q₁.1 q₂.1 c ∧
      0 < annD σ q₁.1 q₂.1 c ∧ 0 < Real.sqrt (annD σ q₁.1 q₂.1 c) - annB σ q₁.1 q₂.1 c ∧
      0 < Real.sqrt (annD σ q₁.1 q₂.1 c) + annL σ q₁.1 q₂.1 c + annB σ q₁.1 q₂.1 c := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1), hL.filter_mono hle,
      hD.filter_mono hle, h₁.filter_mono hle, h₂.filter_mono hle] with σ hσ hL hD h₁ h₂
    exact ⟨hσ.1, hσ.2, hL, hD, h₁, h₂⟩
  -- the ends of the gap
  have h1σ : Tendsto (fun σ : ℝ => 1 - σ) (𝓝[<] 1) (𝓝 0) := by
    have h : Tendsto (fun σ : ℝ => 1 - σ) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_const.sub continuous_id).tendsto 1
    rw [sub_self] at h
    exact h.mono_left hle
  have hU := (tendsto_annU (t₁ := q₁.1) (t₂ := q₂.1) hc).mono_left hle
  have hU' := (tendsto_annU' (t₁ := q₁.1) (t₂ := q₂.1) hc).mono_left hle
  have hgap : ∀ᶠ σ in 𝓝[<] (1 : ℝ),
      0 < (1 - σ) * annU σ q₁.1 q₂.1 c ∧
      (1 - σ) * annU σ q₁.1 q₂.1 c < 1 - (1 - σ) * annU' σ q₁.1 q₂.1 c ∧
      1 - (1 - σ) * annU' σ q₁.1 q₂.1 c < 1 ∧
      segSet (annulus 0 σ 1) (annPt σ q₁) (annPt σ q₂) =
        Icc 0 ((1 - σ) * annU σ q₁.1 q₂.1 c) ∪ Icc (1 - (1 - σ) * annU' σ q₁.1 q₂.1 c) 1 :=
    hev.mono fun σ h => segSet_annulus_eq_gap h.1 h.2.1 hq₁ hq₂ ht₁' ht₂' h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2
  have hu : Tendsto (fun σ => (1 - σ) * annU σ q₁.1 q₂.1 c) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hgap.mono fun σ h => h.1⟩
    simpa using h1σ.mul hU
  have hu' : Tendsto (fun σ => (1 - σ) * annU' σ q₁.1 q₂.1 c) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hgap.mono fun σ h => mem_Ioi.2 (by linarith [h.2.2.1])⟩
    simpa using h1σ.mul hU'
  have hr : Tendsto (fun σ => (1 - σ) * annU σ q₁.1 q₂.1 c / ((1 - σ) * annU' σ q₁.1 q₂.1 c))
      (𝓝[<] 1) (𝓝 ((q₁.1 / (1 - c)) / (q₂.1 / (1 - c)))) := by
    refine (hU.div hU' (by positivity)).congr' (hev.mono fun σ h => ?_)
    simp only [Pi.div_apply]
    rw [mul_div_mul_left _ _ (by linarith [h.2.1] : (1 - σ) ≠ 0)]
  have hF := ENNReal.tendsto_ofReal (tendsto_Fgap hu hu' (by positivity) hr)
  refine hF.congr' (hgap.mono fun σ h => ?_)
  dsimp only
  rw [h.2.2.2, Ffun_gap h.1 h.2.1 h.2.2.1]

/-! ### The limit `σ → 1` -/

/-- A.e. parameter pair has `t₁, t₂ ≠ 0` and `θ₁ ≠ θ₂`. -/
lemma ae_annT_generic :
    ∀ᵐ q ∂pairLaw annT, (q.1.1 ≠ 0 ∧ q.2.1 ≠ 0) ∧ q.1.2 ≠ q.2.2 := by
  have ht : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x.1 ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [show {x : ℝ × ℝ | x.1 = 0} = {0} ×ˢ univ by ext; simp, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hm : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 = p.2.2} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hθ : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(volume : Measure (ℝ × ℝ)).prod volume,
      p.1.2 ≠ p.2.2 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [Measure.measure_prod_null hm]
    refine Eventually.of_forall fun x => ?_
    simp only [Pi.zero_apply]
    rw [show Prod.mk x ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 = p.2.2} = univ ×ˢ {x.2} by
      ext y; simp [eq_comm], Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton,
      mul_zero]
  filter_upwards [ae_pairLaw_of_ae ht, (pairLaw_absolutelyContinuous annT).ae_le hθ] with q h1 h2
  exact ⟨h1, h2⟩

/-- Part (c) of the theorem on non-convex regions, `σ → 1`: `cAnn σ → 4 ln 2`. -/
theorem tendsto_cAnn_one :
    Tendsto cAnn (𝓝[<] 1) (𝓝 (ENNReal.ofReal (4 * Real.log 2))) := by
  have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝 1 := nhdsWithin_le_nhds
  have hpi := Real.pi_pos
  have hpi2 : 0 < Real.pi ^ 2 := pow_pos hpi 2
  set w : ℝ := 1 * 1 / (Real.pi ^ 2 * (1 + 1) ^ 2) with hw
  have hlim : Tendsto (fun σ => ∫⁻ q, ENNReal.ofReal (annRho σ q.1.1 * annRho σ q.2.1 /
      (Real.pi ^ 2 * (1 + σ) ^ 2)) *
      Ffun (segSet (annulus 0 σ 1) (annPt σ q.1) (annPt σ q.2)) ∂pairLaw annT) (𝓝[<] 1)
      (𝓝 (∫⁻ _, ENNReal.ofReal w * ENNReal.ofReal (4 * Real.log 2) ∂pairLaw annT)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun _ => ENNReal.ofReal (1 / Real.pi ^ 2) * 4)
      (Eventually.of_forall fun σ => (ENNReal.measurable_ofReal.comp
        (by unfold annRho; fun_prop)).mul (measurable_Ffun_annPt σ)) ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with σ hσ
      filter_upwards [ae_pairLaw_mem measurableSet_annT] with q hq
      have h₁ := annRho_mem hσ.2.le hq.1.1
      have h₂ := annRho_mem hσ.2.le hq.2.1
      have hρ : annRho σ q.1.1 * annRho σ q.2.1 ≤ 1 :=
        mul_le_one₀ h₁.2 (by linarith [hσ.1, h₂.1]) h₂.2
      have hw : annRho σ q.1.1 * annRho σ q.2.1 / (Real.pi ^ 2 * (1 + σ) ^ 2) ≤
          1 / Real.pi ^ 2 := by
        rw [div_le_div_iff₀ (mul_pos hpi2 (pow_pos (by linarith [hσ.1]) 2)) hpi2]
        nlinarith [sq_nonneg σ, hσ.1, pow_pos hpi 2, mul_pos (pow_pos hpi 2) hσ.1]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hw) (Ffun_segSet_annulus_le_four
        (annPt_mem_eucCBall hσ.1.le hσ.2.le hq.1) (annPt_mem_eucCBall hσ.1.le hσ.2.le hq.2))
    · rw [lintegral_const, pairLaw_univ_eq, volume_annT]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    · filter_upwards [ae_pairLaw_mem measurableSet_annT, ae_annT_generic] with q hq hg
      have hρ : ∀ t, Tendsto (fun σ => annRho σ t) (𝓝 1) (𝓝 1) := fun t => by
        have h := (continuous_annRho t).tendsto 1
        rwa [annRho_one] at h
      have hden : Tendsto (fun σ : ℝ => Real.pi ^ 2 * (1 + σ) ^ 2) (𝓝 1)
          (𝓝 (Real.pi ^ 2 * (1 + 1) ^ 2)) := (by fun_prop : Continuous _).tendsto 1
      have hwl := (((hρ q.1.1).mul (hρ q.2.1)).div hden (mul_pos hpi2 (by norm_num)).ne').mono_left hle
      exact ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hwl) (Or.inr ENNReal.ofReal_ne_top)
        (tendsto_Ffun_annPt_one hq.1 hq.2 hg.1.1 hg.1.2 hg.2) (Or.inr ENNReal.ofReal_ne_top)
  have hval : ∫⁻ _, ENNReal.ofReal w * ENNReal.ofReal (4 * Real.log 2) ∂pairLaw annT =
      ENNReal.ofReal (4 * Real.log 2) := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hw0 : 0 ≤ w := div_nonneg (by norm_num) (mul_pos hpi2 (by norm_num)).le
    rw [lintegral_const, pairLaw_univ_eq, volume_annT, ← ENNReal.ofReal_mul hw0,
      ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (mul_nonneg hw0 (by linarith))]
    congr 1
    rw [hw]
    field_simp
    ring
  have hev : ∀ᶠ σ in 𝓝[<] (1 : ℝ), ∫⁻ q, ENNReal.ofReal (annRho σ q.1.1 * annRho σ q.2.1 /
      (Real.pi ^ 2 * (1 + σ) ^ 2)) *
      Ffun (segSet (annulus 0 σ 1) (annPt σ q.1) (annPt σ q.2)) ∂pairLaw annT = cAnn σ := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with σ hσ
    rw [cAnn_eq_polar hσ.1 hσ.2]
  rw [← hval]
  exact hlim.congr' hev

end KHoles
