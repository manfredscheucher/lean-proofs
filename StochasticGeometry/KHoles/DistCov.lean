/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ErrDefs
import KHoles.PiLinear
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lemma "distance": the covariogram lower bound (`P = πΔ`)

For a convex measurable `K ⊆ ℝ²` of area `1` and Euclidean diameter `≤ Δ`,
`Pr[|p₁ - p₂| ≤ s] ≥ π s² - (2/3) (πΔ) s³` (`pairLaw_ge_cov`).

Proof:
* `volume_shift_diff_le` (covariogram bound): `vol{p ∈ K : p + v ∉ K} ≤ |v| Δ`. Rotate `v` to
  `(|v|, 0)` by `pairLin 0 (v / |v|) 1` (determinant `1`, preserves `sqDist 1`); then by Fubini
  over horizontal lines, each slice `{x ∈ I : x + |v| ∉ I}` of a convex `I ⊆ ℝ` has diameter
  `≤ |v|`, and the lines meeting `K` have heights in a set of diameter `≤ Δ`
  (`Real.volume_le_diam`).
* Substituting `v = p₂ - p₁` (`measurePreserving_prod_sub`),
  `Pr[|p₁ - p₂| ≤ s] = ∫_{|v| ≤ s} vol(K ∩ (K - v)) dv ≥ vol(disk_s) - Δ ∫_{|v| ≤ s} |v| dv`,
  and the disk integrals (`π s²`, `2π s³/3`) are computed in `ℂ`
  (`Complex.volume_closedBall`, `integral_fun_norm_addHaar`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-- A set of reals in which no two points are more than `r` apart has measure `≤ r`. -/
private lemma dcov_volume_le_of_dist {S : Set ℝ} {r : ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ r) : volume S ≤ ENNReal.ofReal r :=
  (Real.volume_le_diam S).trans <| Metric.ediam_le fun x hx y hy => by
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- 1D: the points of a convex `I ⊆ ℝ` whose shift by `r ≥ 0` leaves `I` span length `≤ r`. -/
private lemma dcov_slice_le {I : Set ℝ} (hI : Convex ℝ I) {r : ℝ} (hr : 0 ≤ r) :
    volume {x | x ∈ I ∧ x + r ∉ I} ≤ ENNReal.ofReal r := by
  refine dcov_volume_le_of_dist ?_
  have key : ∀ x ∈ {x | x ∈ I ∧ x + r ∉ I}, ∀ y ∈ {x | x ∈ I ∧ x + r ∉ I}, x ≤ y → y - x ≤ r := by
    rintro x ⟨hx, hxr⟩ y ⟨hy, -⟩ hxy
    by_contra! hlt
    exact hxr (hI.ordConnected.out hx hy ⟨by linarith, by linarith⟩)
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact key x hx y hy hxy
  · rw [abs_of_nonneg (by linarith)]; exact key y hy x hx hxy

/-- Horizontal case of the covariogram bound: `vol{w ∈ K : w + (r, 0) ∉ K} ≤ r Δ`. -/
private lemma dcov_horiz_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : DiamLE K Δ) {r : ℝ} (hr : 0 ≤ r) :
    volume {w | w ∈ K ∧ w + (r, 0) ∉ K} ≤ ENNReal.ofReal (r * Δ) := by
  have hS : MeasurableSet {w | w ∈ K ∧ w + (r, 0) ∉ K} :=
    hKm.inter (hKm.preimage (measurable_add_const _)).compl
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS]
  set P : Set ℝ := Prod.snd '' K
  have hslice : ∀ y, volume ((fun x => (x, y)) ⁻¹' {w | w ∈ K ∧ w + (r, 0) ∉ K}) ≤
      P.indicator (fun _ => ENNReal.ofReal r) y := by
    intro y
    by_cases hy : y ∈ P
    · rw [indicator_of_mem hy]
      have hI : Convex ℝ {x : ℝ | (x, y) ∈ K} := by
        intro x hx x' hx' a b ha hb hab
        have h := hK hx hx' ha hb hab
        have e : a • ((x, y) : ℝ × ℝ) + b • (x', y) = (a • x + b • x', y) :=
          Prod.ext rfl (show a * y + b * y = y by linear_combination y * hab)
        rwa [e] at h
      convert dcov_slice_le hI hr using 2
      ext x
      simp
    · rw [indicator_of_notMem hy]
      refine le_of_eq (measure_eq_zero_iff_ae_notMem.mpr ?_ |>.trans rfl)
      exact Filter.Eventually.of_forall fun x hx => hy ⟨(x, y), hx.1, rfl⟩
  calc ∫⁻ y, volume ((fun x => (x, y)) ⁻¹' {w | w ∈ K ∧ w + (r, 0) ∉ K})
      ≤ ∫⁻ y, P.indicator (fun _ => ENNReal.ofReal r) y := lintegral_mono hslice
    _ ≤ ENNReal.ofReal r * volume P := lintegral_indicator_const_le _ _
    _ ≤ ENNReal.ofReal r * ENNReal.ofReal Δ := by
      gcongr
      refine dcov_volume_le_of_dist ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      refine abs_le_of_sq_le_sq ?_ hΔ0
      have := hΔ a ha b hb
      simp only [sqDist, one_mul] at this
      nlinarith [sq_nonneg (a.1 - b.1)]
    _ = ENNReal.ofReal (r * Δ) := (ENNReal.ofReal_mul hr).symm

private lemma dcov_eucDist_eq (v : ℝ × ℝ) : eucDist 0 v = Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := by
  rw [eucDist, sqDist, Prod.fst_zero, Prod.snd_zero]
  congr 1
  ring

/-- Covariogram bound: `vol{p ∈ K : p + v ∉ K} ≤ |v| Δ` (`|v| = eucDist 0 v`) for convex `K` of diameter `≤ Δ`. -/
theorem volume_shift_diff_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : DiamLE K Δ) (v : ℝ × ℝ) :
    volume {p | p ∈ K ∧ p + v ∉ K} ≤ ENNReal.ofReal (eucDist 0 v * Δ) := by
  have hr0 : 0 ≤ eucDist 0 v := Real.sqrt_nonneg _
  have hr2 : eucDist 0 v ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
    rw [dcov_eucDist_eq]; exact Real.sq_sqrt (by positivity)
  set r := eucDist 0 v
  rcases eq_or_lt_of_le hr0 with hr | hr
  · have hv : v = 0 := by
      have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      exact Prod.ext h1 h2
    subst hv
    simp
  -- rotation `R w = w.1 • u + w.2 • perp u`, `u = v / r`
  set u : ℝ × ℝ := (v.1 / r, v.2 / r)
  have hrne := hr.ne'
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    simp only [u, div_pow]; field_simp; linarith
  set R := pairLin 0 u 1
  have hdet : LinearMap.det R = 1 := by
    rw [det_pairLin]
    simp only [sqDist, Prod.fst_zero, Prod.snd_zero]
    linear_combination hu
  have hRv : R (r, 0) = v := by
    rw [pairLin_apply]; ext <;> simp [u, perp] <;> field_simp
  have hRK : Convex ℝ (R ⁻¹' K) := hK.linear_preimage R
  have hRm : MeasurableSet (R ⁻¹' K) :=
    hKm.preimage (LinearMap.continuous_of_finiteDimensional R).measurable
  have hRΔ : DiamLE (R ⁻¹' K) Δ := by
    intro a ha b hb
    have := hΔ _ ha _ hb
    convert this using 1
    simp only [R, pairLin_apply, sqDist, perp, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, sub_zero, one_mul]
    linear_combination (-(a.1 - b.1) ^ 2 - (a.2 - b.2) ^ 2) * hu
  have hpre : R ⁻¹' {p | p ∈ K ∧ p + v ∉ K} = {w | w ∈ R ⁻¹' K ∧ w + (r, 0) ∉ R ⁻¹' K} := by
    ext w
    simp [map_add, hRv]
  have := Measure.addHaar_preimage_linearMap (volume : Measure (ℝ × ℝ))
    (by rw [hdet]; exact one_ne_zero) {p | p ∈ K ∧ p + v ∉ K}
  rw [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_mul, hpre] at this
  rw [← this]
  exact dcov_horiz_le hRK hRm hΔ0 hRΔ hr0


private lemma dcov_eucDist_equiv (z : ℂ) :
    eucDist 0 (Complex.measurableEquivRealProd z) = ‖z‖ := by
  rw [dcov_eucDist_eq, Complex.measurableEquivRealProd_apply, Complex.norm_eq_sqrt_sq_add_sq]

/-- `∫_{|z| ≤ s} |z| Δ dz = 2 π Δ s³ / 3`. -/
private lemma dcov_integral_disk {Δ s : ℝ} (hs : 0 ≤ s) :
    ∫ z : ℂ, (Iic s).indicator (fun t => t * Δ) ‖z‖ = 2 / 3 * (Real.pi * Δ) * s ^ 3 := by
  rw [integral_fun_norm_addHaar volume (fun t => (Iic s).indicator (fun t => t * Δ) t),
    Complex.finrank_real_complex, measureReal_def, Complex.volume_ball]
  have h1 : (fun y : ℝ => y ^ (2 - 1) • (Iic s).indicator (fun t => t * Δ) y) =
      (Iic s).indicator (fun y => y ^ 2 * Δ) := by
    funext y
    by_cases hy : y ∈ Iic s
    · simp only [indicator_of_mem hy, smul_eq_mul]; ring
    · simp [indicator_of_notMem hy]
  rw [h1, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hs, intervalIntegral.integral_mul_const, integral_pow]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_toReal, NNReal.coe_real_pi,
    nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- The Euclidean disk `{v : |v| ≤ s}` corresponds to `closedBall 0 s ⊆ ℂ`. -/
private lemma dcov_mem_disk {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    Complex.measurableEquivRealProd z ∈ {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 ≤ s ^ 2} ↔ ‖z‖ ≤ s := by
  rw [mem_ofPred_eq, Complex.measurableEquivRealProd_apply, ← sq_le_sq₀ (norm_nonneg z) hs,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [sq]

/-- Lemma "distance", covariogram form: `Pr[|p₁ - p₂| ≤ s] ≥ π s² - (2/3) (πΔ) s³`. -/
theorem pairLaw_ge_cov {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK1 : volume K = 1) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : DiamLE K Δ) {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (Real.pi * s ^ 2 - 2 / 3 * (Real.pi * Δ) * s ^ 3) ≤
      pairLaw K {p | sqDist 1 p.1 p.2 ≤ s ^ 2} := by
  set D : Set (ℝ × ℝ) := {v | v.1 ^ 2 + v.2 ^ 2 ≤ s ^ 2}
  have hDm : MeasurableSet D := measurableSet_le (by fun_prop) measurable_const
  set B : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | q.1 ∈ K ∧ q.1 + q.2 ∈ K ∧ q.2 ∈ D}
  have hBm : MeasurableSet B := (hKm.preimage measurable_fst).inter
    ((hKm.preimage (measurable_fst.add measurable_snd)).inter (hDm.preimage measurable_snd))
  have hEm : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | sqDist 1 p.1 p.2 ≤ s ^ 2} :=
    measurableSet_le (by unfold sqDist; fun_prop) measurable_const
  -- the difference `v = p₂ - p₁`
  have hlaw : pairLaw K {p | sqDist 1 p.1 p.2 ≤ s ^ 2} =
      ∫⁻ v, volume ((fun p => (p, v)) ⁻¹' B) := by
    rw [pairLaw_def, Measure.prod_restrict, Measure.restrict_apply hEm,
      ← Measure.prod_apply_symm hBm]
    have hpre : {p : (ℝ × ℝ) × (ℝ × ℝ) | sqDist 1 p.1 p.2 ≤ s ^ 2} ∩ K ×ˢ K =
        (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1, z.2 - z.1)) ⁻¹' B := by
      ext ⟨p₁, p₂⟩
      simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_preimage, B, D, add_sub_cancel,
        sqDist, Prod.fst_sub, Prod.snd_sub]
      have : (p₂.1 - p₁.1) ^ 2 + (p₂.2 - p₁.2) ^ 2 = (p₁.1 - p₂.1) ^ 2 + 1 * (p₁.2 - p₂.2) ^ 2 := by
        ring
      rw [this]
      tauto
    rw [hpre, (measurePreserving_prod_sub _ _).measure_preimage hBm.nullMeasurableSet]
  -- covariogram: `1_D ≤ g + 1_D |v| Δ`
  have hpt : ∀ v, D.indicator 1 v ≤ volume ((fun p => (p, v)) ⁻¹' B) +
      D.indicator (fun v => ENNReal.ofReal (eucDist 0 v * Δ)) v := by
    intro v
    by_cases hv : v ∈ D
    · simp only [indicator_of_mem hv, Pi.one_apply]
      have hsl : (fun p => (p, v)) ⁻¹' B = {p | p ∈ K ∧ p + v ∈ K} := by
        ext p; simp [B, hv]
      rw [hsl, ← hK1]
      calc volume K ≤ volume ({p | p ∈ K ∧ p + v ∈ K} ∪ {p | p ∈ K ∧ p + v ∉ K}) :=
            measure_mono fun p hp => by by_cases h : p + v ∈ K <;> simp [hp, h]
        _ ≤ _ := (measure_union_le _ _).trans
            (by gcongr; exact volume_shift_diff_le hK hKm hΔ0 hΔ v)
    · simp [indicator_of_notMem hv]
  have hFm : Measurable (D.indicator (fun v => ENNReal.ofReal (eucDist 0 v * Δ))) :=
    (by unfold eucDist sqDist; fun_prop : Measurable fun v : ℝ × ℝ =>
      ENNReal.ofReal (eucDist 0 v * Δ)).indicator hDm
  have he := Complex.volume_preserving_equiv_real_prod
  -- the disk integrals
  have hDvol : volume D = ENNReal.ofReal (Real.pi * s ^ 2) := by
    have hpreD : Complex.measurableEquivRealProd ⁻¹' D = Metric.closedBall 0 s := by
      ext z; rw [mem_preimage, dcov_mem_disk hs, mem_closedBall_zero_iff]
    rw [← he.measure_preimage hDm.nullMeasurableSet, hpreD, Complex.volume_closedBall,
      ← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hdisk : ∫⁻ v, D.indicator (fun v => ENNReal.ofReal (eucDist 0 v * Δ)) v =
      ENNReal.ofReal (2 / 3 * (Real.pi * Δ) * s ^ 3) := by
    rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hf : ∀ z : ℂ, D.indicator (fun v => ENNReal.ofReal (eucDist 0 v * Δ))
        (Complex.measurableEquivRealProd z) =
        ENNReal.ofReal ((Iic s).indicator (fun t => t * Δ) ‖z‖) := by
      intro z
      by_cases hz : ‖z‖ ≤ s
      · rw [indicator_of_mem ((dcov_mem_disk hs z).mpr hz), indicator_of_mem (mem_Iic.mpr hz),
          dcov_eucDist_equiv]
      · rw [indicator_of_notMem (fun h => hz ((dcov_mem_disk hs z).mp h)),
          indicator_of_notMem (fun h => hz (mem_Iic.mp h)), ENNReal.ofReal_zero]
    simp_rw [hf]
    have hint : Integrable (fun z : ℂ => (Iic s).indicator (fun t => t * Δ) ‖z‖) := by
      have he2 : (fun z : ℂ => (Iic s).indicator (fun t => t * Δ) ‖z‖) =
          (Metric.closedBall 0 s).indicator (fun z : ℂ => ‖z‖ * Δ) := by
        funext z
        by_cases hz : ‖z‖ ≤ s
        · rw [indicator_of_mem (mem_Iic.mpr hz), indicator_of_mem (mem_closedBall_zero_iff.mpr hz)]
        · rw [indicator_of_notMem (fun h => hz (mem_Iic.mp h)),
            indicator_of_notMem (fun h => hz (mem_closedBall_zero_iff.mp h))]
      rw [he2]
      exact ((by fun_prop : Continuous fun z : ℂ => ‖z‖ * Δ).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 s)).integrable_indicator measurableSet_closedBall
    rw [← ofReal_integral_eq_lintegral_ofReal hint, dcov_integral_disk hs]
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [Pi.zero_apply]
    by_cases hz : ‖z‖ ≤ s
    · rw [indicator_of_mem (mem_Iic.mpr hz)]; exact mul_nonneg (norm_nonneg z) hΔ0
    · simp [indicator_of_notMem (fun h => hz (mem_Iic.mp h))]
  have hmain : volume D ≤ (∫⁻ v, volume ((fun p => (p, v)) ⁻¹' B)) +
      ENNReal.ofReal (2 / 3 * (Real.pi * Δ) * s ^ 3) := by
    rw [← lintegral_indicator_one hDm, ← hdisk, ← lintegral_add_right _ hFm]
    exact lintegral_mono hpt
  rw [hlaw, ENNReal.ofReal_sub _ (mul_nonneg (mul_nonneg (by norm_num)
    (mul_nonneg Real.pi_pos.le hΔ0)) (pow_nonneg hs 3)), ← hDvol]
  exact tsub_le_iff_right.mpr hmain

end KHoles
