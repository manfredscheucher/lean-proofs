/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.PolyEnd

/-!
# `Ψ_K` for convex polygons: elementary estimates and the end model

Auxiliary estimates for the asymptotics of `Ψ_K` in `PolyPsi.lean` (Section "Polygons" of the
follow-up paper on holes in random point sets (in preparation)): the end model `endModel` with
`∫₀^G β⁻¹ ln₊(β/z) dβ = ln₊²(G/z)/2` (`integral_endModel`), integrals of `1/max(|x|, z)`
(`integral_inv_max_le`), the elementary inequalities (`abs_end_sub_le`), the sum `deltaSum`
bounding `1/max(δ(φ), z)` (`IsPolygon.inv_max_polyDelta_le`), and the pointwise error of the
model of the main term (`IsPolygon.exists_abs_main_sub_model_le`). See `PolyPsi.lean` for the
overview.
-/

open MeasureTheory Set Real

namespace KHoles

/-! ### Elementary integrals -/

/-- The model end term `β⁻¹ ln₊(β/z)`. -/
noncomputable def endModel (z β : ℝ) : ℝ := 1 / β * max (log (β / z)) 0

lemma endModel_nonneg {z β : ℝ} (hβ : 0 ≤ β) : 0 ≤ endModel z β :=
  mul_nonneg (one_div_nonneg.mpr hβ) (le_max_right _ _)

lemma endModel_eq_zero {z β : ℝ} (hz : 0 < z) (h0 : 0 ≤ β) (h1 : β ≤ z) : endModel z β = 0 := by
  rw [endModel, max_eq_right (log_nonpos (div_nonneg h0 hz.le) ((div_le_one hz).mpr h1)),
    mul_zero]

lemma endModel_le {z β : ℝ} (hz : 0 < z) (hβ : 0 ≤ β) : endModel z β ≤ 1 / z := by
  rcases hβ.eq_or_lt with h | h
  · rw [endModel, ← h, div_zero, zero_mul]
    positivity
  · have h1 : max (log (β / z)) 0 ≤ β / z :=
      max_le ((log_le_sub_one_of_pos (by positivity)).trans (by linarith)) (by positivity)
    have hne := h.ne'
    calc endModel z β ≤ 1 / β * (β / z) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / z := by field_simp

/-- Far from its end, the model term is `O(1 + L)`. -/
lemma endModel_le_of_ge {z β G : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hG : 0 < G) (hβ : G / 2 ≤ β)
    (hβπ : β ≤ π) : endModel z β ≤ 2 / G * (log π - log z) := by
  have hβ0 : 0 < β := by linarith
  have hlz : log z ≤ 0 := log_nonpos hz.le hz1
  have hlπ : 0 ≤ log π := log_nonneg (by linarith [pi_gt_three])
  have h1 : 1 / β ≤ 2 / G := by
    rw [div_le_div_iff₀ hβ0 hG]
    linarith
  have h2 : max (log (β / z)) 0 ≤ log π - log z := by
    refine max_le ?_ (by linarith)
    rw [log_div hβ0.ne' hz.ne']
    linarith [log_le_log hβ0 hβπ]
  exact mul_le_mul h1 h2 (le_max_right _ _) (by positivity)

lemma measurable_endModel (z : ℝ) : Measurable (endModel z) := by
  unfold endModel
  fun_prop

lemma intervalIntegrable_endModel {z G : ℝ} (hz : 0 < z) (hG : 0 ≤ G) :
    IntervalIntegrable (endModel z) volume 0 G := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hG]
  refine Measure.integrableOn_of_bounded (M := 1 / z) measure_Ioc_lt_top.ne
    (measurable_endModel z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
  rw [Real.norm_eq_abs, abs_of_nonneg (endModel_nonneg hβ.1.le)]
  exact endModel_le hz hβ.1.le

/-- `∫₀^G β⁻¹ ln₊(β/z) dβ = ln₊²(G/z)/2`. -/
theorem integral_endModel {z G : ℝ} (hz : 0 < z) (hG : 0 < G) :
    ∫ β in (0 : ℝ)..G, endModel z β = max (log (G / z)) 0 ^ 2 / 2 := by
  rcases le_or_gt G z with hGz | hzG
  · rw [max_eq_right (log_nonpos (by positivity) ((div_le_one hz).mpr hGz)),
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun β hβ => ?_]
    · simp
    · rw [uIcc_of_le hG.le] at hβ
      exact endModel_eq_zero hz hβ.1 (hβ.2.trans hGz)
  · have hI := intervalIntegrable_endModel hz hG.le
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := z)
      (hI.mono_set (by rw [uIcc_of_le hz.le, uIcc_of_le hG.le]; exact Icc_subset_Icc le_rfl hzG.le))
      (hI.mono_set (by rw [uIcc_of_le hzG.le, uIcc_of_le hG.le]; exact Icc_subset_Icc hz.le le_rfl)),
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun β hβ => ?_]
    · have hderiv : ∀ β ∈ uIcc z G,
          HasDerivAt (fun β => log (β / z) * log (β / z) / 2) (endModel z β) β := by
        intro β hβ
        rw [uIcc_of_le hzG.le] at hβ
        have hβ0 : 0 < β := hz.trans_le hβ.1
        have h1 : HasDerivAt (fun β => log (β / z)) (1 / β) β := by
          have := ((hasDerivAt_id' β).div_const z).log (by positivity)
          convert this using 1
          field_simp
        refine ((h1.mul h1).div_const 2).congr_deriv ?_
        unfold endModel
        rw [max_eq_left (log_nonneg ((one_le_div hz).mpr hβ.1))]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hI.mono_set (by rw [uIcc_of_le hzG.le, uIcc_of_le hG.le]; exact Icc_subset_Icc hz.le le_rfl)),
        max_eq_left (log_nonneg ((one_le_div hz).mpr hzG.le)), div_self hz.ne', log_one]
      simp only [intervalIntegral.integral_zero]
      ring
    · rw [uIcc_of_le hz.le] at hβ
      exact endModel_eq_zero hz hβ.1 hβ.2

lemma continuous_inv_max {z : ℝ} (hz : 0 < z) (c : ℝ) :
    Continuous fun φ : ℝ => 1 / max |φ - c| z :=
  continuous_const.div ((continuous_id.sub continuous_const).abs.max continuous_const)
    fun _ => (hz.trans_le (le_max_right _ _)).ne'

lemma inv_max_nonneg {z : ℝ} (hz : 0 < z) (x : ℝ) : 0 ≤ 1 / max x z :=
  one_div_nonneg.mpr (hz.le.trans (le_max_right _ _))

/-- `∫_{-R}^{R} du / max(|u|, z) = 2(1 + ln(R/z))`. -/
theorem integral_inv_max_abs {z R : ℝ} (hz : 0 < z) (hzR : z ≤ R) :
    ∫ u in (-R)..R, 1 / max |u| z = 2 * (1 + log (R / z)) := by
  have hc : Continuous fun u : ℝ => 1 / max |u| z := by
    simpa using continuous_inv_max hz 0
  have hR : 0 < R := hz.trans_le hzR
  have hhalf : ∫ u in (0 : ℝ)..R, 1 / max |u| z = 1 + log (R / z) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := z) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_congr (g := fun _ => 1 / z)
      fun u hu => ?_, intervalIntegral.integral_congr (a := z) (g := fun u => u⁻¹) fun u hu => ?_,
      integral_inv_of_pos hz hR, intervalIntegral.integral_const, smul_eq_mul]
    · field_simp
      ring
    · rw [uIcc_of_le hzR] at hu
      simp only
      rw [abs_of_nonneg (hz.le.trans hu.1), max_eq_left hu.1, one_div]
    · rw [uIcc_of_le hz.le] at hu
      simp only
      rw [abs_of_nonneg hu.1, max_eq_right hu.2]
  have hneg : ∫ u in (-R)..0, 1 / max |u| z = ∫ u in (0 : ℝ)..R, 1 / max |u| z := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := R) (fun u : ℝ => 1 / max |u| z)
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), hneg, hhalf]
  ring

/-- `∫_a^b dφ / max(|φ - c|, z) ≤ 2(1 + ln(R/z))` if `[a, b] ⊆ [c - R, c + R]`. -/
theorem integral_inv_max_le {a b c z R : ℝ} (hz : 0 < z) (hzR : z ≤ R) (hab : a ≤ b)
    (ha : c - R ≤ a) (hb : b ≤ c + R) :
    ∫ φ in a..b, 1 / max |φ - c| z ≤ 2 * (1 + log (R / z)) := by
  have hc := continuous_inv_max hz c
  calc ∫ φ in a..b, 1 / max |φ - c| z ≤ ∫ φ in (c - R)..(c + R), 1 / max |φ - c| z :=
        intervalIntegral.integral_mono_interval ha hab hb
          (ae_of_all _ fun φ => inv_max_nonneg hz _) (hc.intervalIntegrable _ _)
    _ = ∫ u in (-R)..R, 1 / max |u| z := by
        have := intervalIntegral.integral_comp_sub_right (a := c - R) (b := c + R)
          (fun u : ℝ => 1 / max |u| z) c
        rw [this, show c - R - c = -R by ring, show c + R - c = R by ring]
    _ = _ := integral_inv_max_abs hz hzR

/-! ### Elementary inequalities -/

/-- `|cot x - 1/x| ≤ π²/8` on `(0, π/2)`. -/
lemma abs_cot_sub_inv_le {x : ℝ} (h0 : 0 < x) (h1 : x < π / 2) :
    |cos x / sin x - 1 / x| ≤ π ^ 2 / 8 := by
  have hs : 2 / π * x ≤ sin x := mul_le_sin h0.le h1.le
  have hs0 : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc0 : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have ht : x * cos x < sin x := by
    have := lt_tan h0 h1
    rwa [tan_eq_sin_div_cos, lt_div_iff₀ hc0] at this
  have hsin : sin x ≤ x := sin_le h0.le
  have hcos : 1 - x ^ 2 / 2 ≤ cos x := one_sub_sq_div_two_le_cos
  have hxs : 0 < x * sin x := mul_pos h0 hs0
  have key : cos x / sin x - 1 / x = (x * cos x - sin x) / (x * sin x) := by
    field_simp
  rw [key, abs_le]
  constructor
  · rw [le_div_iff₀ hxs]
    have A1 : π ^ 2 / 8 * (x * (2 / π * x)) ≤ π ^ 2 / 8 * (x * sin x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs h0.le) (by positivity)
    have A2 : x * (1 - x ^ 2 / 2) ≤ x * cos x := mul_le_mul_of_nonneg_left hcos h0.le
    have A3 : 0 ≤ x ^ 2 * (π / 4 - x / 2) := mul_nonneg (sq_nonneg x) (by linarith)
    have e : π ^ 2 / 8 * (x * (2 / π * x)) = π / 4 * x ^ 2 := by
      field_simp
      ring
    nlinarith
  · rw [div_le_iff₀ hxs]
    nlinarith [mul_pos hxs (by positivity : (0 : ℝ) < π ^ 2 / 8)]

/-- `|cot x + cot y - 1/x| ≤ π²/8 + π²/(G(π - G))` for `0 < x ≤ y`, `x + y = G < π`. -/
lemma abs_cot_add_cot_sub_inv_le {x y G : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hG : x + y = G)
    (hGπ : G < π) :
    |cos x / sin x + cos y / sin y - 1 / x| ≤ π ^ 2 / 8 + π ^ 2 / (G * (π - G)) := by
  have hy : 0 < y := hx.trans_le hxy
  have hG0 : 0 < G := by linarith
  have hπG : 0 < π - G := by linarith
  have hsy : G * (π - G) / π ^ 2 ≤ sin y := by
    refine le_trans ?_ (mul_le_sin' hy.le (by linarith))
    have h1 : G / 2 * (π - G) ≤ y * (π - y) :=
      mul_le_mul (by linarith) (by linarith) hπG.le hy.le
    calc G * (π - G) / π ^ 2 = 2 / π ^ 2 * (G / 2 * (π - G)) := by ring
      _ ≤ 2 / π ^ 2 * (y * (π - y)) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsy0 : 0 < sin y := lt_of_lt_of_le (by positivity) hsy
  have hcy : |cos y / sin y| ≤ π ^ 2 / (G * (π - G)) := by
    rw [abs_div, abs_of_pos hsy0]
    calc |cos y| / sin y ≤ 1 / sin y := div_le_div_of_nonneg_right (abs_cos_le_one y) hsy0.le
      _ ≤ 1 / (G * (π - G) / π ^ 2) := one_div_le_one_div_of_le (by positivity) hsy
      _ = π ^ 2 / (G * (π - G)) := one_div_div _ _
  have hcx := abs_cot_sub_inv_le hx (by linarith)
  calc |cos x / sin x + cos y / sin y - 1 / x|
      = |(cos x / sin x - 1 / x) + cos y / sin y| := by ring_nf
    _ ≤ |cos x / sin x - 1 / x| + |cos y / sin y| := abs_add_le _ _
    _ ≤ _ := add_le_add hcx hcy

lemma abs_log_le_of_le_of_le {u c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (h1 : c₁ ≤ u) (h2 : u ≤ c₂) :
    |log u| ≤ |log c₁| + |log c₂| := by
  have l1 := log_le_log hc₁ h1
  have l2 := log_le_log (hc₁.trans_le h1) h2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (log c₁), abs_nonneg (log c₂)]
  · linarith [le_abs_self (log c₂), abs_nonneg (log c₁)]

/-- One end of an arc: if `|m - 1/β| ≤ A` and `|ln(Q/(16β))| ≤ C₀`, then
`m ln₊(Q/(16z))` differs from `β⁻¹ ln₊(β/z)` by at most `A L + C₀/max(β, z e^{-C₀})`. -/
theorem abs_end_sub_le {m Q β z A C₀ : ℝ} (hβ : 0 < β) (hz : 0 < z) (hz1 : z ≤ 1) (hQ0 : 0 < Q)
    (hQ1 : Q ≤ 1) (hA : |m - 1 / β| ≤ A) (hC : |log (Q / (16 * β))| ≤ C₀) :
    |m * max (log (Q / (16 * z))) 0 - endModel z β| ≤
      A * (-log z) + C₀ * (1 / max β (z * exp (-C₀))) := by
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans hC
  have hXY : log (Q / (16 * z)) - log (β / z) = log (Q / (16 * β)) := by
    rw [← log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have hX : max (log (Q / (16 * z))) 0 ≤ -log z := by
    have hL : 0 ≤ -log z := neg_nonneg.mpr (log_nonpos hz.le hz1)
    refine max_le ?_ hL
    rw [← log_inv]
    refine log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hz]
    nlinarith
  have hX0 : 0 ≤ max (log (Q / (16 * z))) 0 := le_max_right _ _
  have e : m * max (log (Q / (16 * z))) 0 - endModel z β =
      (m - 1 / β) * max (log (Q / (16 * z))) 0 +
        1 / β * (max (log (Q / (16 * z))) 0 - max (log (β / z)) 0) := by
    rw [endModel]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hX0]
    exact mul_le_mul hA hX hX0 ((abs_nonneg _).trans hA)
  · have hd : |max (log (Q / (16 * z))) 0 - max (log (β / z)) 0| ≤ C₀ :=
      (abs_max_sub_max_le_abs _ _ 0).trans (by rw [hXY]; exact hC)
    rcases le_or_gt (log (β / z)) (-C₀) with hY | hY
    · have hX' : log (Q / (16 * z)) ≤ 0 := by
        have := (abs_le.mp hC).2
        linarith
      rw [max_eq_right hX', max_eq_right (by linarith : log (β / z) ≤ 0), sub_self, mul_zero,
        abs_zero]
      exact mul_nonneg hC₀ (one_div_nonneg.mpr (hβ.le.trans (le_max_left _ _)))
    · have hβz : z * exp (-C₀) < β := by
        have h := exp_lt_exp.mpr hY
        rw [exp_log (by positivity), lt_div_iff₀ hz] at h
        linarith
      rw [max_eq_left hβz.le, abs_mul, abs_of_pos (one_div_pos.mpr hβ), mul_comm C₀]
      exact mul_le_mul_of_nonneg_left hd (by positivity)

/-- `|ln₊²(G/z) - ln² z| ≤ (ln² G + 2|ln G|)(1 - ln z)` for `0 < z ≤ 1`. -/
lemma abs_max_log_sq_sub_le {G z : ℝ} (hG : 0 < G) (hz : 0 < z) (hz1 : z ≤ 1) :
    |max (log (G / z)) 0 ^ 2 - log z ^ 2| ≤ (log G ^ 2 + 2 * |log G|) * (1 - log z) := by
  rw [log_div hG.ne' hz.ne']
  have hL : 0 ≤ -log z := neg_nonneg.mpr (log_nonpos hz.le hz1)
  have hu := abs_nonneg (log G)
  have p1 := mul_nonneg (by linarith [neg_abs_le (log G)] : 0 ≤ log G + |log G|) hL
  have p2 := mul_nonneg (by linarith [le_abs_self (log G)] : 0 ≤ |log G| - log G) hL
  have p3 := mul_nonneg (sq_nonneg (log G)) hL
  rcases le_total 0 (log G - log z) with h | h
  · rw [max_eq_left h, abs_le]
    constructor <;> nlinarith
  · rw [max_eq_right h, abs_le]
    have p4 : -log z * -log z ≤ |log G| * -log z :=
      mul_le_mul_of_nonneg_right (by linarith [neg_abs_le (log G)]) hL
    constructor <;> nlinarith

/-! ### Polygons -/

/-- A finite sum of `1/max(|φ - e|, z)` over the points `e ∈ E` (outer edge normals `α j` and
their antipodes) and their translates by `2πn`, `|n| ≤ 2`. -/
noncomputable def deltaSum (r : ℕ) (α : ℕ → ℝ) (z φ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range r, ∑ n ∈ Finset.Icc (-2 : ℤ) 2,
    (1 / max |φ - (α j + n * (2 * π))| z + 1 / max |φ - (α j + π + n * (2 * π))| z)

lemma deltaSum_nonneg {r : ℕ} {α : ℕ → ℝ} {z : ℝ} (hz : 0 < z) (φ : ℝ) :
    0 ≤ deltaSum r α z φ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (inv_max_nonneg hz _) (inv_max_nonneg hz _)

lemma continuous_deltaSum {r : ℕ} {α : ℕ → ℝ} {z : ℝ} (hz : 0 < z) :
    Continuous (deltaSum r α z) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (continuous_inv_max hz _).add (continuous_inv_max hz _)

/-- `angDist x = |x - 2πn|` for some `|n| ≤ 2` if `|x| ≤ 4π`. -/
lemma angDist_eq_of_mem {x : ℝ} (h1 : -(4 * π) ≤ x) (h2 : x ≤ 4 * π) :
    ∃ n ∈ Finset.Icc (-2 : ℤ) 2, angDist x = |x - n * (2 * π)| := by
  refine ⟨round ((2 * π)⁻¹ * x), ?_, AddCircle.norm_eq _⟩
  have hr := abs_le.mp (abs_sub_round ((2 * π)⁻¹ * x))
  have hy1 : -2 ≤ (2 * π)⁻¹ * x := by
    rw [le_inv_mul_iff₀ (by positivity)]
    linarith
  have hy2 : (2 * π)⁻¹ * x ≤ 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have hn1 : ((-3 : ℤ) : ℝ) < round ((2 * π)⁻¹ * x) := by
    push_cast
    linarith [hr.1]
  have hn2 : (round ((2 * π)⁻¹ * x) : ℝ) < ((3 : ℤ) : ℝ) := by
    push_cast
    linarith [hr.2]
  have h3 := Int.cast_lt.mp hn1
  have h4 := Int.cast_lt.mp hn2
  rw [Finset.mem_Icc]
  omega

namespace IsPolygon

variable {r : ℕ} {α hp : ℕ → ℝ}

lemma α_mono (hP : IsPolygon r α hp) : Monotone α :=
  (strictMono_nat_of_lt_succ hP.gap_pos).monotone

lemma α_le_add_two_pi (hP : IsPolygon r α hp) {j : ℕ} (hj : j ≤ r) : α j ≤ α 0 + 2 * π := by
  have h := hP.shift_α 0
  rw [zero_add] at h
  exact (hP.α_mono hj).trans h.le

/-- `1/max(δ(φ), z) ≤ deltaSum` for `φ ∈ [α 0, α 0 + 2π]`. -/
theorem inv_max_polyDelta_le (hP : IsPolygon r α hp) {z φ : ℝ} (hz : 0 < z) (h1 : α 0 ≤ φ)
    (h2 : φ ≤ α 0 + 2 * π) : 1 / max (polyDelta r α φ) z ≤ deltaSum r α z φ := by
  have : Nonempty (Fin r) := ⟨⟨0, hP.pos⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite
    (f := fun j : Fin r => min (angDist (φ - α j)) (angDist (φ - α j - π)))
  have hδ : polyDelta r α φ = min (angDist (φ - α j)) (angDist (φ - α j - π)) := hj.symm
  have hj0 : α 0 ≤ α j := hP.α_mono (Nat.zero_le _)
  have hj1 : α j ≤ α 0 + 2 * π := hP.α_le_add_two_pi j.2.le
  have hpi := pi_pos
  have hterm : ∀ n ∈ Finset.Icc (-2 : ℤ) 2, ∀ t,
      (t = 1 / max |φ - (α j + n * (2 * π))| z ∨ t = 1 / max |φ - (α j + π + n * (2 * π))| z) →
      t ≤ deltaSum r α z φ := by
    intro n hn t ht
    have hpair : t ≤ 1 / max |φ - (α j + n * (2 * π))| z +
        1 / max |φ - (α j + π + n * (2 * π))| z := by
      rcases ht with rfl | rfl
      · exact le_add_of_nonneg_right (inv_max_nonneg hz _)
      · exact le_add_of_nonneg_left (inv_max_nonneg hz _)
    refine hpair.trans ((Finset.single_le_sum (f := fun n : ℤ =>
      1 / max |φ - (α j + n * (2 * π))| z + 1 / max |φ - (α j + π + n * (2 * π))| z)
      (fun n _ => add_nonneg (inv_max_nonneg hz _) (inv_max_nonneg hz _)) hn).trans ?_)
    exact Finset.single_le_sum (f := fun j : ℕ => ∑ n ∈ Finset.Icc (-2 : ℤ) 2,
      (1 / max |φ - (α j + n * (2 * π))| z + 1 / max |φ - (α j + π + n * (2 * π))| z))
      (fun j _ => Finset.sum_nonneg fun n _ => add_nonneg (inv_max_nonneg hz _)
        (inv_max_nonneg hz _)) (Finset.mem_range.mpr j.2)
  rcases min_choice (angDist (φ - α j)) (angDist (φ - α j - π)) with h | h
  · obtain ⟨n, hn, hd⟩ := angDist_eq_of_mem (x := φ - α j) (by linarith) (by linarith)
    refine hterm n hn _ (Or.inl ?_)
    rw [hδ, h, hd, show φ - α j - n * (2 * π) = φ - (α j + n * (2 * π)) by ring]
  · obtain ⟨n, hn, hd⟩ := angDist_eq_of_mem (x := φ - α j - π) (by linarith) (by linarith)
    refine hterm n hn _ (Or.inr ?_)
    rw [hδ, h, hd, show φ - α j - π - n * (2 * π) = φ - (α j + π + n * (2 * π)) by ring]

/-- `∫_a^b deltaSum ≤ 4 r |{-2, …, 2}| (1 + ln(10π/z))` for `[a, b] ⊆ [α 0, α 0 + 2π]`. -/
theorem integral_deltaSum_le (hP : IsPolygon r α hp) {a b z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (h0 : α 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ α 0 + 2 * π) :
    ∫ φ in a..b, deltaSum r α z φ ≤
      r * (Finset.Icc (-2 : ℤ) 2).card * (4 * (1 + log (10 * π / z))) := by
  have hpi := pi_gt_three
  have hzR : z ≤ 10 * π := by linarith
  have hc := fun c => continuous_inv_max hz c
  unfold deltaSum
  rw [intervalIntegral.integral_finsetSum fun j _ => ?_]
  swap
  · exact (continuous_finsetSum _ fun n _ => (hc _).add (hc _)).intervalIntegrable _ _
  have hj : ∀ j ∈ Finset.range r, ∫ φ in a..b, ∑ n ∈ Finset.Icc (-2 : ℤ) 2,
      (1 / max |φ - (α j + n * (2 * π))| z + 1 / max |φ - (α j + π + n * (2 * π))| z) ≤
        ∑ n ∈ Finset.Icc (-2 : ℤ) 2, 4 * (1 + log (10 * π / z)) := by
    intro j hjr
    have hj0 : α 0 ≤ α j := hP.α_mono (Nat.zero_le _)
    have hj1 : α j ≤ α 0 + 2 * π := hP.α_le_add_two_pi (Finset.mem_range.mp hjr).le
    rw [intervalIntegral.integral_finsetSum fun n _ => ?_]
    swap
    · exact ((hc _).add (hc _)).intervalIntegrable _ _
    refine Finset.sum_le_sum fun n hn => ?_
    have hn' := Finset.mem_Icc.mp hn
    have hn1 : (-2 : ℝ) ≤ n := by exact_mod_cast hn'.1
    have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast hn'.2
    rw [intervalIntegral.integral_add ((hc (α j + n * (2 * π))).intervalIntegrable _ _)
      ((hc (α j + π + n * (2 * π))).intervalIntegrable _ _)]
    have i1 := integral_inv_max_le (a := a) (b := b) (c := α j + n * (2 * π)) hz hzR hab
      (by nlinarith) (by nlinarith)
    have i2 := integral_inv_max_le (a := a) (b := b) (c := α j + π + n * (2 * π)) hz hzR hab
      (by nlinarith) (by nlinarith)
    linarith
  refine (Finset.sum_le_sum hj).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- The main term `(3/4) m_φ ln₊(Q_φ/(16z))` of the lemma on ends of chords against the model
`(3/4)(β'⁻¹ ln₊(β'/z) + β''⁻¹ ln₊(β''/z))` on the normal arc of the vertex `v_k`. -/
theorem exists_abs_main_sub_model_le (hP : IsPolygon r α hp) (hK1 : volume (polyOf r α hp) = 1)
    {k : ℕ} (hk : k < r) :
    ∃ A C₀, 0 ≤ A ∧ 0 ≤ C₀ ∧ ∀ φ ∈ Ioo (α k) (α (k + 1)), ∀ z, 0 < z → z ≤ 1 →
      |3 / 4 * polySlope α k φ * max (log (polyQ r α hp k φ / (16 * z))) 0 -
          3 / 4 * (endModel z (φ - α k) + endModel z (α (k + 1) - φ))| ≤
        3 / 4 * (A * (-log z) + C₀ * (1 / max |φ - α k| (z * exp (-C₀)) +
          1 / max |φ - α (k + 1)| (z * exp (-C₀))) +
          2 / (α (k + 1) - α k) * (log π - log z)) := by
  obtain ⟨Cm, hCm, hm⟩ := hP.exists_polySlope_le
  obtain ⟨cx, hcx, hx⟩ := hP.exists_le_polyDepth
  obtain ⟨cs, hcs, hcsb⟩ := hP.exists_le_slope_mul_depth
  have hG0 : 0 < α (k + 1) - α k := sub_pos.mpr (hP.gap_pos k)
  have hGπ : α (k + 1) - α k < π := hP.gap_lt k
  have hℓ₁ := hP.polyLen_pos (k + r - 1)
  have hℓ₂ := hP.polyLen_pos k
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = polyLen α hp (k + r - 1) + polyLen α hp k := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by rw [hℓ]; linarith
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = |log (cs * cx / 2 / 16)| + |log (Cm * ℓ ^ 2 / 2 / 16)| :=
    ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀]; positivity
  refine ⟨π ^ 2 / 8 + π ^ 2 / ((α (k + 1) - α k) * (π - (α (k + 1) - α k))), C₀,
    add_nonneg (by positivity) (div_nonneg (by positivity) (mul_pos hG0 (sub_pos.mpr hGπ)).le),
    hC₀0, fun φ hφ z hz hz1 => ?_⟩
  have hβ₁ : 0 < φ - α k := sub_pos.mpr hφ.1
  have hβ₂ : 0 < α (k + 1) - φ := sub_pos.mpr hφ.2
  have hm0 := hP.polySlope_pos hφ
  have hx0 := hP.polyDepth_pos hφ
  have hQ1 := hP.polyQ_le_one hK1 hφ
  have hQ : polyQ r α hp k φ = polySlope α k φ * polyDepth r α hp k φ ^ 2 / 2 := rfl
  have hQ0 : 0 < polyQ r α hp k φ := by rw [hQ]; positivity
  -- `Q_φ ≍ min(β', β'')`, hence `ln(Q_φ/(16z)) = ln(min(β', β'')/z) + O(1)`
  have hlog : ∀ d, d = min (φ - α k) (α (k + 1) - φ) →
      |log (polyQ r α hp k φ / (16 * d))| ≤ C₀ := by
    intro d hd
    have hd0 : 0 < d := by rw [hd]; exact lt_min hβ₁ hβ₂
    have hmd := hm k hk φ hφ d hd0 hd.le
    have hxd := hx k hk φ hφ d hd0.le hd.le
    have hmx := hcsb k hk φ hφ
    have hxℓ : polyDepth r α hp k φ ≤ ℓ * d := by
      rw [hd, mul_min_of_nonneg _ _ hℓ0.le]
      refine le_min ?_ ?_
      · calc polyDepth r α hp k φ ≤ polyLen α hp (k + r - 1) * sin (φ - α k) := min_le_left _ _
          _ ≤ ℓ * (φ - α k) := mul_le_mul (by linarith) (sin_le hβ₁.le)
              (sin_sub_left_pos hGπ hφ).le hℓ0.le
      · calc polyDepth r α hp k φ ≤ polyLen α hp k * sin (α (k + 1) - φ) := min_le_right _ _
          _ ≤ ℓ * (α (k + 1) - φ) := mul_le_mul (by linarith) (sin_le hβ₂.le)
              (sin_sub_right_pos hGπ hφ).le hℓ0.le
    have hlo : cs * cx / 2 / 16 ≤ polyQ r α hp k φ / (16 * d) := by
      rw [le_div_iff₀ (by positivity), hQ]
      have : cs * (cx * d) ≤ polySlope α k φ * polyDepth r α hp k φ * polyDepth r α hp k φ :=
        mul_le_mul hmx hxd (by positivity) (by positivity)
      linarith
    have hhi : polyQ r α hp k φ / (16 * d) ≤ Cm * ℓ ^ 2 / 2 / 16 := by
      rw [div_le_iff₀ (by positivity), hQ]
      have h1 : polyDepth r α hp k φ ^ 2 ≤ (ℓ * d) ^ 2 := pow_le_pow_left₀ hx0.le hxℓ 2
      have h2 : polySlope α k φ * polyDepth r α hp k φ ^ 2 ≤ Cm / d * (ℓ * d) ^ 2 :=
        mul_le_mul hmd h1 (by positivity) (by positivity)
      have h3 : Cm / d * (ℓ * d) ^ 2 = Cm * ℓ ^ 2 * d := by
        rw [div_mul_eq_mul_div, div_eq_iff hd0.ne']
        ring
      linarith
    rw [hC₀]
    exact abs_log_le_of_le_of_le (by positivity) hlo hhi
  have hz' : 0 < z * exp (-C₀) := by positivity
  have hCI₁ := mul_nonneg hC₀0 (inv_max_nonneg hz' |φ - α k|)
  have hCI₂ := mul_nonneg hC₀0 (inv_max_nonneg hz' |φ - α (k + 1)|)
  have habs₁ : |φ - α k| = φ - α k := abs_of_pos hβ₁
  have habs₂ : |φ - α (k + 1)| = α (k + 1) - φ := by
    rw [abs_sub_comm]
    exact abs_of_pos hβ₂
  rcases le_total (φ - α k) (α (k + 1) - φ) with h | h
  · -- the end `β' → 0`
    have hA := abs_cot_add_cot_sub_inv_le (G := α (k + 1) - α k) hβ₁ h (by ring) hGπ
    have hE := abs_end_sub_le (m := polySlope α k φ) hβ₁ hz hz1 hQ0 hQ1 hA
      (hlog _ (min_eq_left h).symm)
    have hF := endModel_le_of_ge (β := α (k + 1) - φ) hz hz1 hG0 (by linarith) (by linarith)
    have hF0 := endModel_nonneg (z := z) hβ₂.le
    rw [habs₁] at hCI₁ ⊢
    rw [abs_le] at hE ⊢
    constructor <;> linarith [hE.1, hE.2]
  · -- the end `β'' → 0`
    have hA' := abs_cot_add_cot_sub_inv_le (G := α (k + 1) - α k) hβ₂ h (by ring) hGπ
    have hA : |polySlope α k φ - 1 / (α (k + 1) - φ)| ≤
        π ^ 2 / 8 + π ^ 2 / ((α (k + 1) - α k) * (π - (α (k + 1) - α k))) := by
      rw [show polySlope α k φ = cos (α (k + 1) - φ) / sin (α (k + 1) - φ) +
        cos (φ - α k) / sin (φ - α k) from add_comm _ _]
      exact hA'
    have hE := abs_end_sub_le (m := polySlope α k φ) hβ₂ hz hz1 hQ0 hQ1 hA
      (hlog _ (min_eq_right h).symm)
    have hF := endModel_le_of_ge (β := φ - α k) hz hz1 hG0 (by linarith) (by linarith)
    have hF0 := endModel_nonneg (z := z) hβ₁.le
    rw [habs₂] at hCI₂ ⊢
    rw [abs_le] at hE ⊢
    constructor <;> linarith [hE.1, hE.2]

end IsPolygon

end KHoles
