/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ErrDefs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The `v`-integrals of the lens term (Lemma "mellin")

With `φ = phiL` (`φ(u) = 2 - 2√(1 - u²)` on `[0, √3/2]`, `φ = 1` beyond), the derivative
`φ'(v) = phiD v = 2 v / √(1 - v²)` on `(0, √3/2)` satisfies
* `φ(u) = ∫_0^{√3/2} 1[v < u] φ'(v) dv` for `u ≥ 0` (`ofReal_phiL_eq_lintegral`),
* `∫ φ' = 1` (`lintegral_phiD`), `∫ φ'(v)/v dv = 2π/3` (`lintegral_phiD_div`),
* `∫ φ'(v) v^(-3/2) dv = (3/2) ∫_0^∞ φ(u) u^(-5/2) du` (`lintegral_phiD_rpow`).

Proof idea: the fundamental theorem of calculus on `[0, a]`, `a ≤ √3/2` (where
`1 - v² ≥ 1/4`, so all integrands are continuous), with antiderivatives `-2√(1 - v²)` and
`2 arcsin v`, transferred to lintegrals by `ofReal_integral_eq_lintegral_ofReal`; the last
identity is Tonelli (`lintegral_lintegral_swap`) with `∫_v^∞ u^(-5/2) du = (2/3) v^(-3/2)`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-- `φ'(v) = 2 v / √(1 - v²)` on `(0, √3/2)`. -/
noncomputable def phiD (v : ℝ) : ℝ := 2 * v / Real.sqrt (1 - v ^ 2)

lemma measurable_phiD : Measurable phiD := by
  unfold phiD; fun_prop

lemma phiD_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ phiD v :=
  div_nonneg (mul_nonneg zero_le_two hv) (Real.sqrt_nonneg _)

private lemma sq_le_of_mem_Icc {a x : ℝ} (ha : a ≤ Real.sqrt 3 / 2) (hx : x ∈ Icc 0 a) :
    x ^ 2 ≤ 3 / 4 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have := pow_le_pow_left₀ hx.1 (hx.2.trans ha) 2
  nlinarith

private lemma one_sub_sq_pos {a x : ℝ} (ha : a ≤ Real.sqrt 3 / 2) (hx : x ∈ Icc 0 a) :
    0 < 1 - x ^ 2 := by
  have := sq_le_of_mem_Icc ha hx; linarith

/-- FTC on `[0, a]` in lintegral form. -/
private lemma lintegral_Ioo_eq_sub {F f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hderiv : ∀ x ∈ Icc 0 a, HasDerivAt F (f x) x) (hcont : ContinuousOn f (Icc 0 a))
    (hnn : ∀ x ∈ Ioo 0 a, 0 ≤ f x) :
    ∫⁻ v in Ioo 0 a, ENNReal.ofReal (f v) = ENNReal.ofReal (F a - F 0) := by
  have hint : IntegrableOn f (Icc 0 a) := hcont.integrableOn_compact isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo hnn)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_eq_sub_of_hasDerivAt]
  · intro x hx
    rw [uIcc_of_le ha] at hx
    exact hderiv x hx
  · exact hcont.intervalIntegrable_of_Icc ha

private lemma continuousOn_phiD {a : ℝ} (ha : a ≤ Real.sqrt 3 / 2) :
    ContinuousOn phiD (Icc 0 a) := by
  refine (continuousOn_const.mul continuousOn_id).div
    (by fun_prop : Continuous fun v : ℝ => Real.sqrt (1 - v ^ 2)).continuousOn ?_
  intro x hx
  exact (Real.sqrt_pos.2 (one_sub_sq_pos ha hx)).ne'

private lemma hasDerivAt_phiD_anti {x : ℝ} (hx : 0 < 1 - x ^ 2) :
    HasDerivAt (fun v => -2 * Real.sqrt (1 - v ^ 2)) (phiD x) x := by
  have h := (((hasDerivAt_pow 2 x).const_sub 1).sqrt hx.ne').const_mul (-2)
  have hs : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  unfold phiD
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  field_simp

/-- `∫_0^a φ' = 2 - 2√(1 - a²)` for `0 ≤ a ≤ √3/2`. -/
lemma lintegral_phiD_Ioo {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.sqrt 3 / 2) :
    ∫⁻ v in Ioo 0 a, ENNReal.ofReal (phiD v) =
      ENNReal.ofReal (2 - 2 * Real.sqrt (1 - a ^ 2)) := by
  rw [lintegral_Ioo_eq_sub ha0 (fun x hx => hasDerivAt_phiD_anti (one_sub_sq_pos ha hx))
    (continuousOn_phiD ha)]
  · congr 1; simp; ring
  · exact fun x hx => phiD_nonneg hx.1.le

private lemma sqrt_one_sub_sqrt3_sq : Real.sqrt (1 - (Real.sqrt 3 / 2) ^ 2) = 1 / 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [show 1 - (Real.sqrt 3 / 2) ^ 2 = (1 / 2) ^ 2 by rw [div_pow, h3]; norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem ofReal_phiL_eq_lintegral {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal (phiL u) = ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2),
      (Iio u).indicator (fun v => ENNReal.ofReal (phiD v)) v := by
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hset : Iio u ∩ Ioo 0 (Real.sqrt 3 / 2) = Ioo 0 (min u (Real.sqrt 3 / 2)) := by
    ext v; simp only [mem_inter_iff, mem_Iio, mem_Ioo, lt_min_iff]; tauto
  have hc : 0 ≤ Real.sqrt 3 / 2 := by positivity
  rw [hset, lintegral_phiD_Ioo (le_min hu hc) (min_le_right _ _)]
  unfold phiL
  split_ifs with h
  · rw [min_eq_left h]
  · rw [min_eq_right (not_le.1 h).le, sqrt_one_sub_sqrt3_sq]; norm_num

theorem lintegral_phiD :
    ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2), ENNReal.ofReal (phiD v) = 1 := by
  rw [lintegral_phiD_Ioo (by positivity) le_rfl, sqrt_one_sub_sqrt3_sq]; norm_num

theorem lintegral_phiD_div :
    ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2), ENNReal.ofReal (phiD v / v) =
      ENNReal.ofReal (2 * Real.pi / 3) := by
  set c := Real.sqrt 3 / 2
  have hc : 0 ≤ c := by positivity
  have hpos : ∀ x ∈ Icc 0 c, 0 < Real.sqrt (1 - x ^ 2) :=
    fun x hx => Real.sqrt_pos.2 (one_sub_sq_pos le_rfl hx)
  rw [setLIntegral_congr_fun measurableSet_Ioo
    (g := fun v => ENNReal.ofReal (2 * (1 / Real.sqrt (1 - v ^ 2)))) (fun v hv => by
      simp only [phiD]
      congr 1
      field_simp [hv.1.ne'])]
  rw [lintegral_Ioo_eq_sub (F := fun v => 2 * Real.arcsin v) hc]
  · congr 1
    have h : Real.arcsin c = Real.pi / 3 :=
      Real.arcsin_eq_of_sin_eq Real.sin_pi_div_three
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [h, Real.arcsin_zero]; ring
  · intro x hx
    have hx2 := one_sub_sq_pos le_rfl hx
    refine (Real.hasDerivAt_arcsin ?_ ?_).const_mul 2
    · intro h; subst h; linarith [hx.1]
    · intro h; subst h; norm_num at hx2
  · refine continuousOn_const.mul (continuousOn_const.div
      (by fun_prop : Continuous fun v : ℝ => Real.sqrt (1 - v ^ 2)).continuousOn
      (fun x hx => (hpos x hx).ne'))
  · intro x hx
    exact mul_nonneg (by norm_num) (one_div_nonneg.2 (hpos x (Ioo_subset_Icc_self hx)).le)

/-- `∫_v^∞ u^(-5/2) du = (2/3) v^(-3/2)` for `v > 0`. -/
private lemma lintegral_Ioi_rpow_five_halves {v : ℝ} (hv : 0 < v) :
    ∫⁻ u in Ioi v, ENNReal.ofReal (u ^ (-(5 / 2 : ℝ))) =
      ENNReal.ofReal (2 / 3 * v ^ (-(3 / 2 : ℝ))) := by
  have ha : -(5 / 2 : ℝ) < -1 := by norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt ha hv)
    (ae_restrict_of_forall_mem measurableSet_Ioi
      (fun u hu => Real.rpow_nonneg (hv.trans hu).le _)),
    integral_Ioi_rpow_of_lt ha hv]
  congr 1
  rw [show -(5 / 2 : ℝ) + 1 = -(3 / 2) by norm_num]
  ring

theorem lintegral_phiD_rpow :
    ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2), ENNReal.ofReal (phiD v * v ^ (-(3 / 2 : ℝ))) =
      3 / 2 * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (phiL u * u ^ (-(5 / 2 : ℝ))) := by
  set c := Real.sqrt 3 / 2
  set g : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (phiD v)
  set h : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (u ^ (-(5 / 2 : ℝ)))
  have hg : Measurable g := measurable_phiD.ennreal_ofReal
  have hh : Measurable h := by
    simp only [h]; fun_prop
  -- expand `φ(u)` and swap the integrals
  have h1 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (phiL u * u ^ (-(5 / 2 : ℝ))) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioo 0 c, (Iio u).indicator g v * h u := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    rw [ENNReal.ofReal_mul' (Real.rpow_nonneg (le_of_lt hu) _),
      ofReal_phiL_eq_lintegral (le_of_lt hu), ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hf : AEMeasurable (Function.uncurry fun u v => (Iio u).indicator g v * h u)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo 0 c))) := by
    have : (Function.uncurry fun u v => (Iio u).indicator g v * h u) =
        fun p : ℝ × ℝ => {q : ℝ × ℝ | q.2 < q.1}.indicator (fun q => g q.2) p * h p.1 := by
      funext p; rfl
    rw [this]
    exact (((hg.comp measurable_snd).indicator
      (measurableSet_lt measurable_snd measurable_fst)).mul (hh.comp measurable_fst)).aemeasurable
  have h32 : (3 / 2 : ℝ≥0∞) * ENNReal.ofReal (2 / 3) = 1 := by
    rw [show (3 / 2 : ℝ≥0∞) = ENNReal.ofReal (3 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [h1, lintegral_lintegral_swap hf, ← lintegral_const_mul' _ _ (ENNReal.div_ne_top (by norm_num) (by norm_num))]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun v hv => ?_)
  have hind : ∀ u, (Iio u).indicator g v * h u = (Ioi v).indicator (fun u => g v * h u) u := by
    intro u
    simp only [indicator_apply, mem_Iio, mem_Ioi]
    split_ifs <;> simp
  simp_rw [hind]
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.2 (Ioi_subset_Ioi hv.1.le), lintegral_const_mul _ hh,
    lintegral_Ioi_rpow_five_halves hv.1, ENNReal.ofReal_mul' (Real.rpow_nonneg hv.1.le _),
    ENNReal.ofReal_mul (by norm_num),
    show (3 / 2 : ℝ≥0∞) * (g v * (ENNReal.ofReal (2 / 3) * ENNReal.ofReal (v ^ (-(3 / 2 : ℝ))))) =
      (3 / 2 * ENNReal.ofReal (2 / 3)) * (g v * ENNReal.ofReal (v ^ (-(3 / 2 : ℝ)))) by ring,
    h32, one_mul]

end KHoles
