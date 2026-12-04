/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.LensCancelBeta

/-!
# Cancellation of the perimeter terms: the remainder of the lens integral

The remainder term of the expansion of `D_L(n)` in `LensCancel.lean` (remark on the
cancellation of the perimeter terms in the follow-up paper on holes in random point sets (in
preparation)) is `O(ln n)` (`lensRem_le`): with `φ'(v) ≤ 4v`, the part `v ≥ 2t` gives at most
`16 t² ln(1/t)` and the part `v < 2t` gives `32 t²`, and `ln(1/t) ≤ ln n + 1/(nt)` reduces the
`t`-integral to Beta integrals. See `LensCancel.lean` for the overview.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace KHoles

/-! ### The remainder -/

/-- `φ'(v) ≤ 4v` for `0 ≤ v < √3/2`. -/
lemma phiD_le {v : ℝ} (hv0 : 0 ≤ v) (hv : v < √3 / 2) : phiD v ≤ 4 * v := by
  have h3 : v ^ 2 < 3 / 4 := by
    have h : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
    nlinarith
  have hs : 1 / 2 ≤ √(1 - v ^ 2) := by
    rw [show (1 / 2 : ℝ) = √((1 / 2) ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by nlinarith)
  rw [phiD, div_le_iff₀ (by linarith)]
  nlinarith

lemma sqrt3_div_two_lt_one : √3 / 2 < 1 := by
  have : √3 < 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [sqrt_sq zero_le_two]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- The remainder kernel `φ'(v) min(s⁴, s³)`, `s² = 2t/v`, is at most `8√2 t^{3/2} v^{-1/2}` for
`v ≤ 2t` and at most `16 t²/v` for `v > 2t`. -/
lemma ofReal_phiD_mul_min_le {t v : ℝ} (ht : 0 < t) (hv0 : 0 < v) (hv : v < √3 / 2) :
    ENNReal.ofReal (phiD v * min (√(2 * t / v) ^ 4) (√(2 * t / v) ^ 3)) ≤
      (Ioc 0 (2 * t)).indicator (fun v => ENNReal.ofReal (8 * √2 * (t * √t) / √v)) v +
        (Ioc (2 * t) 1).indicator (fun v => ENNReal.ofReal (16 * t ^ 2 / v)) v := by
  have hphi := phiD_le hv0.le hv
  have hphi0 := phiD_nonneg hv0.le
  have hs2 : √(2 * t / v) ^ 2 = 2 * t / v := sq_sqrt (by positivity)
  have hsv := sqrt_pos.2 hv0
  rcases le_or_gt v (2 * t) with h | h
  · rw [indicator_of_mem (show v ∈ Ioc 0 (2 * t) from ⟨hv0, h⟩),
      indicator_of_notMem (fun h' : v ∈ Ioc (2 * t) 1 => absurd h'.1 (not_lt.2 h)), add_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    calc phiD v * min (√(2 * t / v) ^ 4) (√(2 * t / v) ^ 3)
        ≤ 4 * v * √(2 * t / v) ^ 3 :=
          mul_le_mul hphi (min_le_right _ _) (by positivity) (by positivity)
      _ = 8 * √2 * (t * √t) / √v := by
          rw [pow_succ, hs2, sqrt_div (by positivity), sqrt_mul (by norm_num)]
          field_simp
          ring
  · rw [indicator_of_notMem (fun h' : v ∈ Ioc 0 (2 * t) => absurd h'.2 (not_le.2 h)),
      indicator_of_mem (show v ∈ Ioc (2 * t) 1 from ⟨h, by linarith [sqrt3_div_two_lt_one]⟩),
      zero_add]
    refine ENNReal.ofReal_le_ofReal ?_
    calc phiD v * min (√(2 * t / v) ^ 4) (√(2 * t / v) ^ 3)
        ≤ 4 * v * √(2 * t / v) ^ 4 :=
          mul_le_mul hphi (min_le_left _ _) (by positivity) (by positivity)
      _ = 16 * t ^ 2 / v := by
          rw [show √(2 * t / v) ^ 4 = (√(2 * t / v) ^ 2) ^ 2 by ring, hs2]
          field_simp
          ring

/-- The `v`-integral of the remainder kernel: at most `32 t² + 16 t² ln(1/t)`. -/
lemma lintegral_phiD_mul_min_le {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∫⁻ v in Ioo (0 : ℝ) (√3 / 2),
        ENNReal.ofReal (phiD v * min (√(2 * t / v) ^ 4) (√(2 * t / v) ^ 3)) ≤
      ENNReal.ofReal (32 * t ^ 2 + 16 * t ^ 2 * log (1 / t)) := by
  have hst := sqrt_pos.2 ht
  have hlog : 0 ≤ log (1 / t) := log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  -- the part `v ≤ 2t`
  have h₁ : ∫⁻ v in Ioc 0 (2 * t), ENNReal.ofReal (8 * √2 * (t * √t) / √v) =
      ENNReal.ofReal (32 * t ^ 2) := by
    rw [lintegral_Ioc_eq_sub_of_hasDerivAt (F := fun v => 16 * √2 * (t * √t) * √v)
      (f := fun v => 8 * √2 * (t * √t) / √v)
      (by linarith) (by fun_prop) (fun v hv => ?_) (fun v _ => by positivity)]
    · congr 1
      rw [sqrt_zero, mul_zero, sub_zero, sqrt_mul (by norm_num)]
      have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
      have ht2 : √t * √t = t := mul_self_sqrt ht.le
      linear_combination (16 * t * √t * √t) * h2 + 32 * t * ht2
    · have hv0 : 0 < v := hv.1
      have := sqrt_pos.2 hv0
      refine ((hasDerivAt_sqrt hv0.ne').const_mul (16 * √2 * (t * √t))).congr_deriv ?_
      rw [mul_one_div, show (16 : ℝ) * √2 * (t * √t) = 2 * (8 * √2 * (t * √t)) by ring,
        mul_div_mul_left _ _ two_ne_zero]
  -- the part `v > 2t`
  have h₂ : ∫⁻ v in Ioc (2 * t) 1, ENNReal.ofReal (16 * t ^ 2 / v) ≤
      ENNReal.ofReal (16 * t ^ 2 * log (1 / t)) := by
    rcases le_or_gt (2 * t) 1 with h | h
    · rw [lintegral_Ioc_eq_sub_of_hasDerivAt (F := fun v => 16 * t ^ 2 * log v)
        (f := fun v => 16 * t ^ 2 / v) h
        (fun v hv => ((continuousAt_log (by linarith [hv.1])).const_mul _).continuousWithinAt)
        (fun v hv => ?_) (fun v hv => div_nonneg (by positivity) (by linarith [hv.1]))]
      · refine ENNReal.ofReal_le_ofReal ?_
        rw [log_one, mul_zero, zero_sub, ← mul_neg, ← log_inv,
          show (2 * t)⁻¹ = 1 / t * (1 / 2) by field_simp]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [log_mul (by positivity) (by norm_num)]
        linarith [log_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      · have hv0 : 0 < v := by linarith [hv.1]
        exact ((hasDerivAt_log hv0.ne').const_mul (16 * t ^ 2)).congr_deriv (div_eq_mul_inv _ _).symm
    · rw [Ioc_eq_empty (by linarith), Measure.restrict_empty, lintegral_zero_measure]
      exact bot_le
  calc ∫⁻ v in Ioo (0 : ℝ) (√3 / 2),
        ENNReal.ofReal (phiD v * min (√(2 * t / v) ^ 4) (√(2 * t / v) ^ 3))
      ≤ ∫⁻ v in Ioo (0 : ℝ) (√3 / 2),
          ((Ioc 0 (2 * t)).indicator (fun v => ENNReal.ofReal (8 * √2 * (t * √t) / √v)) v +
            (Ioc (2 * t) 1).indicator (fun v => ENNReal.ofReal (16 * t ^ 2 / v)) v) :=
        setLIntegral_mono' measurableSet_Ioo fun v hv =>
          ofReal_phiD_mul_min_le ht hv.1 hv.2
    _ ≤ ∫⁻ v, ((Ioc 0 (2 * t)).indicator (fun v => ENNReal.ofReal (8 * √2 * (t * √t) / √v)) v +
            (Ioc (2 * t) 1).indicator (fun v => ENNReal.ofReal (16 * t ^ 2 / v)) v) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (32 * t ^ 2) +
          ∫⁻ v in Ioc (2 * t) 1, ENNReal.ofReal (16 * t ^ 2 / v) := by
        rw [lintegral_add_left ((by fun_prop : Measurable fun v : ℝ =>
            ENNReal.ofReal (8 * √2 * (t * √t) / √v)).indicator measurableSet_Ioc),
          lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioc, h₁]
    _ ≤ ENNReal.ofReal (32 * t ^ 2) + ENNReal.ofReal (16 * t ^ 2 * log (1 / t)) := by gcongr
    _ = ENNReal.ofReal (32 * t ^ 2 + 16 * t ^ 2 * log (1 / t)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- `t² ln(1/t) ≤ t² ln n + t/n` for `0 < t`, `n > 0`. -/
lemma sq_mul_log_inv_le {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    t ^ 2 * log (1 / t) ≤ t ^ 2 * log x + t / x := by
  have h : log (1 / t) = log x + log (1 / (x * t)) := by
    rw [← log_mul hx.ne' (by positivity)]
    congr 1
    field_simp
  have hl := log_le_sub_one_of_pos (show 0 < 1 / (x * t) by positivity)
  rw [h, mul_add]
  have : t ^ 2 * log (1 / (x * t)) ≤ t ^ 2 * (1 / (x * t)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc t ^ 2 * log x + t ^ 2 * log (1 / (x * t)) ≤ t ^ 2 * log x + t ^ 2 * (1 / (x * t)) := by
        linarith
    _ = t ^ 2 * log x + t / x := by field_simp

/-- The remainder term of `D_L(n)`: at most `C (160 + 64 ln n)`. -/
lemma lensRem_le {n : ℕ} (hn : 3 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    3 * (n.choose 3 : ℝ≥0∞) * (4 * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (√3 / 2),
      ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) *
        ENNReal.ofReal (C * min (√(2 * t / v) ^ 4) (√(2 * t / v) ^ 3))) ≤
      ENNReal.ofReal (C * (160 + 64 * log n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  set L := log (n : ℝ)
  -- pointwise in `t`
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (√3 / 2),
      ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) *
        ENNReal.ofReal (C * min (√(2 * t / v) ^ 4) (√(2 * t / v) ^ 3)) ≤
      ENNReal.ofReal (C * (32 + 16 * L)) * ENNReal.ofReal (t ^ 2 * (1 - t) ^ (n - 3)) +
        ENNReal.ofReal (C * (16 / n)) * ENNReal.ofReal (t * (1 - t) ^ (n - 3)) := by
    intro t ht
    have ha : 0 ≤ (1 - t) ^ (n - 3) := pow_nonneg (by linarith [ht.2]) _
    have hca : 0 ≤ C * (1 - t) ^ (n - 3) := mul_nonneg hC ha
    have hlt : 0 ≤ log (1 / t) := log_nonneg (by rw [le_div_iff₀ ht.1]; linarith [ht.2])
    calc ∫⁻ v in Ioo (0 : ℝ) (√3 / 2), ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) *
          ENNReal.ofReal (C * min (√(2 * t / v) ^ 4) (√(2 * t / v) ^ 3))
        = ∫⁻ v in Ioo (0 : ℝ) (√3 / 2), ENNReal.ofReal (C * (1 - t) ^ (n - 3)) *
            ENNReal.ofReal (phiD v * min (√(2 * t / v) ^ 4) (√(2 * t / v) ^ 3)) :=
          setLIntegral_congr_fun measurableSet_Ioo fun v hv => by
            have := phiD_nonneg hv.1.le
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hca]
            congr 1
            ring
      _ = ENNReal.ofReal (C * (1 - t) ^ (n - 3)) * ∫⁻ v in Ioo (0 : ℝ) (√3 / 2),
            ENNReal.ofReal (phiD v * min (√(2 * t / v) ^ 4) (√(2 * t / v) ^ 3)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C * (1 - t) ^ (n - 3)) *
            ENNReal.ofReal (32 * t ^ 2 + 16 * t ^ 2 * log (1 / t)) := by
          exact mul_le_mul_right (lintegral_phiD_mul_min_le ht.1 ht.2) _
      _ ≤ ENNReal.ofReal (C * (1 - t) ^ (n - 3)) *
            ENNReal.ofReal (32 * t ^ 2 + 16 * (t ^ 2 * L + t / n)) := by
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          linarith [sq_mul_log_inv_le ht.1 hn0]
      _ = _ := by
          have := ht.1
          rw [← ENNReal.ofReal_mul hca, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
          congr 1
          ring
  have hB3 := lintegral_beta_three (m := n - 2) (by omega)
  have hB2 := lintegral_beta_two (m := n - 2) (by omega)
  rw [show n - 2 - 1 = n - 3 by omega] at hB3 hB2
  have hm1 : Measurable fun t : ℝ =>
      ENNReal.ofReal (C * (16 / n)) * ENNReal.ofReal (t * (1 - t) ^ (n - 3)) := by fun_prop
  have hint : ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (√3 / 2),
      ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) *
        ENNReal.ofReal (C * min (√(2 * t / v) ^ 4) (√(2 * t / v) ^ 3)) ≤
      ENNReal.ofReal (C * (32 + 16 * L) * (2 / (((n - 2 : ℕ) : ℝ) * ((n - 2 : ℕ) + 1) *
        ((n - 2 : ℕ) + 2))) + C * (16 / n) * (1 / (((n - 2 : ℕ) : ℝ) * ((n - 2 : ℕ) + 1)))) := by
    refine (setLIntegral_mono' measurableSet_Ioo hpt).trans (le_of_eq ?_)
    rw [lintegral_add_right _ hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hB3, hB2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (mul_le_mul_right (mul_le_mul_right hint 4) _).trans (le_of_eq ?_)
  have hpref := lensChoose_pref hn
  have hn2 : ((n - 2 : ℕ) : ℝ) + 2 = n := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hD : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) + 1) := by
    have : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 2)
    positivity
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
    show (3 : ℝ≥0∞) * (n.choose 3 : ℝ≥0∞) = ENNReal.ofReal (3 * n.choose 3) by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; simp,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_iff hD.ne'] at hpref
  have hN : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 2)
  set N : ℝ := ((n - 2 : ℕ) : ℝ)
  have hc3 : (n.choose 3 : ℝ) = (N + 2) * (N * (N + 1)) / 6 := by
    rw [← hn2] at hpref; linarith
  have h0 : N ≠ 0 := by positivity
  have h1 : N + 1 ≠ 0 := by positivity
  have h2 : N + 2 ≠ 0 := by positivity
  rw [hc3, ← hn2]
  field_simp
  ring

end KHoles
