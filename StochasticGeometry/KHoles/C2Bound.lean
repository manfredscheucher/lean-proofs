/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ErrDefs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bounds on `c₂ = ∫_0^∞ φ(u) u^(-5/2) du`

`c₂` is finite, nonnegative and
`c₂ ≤ 2.785` (true value `≈ 2.7812`).

Proof idea. Split `(0, ∞)` at `a = √3/2`.
* On `(a, ∞)`, `φ = 1` and `∫_a^∞ u^(-5/2) = (2/3) a^(-3/2)`.
* On `(0, a]`, with `x = u² ≤ 3/4`, `φ(u) = 2 - 2√(1-x) ≤ 2 x P(x)` for the polynomial
  `P(x) = 1/2 + x/8 + x²/16 + 5x³/128 + 3x⁴/40` (a truncated power series of
  `1/(1+√(1-x))` with enlarged last coefficient). Indeed `(1 - xP)² - (1 - x) = x⁵ q(x)` with
  `q ≤ 0` on `[0, 3/4]`. Hence the integrand is at most
  `u^(-1/2) + u^(3/2)/4 + u^(7/2)/8 + 5u^(11/2)/64 + 3u^(15/2)/20`, integrated with
  `integral_rpow`.
With `b = √a` (so `b⁴ = 3/4`) every term is a rational multiple of `b`; the total is
`S b` with `S = 60901831/20367360 ≈ 2.9902`, and `b ≤ 0.931` gives `S b ≤ 2.785`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-- The pointwise bound `φ(u) ≤ 2 u² P(u²)` on `[0, √3/2]`. -/
private lemma c2b_phiL_le {u : ℝ} (hu0 : 0 ≤ u) (hua : u ≤ Real.sqrt 3 / 2) :
    phiL u ≤ u ^ 2 + u ^ 4 / 4 + u ^ 6 / 8 + 5 * u ^ 8 / 64 + 3 * u ^ 10 / 20 := by
  rw [phiL, if_pos hua]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set x := u ^ 2 with hxdef
  have hx0 : 0 ≤ x := sq_nonneg u
  have hx : x ≤ 3 / 4 := by
    have := pow_le_pow_left₀ hu0 hua 2
    rw [div_pow, h3] at this
    linarith
  set P := 1 / 2 + x / 8 + x ^ 2 / 16 + 5 * x ^ 3 / 128 + 3 * x ^ 4 / 40 with hP
  have hpow : ∀ k : ℕ, x ^ (k + 1) ≤ (3 / 4) ^ k * x := fun k => by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx k) hx0
  have h2 := hpow 1
  have h3' := hpow 2
  have h4 := hpow 3
  have h5 := hpow 4
  have hq : -61 / 640 + 227 / 2560 * x + 121 / 5120 * x ^ 2 + 893 / 81920 * x ^ 3 +
      3 / 512 * x ^ 4 + 9 / 1600 * x ^ 5 ≤ 0 := by
    norm_num at h2 h3' h4 h5
    linarith
  have hsq : (1 - x * P) ^ 2 ≤ 1 - x := by
    have hid : (1 - x * P) ^ 2 - (1 - x) = x ^ 5 * (-61 / 640 + 227 / 2560 * x +
        121 / 5120 * x ^ 2 + 893 / 81920 * x ^ 3 + 3 / 512 * x ^ 4 + 9 / 1600 * x ^ 5) := by
      rw [hP]; ring
    have := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx0 5) hq
    linarith
  have hxP : 0 ≤ 1 - x * P := by
    norm_num at h2 h3' h4 h5
    have : x * P = x / 2 + x ^ 2 / 8 + x ^ 3 / 16 + 5 * x ^ 4 / 128 + 3 * x ^ 5 / 40 := by
      rw [hP]; ring
    nlinarith
  have hle : 1 - x * P ≤ Real.sqrt (1 - x) := (Real.le_sqrt hxP (by linarith)).2 hsq
  have e : u ^ 2 + u ^ 4 / 4 + u ^ 6 / 8 + 5 * u ^ 8 / 64 + 3 * u ^ 10 / 20 = 2 * (x * P) := by
    rw [hP, hxdef]; ring
  rw [e]
  linarith

/-- `u^m u^(-5/2) = u^s` for `u > 0` and `m - 5/2 = s`. -/
private lemma c2b_pow_mul {u : ℝ} (hu : 0 < u) (m : ℕ) {s : ℝ} (hs : (m : ℝ) - 5 / 2 = s) :
    u ^ m * u ^ (-(5 / 2 : ℝ)) = u ^ s := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hu, ← hs, sub_eq_add_neg]

/-- The majorant of the integrand on `(0, √3/2]`. -/
private noncomputable def c2bMaj (u : ℝ) : ℝ :=
  u ^ (-1 / 2 : ℝ) + 1 / 4 * u ^ (3 / 2 : ℝ) + 1 / 8 * u ^ (7 / 2 : ℝ) +
    5 / 64 * u ^ (11 / 2 : ℝ) + 3 / 20 * u ^ (15 / 2 : ℝ)

private lemma c2b_le_maj {u : ℝ} (hu : 0 < u) (hua : u ≤ Real.sqrt 3 / 2) :
    phiL u * u ^ (-(5 / 2 : ℝ)) ≤ c2bMaj u := by
  have h := mul_le_mul_of_nonneg_right (c2b_phiL_le hu.le hua)
    (Real.rpow_nonneg hu.le (-(5 / 2 : ℝ)))
  have e : (u ^ 2 + u ^ 4 / 4 + u ^ 6 / 8 + 5 * u ^ 8 / 64 + 3 * u ^ 10 / 20) *
      u ^ (-(5 / 2 : ℝ)) = c2bMaj u := by
    rw [c2bMaj, ← c2b_pow_mul hu 2 (s := -1 / 2) (by norm_num),
      ← c2b_pow_mul hu 4 (s := 3 / 2) (by norm_num), ← c2b_pow_mul hu 6 (s := 7 / 2) (by norm_num),
      ← c2b_pow_mul hu 8 (s := 11 / 2) (by norm_num),
      ← c2b_pow_mul hu 10 (s := 15 / 2) (by norm_num)]
    ring
  linarith

/-- `∫_0^a u^(2n - 1/2) = (3/4)^n b / (2n + 1/2)` for `a = √3/2`, `b = √a`. -/
private lemma c2b_int_rpow (n : ℕ) {s : ℝ} (hs : s = 2 * n - 1 / 2) :
    ∫ u in (0 : ℝ)..Real.sqrt 3 / 2, u ^ s =
      (3 / 4) ^ n * Real.sqrt (Real.sqrt 3 / 2) / (2 * n + 1 / 2) := by
  have ha : 0 < Real.sqrt 3 / 2 := by positivity
  have ha2 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs1 : s + 1 = ((2 * n : ℕ) : ℝ) + 1 / 2 := by rw [hs]; push_cast; ring
  have hpos : 0 < s + 1 := by rw [hs1]; positivity
  rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow hpos.ne', sub_zero, hs1,
    Real.rpow_add ha, Real.rpow_natCast, pow_mul, ha2, ← Real.sqrt_eq_rpow]
  push_cast
  ring

private lemma c2b_ii {s : ℝ} (hs : -1 < s) :
    IntervalIntegrable (fun u : ℝ => u ^ s) volume 0 (Real.sqrt 3 / 2) :=
  intervalIntegral.intervalIntegrable_rpow' hs

private lemma c2b_int_maj :
    ∫ u in (0 : ℝ)..Real.sqrt 3 / 2, c2bMaj u =
      Real.sqrt (Real.sqrt 3 / 2) * (2 + 3 / 40 + 1 / 64 + 135 / 26624 + 243 / 43520) := by
  have hA := c2b_ii (s := -1 / 2) (by norm_num)
  have hB := (c2b_ii (s := 3 / 2) (by norm_num)).const_mul (1 / 4)
  have hC := (c2b_ii (s := 7 / 2) (by norm_num)).const_mul (1 / 8)
  have hD := (c2b_ii (s := 11 / 2) (by norm_num)).const_mul (5 / 64)
  have hE := (c2b_ii (s := 15 / 2) (by norm_num)).const_mul (3 / 20)
  unfold c2bMaj
  rw [intervalIntegral.integral_add (((hA.add hB).add hC).add hD) hE,
    intervalIntegral.integral_add ((hA.add hB).add hC) hD,
    intervalIntegral.integral_add (hA.add hB) hC, intervalIntegral.integral_add hA hB,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    c2b_int_rpow 0 (by norm_num), c2b_int_rpow 1 (by norm_num), c2b_int_rpow 2 (by norm_num),
    c2b_int_rpow 3 (by norm_num), c2b_int_rpow 4 (by norm_num)]
  push_cast
  ring

/-- The part of the integral over `(0, √3/2]`. -/
private lemma c2b_lint_Ioc :
    ∫⁻ u in Ioc 0 (Real.sqrt 3 / 2), ENNReal.ofReal (phiL u * u ^ (-(5 / 2 : ℝ))) ≤
      ENNReal.ofReal (Real.sqrt (Real.sqrt 3 / 2) *
        (2 + 3 / 40 + 1 / 64 + 135 / 26624 + 243 / 43520)) := by
  have ha : 0 ≤ Real.sqrt 3 / 2 := by positivity
  have hint : IntegrableOn c2bMaj (Ioc 0 (Real.sqrt 3 / 2)) := by
    have h : IntervalIntegrable c2bMaj volume 0 (Real.sqrt 3 / 2) :=
      ((((c2b_ii (s := -1 / 2) (by norm_num)).add
        ((c2b_ii (s := 3 / 2) (by norm_num)).const_mul (1 / 4))).add
        ((c2b_ii (s := 7 / 2) (by norm_num)).const_mul (1 / 8))).add
        ((c2b_ii (s := 11 / 2) (by norm_num)).const_mul (5 / 64))).add
        ((c2b_ii (s := 15 / 2) (by norm_num)).const_mul (3 / 20))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).1 h
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 (Real.sqrt 3 / 2))] c2bMaj := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have h0 := hu.1.le
    unfold c2bMaj
    positivity
  calc ∫⁻ u in Ioc 0 (Real.sqrt 3 / 2), ENNReal.ofReal (phiL u * u ^ (-(5 / 2 : ℝ)))
      ≤ ∫⁻ u in Ioc 0 (Real.sqrt 3 / 2), ENNReal.ofReal (c2bMaj u) :=
        setLIntegral_mono' measurableSet_Ioc fun u hu =>
          ENNReal.ofReal_le_ofReal (c2b_le_maj hu.1 hu.2)
    _ = ENNReal.ofReal (∫ u in Ioc 0 (Real.sqrt 3 / 2), c2bMaj u) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = _ := by rw [← intervalIntegral.integral_of_le ha, c2b_int_maj]

/-- The part of the integral over `(√3/2, ∞)`. -/
private lemma c2b_lint_Ioi :
    ∫⁻ u in Ioi (Real.sqrt 3 / 2), ENNReal.ofReal (phiL u * u ^ (-(5 / 2 : ℝ))) =
      ENNReal.ofReal (Real.sqrt (Real.sqrt 3 / 2) * (8 / 9)) := by
  have ha : 0 < Real.sqrt 3 / 2 := by positivity
  have ha2 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [setLIntegral_congr_fun measurableSet_Ioi
      (g := fun u => ENNReal.ofReal (u ^ (-(5 / 2 : ℝ)))) fun u hu => by
        simp only [phiL, if_neg (not_le.2 (mem_Ioi.1 hu)), one_mul],
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) ha)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact Real.rpow_nonneg (ha.trans (mem_Ioi.1 hu)).le _),
    integral_Ioi_rpow_of_lt (by norm_num) ha]
  congr 1
  -- `a^(-3/2) = a^(1/2) / a^2 = (4/3) b`
  have e : (Real.sqrt 3 / 2) ^ (-(5 / 2 : ℝ) + 1) * (Real.sqrt 3 / 2) ^ (2 : ℕ) =
      Real.sqrt (Real.sqrt 3 / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha, Real.sqrt_eq_rpow (Real.sqrt 3 / 2)]
    congr 1
    norm_num
  rw [ha2] at e
  have e' : (Real.sqrt 3 / 2) ^ (-(5 / 2 : ℝ) + 1) = 4 / 3 * Real.sqrt (Real.sqrt 3 / 2) := by
    linarith
  rw [e']
  norm_num
  ring

/-- `b = √(√3/2) ≤ 0.931` (`b⁴ = 3/4`). -/
private lemma c2b_b_le : Real.sqrt (Real.sqrt 3 / 2) ≤ 931 / 1000 := by
  have hb0 := Real.sqrt_nonneg (Real.sqrt 3 / 2)
  have hb2 : Real.sqrt (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 / 2 :=
    Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb4 : Real.sqrt (Real.sqrt 3 / 2) ^ 4 = 3 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hb2, div_pow, h3]; norm_num
  by_contra h
  have := pow_lt_pow_left₀ (not_le.1 h) (by norm_num) (n := 4) (by norm_num)
  rw [hb4] at this
  norm_num at this

/-- The sharp bound `∫ φ(u) u^(-5/2) ≤ 2.785`. -/
private lemma c2b_lint_le :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (phiL u * u ^ (-(5 / 2 : ℝ))) ≤
      ENNReal.ofReal (2785 / 1000) := by
  have ha : 0 ≤ Real.sqrt 3 / 2 := by positivity
  have hb0 := Real.sqrt_nonneg (Real.sqrt 3 / 2)
  rw [← Ioc_union_Ioi_eq_Ioi ha, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    c2b_lint_Ioi]
  refine (add_le_add c2b_lint_Ioc le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := c2b_b_le
  nlinarith

theorem lintegral_c2_ne_top :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (phiL u * u ^ (-(5 / 2 : ℝ))) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top c2b_lint_le

theorem c2_eq : ENNReal.ofReal c2 =
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (phiL u * u ^ (-(5 / 2 : ℝ))) :=
  ENNReal.ofReal_toReal lintegral_c2_ne_top

theorem c2_nonneg : 0 ≤ c2 := ENNReal.toReal_nonneg

/-- `c₂ ≤ 2.785` (needed for the constant `140` in the error-term theorem). -/
theorem c2_le : c2 ≤ 2785 / 1000 :=
  ENNReal.toReal_le_of_le_ofReal (by norm_num) c2b_lint_le

end KHoles
