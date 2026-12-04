/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib

/-!
# Beta integrals for the lens term

The Beta integrals `B(2, m) = 1/(m(m+1))` and `B(3, m) = 2/(m(m+1)(m+2))` as lintegrals over
`(0, 1)`, and the bound `B(5/2, m) ≤ √(B(2, m) B(3, m)) = √2/(m(m+1)√(m+2))`.

Proof idea: the lintegral of a nonnegative continuous function over `(0, 1)` is the `ofReal`
of its interval integral over `[0, 1]`; after the substitution `s = 1 - t` the integrands are
polynomials `(1 - s) s^n` and `(1 - s)^2 s^n`, integrated by `integral_pow`. For `B(5/2, m)` we
use the pointwise AM-GM bound `t^{3/2} ≤ (λ t + t²/λ)/2` with `λ = √2/√(m+2)` instead of
Cauchy–Schwarz.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-- The lintegral over `(0, 1)` of a continuous function, nonnegative on `(0, 1)`, is the
`ofReal` of its interval integral. -/
private lemma lintegral_Ioo_ofReal_eq {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f t) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (f t) = ENNReal.ofReal (∫ t in (0 : ℝ)..1, f t) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal ((hf.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall h0))]

/-- `∫₀¹ g(t) (1 - t)^n dt = ∫₀¹ g(1 - s) s^n ds`. -/
private lemma integral_mul_one_sub_pow (g : ℝ → ℝ) (n : ℕ) :
    ∫ t in (0 : ℝ)..1, g t * (1 - t) ^ n = ∫ s in (0 : ℝ)..1, g (1 - s) * s ^ n := by
  simpa using intervalIntegral.integral_comp_sub_left (fun s => g (1 - s) * s ^ n) (1 : ℝ)
    (a := 0) (b := 1)

theorem integral_beta_two_nat (n : ℕ) :
    ∫ t in (0 : ℝ)..1, t * (1 - t) ^ n = 1 / (((n : ℝ) + 1) * (n + 2)) := by
  rw [integral_mul_one_sub_pow (fun t => t)]
  have h : ∀ s : ℝ, (1 - s) * s ^ n = s ^ n - s ^ (n + 1) := fun s => by ring
  simp only [h]
  rw [intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_pow _)
    (intervalIntegral.intervalIntegrable_pow _), integral_pow, integral_pow]
  simp
  field_simp
  ring

theorem integral_beta_three_nat (n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) ^ n = 2 / (((n : ℝ) + 1) * (n + 2) * (n + 3)) := by
  rw [integral_mul_one_sub_pow (fun t => t ^ 2)]
  have h : ∀ s : ℝ, (1 - s) ^ 2 * s ^ n = s ^ n - 2 * s ^ (n + 1) + s ^ (n + 2) :=
    fun s => by ring
  simp only [h]
  have hp : ∀ k : ℕ, IntervalIntegrable (fun s : ℝ => s ^ k) volume 0 1 :=
    fun k => intervalIntegral.intervalIntegrable_pow k
  rw [intervalIntegral.integral_add ((hp n).sub ((hp (n + 1)).const_mul 2)) (hp (n + 2)),
    intervalIntegral.integral_sub (hp n) ((hp (n + 1)).const_mul 2),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  simp
  field_simp
  ring

private lemma beta_nonneg (k n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ t ^ k * (1 - t) ^ n :=
  mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg (sub_nonneg.2 ht.2.le) _)

private lemma beta_nonneg_one (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ t * (1 - t) ^ n := by
  simpa using beta_nonneg 1 n ht

theorem lintegral_beta_two {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t * (1 - t) ^ (m - 1)) =
      ENNReal.ofReal (1 / ((m : ℝ) * (m + 1))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, lintegral_Ioo_ofReal_eq (by fun_prop) fun _ => beta_nonneg_one n,
    integral_beta_two_nat]
  congr 1
  push_cast
  ring

theorem lintegral_beta_three {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ 2 * (1 - t) ^ (m - 1)) =
      ENNReal.ofReal (2 / ((m : ℝ) * (m + 1) * (m + 2))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, lintegral_Ioo_ofReal_eq (by fun_prop) fun _ => beta_nonneg 2 n,
    integral_beta_three_nat]
  congr 1
  push_cast
  ring

/-- Pointwise AM-GM: `t^{3/2} ≤ c t + d t²` for `t ≥ 0`, `d ≥ 0`, `4 c d = 1`. -/
private lemma rpow_three_halves_le {t c d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (hcd : 4 * c * d = 1) :
    t ^ (3 / 2 : ℝ) ≤ c * t + d * t ^ 2 := by
  have h32 : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' ht (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hs := Real.sq_sqrt ht
  have key : c * t + d * t ^ 2 - t * Real.sqrt t = d * (t - 2 * c * Real.sqrt t) ^ 2 := by
    linear_combination (t * Real.sqrt t - c * Real.sqrt t ^ 2) * hcd - c * hs
  rw [h32, ← sub_nonneg, key]
  positivity

theorem lintegral_beta_five_halves_le {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (3 / 2 : ℝ) * (1 - t) ^ (m - 1)) ≤
      ENNReal.ofReal (Real.sqrt 2 / ((m : ℝ) * (m + 1) * Real.sqrt (m + 2))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set a := Real.sqrt 2
  set b := Real.sqrt ((m : ℝ) + 2)
  have ha : 0 < a := by positivity
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb2 : b ^ 2 = (m : ℝ) + 2 := Real.sq_sqrt (by positivity)
  -- AM-GM weights `c = λ/2`, `d = 1/(2λ)` with `λ = √2/√(m+2)`
  set c := a / (2 * b)
  set d := a * b / 4
  have hc : 0 ≤ c := by positivity
  have hd : 0 ≤ d := by positivity
  have hcd : 4 * c * d = 1 := by
    have : 4 * c * d = a ^ 2 / 2 := by simp only [c, d]; field_simp
    rw [this, ha2]; norm_num
  have hf2 : Measurable fun t : ℝ => ENNReal.ofReal (t * (1 - t) ^ (m - 1)) := by fun_prop
  have hf3 : Measurable fun t : ℝ => ENNReal.ofReal (t ^ 2 * (1 - t) ^ (m - 1)) := by fun_prop
  calc ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (3 / 2 : ℝ) * (1 - t) ^ (m - 1))
      ≤ ∫⁻ t in Ioo (0 : ℝ) 1, (ENNReal.ofReal c * ENNReal.ofReal (t * (1 - t) ^ (m - 1))
          + ENNReal.ofReal d * ENNReal.ofReal (t ^ 2 * (1 - t) ^ (m - 1))) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        have h2 := beta_nonneg_one (m - 1) ht
        have h3 := beta_nonneg 2 (m - 1) ht
        rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hd,
          ← ENNReal.ofReal_add (mul_nonneg hc h2) (mul_nonneg hd h3)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_right (rpow_three_halves_le ht.1.le hd hcd)
          (pow_nonneg (sub_nonneg.2 ht.2.le) (m - 1))
        exact this.trans_eq (by ring)
    _ = ENNReal.ofReal (c * (1 / ((m : ℝ) * (m + 1)))
          + d * (2 / ((m : ℝ) * (m + 1) * (m + 2)))) := by
        rw [lintegral_add_left (hf2.const_mul _), lintegral_const_mul _ hf2,
          lintegral_const_mul _ hf3, lintegral_beta_two hm, lintegral_beta_three hm,
          ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hd,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = ENNReal.ofReal (a / ((m : ℝ) * (m + 1) * b)) := by
        congr 1
        simp only [c, d]
        rw [← hb2]
        field_simp
        ring

end KHoles
