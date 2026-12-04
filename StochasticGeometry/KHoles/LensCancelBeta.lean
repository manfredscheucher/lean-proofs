/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.LensBounds
import KHoles.SmoothModel

/-!
# Cancellation of the perimeter terms: the Beta integral `B(5/2, n-2)`

The cubic term of the expansion of `D_L(n)` in `LensCancel.lean` (remark on the cancellation of
the perimeter terms in the follow-up paper on holes in random point sets (in preparation)) is a
multiple of `binom(n,3) B(5/2, n-2)` (`lintegral_beta_five_halves`), and
`|binom(n,3) B(5/2, n-2) - (√π/8) √n| ≤ 1` (`choose_mul_beta_sub_le`), by the Gautschi-type
bounds `1/x ≤ (Γ(x)/Γ(x+1/2))² ≤ (x+1/2)/x²` from the log-convexity of `Γ`
(`Gamma_ratio_sq_bounds`). See `LensCancel.lean` for the overview.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace KHoles

/-! ### The Beta integral `B(5/2, n-2)` -/

/-- Gautschi-type bounds from the log-convexity of `Γ`:
`1/x ≤ (Γ(x)/Γ(x+1/2))² ≤ (x+1/2)/x²`, in the form `Γ(x+1/2)² ≤ x Γ(x)²` and
`x² Γ(x)² ≤ (x+1/2) Γ(x+1/2)²`. -/
lemma Gamma_ratio_sq_bounds {x : ℝ} (hx : 0 < x) :
    Gamma (x + 1 / 2) ^ 2 ≤ x * Gamma x ^ 2 ∧
      x ^ 2 * Gamma x ^ 2 ≤ (x + 1 / 2) * Gamma (x + 1 / 2) ^ 2 := by
  have hsq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) ^ 2 = a * b :=
    fun a b ha hb => by
      rw [mul_pow, ← sqrt_eq_rpow, ← sqrt_eq_rpow, sq_sqrt ha, sq_sqrt hb]
  have hG := Gamma_pos_of_pos hx
  have hH := Gamma_pos_of_pos (by linarith : 0 < x + 1 / 2)
  have h1 := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx (by linarith : 0 < x + 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show 1 / 2 * x + 1 / 2 * (x + 1) = x + 1 / 2 by ring] at h1
  have h1' := pow_le_pow_left₀ hH.le h1 2
  rw [hsq _ _ hG.le (Gamma_pos_of_pos (by linarith)).le, Gamma_add_one hx.ne'] at h1'
  have h2 := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (by linarith : 0 < x + 1 / 2)
    (by linarith : 0 < x + 3 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  rw [show 1 / 2 * (x + 1 / 2) + 1 / 2 * (x + 3 / 2) = x + 1 by ring] at h2
  have h2' := pow_le_pow_left₀ (Gamma_pos_of_pos (by linarith)).le h2 2
  rw [hsq _ _ hH.le (Gamma_pos_of_pos (by linarith)).le, Gamma_add_one hx.ne',
    show x + 3 / 2 = x + 1 / 2 + 1 by ring, Gamma_add_one (by linarith : x + 1 / 2 ≠ 0)] at h2'
  refine ⟨h1'.trans_eq (by ring), ?_⟩
  calc x ^ 2 * Gamma x ^ 2 = (x * Gamma x) ^ 2 := by ring
    _ ≤ _ := h2'
    _ = _ := by ring

/-- `B(5/2, n-2) = Γ(5/2) Γ(n-2) / Γ(n+1/2)` as a lintegral over `(0, 1)`. -/
lemma lintegral_beta_five_halves {n : ℕ} (hn : 3 ≤ n) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (3 / 2 : ℝ) * (1 - t) ^ (n - 3)) =
      ENNReal.ofReal (Gamma (5 / 2) * Gamma ((n : ℝ) - 2) / Gamma (5 / 2 + ((n : ℝ) - 2))) := by
  have hN : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [← lintegral_beta_Ioc (by norm_num) hN, setLIntegral_congr Ioo_ae_eq_Ioc]
  refine setLIntegral_congr_fun measurableSet_Ioc (fun t _ => ?_)
  rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num,
    show (n : ℝ) - 2 - 1 = ((n - 3 : ℕ) : ℝ) by rw [Nat.cast_sub hn]; push_cast; ring,
    rpow_natCast]

lemma beta_five_halves_nonneg {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ Gamma (5 / 2) * Gamma ((n : ℝ) - 2) / Gamma (5 / 2 + ((n : ℝ) - 2)) := by
  have h : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have := Gamma_pos_of_pos h
  have := Gamma_pos_of_pos (by linarith : (0 : ℝ) < 5 / 2 + ((n : ℝ) - 2))
  have := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 2)
  positivity

/-- `|binom(n,3) B(5/2, n-2) - (√π/8) √n| ≤ 1`. -/
lemma choose_mul_beta_sub_le {n : ℕ} (hn : 3 ≤ n) :
    |(n.choose 3 : ℝ) * (Gamma (5 / 2) * Gamma ((n : ℝ) - 2) / Gamma (5 / 2 + ((n : ℝ) - 2))) -
      √π / 8 * √n| ≤ 1 := by
  set x : ℝ := (n : ℝ) - 2 with hxdef
  have hx1 : 1 ≤ x := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hx : 0 < x := by linarith
  have hnx : (n : ℝ) = x + 2 := by rw [hxdef]; ring
  -- `binom(n,3) = (x+2)(x+1)x/6`
  have hch : (n.choose 3 : ℝ) = (x + 2) * (x + 1) * x / 6 := by
    have hp := lensChoose_pref hn
    have hN : ((n - 2 : ℕ) : ℝ) = x := by rw [Nat.cast_sub (by omega), hxdef]; norm_num
    rw [hN, div_eq_iff (by positivity)] at hp
    rw [hnx] at hp
    linear_combination hp / 12
  -- `Γ(5/2) = 3√π/4` and `Γ(x + 5/2) = (x+3/2)(x+1/2) Γ(x+1/2)`
  have hG52 : Gamma (5 / 2) = 3 / 4 * √π := by
    rw [show (5 / 2 : ℝ) = 1 / 2 + 1 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have hGx : Gamma (5 / 2 + x) = (x + 3 / 2) * ((x + 1 / 2) * Gamma (x + 1 / 2)) := by
    rw [show 5 / 2 + x = x + 1 / 2 + 1 + 1 by ring, Gamma_add_one (by linarith),
      Gamma_add_one (by linarith)]
    ring
  obtain ⟨hlo, hhi⟩ := Gamma_ratio_sq_bounds hx
  have hG := Gamma_pos_of_pos hx
  have hH := Gamma_pos_of_pos (by linarith : 0 < x + 1 / 2)
  -- `A = X Γ(x)/Γ(x+1/2)` with `X = (x+2)(x+1)x/((x+3/2)(x+1/2))`; `x+1 ≤ A² ≤ x+3`
  set A := (x + 2) * (x + 1) * x * Gamma x / ((x + 3 / 2) * (x + 1 / 2) * Gamma (x + 1 / 2))
    with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hQ : 0 < (x + 3 / 2) * (x + 1 / 2) * Gamma (x + 1 / 2) := by positivity
  have hAQ : A * ((x + 3 / 2) * (x + 1 / 2) * Gamma (x + 1 / 2)) =
      (x + 2) * (x + 1) * x * Gamma x := div_mul_cancel₀ _ hQ.ne'
  have hlow : x + 1 ≤ A ^ 2 := by
    have hc : 0 ≤ x ^ 3 + 5 / 2 * x ^ 2 + x - 9 / 16 := by nlinarith
    have key : (x + 1) * ((x + 3 / 2) * (x + 1 / 2) * Gamma (x + 1 / 2)) ^ 2 ≤
        ((x + 2) * (x + 1) * x * Gamma x) ^ 2 := by
      have e : ((x + 2) * (x + 1) * x * Gamma x) ^ 2 - (x + 1) * ((x + 3 / 2) * (x + 1 / 2) *
          Gamma (x + 1 / 2)) ^ 2 = (x + 1) * ((x + 3 / 2) * (x + 1 / 2)) ^ 2 *
            (x * Gamma x ^ 2 - Gamma (x + 1 / 2) ^ 2) +
          (x + 1) * x * Gamma x ^ 2 * (x ^ 3 + 5 / 2 * x ^ 2 + x - 9 / 16) := by ring
      have t1 := mul_nonneg (by positivity : (0 : ℝ) ≤ (x + 1) * ((x + 3 / 2) * (x + 1 / 2)) ^ 2)
        (sub_nonneg.2 hlo)
      have t2 := mul_nonneg (by positivity : (0 : ℝ) ≤ (x + 1) * x * Gamma x ^ 2) hc
      linarith
    rw [← hAQ, mul_pow] at key
    exact le_of_mul_le_mul_right (by linarith) (pow_pos hQ 2)
  have hupp : A ^ 2 ≤ x + 3 := by
    have hc : 0 ≤ x ^ 3 / 2 + 5 / 4 * x ^ 2 + 3 / 8 * x - 5 / 8 := by nlinarith
    have key : ((x + 2) * (x + 1) * x * Gamma x) ^ 2 ≤
        (x + 3) * ((x + 3 / 2) * (x + 1 / 2) * Gamma (x + 1 / 2)) ^ 2 := by
      have e : (x + 3) * ((x + 3 / 2) * (x + 1 / 2) * Gamma (x + 1 / 2)) ^ 2 -
          ((x + 2) * (x + 1) * x * Gamma x) ^ 2 = ((x + 2) * (x + 1)) ^ 2 *
            ((x + 1 / 2) * Gamma (x + 1 / 2) ^ 2 - x ^ 2 * Gamma x ^ 2) +
          (x + 1 / 2) * Gamma (x + 1 / 2) ^ 2 * (x ^ 3 / 2 + 5 / 4 * x ^ 2 + 3 / 8 * x - 5 / 8) :=
        by ring
      have t1 := mul_nonneg (by positivity : (0 : ℝ) ≤ ((x + 2) * (x + 1)) ^ 2) (sub_nonneg.2 hhi)
      have t2 := mul_nonneg (by positivity : (0 : ℝ) ≤ (x + 1 / 2) * Gamma (x + 1 / 2) ^ 2) hc
      linarith
    rw [← hAQ, mul_pow] at key
    exact le_of_mul_le_mul_right (by linarith) (pow_pos hQ 2)
  -- the expression is `(√π/8) A` and `√n = √(x+2)`
  have hexpr : (n.choose 3 : ℝ) * (Gamma (5 / 2) * Gamma x / Gamma (5 / 2 + x)) = √π / 8 * A := by
    rw [hch, hG52, hGx, hAdef]
    field_simp
    ring
  rw [hexpr, hnx, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < √π / 8)]
  set b := √(x + 2)
  have hb1 : 1 ≤ b := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt (by linarith)
  have hb2 : b ^ 2 = x + 2 := sq_sqrt (by linarith)
  have hAb : |A - b| ≤ 1 := by
    have hsum : 1 ≤ A + b := by linarith
    have hprod : |A - b| * (A + b) = |A ^ 2 - b ^ 2| := by
      rw [← abs_of_pos (by linarith : 0 < A + b), ← abs_mul]
      congr 1
      ring
    have hd : |A ^ 2 - b ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (A - b)]
  have hpi : √π / 8 ≤ 1 := by
    have : √π ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]]
      exact sqrt_le_sqrt (by linarith [pi_le_four])
    linarith
  calc √π / 8 * |A - b| ≤ 1 * 1 := mul_le_mul hpi hAb (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

end KHoles
