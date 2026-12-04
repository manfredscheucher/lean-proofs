/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.LensBounds
import KHoles.BoundaryBound
import KHoles.PlanePosition

/-!
# The error term for empty triangles

The error-term theorem of the follow-up paper on holes in random point sets (in preparation), in
an explicit form. For every convex `K ⊆ ℝ × ℝ` of
area one (no measurability, openness or compactness assumed) and every `n ≥ 3`, the deficit
`D^K(n) = 4 binom(n,2) - EH_3^K(n)` (`Dfct K n`) satisfies

* (a) `Dfct_ge`:        `2n/√3 ≤ D^K(n)`;
* (b) `Dfct_sub_ge`:    `-140 √n ≤ D^K(n) - (8π²/3) n`,
      `Dfct_sub_le`:    `D^K(n) - (8π²/3) n ≤ 5600 √n`
      (exact constant `1024 √3 π ≈ 5572.1` in `Dfct_sub_le_exact`);
* `error_term_three_holes`: (a) and (b) together;
* corollary `EH_three_asymp`:
  `-5600 √n ≤ EH_3^K(n) - (2n² - (2 + 8π²/3) n) ≤ 140 √n`, and `EH_three_asymp_abs`
  (`|…| ≤ 5600 √n`), with `EH_three_ne_top` (so `toReal` loses nothing).

Proof: replace `K` by an open convex `K'` of area one with `diam K' ≤ 2` and the same `EH`
(`exists_open_diamLE_two`, affine invariance + interior). Then `D = D_L + D_B` (`Dfct_eq`),
`D_B ≥ 0`, and with `Δ = 2`:
`D_L ≥ min(2n, 8n/(4√3)) = 2n/√3` (`DL_ge_diam`), `D_L ≤ (8π²/3) n` (`DL_le`),
`D_L ≥ (8π²/3) n - 16π c₂ √n` (`DL_ge`) with `16π c₂ ≤ 16π · 2.785 < 140` (`c2_le`), and
`D_B ≤ 512π n(n-1)/(n-2)^{3/2} ≤ 1024 √3 π √n` (`DB_le_pi`; `n(n-1)² ≤ 12 (n-2)³` for `n ≥ 3`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-- `n(n-1)/(n-2)^{3/2} ≤ 2√3 √n` for `n ≥ 3` (equality at `n = 3`). -/
theorem mul_pred_div_rpow_le {n : ℕ} (hn : 3 ≤ n) :
    (n * (n - 1) : ℝ) / ((n : ℝ) - 2) ^ (3 / 2 : ℝ) ≤ 2 * Real.sqrt 3 * Real.sqrt n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hr : ((n : ℝ) - 2) ^ (3 / 2 : ℝ) = ((n : ℝ) - 2) * Real.sqrt ((n : ℝ) - 2) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs : Real.sqrt 3 * Real.sqrt n * Real.sqrt ((n : ℝ) - 2) =
      Real.sqrt (3 * n * ((n : ℝ) - 2)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
  have hsx : 0 < Real.sqrt ((n : ℝ) - 2) := Real.sqrt_pos.2 hx
  rw [hr, div_le_iff₀ (mul_pos hx hsx)]
  have key : (n * (n - 1) : ℝ) / (2 * ((n : ℝ) - 2)) ≤ Real.sqrt (3 * n * ((n : ℝ) - 2)) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) - 3), mul_nonneg (sub_nonneg.2 hn') (sq_nonneg ((n : ℝ) - 3))]
  rw [div_le_iff₀ (by positivity)] at key
  calc (n * (n - 1) : ℝ) ≤ Real.sqrt (3 * n * ((n : ℝ) - 2)) * (2 * ((n : ℝ) - 2)) := key
    _ = 2 * Real.sqrt 3 * Real.sqrt n * (((n : ℝ) - 2) * Real.sqrt ((n : ℝ) - 2)) := by
      rw [← hs]; ring

/-! ### The normalised case: open convex `K` of area one and diameter at most `2` -/

section Normal

variable {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKo : IsOpen K) (hK1 : volume K = 1)
  (hΔ : DiamLE K 2) {n : ℕ} (hn : 3 ≤ n)
include hK hKo hK1 hΔ hn

theorem Dfct_ge_of_diam_two : 2 * n / Real.sqrt 3 ≤ Dfct K n := by
  have hKm := hKo.measurableSet
  rw [Dfct_eq hK hKm hK1 hn]
  have h := DL_ge_diam hK hKm hK1 (by norm_num) hΔ hn
  have hmin : min (2 * (n : ℝ)) (8 * n / (Real.sqrt 3 * 2 ^ 2)) = 2 * n / Real.sqrt 3 := by
    have h3 : 1 ≤ Real.sqrt 3 := by rw [Real.one_le_sqrt]; norm_num
    have h3' : 0 < Real.sqrt 3 := by positivity
    rw [show 8 * (n : ℝ) / (Real.sqrt 3 * 2 ^ 2) = 2 * n / Real.sqrt 3 by field_simp; ring]
    exact min_eq_right (div_le_self (by positivity) h3)
  rw [hmin] at h
  have := (ENNReal.ofReal_le_iff_le_toReal (DL_ne_top hK hKm hK1 hn)).1 h
  linarith [ENNReal.toReal_nonneg (a := DB K n)]

theorem Dfct_sub_ge_of_diam_two : -140 * Real.sqrt n ≤ Dfct K n - 8 * Real.pi ^ 2 / 3 * n := by
  have hKm := hKo.measurableSet
  rw [Dfct_eq hK hKm hK1 hn]
  have h := DL_ge hK hKm hK1 (by norm_num) hΔ hn
  have hc : 8 * c2 * (Real.pi * 2) ≤ 140 := by
    nlinarith [c2_le, Real.pi_pos, Real.pi_lt_d4]
  have hs := Real.sqrt_nonneg (n : ℝ)
  nlinarith [ENNReal.toReal_nonneg (a := DB K n), mul_le_mul_of_nonneg_right hc hs]

theorem Dfct_sub_le_exact_of_diam_two :
    Dfct K n - 8 * Real.pi ^ 2 / 3 * n ≤ 1024 * Real.sqrt 3 * Real.pi * Real.sqrt n := by
  have hKm := hKo.measurableSet
  rw [Dfct_eq hK hKm hK1 hn]
  have hL : (DL K n).toReal ≤ 8 * Real.pi ^ 2 / 3 * n :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (DL_le hK hKm hK1 hn)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hB : (DB K n).toReal ≤ 256 * Real.pi * 2 * (n * (n - 1)) / ((n : ℝ) - 2) ^ (3 / 2 : ℝ) := by
    refine ENNReal.toReal_le_of_le_ofReal ?_ (DB_le_pi hK hKo (by norm_num) hΔ hn)
    have : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
    have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
    positivity
  have hq := mul_pred_div_rpow_le hn
  have hB' : 256 * Real.pi * 2 * (n * (n - 1)) / ((n : ℝ) - 2) ^ (3 / 2 : ℝ) =
      512 * Real.pi * ((n * (n - 1) : ℝ) / ((n : ℝ) - 2) ^ (3 / 2 : ℝ)) := by ring
  have := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 512 * Real.pi)
  nlinarith

end Normal

/-! ### The error-term theorem for every convex `K` of area one -/

/-- `1024 √3 π ≤ 5600`. -/
theorem const_upper_le : 1024 * Real.sqrt 3 * Real.pi ≤ 5600 := by
  have h3 : Real.sqrt 3 ≤ 1.7321 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  nlinarith [Real.pi_pos, Real.pi_lt_d4, Real.sqrt_nonneg 3]

/-- **Error-term theorem, lower bound.** `2n/√3 ≤ D^K(n)`. -/
theorem Dfct_ge {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hK1 : volume K = 1) {n : ℕ} (hn : 3 ≤ n) :
    2 * n / Real.sqrt 3 ≤ Dfct K n := by
  obtain ⟨K', h1, h2, -, h4, h5, h6⟩ := exists_open_diamLE_two_Dfct hK hK1
  rw [← h6]
  exact Dfct_ge_of_diam_two h1 h2 h4 h5 hn

/-- **Error-term theorem, lower error bound.** `-140 √n ≤ D^K(n) - (8π²/3) n`. -/
theorem Dfct_sub_ge {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hK1 : volume K = 1) {n : ℕ}
    (hn : 3 ≤ n) : -140 * Real.sqrt n ≤ Dfct K n - 8 * Real.pi ^ 2 / 3 * n := by
  obtain ⟨K', h1, h2, -, h4, h5, h6⟩ := exists_open_diamLE_two_Dfct hK hK1
  rw [← h6]
  exact Dfct_sub_ge_of_diam_two h1 h2 h4 h5 hn

/-- **Error-term theorem, upper error bound, exact constant.**
`D^K(n) - (8π²/3) n ≤ 1024 √3 π √n` (`1024 √3 π ≈ 5572.1`). -/
theorem Dfct_sub_le_exact {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hK1 : volume K = 1) {n : ℕ}
    (hn : 3 ≤ n) :
    Dfct K n - 8 * Real.pi ^ 2 / 3 * n ≤ 1024 * Real.sqrt 3 * Real.pi * Real.sqrt n := by
  obtain ⟨K', h1, h2, -, h4, h5, h6⟩ := exists_open_diamLE_two_Dfct hK hK1
  rw [← h6]
  exact Dfct_sub_le_exact_of_diam_two h1 h2 h4 h5 hn

/-- **Error-term theorem, upper error bound.** `D^K(n) - (8π²/3) n ≤ 5600 √n`. -/
theorem Dfct_sub_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hK1 : volume K = 1) {n : ℕ}
    (hn : 3 ≤ n) : Dfct K n - 8 * Real.pi ^ 2 / 3 * n ≤ 5600 * Real.sqrt n :=
  (Dfct_sub_le_exact hK hK1 hn).trans
    (mul_le_mul_of_nonneg_right const_upper_le (Real.sqrt_nonneg _))

/-- **Error-term theorem** (explicit form): for every
convex `K ⊆ ℝ²` of area one and every `n ≥ 3`, the deficit `D^K(n) = 4 binom(n,2) - EH_3^K(n)`
satisfies `2n/√3 ≤ D^K(n)` and `-140 √n ≤ D^K(n) - (8π²/3) n ≤ 5600 √n`. -/
theorem error_term_three_holes {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hK1 : volume K = 1) {n : ℕ}
    (hn : 3 ≤ n) :
    2 * n / Real.sqrt 3 ≤ Dfct K n ∧
      -140 * Real.sqrt n ≤ Dfct K n - 8 * Real.pi ^ 2 / 3 * n ∧
      Dfct K n - 8 * Real.pi ^ 2 / 3 * n ≤ 5600 * Real.sqrt n :=
  ⟨Dfct_ge hK hK1 hn, Dfct_sub_ge hK hK1 hn, Dfct_sub_le hK hK1 hn⟩

/-! ### Corollary: `EH_3^K(n) = 2n² - (2 + 8π²/3) n + O(√n)` -/

/-- The expected number of empty triangles is finite (Valtr's bound `≤ 4 binom(n,2)`). -/
theorem EH_three_ne_top {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hK1 : volume K = 1) {n : ℕ}
    (hn : 3 ≤ n) : EH K n 3 ≠ ⊤ := by
  obtain ⟨K', h1, -, h3, h4, -, h6⟩ := exists_open_diamLE_two hK hK1
  rw [← h6 n 3]
  exact ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top]) (EH_three_le h1 h3 h4 hn)

theorem EH_three_toReal_eq (K : Set (ℝ × ℝ)) (n : ℕ) :
    (EH K n 3).toReal = 2 * (n : ℝ) ^ 2 - 2 * n - Dfct K n := by
  rw [Dfct, Nat.cast_choose_two]; ring

/-- **Corollary.** `-5600 √n ≤ EH_3^K(n) - (2n² - (2 + 8π²/3) n) ≤ 140 √n`. -/
theorem EH_three_asymp {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hK1 : volume K = 1) {n : ℕ}
    (hn : 3 ≤ n) :
    -5600 * Real.sqrt n ≤ (EH K n 3).toReal - (2 * (n : ℝ) ^ 2 - (2 + 8 * Real.pi ^ 2 / 3) * n) ∧
      (EH K n 3).toReal - (2 * (n : ℝ) ^ 2 - (2 + 8 * Real.pi ^ 2 / 3) * n) ≤
        140 * Real.sqrt n := by
  rw [EH_three_toReal_eq]
  have h1 := Dfct_sub_ge hK hK1 hn
  have h2 := Dfct_sub_le hK hK1 hn
  constructor <;> linarith

/-- **Corollary**, absolute-value form:
`|EH_3^K(n) - (2n² - (2 + 8π²/3) n)| ≤ 5600 √n`. -/
theorem EH_three_asymp_abs {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hK1 : volume K = 1) {n : ℕ}
    (hn : 3 ≤ n) :
    |(EH K n 3).toReal - (2 * (n : ℝ) ^ 2 - (2 + 8 * Real.pi ^ 2 / 3) * n)| ≤
      5600 * Real.sqrt n := by
  obtain ⟨h1, h2⟩ := EH_three_asymp hK hK1 hn
  have := Real.sqrt_nonneg (n : ℝ)
  rw [abs_le]; constructor <;> linarith

end KHoles
