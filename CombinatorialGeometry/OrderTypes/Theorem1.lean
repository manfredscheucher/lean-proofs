/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.Assembly
import OrderTypes.UpperBound
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 1 of arXiv:2007.15334

M. Scheucher, *Many Order Types on Integer Grids of Polynomial Size*,
https://arxiv.org/abs/2007.15334, Theorem 1: *The number of non-degenerate order types which can
be realized on an integer grid of size `(3n⁴) × (3n⁴)` is of order `n^{4n+o(n)}`.*

* `lower_bound`: at least `n^{4n - f(n)}` with `f = o(n)` (the construction, Section 2, with
  `λ = ⌊log₂ n⌋` and a prime `p` with `n/(2λ) < p ≤ n/λ` by Bertrand's postulate);
* `upper_bound` (`UpperBound.lean`): at most `n^{4n + g(n)}` with `g = o(n)`, from Warren's
  bound (`warren_bound`, statement only);
* `theorem1`: both together.

Order types are labeled (`chirotope`), as in the paper.
-/

open Filter Asymptotics

namespace OrderTypes

open Construction

theorem sixtyfour_pow_le : ∀ k : ℕ, 32 ≤ k → 64 * k ^ 4 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 64 * (k + 1) ^ 4 ≤ 2 * (64 * k ^ 4) := by
      have h1 : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
        have : 32 * (k + 1) ≤ 33 * k := by omega
        have h2 : (32 * (k + 1)) ^ 4 ≤ (33 * k) ^ 4 := Nat.pow_le_pow_left this 4
        have : 33 ^ 4 ≤ 2 * 32 ^ 4 := by norm_num
        nlinarith [Nat.zero_le (k ^ 4), Nat.zero_le ((k + 1) ^ 4)]
      omega
    rw [pow_succ 2 k]; omega

/-- The parameters of the construction for large `n`: `λ = ⌊log₂ n⌋` and a prime `p` with
`n < 2 λ p` and `p λ ≤ n` (Bertrand's postulate). -/
theorem exists_params {n : ℕ} (hn : 2 ^ 32 ≤ n) :
    ∃ p, Hyp n (Nat.log 2 n) p ∧ n < 2 * Nat.log 2 n * p ∧ 4 * n ^ 3 ≤ p ^ 4 ∧
      64 * Nat.log 2 n ^ 4 ≤ n := by
  set L := Nat.log 2 n with hL
  have hL32 : 32 ≤ L := Nat.le_log_of_pow_le one_lt_two hn
  have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by positivity)
  have h64 : 64 * L ^ 4 ≤ n := (sixtyfour_pow_le L hL32).trans h2L
  have hL4 : 32 * 32 * 32 * L ≤ L ^ 4 := by
    have : L ^ 4 = L * L * L * L := by ring
    rw [this]; have := Nat.mul_le_mul (Nat.mul_le_mul hL32 hL32) hL32
    nlinarith
  set k := n / (2 * L) with hk
  have hk2 : 2 ≤ k := by
    rw [hk, Nat.le_div_iff_mul_le (by omega)]; nlinarith
  obtain ⟨p, hp, hkp, hp2k⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have hpL : p * L ≤ n := by
    calc p * L ≤ 2 * k * L := Nat.mul_le_mul_right _ hp2k
      _ = 2 * L * (n / (2 * L)) := by rw [hk]; ring
      _ ≤ n := Nat.mul_div_le n (2 * L)
  have hlt : n < 2 * L * p := by
    have := Nat.lt_mul_div_succ n (show 0 < 2 * L by omega)
    calc n < 2 * L * (n / (2 * L) + 1) := this
      _ ≤ 2 * L * p := Nat.mul_le_mul_left _ (by omega)
  have h4 : 4 * n ^ 3 ≤ p ^ 4 := by
    have h1 : n ^ 4 < (2 * L * p) ^ 4 := Nat.pow_lt_pow_left hlt (by norm_num)
    have h2 : 4 * n ^ 3 * (16 * L ^ 4) ≤ n ^ 4 := by
      have : n ^ 4 = n ^ 3 * n := by ring
      rw [this]; nlinarith [Nat.zero_le (n ^ 3)]
    have h3 : (2 * L * p) ^ 4 = 16 * L ^ 4 * p ^ 4 := by ring
    have hL0 : 0 < 16 * L ^ 4 := by positivity
    have : 4 * n ^ 3 * (16 * L ^ 4) < p ^ 4 * (16 * L ^ 4) := by nlinarith
    exact (Nat.lt_of_mul_lt_mul_right this).le
  refine ⟨p, ⟨by omega, hL32, hp, by omega, hpL, by omega⟩, hlt, h4, h64⟩

/-- `K(n) = n⁴ / (32 λ⁴)` with `λ = ⌊log₂ n⌋`. -/
noncomputable def Kr (n : ℕ) : ℝ := (n : ℝ) ^ 4 / (32 * (Nat.log 2 n : ℝ) ^ 4)

/-- The exponent `n - 4n/λ`. -/
noncomputable def expo (n : ℕ) : ℝ := n - 4 * n / (Nat.log 2 n : ℝ)

/-- The lower bound in the form `K(n)^{n - 4n/λ}`. -/
theorem Kr_rpow_le {n : ℕ} (hn : 2 ^ 32 ≤ n) :
    Kr n ^ expo n ≤ (gridOrderTypes n (3 * n ^ 4)).card := by
  obtain ⟨p, H, hlt, h4, h64⟩ := exists_params hn
  set L := Nat.log 2 n
  have hc := card_construction H
  have hL32 : (32 : ℝ) ≤ L := by exact_mod_cast H.hlam
  have hL0 : (0 : ℝ) < L := by linarith
  have hn0 : (0 : ℝ) < n := by
    have : (64 : ℝ) ≤ n := by exact_mod_cast H.hn
    linarith
  have hp4 : ((2 * n ^ 3 : ℕ) : ℝ) ≤ (p ^ 4 : ℕ) := by exact_mod_cast H.hp4
  have hpn : 4 * p ≤ n := by have := H.hpl; have := H.hlam; nlinarith
  -- `p⁴ - 2n³ ≥ K`
  have hK : Kr n ≤ ((p ^ 4 - 2 * n ^ 3 : ℕ) : ℝ) := by
    rw [Nat.cast_sub H.hp4]
    push_cast
    have h4' : (4 : ℝ) * n ^ 3 ≤ (p : ℝ) ^ 4 := by exact_mod_cast h4
    have hlt' : (n : ℝ) < 2 * L * p := by exact_mod_cast hlt
    have h1 : (n : ℝ) ^ 4 ≤ (2 * L * p) ^ 4 := pow_le_pow_left₀ hn0.le hlt'.le 4
    rw [Kr, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hL0 4]
  have hK1 : 1 ≤ Kr n := by
    rw [Kr, le_div_iff₀ (by positivity), one_mul]
    have h64' : (64 : ℝ) * L ^ 4 ≤ n := by exact_mod_cast h64
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
      have : (64 : ℝ) ≤ n := by exact_mod_cast H.hn
      have : (1 : ℝ) ≤ n := by linarith
      calc (n : ℝ) = n ^ 1 := (pow_one _).symm
        _ ≤ n ^ 4 := pow_le_pow_right₀ this (by norm_num)
    nlinarith [pow_pos hL0 4]
  have hexp : expo n ≤ ((n - 4 * p : ℕ) : ℝ) := by
    rw [Nat.cast_sub hpn, expo]
    push_cast
    have hpl : (p : ℝ) * L ≤ n := by exact_mod_cast H.hpl
    have : (p : ℝ) ≤ n / L := by rw [le_div_iff₀ hL0]; linarith
    have : 4 * (p : ℝ) ≤ 4 * n / L := by rw [mul_div_assoc]; linarith
    linarith
  calc Kr n ^ expo n ≤ Kr n ^ ((n - 4 * p : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 hexp
    _ = Kr n ^ (n - 4 * p) := Real.rpow_natCast _ _
    _ ≤ ((p ^ 4 - 2 * n ^ 3 : ℕ) : ℝ) ^ (n - 4 * p) :=
        pow_le_pow_left₀ (by linarith) hK _
    _ = (((p ^ 4 - 2 * n ^ 3) ^ (n - 4 * p) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (gridOrderTypes n (3 * n ^ 4)).card := by exact_mod_cast hc

/-- The error term of the lower bound: `n^{4n - f n} = K(n)^{n - 4n/λ}`. -/
noncomputable def lowerErr (n : ℕ) : ℝ := 4 * n - expo n * Real.log (Kr n) / Real.log n

theorem rpow_lowerErr {n : ℕ} (hn : 2 ≤ n) (hK : 0 < Kr n) :
    (n : ℝ) ^ (4 * (n : ℝ) - lowerErr n) = Kr n ^ expo n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hK, lowerErr]
  congr 1
  field_simp
  ring

theorem tendsto_log2 : Tendsto (fun n : ℕ => (Nat.log 2 n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp <| tendsto_atTop.2 fun b =>
    eventually_atTop.2 ⟨2 ^ b, fun _ hn => Nat.le_log_of_pow_le one_lt_two hn⟩

theorem lowerErr_isLittleO : lowerErr =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- `g n = (log 32 + 4 log λ) / log n → 0`
  set g : ℕ → ℝ := fun n => (Real.log 32 + 4 * Real.log (Nat.log 2 n)) / Real.log n
  have hg : Tendsto g atTop (nhds 0) := by
    have hll : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogn
    have hup : Tendsto (fun n : ℕ => (Real.log 32 + 4 * Real.log 2) / Real.log n +
        4 * (Real.log (Real.log n) / Real.log n)) atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := Real.log 32 + 4 * Real.log 2)).div_atTop hlogn
      simpa using this.add (hll.const_mul 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hL1 : (1 : ℝ) ≤ Nat.log 2 n := by
        exact_mod_cast Nat.le_log_of_pow_le one_lt_two (by simpa using hn)
      have : 0 ≤ Real.log (Nat.log 2 n : ℝ) := Real.log_nonneg hL1
      have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have : (0 : ℝ) ≤ Real.log 32 := Real.log_nonneg (by norm_num)
      exact div_nonneg (by linarith) hl.le
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hL1 : (1 : ℝ) ≤ Nat.log 2 n := by
        exact_mod_cast Nat.le_log_of_pow_le one_lt_two (by simpa using hn)
      have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      -- `λ ≤ 2 log n`
      have h2L : ((2 : ℝ) ^ (Nat.log 2 n)) ≤ n := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have hLle : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
        have := Real.log_le_log (by positivity) h2L
        rw [Real.log_pow] at this
        nlinarith
      have hlogL : Real.log (Nat.log 2 n : ℝ) ≤ Real.log 2 + Real.log (Real.log n) := by
        rw [← Real.log_mul (by norm_num) hl.ne']
        exact Real.log_le_log (by linarith) hLle
      simp only [g]
      rw [mul_div_assoc', ← add_div]
      apply div_le_div_of_nonneg_right _ hl.le
      nlinarith
  -- `lowerErr n / n = 4 - (1 - 4/λ) (4 - g n)`
  have hinv : Tendsto (fun n : ℕ => 4 / (Nat.log 2 n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_log2
  have hlim : Tendsto (fun n : ℕ => 4 - (1 - 4 / (Nat.log 2 n : ℝ)) * (4 - g n)) atTop
      (nhds 0) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul
      ((tendsto_const_nhds (x := (4 : ℝ))).sub hg)
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub this
  rw [isLittleO_iff_tendsto']
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hL0 : (0 : ℝ) < Nat.log 2 n := by
      exact_mod_cast Nat.lt_of_lt_of_le zero_lt_one
        (Nat.le_log_of_pow_le one_lt_two (by simpa using hn))
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogK : Real.log (Kr n) = 4 * Real.log n - (Real.log 32 + 4 * Real.log (Nat.log 2 n)) := by
      rw [Kr, Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num)
        (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    simp only [lowerErr, expo, g, hlogK]
    field_simp
  · filter_upwards [eventually_ge_atTop 1] with n hn h
    exact absurd h (by positivity)

/-- **Theorem 1 of arXiv:2007.15334, lower bound.** At least `n^{4n - o(n)}` non-degenerate
order types of `n` points are realizable on the integer grid of size `3n⁴ × 3n⁴`. -/
theorem lower_bound : ∃ f : ℕ → ℝ, f =o[atTop] (fun n : ℕ => (n : ℝ)) ∧
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (4 * (n : ℝ) - f n) ≤ (gridOrderTypes n (3 * n ^ 4)).card := by
  refine ⟨lowerErr, lowerErr_isLittleO, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ 32)] with n hn
  have hK : 0 < Kr n := by
    have hL : (0 : ℝ) < Nat.log 2 n := by
      exact_mod_cast Nat.lt_of_lt_of_le (by norm_num : 0 < 32) (Nat.le_log_of_pow_le one_lt_two hn)
    have : (0 : ℝ) < n := by exact_mod_cast (by positivity : 0 < 2 ^ 32).trans_le hn
    rw [Kr]; positivity
  rw [rpow_lowerErr (by omega) hK]
  exact Kr_rpow_le hn

/-- **Theorem 1 of arXiv:2007.15334.** The number of non-degenerate order types which can be
realized on an integer grid of size `(3n⁴) × (3n⁴)` is of order `n^{4n+o(n)}`: between
`n^{4n - f(n)}` and `n^{4n + g(n)}` with `f, g = o(n)`. The upper bound uses Warren's bound
`warren_bound`, whose proof is not formalized (`sorry`). -/
theorem theorem1 : ∃ f g : ℕ → ℝ, f =o[atTop] (fun n : ℕ => (n : ℝ)) ∧
    g =o[atTop] (fun n : ℕ => (n : ℝ)) ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (4 * (n : ℝ) - f n) ≤ (gridOrderTypes n (3 * n ^ 4)).card ∧
        ((gridOrderTypes n (3 * n ^ 4)).card : ℝ) ≤ (n : ℝ) ^ (4 * (n : ℝ) + g n) := by
  obtain ⟨f, hf, hlow⟩ := lower_bound
  refine ⟨f, upperErr, hf, upperErr_isLittleO, ?_⟩
  filter_upwards [hlow, eventually_ge_atTop 2] with n h1 h2
  exact ⟨h1, upper_bound _ h2⟩

end OrderTypes
