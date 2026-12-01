/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.Frame
import OrderTypes.Counting
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.Interval

/-!
# The construction of arXiv:2007.15334, Section 2

M. Scheucher, *Many Order Types on Integer Grids of Polynomial Size*,
https://arxiv.org/abs/2007.15334. Parameters `n`, `λ` (`lam`, in the paper `⌊log n⌋`) and a
prime `p` with `p λ ≤ n`; `α = 2n`, `s = α n λ`, `A = α n²`, `m = α (2n² + n³)`,
`Q_p = {(i, i² mod p)}`, and the four copies
`D_i = (A + s i, -σ_i)`, `U_i = (A + s i, m + σ_i)`, `L_i = (-σ_i, A + s i)`,
`R_i = (m + σ_i, A + s i)` with `σ_i = i² mod p` (the paper's translations, up to reflecting
`D` and `L`; everything is finally translated by `(p, p)` into `{0, …, 3n⁴ - 1}²`).

Deviation in the details: the paper's almost-square region between the lines `L_a R_b`,
`L_a R_{b+1}` and `D_c U_d`, `D_c U_{d+1}` is replaced by an explicit square of `(2n+1)²` grid
points around an integer point near the intersection of the two middle lines (`center`); we use
all `p⁴` index quadruples `(a, b, c, d)` (also `b = p-1`, `d = p-1`: the region above the last
line of a fan), and the cruder count `n²` of lines. The result: at least `(p⁴ - 2n³)^{n - 4p}`
grid order types (`card_gridOrderTypes_construction`).
-/

open Finset

namespace OrderTypes.Construction

open Wedge

/-- The hypotheses on the parameters. -/
structure Hyp (n lam p : ℕ) : Prop where
  hn : 64 ≤ n
  hlam : 32 ≤ lam
  prime : p.Prime
  hp3 : 3 ≤ p
  hpl : p * lam ≤ n
  hp4 : 2 * n ^ 3 ≤ p ^ 4

variable (n lam p : ℕ)

/-- `s = α n λ` with `α = 2n`. -/
def s : ℤ := 2 * (n : ℤ) ^ 2 * lam
/-- `A = α n²`. -/
def A : ℤ := 2 * (n : ℤ) ^ 3
/-- `m = α (2n² + n³)`. -/
def m : ℤ := 2 * (n : ℤ) ^ 4 + 4 * (n : ℤ) ^ 3
/-- `σ_i = i² mod p`. -/
def σ (i : ℕ) : ℤ := ((i ^ 2 % p : ℕ) : ℤ)

variable {n lam p}

theorem vand_ne (hp : p.Prime) {i j k : ℕ} (hi : i < p) (hj : j < p) (hk : k < p) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : vand (σ p) i j k ≠ 0 := by
  have := Fact.mk hp
  intro h
  have h' := congrArg (Int.cast : ℤ → ZMod p) h
  simp only [vand, σ, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_zero,
    ZMod.natCast_mod, Nat.cast_pow] at h'
  have h2 : ((j : ZMod p) - i) * ((k : ZMod p) - i) * ((k : ZMod p) - j) = 0 := by
    linear_combination h'
  have inj : ∀ x y : ℕ, x < p → y < p → (x : ZMod p) - y = 0 → x = y := by
    intro x y hx hy hxy
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
      at hxy
    exact hxy
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · exact hij (inj j i hj hi h4).symm
    · exact hik (inj k i hk hi h4).symm
  · exact hjk (inj k j hk hj h3).symm

/-- Polynomial inequalities between the parameters. -/
theorem arith (H : Hyp n lam p) :
    (64 : ℤ) ≤ n ∧ (32 : ℤ) ≤ lam ∧ (3 : ℤ) ≤ p ∧ (p : ℤ) * lam ≤ n ∧ (p : ℤ) ≤ n ∧
      64 * (n : ℤ) ^ 4 ≤ (n : ℤ) ^ 5 ∧ 64 * (n : ℤ) ^ 3 ≤ (n : ℤ) ^ 4 ∧
      64 * (n : ℤ) ^ 2 ≤ (n : ℤ) ^ 3 ∧ 64 * (n : ℤ) ≤ (n : ℤ) ^ 2 ∧
      32 * (n : ℤ) ^ 5 ≤ (lam : ℤ) * (n : ℤ) ^ 5 ∧ 32 * (n : ℤ) ^ 2 ≤ (lam : ℤ) * (n : ℤ) ^ 2 ∧
      (p : ℤ) * (n : ℤ) ^ 2 * lam ≤ (n : ℤ) ^ 3 := by
  have hN : (64 : ℤ) ≤ n := by exact_mod_cast H.hn
  have hΛ : (32 : ℤ) ≤ lam := by exact_mod_cast H.hlam
  have hP : (3 : ℤ) ≤ p := by exact_mod_cast H.hp3
  have hPΛ : (p : ℤ) * lam ≤ n := by exact_mod_cast H.hpl
  have hN0 : (0 : ℤ) ≤ n := by linarith
  have hPN : (p : ℤ) ≤ n := by nlinarith
  have hpow : ∀ k : ℕ, 64 * (n : ℤ) ^ k ≤ (n : ℤ) ^ (k + 1) := fun k => by
    rw [pow_succ, mul_comm ((n : ℤ) ^ k)]; exact mul_le_mul_of_nonneg_right hN (pow_nonneg hN0 k)
  refine ⟨hN, hΛ, hP, hPΛ, hPN, hpow 4, hpow 3, hpow 2, by simpa using hpow 1,
    mul_le_mul_of_nonneg_right hΛ (pow_nonneg hN0 5),
    mul_le_mul_of_nonneg_right hΛ (pow_nonneg hN0 2), ?_⟩
  calc (p : ℤ) * (n : ℤ) ^ 2 * lam = ((p : ℤ) * lam) * (n : ℤ) ^ 2 := by ring
    _ ≤ (n : ℤ) * (n : ℤ) ^ 2 := mul_le_mul_of_nonneg_right hPΛ (pow_nonneg hN0 2)
    _ = (n : ℤ) ^ 3 := by ring

theorem frameHyp (H : Hyp n lam p) : FrameHyp (s n lam) (A n) (m n) p (σ p) := by
  obtain ⟨hN, hΛ, hP, hPΛ, hPN, h5, h4, h3, h2, hΛ5, hΛ2, hPNΛ⟩ := arith H
  have hp0 : 0 < p := by have := H.hp3; omega
  refine ⟨?_, ?_, fun i => ⟨by simp only [σ]; exact Nat.cast_nonneg _, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s]; positivity
  · simp only [A]; positivity
  · simp only [σ]; exact_mod_cast (Nat.mod_lt _ hp0).le
  · simp only [s, A]; nlinarith
  · simp only [A]; nlinarith
  · simp only [A, m]; nlinarith
  · simp only [s, A, m]; nlinarith
  · intro i j k hi hj hk hij hik hjk
    exact vand_ne H.prime (by exact_mod_cast hi) (by exact_mod_cast hj) (by exact_mod_cast hk)
      hij hik hjk

end OrderTypes.Construction
