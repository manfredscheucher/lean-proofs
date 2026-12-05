/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Translate.BitCode
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Upper bound on the number of arrangements (Felsner Thm 6.7)

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Thm 6.7. By Thm 6.6 (`card_sigs_le_prod`) the number `B_n` of simple marked
arrangements of `n` pseudolines is at most `|B(n)| = f(n) = ∏_{k=0}^{n-1} C(n-1, k)`. The book uses
`f(n+1) = n^n / n! · f(n)` (`prod_choose_succ`) and Stirling's formula; with `n^n / n! ≤ e^n` this
gives `f(n) ≤ e^{C(n,2)} = 2^{log₂ e · C(n,2)}` (`card_sigs_le_exp`), and `log₂ e / 2 < 0.7214`
gives `B_n ≤ 2^{0.7214 n²}` (`card_sigs_le_two_rpow`).

The book states `2^{0.72 n²}`. Its argument only gives the constant `log₂ e / 2 = 0.72135…`:
`log₂ f(n) = 0.72135 n² - O(n log n)`, and `f(n) > 2^{0.72 n²}` for large `n` (numerically from
about `n = 6000` on). The statement with `0.72` is true, but only by later work: Felsner and Valtr
(*Coding and counting arrangements of pseudolines*, Discrete Comput. Geom. 46 (2011)) proved
`B_n ≤ 2^{0.657 n²}`; this is not formalized here.
-/

open Finset

namespace Translate.Allowable

open Pca.Great.Sig Pca.FlipGraph.PL.FK

/-- The book's recursion `f(m+2) = (m+1)^{m+1} / (m+1)! · f(m+1)` for
`f(m+1) = ∏_{k ≤ m} C(m, k)`, without division. -/
theorem prod_choose_succ (m : ℕ) :
    (∏ k ∈ range (m + 2), (m + 1).choose k) * (m + 1).factorial =
      (m + 1) ^ (m + 1) * ∏ k ∈ range (m + 1), m.choose k := by
  have hfac : (m + 1).factorial = ∏ k ∈ range (m + 1), (m + 1 - k) := by
    rw [← prod_range_add_one_eq_factorial, ← prod_range_reflect (fun j => j + 1) (m + 1)]
    apply prod_congr rfl
    intro k hk
    have := mem_range.1 hk
    omega
  have hpow : (m + 1) ^ (m + 1) = ∏ _k ∈ range (m + 1), (m + 1) := by
    rw [prod_const, card_range]
  rw [prod_range_succ, Nat.choose_self, mul_one, hfac, hpow, ← prod_mul_distrib,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  rw [(Nat.choose_mul_succ_eq m k).symm, mul_comm]

/-- `f(m+1) = ∏_{k ≤ m} C(m, k) ≤ e^{C(m+1, 2)}`. -/
theorem prod_choose_le_exp (m : ℕ) :
    ((∏ k ∈ range (m + 1), m.choose k : ℕ) : ℝ) ≤ Real.exp ((m + 1).choose 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := prod_choose_succ m
    have hfac : (0 : ℝ) < ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hx : (((∏ k ∈ range (m + 2), (m + 1).choose k : ℕ)) : ℝ) =
        ((m + 1 : ℕ) : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) *
          ((∏ k ∈ range (m + 1), m.choose k : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hfac.ne']
      exact_mod_cast hrec
    have hexp := Real.pow_div_factorial_le_exp (x := ((m + 1 : ℕ) : ℝ)) (by positivity) (m + 1)
    have hc : (m + 1 + 1).choose 2 = (m + 1) + (m + 1).choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    rw [hx, hc, show (((m + 1 + (m + 1).choose 2 : ℕ)) : ℝ) =
      ((m + 1 : ℕ) : ℝ) + ((m + 1).choose 2 : ℕ) from Nat.cast_add _ _, Real.exp_add]
    exact mul_le_mul hexp ih (by positivity) (Real.exp_pos _).le

/-- `∏_p C(n-1, n-1-p) = ∏_{k < n} C(n-1, k)`. -/
lemma prod_choose_reflect (m : ℕ) :
    ∏ p : Fin (m + 1), (m + 1 - 1).choose (m + 1 - 1 - p) = ∏ k ∈ range (m + 1), m.choose k := by
  rw [Fin.prod_univ_eq_prod_range (fun k => (m + 1 - 1).choose (m + 1 - 1 - k)) (m + 1),
    ← prod_range_reflect (fun k => m.choose k) (m + 1)]
  apply prod_congr rfl
  intro k _
  simp

variable {n : ℕ}

/-- **Felsner Thm 6.7** (with the constant of the book's argument): the number `B_n` of simple
marked arrangements of `n` pseudolines is at most `e^{C(n,2)} = 2^{log₂ e · C(n,2)}`. -/
theorem card_sigs_le_exp : ((sigs n).card : ℝ) ≤ Real.exp (n.choose 2) := by
  have h := card_sigs_le_prod (n := n)
  cases n with
  | zero =>
    have : (sigs 0).card ≤ 1 := by simpa using h
    simp only [Nat.choose_zero_succ, Nat.cast_zero, Real.exp_zero]
    exact_mod_cast this
  | succ m =>
    rw [prod_choose_reflect] at h
    exact (Nat.cast_le.2 h).trans (prod_choose_le_exp m)

lemma two_mul_choose_two_le (n : ℕ) : 2 * n.choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))

/-- **Felsner Thm 6.7** in the book's form, with the constant `0.7214 > log₂ e / 2`:
`B_n ≤ 2^{0.7214 n²}`. -/
theorem card_sigs_le_two_rpow : ((sigs n).card : ℝ) ≤ (2 : ℝ) ^ ((0.7214 : ℝ) * (n : ℝ) ^ 2) := by
  refine card_sigs_le_exp.trans ?_
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
  have h1 : (2 * n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast two_mul_choose_two_le n
  have h2 := Real.log_two_gt_d9
  have h3 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  nlinarith

end Translate.Allowable
