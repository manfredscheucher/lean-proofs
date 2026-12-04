/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib

/-!
# Next-order error term: the algebra of the exact formula

Building blocks of the follow-up paper on holes in random point sets (in preparation),
Section "The chord-function formula" (proof of the chord-function formula), for `n ≥ 3`:

* `nextOrder_Vn_eq`: the antiderivative
  `V_n(τ) = 2∫_τ^1 y(1-y)^{n-3} dy = 2(1-τ)^{n-2}(1+(n-2)τ)/((n-1)(n-2))`;
* `nextOrder_two_beta`: `8·binom(n,3)·2B(2,n-2) = 8n/3`, with `B(2,n-2) = ∫₀¹ y(1-y)^{n-3}`;
* `nextOrder_Vn_kn`: `8·binom(n,3)·V_n = (8/3)k_n`, `k_n(z) = n(1-z)^{n-2}(1+(n-2)z)`;
* `nextOrder_integral_kn`: `∫₀¹ k_n = 2`;
* `nextOrder_Wn_eq`: `W_n(τ) = 2B(2,n-2) - V_n(min(τ,1))`;
* `nextOrder_count`: `4·binom(n,2) = binom(n,3)·12·∫₀¹(1-y)^{n-3}` (used for the density);
* `nextOrder_D_formula`: the final assembly: if `Ψ` is integrable on `(0,∞)` with
  `∫₀^∞ Ψ = π²` (the Plancherel lemma, not formalised here), then
  `8·binom(n,3)∫₀^∞ W_n Ψ = (8π²/3)n - (8/3)∫₀¹ k_n Ψ`.

The analytic inputs (the Crofton-type lemma, Blaschke–Petkantschin, Crofton, the Fourier proof
of the Plancherel lemma, Tonelli and the moment uniqueness for the density) are not formalised.
-/

open MeasureTheory Set intervalIntegral

namespace KHoles

/-- `V_n(τ) = 2∫_τ^1 y (1-y)^{n-3} dy` (proof of the chord-function formula). -/
noncomputable def nextOrderV (n : ℕ) (τ : ℝ) : ℝ := 2 * ∫ y in τ..1, y * (1 - y) ^ (n - 3)

/-- `W_n(τ) = 2∫_0^{min(τ,1)} y (1-y)^{n-3} dy` (the formula for `G_n` via `g_n`). -/
noncomputable def nextOrderW (n : ℕ) (τ : ℝ) : ℝ := 2 * ∫ y in (0 : ℝ)..min τ 1, y * (1 - y) ^ (n - 3)

/-- `k_n(z) = n (1-z)^{n-2} (1 + (n-2) z)` (Notation paragraph of the paper). -/
noncomputable def nextOrderK (n : ℕ) (z : ℝ) : ℝ := n * (1 - z) ^ (n - 2) * (1 + ((n : ℝ) - 2) * z)

private lemma hasDerivAt_V (m : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => -((1 - y) ^ (m + 1) * (1 + ((m : ℝ) + 1) * y)) / (((m : ℝ) + 1) * (m + 2)))
      (y * (1 - y) ^ m) y := by
  have h1 := ((hasDerivAt_id y).const_sub (1 : ℝ)).pow (m + 1)
  have h2 : HasDerivAt (fun y : ℝ => 1 + ((m : ℝ) + 1) * y) ((m : ℝ) + 1) y := by
    simpa using ((hasDerivAt_id y).const_mul ((m : ℝ) + 1)).const_add 1
  refine (((h1.mul h2).neg).div_const (((m : ℝ) + 1) * (m + 2))).congr_deriv ?_
  simp only [id, Pi.pow_apply, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

private lemma integral_V (m : ℕ) (τ : ℝ) :
    ∫ y in τ..1, y * (1 - y) ^ m = (1 - τ) ^ (m + 1) * (1 + ((m : ℝ) + 1) * τ) / (((m : ℝ) + 1) * (m + 2)) := by
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_V m y)
    ((continuous_id.mul ((continuous_const.sub continuous_id).pow m)).intervalIntegrable _ _)]
  simp
  ring

private lemma choose_three_cast (m : ℕ) :
    ((m + 3).choose 3 : ℝ) = ((m : ℝ) + 3) * (m + 2) * (m + 1) / 6 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (m + 3) 3
  simp [Nat.descFactorial, Nat.factorial] at h
  have h' : (((m + 3) * ((m + 2) * (m + 1)) : ℕ) : ℝ) = (6 * (m + 3).choose 3 : ℕ) := by
    rw [← h]; ring_nf
  push_cast at h'
  linarith

private lemma choose_two_cast (m : ℕ) :
    ((m + 3).choose 2 : ℝ) = ((m : ℝ) + 3) * (m + 2) / 2 := by
  rw [Nat.cast_choose_two]; push_cast; ring

/-- The antiderivative of `V_n` (proof of the chord-function formula); the identity holds for every
real `τ` (the paper uses it for `τ < 1`). -/
theorem nextOrder_Vn_eq (n : ℕ) (hn : 3 ≤ n) (τ : ℝ) :
    nextOrderV n τ =
      2 * (1 - τ) ^ (n - 2) * (1 + ((n : ℝ) - 2) * τ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [nextOrderV, Nat.add_sub_cancel, integral_V]
  have : m + 3 - 2 = m + 1 := by omega
  rw [this]; push_cast
  have h1 : ((m : ℝ) + 3 - 2) = m + 1 := by ring
  have h2 : ((m : ℝ) + 3 - 1) = m + 2 := by ring
  rw [h1, h2]; ring

/-- `V_n(1) = 0`. -/
theorem nextOrder_Vn_one (n : ℕ) : nextOrderV n 1 = 0 := by simp [nextOrderV]

/-- `8·binom(n,3)·2B(2,n-2) = 8n/3` (proof of the chord-function formula), with
`B(2,n-2) = ∫₀¹ y(1-y)^{n-3}`. -/
theorem nextOrder_two_beta (n : ℕ) (hn : 3 ≤ n) :
    8 * (n.choose 3 : ℝ) * (2 * ∫ y in (0 : ℝ)..1, y * (1 - y) ^ (n - 3)) = 8 * n / 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [Nat.add_sub_cancel, integral_V, choose_three_cast]
  push_cast
  field_simp
  ring

/-- `8·binom(n,3)·V_n(τ) = (8/3) k_n(τ)` (proof of the chord-function formula). -/
theorem nextOrder_Vn_kn (n : ℕ) (hn : 3 ≤ n) (τ : ℝ) :
    8 * (n.choose 3 : ℝ) * nextOrderV n τ = 8 / 3 * nextOrderK n τ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [nextOrderV, nextOrderK, Nat.add_sub_cancel, integral_V, choose_three_cast]
  have : m + 3 - 2 = m + 1 := by omega
  rw [this]; push_cast
  field_simp
  ring

private lemma hasDerivAt_K (m : ℕ) (z : ℝ) :
    HasDerivAt (fun z : ℝ => -((1 - z) ^ (m + 2) * (2 + ((m : ℝ) + 1) * z)))
      (((m : ℝ) + 3) * (1 - z) ^ (m + 1) * (1 + ((m : ℝ) + 1) * z)) z := by
  have h1 := ((hasDerivAt_id z).const_sub (1 : ℝ)).pow (m + 2)
  have h2 : HasDerivAt (fun z : ℝ => 2 + ((m : ℝ) + 1) * z) ((m : ℝ) + 1) z := by
    simpa using ((hasDerivAt_id z).const_mul ((m : ℝ) + 1)).const_add 2
  refine ((h1.mul h2).neg).congr_deriv ?_
  simp only [id, Pi.pow_apply, show m + 2 - 1 = m + 1 by omega]
  push_cast
  ring

/-- `∫₀¹ k_n = 2` (Notation paragraph of the paper). -/
theorem nextOrder_integral_kn (n : ℕ) (hn : 3 ≤ n) : ∫ z in (0 : ℝ)..1, nextOrderK n z = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hk : ∀ z, nextOrderK (m + 3) z = ((m : ℝ) + 3) * (1 - z) ^ (m + 1) * (1 + ((m : ℝ) + 1) * z) := by
    intro z
    rw [nextOrderK, show m + 3 - 2 = m + 1 by omega]; push_cast; ring
  simp_rw [hk]
  rw [integral_eq_sub_of_hasDerivAt (fun z _ => hasDerivAt_K m z)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

/-- `W_n(τ) = 2B(2,n-2) - V_n(min(τ,1))`; in particular `W_n = 2B(2,n-2) - V_n` on
`[0,1)` and `W_n = 2B(2,n-2)` on `[1,∞)` (proof of the chord-function formula). The identity
holds for every real `τ`. -/
theorem nextOrder_Wn_eq (n : ℕ) (τ : ℝ) :
    nextOrderW n τ = 2 * (∫ y in (0 : ℝ)..1, y * (1 - y) ^ (n - 3)) - nextOrderV n (min τ 1) := by
  have hi : ∀ u v : ℝ, IntervalIntegrable (fun y : ℝ => y * (1 - y) ^ (n - 3)) volume u v :=
    fun u v => (by fun_prop : Continuous fun y : ℝ => y * (1 - y) ^ (n - 3)).intervalIntegrable _ _
  rw [nextOrderW, nextOrderV, ← integral_add_adjacent_intervals (hi 0 (min τ 1)) (hi (min τ 1) 1)]
  ring

/-- `4·binom(n,2) = binom(n,3)·12·∫₀¹(1-y)^{n-3}` (proof of the Crofton-type lemma). -/
theorem nextOrder_count (n : ℕ) (hn : 3 ≤ n) :
    4 * (n.choose 2 : ℝ) = (n.choose 3 : ℝ) * 12 * ∫ y in (0 : ℝ)..1, (1 - y) ^ (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [Nat.add_sub_cancel, choose_two_cast, choose_three_cast]
  have : ∫ y in (0 : ℝ)..1, (1 - y) ^ m = 1 / ((m : ℝ) + 1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun y => y ^ m) (1 : ℝ)]
    simp [integral_pow]
  rw [this]
  field_simp
  ring

/-- The assembly step of the proof of the chord-function formula: from
`D^K(n) = 8·binom(n,3)∫₀^∞ W_n Ψ_K` and `∫₀^∞ Ψ_K = π²` (the Plancherel lemma) one gets
`D^K(n) = (8π²/3)n - (8/3)∫₀¹ k_n Ψ_K`. Here `Ψ` is any function integrable on `(0,∞)` with
integral `π²`. -/
theorem nextOrder_D_formula (n : ℕ) (hn : 3 ≤ n) (Ψ : ℝ → ℝ) (hΨ : IntegrableOn Ψ (Ioi 0))
    (hΨπ : ∫ z in Ioi (0 : ℝ), Ψ z = Real.pi ^ 2) :
    8 * (n.choose 3 : ℝ) * ∫ τ in Ioi (0 : ℝ), nextOrderW n τ * Ψ τ =
      8 * Real.pi ^ 2 / 3 * n - 8 / 3 * ∫ z in (0 : ℝ)..1, nextOrderK n z * Ψ z := by
  set B := ∫ y in (0 : ℝ)..1, y * (1 - y) ^ (n - 3)
  have hVc : Continuous fun τ : ℝ => nextOrderV n (min τ 1) := by
    have : (fun τ : ℝ => nextOrderV n (min τ 1)) = fun τ =>
        2 * (1 - min τ 1) ^ (n - 2) * (1 + ((n : ℝ) - 2) * min τ 1) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      funext τ; exact nextOrder_Vn_eq n hn _
    rw [this]; fun_prop
  -- `V_n(min τ 1)` is bounded on `(0,∞)`, by its sup on `[0,1]`.
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun τ => nextOrderV n τ) (hVc.continuousOn (s := Icc 0 1) |>.congr fun τ hτ => by
      simp [min_eq_left hτ.2])
  have hbd : ∀ᵐ τ ∂(volume.restrict (Ioi (0 : ℝ))), ‖nextOrderV n (min τ 1)‖ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun τ hτ =>
      hC _ ⟨le_min (le_of_lt hτ) zero_le_one, min_le_right _ _⟩
  have hvΨ : IntegrableOn (fun τ => nextOrderV n (min τ 1) * Ψ τ) (Ioi 0) :=
    hΨ.bdd_mul hVc.aestronglyMeasurable hbd
  have hW : ∫ τ in Ioi (0 : ℝ), nextOrderW n τ * Ψ τ =
      ∫ τ in Ioi (0 : ℝ), (2 * B * Ψ τ - nextOrderV n (min τ 1) * Ψ τ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [nextOrder_Wn_eq n τ]; ring
  have hsplit : ∫ τ in Ioi (0 : ℝ), nextOrderV n (min τ 1) * Ψ τ =
      ∫ z in (0 : ℝ)..1, nextOrderV n z * Ψ z := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hvΨ.mono_set Ioc_subset_Ioi_self) (hvΨ.mono_set (Ioi_subset_Ioi zero_le_one))]
    have h1 : ∫ τ in Ioi (1 : ℝ), nextOrderV n (min τ 1) * Ψ τ = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) fun τ hτ => by
        simp [min_eq_right (le_of_lt (mem_Ioi.mp hτ)), nextOrder_Vn_one]]
      simp
    rw [h1, add_zero, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by simp [min_eq_left hτ.2]
  rw [hW, integral_sub (hΨ.const_mul _) hvΨ, MeasureTheory.integral_const_mul, hΨπ, hsplit, mul_sub]
  have hk : 8 * (n.choose 3 : ℝ) * ∫ z in (0 : ℝ)..1, nextOrderV n z * Ψ z =
      8 / 3 * ∫ z in (0 : ℝ)..1, nextOrderK n z * Ψ z := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1; funext z
    rw [← mul_assoc, nextOrder_Vn_kn n hn z, mul_assoc]
  rw [hk]
  have hb := nextOrder_two_beta n hn
  congr 1
  calc 8 * (n.choose 3 : ℝ) * (2 * B * Real.pi ^ 2)
      = (8 * (n.choose 3 : ℝ) * (2 * B)) * Real.pi ^ 2 := by ring
    _ = 8 * Real.pi ^ 2 / 3 * n := by rw [hb]; ring

end KHoles
