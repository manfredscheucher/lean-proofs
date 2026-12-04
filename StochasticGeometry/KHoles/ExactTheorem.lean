/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ChordLayer

/-!
# The chord-function formula and the explicit bounds on the deficit

The chord-function formula and the proposition with explicit bounds on the deficit of the
follow-up paper on holes in random point sets (in preparation). Throughout `K` is a convex body
(convex, compact, of area one), `W_n = nextOrderW n`, `ω_n = nextOrderK n`, `Ψ_K = PsiK K`.

Unlike the paper, the lemma `∫_0^∞ Ψ_K = π²` is proved without Fourier analysis:
`D^K(n) = 8 binom(n,3) ∫_0^∞ W_n Ψ_K` (`ofReal_Dfct_eq`, `ChordLayer.lean`), and the
weights `(8 binom(n,3)/n) W_n(τ) = 8/3 - (8/3)(1-m)^{n-2}(1+(n-2)m)`, `m = min(τ,1)`, lie in
`[0, 8/3]` and tend to `8/3` for every `τ > 0` (`wN_eq`, `wN_le`, `tendsto_wN`). Since
`D^K(n)/n → 8π²/3` by the error-term theorem (`error_term_three_holes`, proved via the boundary
strip, not via the chord-function formula; `tendsto_Dfct_div`), Fatou's lemma gives
`(8/3) ∫ Ψ_K ≤ 8π²/3 < ∞`, and then dominated convergence gives `(8/3) ∫ Ψ_K = 8π²/3`
(`lintegral_PsiK_eq`, `integrableOn_PsiK`, `integral_PsiK`).

* `thm_exact`: `Ψ_K ≥ 0`, `Ψ_K` is integrable on `(0,∞)` with integral `π²`, and
  `EH_3^K(n) = 2n² - (2 + 8π²/3) n + (8/3) ∫_0^1 ω_n Ψ_K` for `n ≥ 3`
  (from `nextOrder_D_formula`).
* `Eerr_eq`: `E(n) = (8/3) ∫_0^1 ω_n Ψ_K`; `intervalIntegrable_K_PsiK`.
* `Dfct_le_exact`: `D^K(n) ≤ (8π²/3) n`; `prop_errorexplicit`:
  `(8π²/3) n - 140 √n ≤ D^K(n) ≤ (8π²/3) n` (lower bound from `Dfct_sub_ge`).
-/

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

namespace KHoles

variable {K : Set (ℝ × ℝ)}

/-! ### The weights `(8 binom(n,3)/n) W_n` -/

/-- `(8 binom(n,3)/n) W_n(τ) = 8/3 - (8/3)(1-m)^{n-2}(1+(n-2)m)` with `m = min(τ,1)`. -/
theorem wN_eq {n : ℕ} (hn : 3 ≤ n) (τ : ℝ) :
    8 * (n.choose 3 : ℝ) / n * nextOrderW n τ =
      8 / 3 - 8 / 3 * ((1 - min τ 1) ^ (n - 2) * (1 + ((n : ℝ) - 2) * min τ 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hW : 8 * (n.choose 3 : ℝ) * nextOrderW n τ =
      n * (8 / 3 - 8 / 3 * ((1 - min τ 1) ^ (n - 2) * (1 + ((n : ℝ) - 2) * min τ 1))) := by
    rw [nextOrder_Wn_eq, mul_sub, nextOrder_two_beta n hn, nextOrder_Vn_kn n hn, nextOrderK]
    ring
  rw [div_mul_eq_mul_div, hW, mul_div_cancel_left₀ _ hn0]

theorem wN_le (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) : 8 * (n.choose 3 : ℝ) / n * nextOrderW n τ ≤ 8 / 3 := by
  rcases lt_or_ge n 3 with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    norm_num
  · have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h
    have hm0 : 0 ≤ min τ 1 := le_min hτ zero_le_one
    have hP : 0 ≤ (1 - min τ 1) ^ (n - 2) * (1 + ((n : ℝ) - 2) * min τ 1) :=
      mul_nonneg (pow_nonneg (by linarith [min_le_right τ 1]) _)
        (add_nonneg zero_le_one (mul_nonneg (by linarith) hm0))
    rw [wN_eq h]
    linarith

/-- For `τ > 0`, `(8 binom(n,3)/n) W_n(τ) → 8/3`. -/
theorem tendsto_wN {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n : ℕ => 8 * (n.choose 3 : ℝ) / n * nextOrderW n τ) atTop (𝓝 (8 / 3)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = min τ 1 := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ lt_min hτ one_pos
  have hm1 : m ≤ 1 := hm ▸ min_le_right τ 1
  have hr0 : 0 ≤ 1 - m := by linarith
  have hr1 : |1 - m| < 1 := by rw [abs_of_nonneg hr0]; linarith
  have h1 : Tendsto (fun k : ℕ => (1 - m) ^ k * (1 + (k : ℝ) * m)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 (by linarith : 1 - m < 1)).add
      ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr1).const_mul m)
    rw [mul_zero, add_zero] at this
    exact this.congr fun k => by ring
  have h2 : Tendsto (fun n : ℕ => (1 - m) ^ (n - 2) * (1 + ((n : ℝ) - 2) * m)) atTop (𝓝 0) := by
    refine (h1.comp (tendsto_sub_atTop_nat 2)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Function.comp_apply, Nat.cast_sub hn, Nat.cast_ofNat]
  have h3 := (tendsto_const_nhds (x := (8 / 3 : ℝ))).sub (h2.const_mul (8 / 3))
  rw [mul_zero, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [wN_eq hn, ← hm]

/-! ### `D^K(n)/n → 8π²/3` (error-term theorem) -/

theorem tendsto_Dfct_div (hK : Convex ℝ K) (hK1 : volume K = 1) :
    Tendsto (fun n : ℕ => Dfct K n / n) atTop (𝓝 (8 * π ^ 2 / 3)) := by
  have hs : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h0 : Tendsto (fun n : ℕ => Dfct K n / n - 8 * π ^ 2 / 3) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => 5600 * (√(n : ℝ))⁻¹) ?_
      (by simpa using hs.const_mul 5600)
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn0 : (0 : ℝ) < n := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
    have hab : |Dfct K n - 8 * π ^ 2 / 3 * n| ≤ 5600 * √(n : ℝ) := by
      have h1 := Dfct_sub_ge hK hK1 hn
      have h2 := Dfct_sub_le hK hK1 hn
      rw [abs_le]
      constructor <;> linarith [Real.sqrt_nonneg (n : ℝ)]
    have hkey : (√(n : ℝ))⁻¹ * n = √(n : ℝ) := by
      rw [inv_mul_eq_div, div_eq_iff hsq.ne', Real.mul_self_sqrt hn0.le]
    rw [Real.norm_eq_abs, show Dfct K n / n - 8 * π ^ 2 / 3 = (Dfct K n - 8 * π ^ 2 / 3 * n) / n by
      rw [sub_div, mul_div_cancel_right₀ _ hn0.ne'], abs_div, abs_of_pos hn0, div_le_iff₀ hn0,
      mul_assoc, hkey]
    exact hab
  have h1 := h0.add_const (8 * π ^ 2 / 3)
  rw [zero_add] at h1
  exact h1.congr fun n => sub_add_cancel _ _

/-! ### `∫_0^∞ Ψ_K = π²` (via Fatou and dominated convergence) -/

theorem lintegral_W_Psi_ne_top (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1)
    {n : ℕ} (hn : 3 ≤ n) :
    ∫⁻ τ in Ioi 0, ENNReal.ofReal (nextOrderW n τ) * ENNReal.ofReal (PsiK K τ) ≠ ⊤ := by
  intro hL
  have h8 : 8 * (n.choose 3 : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne')
  have hD := ofReal_Dfct_eq hK hKc hK1 hn
  rw [hL, ENNReal.mul_top h8] at hD
  exact ENNReal.ofReal_ne_top hD

/-- `D^K(n) = 8 binom(n,3) (∫_0^∞ W_n Ψ_K).toReal`. -/
theorem Dfct_eq_toReal (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) {n : ℕ}
    (hn : 3 ≤ n) :
    Dfct K n = 8 * n.choose 3 * (∫⁻ τ in Ioi 0,
      ENNReal.ofReal (nextOrderW n τ) * ENNReal.ofReal (PsiK K τ)).toReal := by
  have hD0 : 0 ≤ Dfct K n := le_trans (by positivity) (Dfct_ge hK hK1 hn)
  rw [← ENNReal.toReal_ofReal hD0, ofReal_Dfct_eq hK hKc hK1 hn, ENNReal.toReal_mul,
    ENNReal.toReal_mul]
  simp

/-- The Fatou sequence `(8 binom(n,3)/n) W_n Ψ_K` (in `ℝ≥0∞`). -/
noncomputable def fatouSeq (K : Set (ℝ × ℝ)) (n : ℕ) (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (8 * (n.choose 3 : ℝ) / n * nextOrderW n z) * ENNReal.ofReal (PsiK K z)

theorem measurable_fatouSeq (hKc : IsCompact K) (n : ℕ) : Measurable (fatouSeq K n) :=
  (ENNReal.measurable_ofReal.comp ((continuous_nextOrderW n).measurable.const_mul _)).mul
    (ENNReal.measurable_ofReal.comp (measurable_PsiK hKc))

theorem lintegral_fatouSeq (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) {n : ℕ}
    (hn : 3 ≤ n) : ∫⁻ z in Ioi 0, fatouSeq K n z = ENNReal.ofReal (Dfct K n / n) := by
  have hc : 0 ≤ 8 * (n.choose 3 : ℝ) / n := by positivity
  have hL := lintegral_W_Psi_ne_top hK hKc hK1 hn
  calc ∫⁻ z in Ioi 0, fatouSeq K n z
      = ENNReal.ofReal (8 * (n.choose 3 : ℝ) / n) * ∫⁻ τ in Ioi 0,
          ENNReal.ofReal (nextOrderW n τ) * ENNReal.ofReal (PsiK K τ) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z => ?_
        rw [fatouSeq, ENNReal.ofReal_mul hc, mul_assoc]
    _ = ENNReal.ofReal (Dfct K n / n) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hL]
        rw [← ENNReal.ofReal_mul hc, Dfct_eq_toReal hK hKc hK1 hn]
        congr 1
        ring

theorem tendsto_fatouSeq {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n => fatouSeq K n z) atTop
      (𝓝 (ENNReal.ofReal (8 / 3) * ENNReal.ofReal (PsiK K z))) :=
  ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_wN hz)) (Or.inr ENNReal.ofReal_ne_top)

theorem tendsto_lintegral_fatouSeq (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) :
    Tendsto (fun n => ∫⁻ z in Ioi 0, fatouSeq K n z) atTop
      (𝓝 (ENNReal.ofReal (8 * π ^ 2 / 3))) := by
  refine (ENNReal.tendsto_ofReal (tendsto_Dfct_div hK hK1)).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact (lintegral_fatouSeq hK hKc hK1 hn).symm

/-- `∫_0^∞ Ψ_K = π²` in `ℝ≥0∞`. -/
theorem lintegral_PsiK_eq (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) :
    ∫⁻ z in Ioi 0, ENNReal.ofReal (PsiK K z) = ENNReal.ofReal (π ^ 2) := by
  have h83 : ENNReal.ofReal (8 / 3) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hInt := tendsto_lintegral_fatouSeq hK hKc hK1
  -- Fatou: `(8/3) ∫ Ψ_K ≤ 8π²/3`, so `∫ Ψ_K < ∞`
  have hfatou : ENNReal.ofReal (8 / 3) * ∫⁻ z in Ioi 0, ENNReal.ofReal (PsiK K z) ≤
      ENNReal.ofReal (8 * π ^ 2 / 3) :=
    calc ENNReal.ofReal (8 / 3) * ∫⁻ z in Ioi 0, ENNReal.ofReal (PsiK K z)
        = ∫⁻ z in Ioi 0, liminf (fun n => fatouSeq K n z) atTop := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_congr_fun measurableSet_Ioi fun z hz =>
            (tendsto_fatouSeq hz).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ z in Ioi 0, fatouSeq K n z) atTop :=
          lintegral_liminf_le (measurable_fatouSeq hKc)
      _ = ENNReal.ofReal (8 * π ^ 2 / 3) := hInt.liminf_eq
  have hfin : ∫⁻ z in Ioi 0, ENNReal.ofReal (PsiK K z) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top h83] at hfatou
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hfatou)
  -- dominated convergence with the bound `(8/3) Ψ_K`
  have hdom := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (fun z => ENNReal.ofReal (8 / 3) * ENNReal.ofReal (PsiK K z)) (measurable_fatouSeq hKc)
    (fun n => (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun z hz => by
      rw [fatouSeq]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (wN_le n (le_of_lt hz))) _))
    (by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun z hz => tendsto_fatouSeq hz))
  have heq := tendsto_nhds_unique hdom hInt
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    show (8 * π ^ 2 / 3 : ℝ) = 8 / 3 * π ^ 2 by ring, ENNReal.ofReal_mul (by norm_num)] at heq
  exact (ENNReal.mul_right_inj h83 ENNReal.ofReal_ne_top).mp heq

theorem integrableOn_PsiK (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) :
    IntegrableOn (PsiK K) (Ioi 0) := by
  refine (lintegral_ofReal_ne_top_iff_integrable (measurable_PsiK hKc).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun z hz =>
      PsiK_nonneg hK hKc hz))).mp ?_
  rw [lintegral_PsiK_eq hK hKc hK1]
  exact ENNReal.ofReal_ne_top

/-- `∫_0^∞ Ψ_K = π²`. -/
theorem integral_PsiK (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) :
    ∫ z in Ioi 0, PsiK K z = π ^ 2 := by
  have h := lintegral_PsiK_eq hK hKc hK1
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_PsiK hK hKc hK1)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun z hz =>
      PsiK_nonneg hK hKc hz))] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun z hz =>
    PsiK_nonneg hK hKc hz) (by positivity)).mp h

/-! ### The chord-function formula -/

theorem integrableOn_W_PsiK (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) {n : ℕ}
    (hn : 3 ≤ n) : IntegrableOn (fun τ => nextOrderW n τ * PsiK K τ) (Ioi 0) := by
  have hc : 0 < 8 * (n.choose 3 : ℝ) / n :=
    div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.choose_pos hn)))
      (Nat.cast_pos.mpr (by omega))
  refine (integrableOn_PsiK hK hKc hK1).bdd_mul (c := 8 / 3 / (8 * (n.choose 3 : ℝ) / n))
    (continuous_nextOrderW n).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun τ hτ => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (nextOrderW_nonneg n (le_of_lt hτ)), le_div_iff₀' hc]
  exact wN_le n (le_of_lt hτ)

/-- `D^K(n) = 8 binom(n,3) ∫_0^∞ W_n Ψ_K` (proof of the chord-function formula). -/
theorem Dfct_eq_integral (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) {n : ℕ}
    (hn : 3 ≤ n) : Dfct K n = 8 * n.choose 3 * ∫ τ in Ioi 0, nextOrderW n τ * PsiK K τ := by
  rw [Dfct_eq_toReal hK hKc hK1 hn, integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun τ hτ =>
      mul_nonneg (nextOrderW_nonneg n (le_of_lt hτ)) (PsiK_nonneg hK hKc hτ)))
    (integrableOn_W_PsiK hK hKc hK1 hn).aestronglyMeasurable]
  congr 2
  refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
  rw [ENNReal.ofReal_mul (nextOrderW_nonneg n (le_of_lt hτ))]

/-- `D^K(n) = (8π²/3) n - (8/3) ∫_0^1 ω_n Ψ_K`. -/
theorem Dfct_eq_exact (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) {n : ℕ}
    (hn : 3 ≤ n) :
    Dfct K n = 8 * π ^ 2 / 3 * n - 8 / 3 * ∫ z in (0 : ℝ)..1, nextOrderK n z * PsiK K z := by
  rw [Dfct_eq_integral hK hKc hK1 hn, nextOrder_D_formula n hn _ (integrableOn_PsiK hK hKc hK1)
    (integral_PsiK hK hKc hK1)]

/-- **The chord-function formula.** -/
theorem thm_exact (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) :
    (∀ z, 0 < z → 0 ≤ PsiK K z) ∧ IntegrableOn (PsiK K) (Ioi 0) ∧
    ∫ z in Ioi 0, PsiK K z = π ^ 2 ∧
    ∀ n, 3 ≤ n → (EH K n 3).toReal =
      2 * n ^ 2 - (2 + 8 * π ^ 2 / 3) * n + 8 / 3 * ∫ z in (0 : ℝ)..1, nextOrderK n z * PsiK K z := by
  refine ⟨fun z hz => PsiK_nonneg hK hKc hz, integrableOn_PsiK hK hKc hK1,
    integral_PsiK hK hKc hK1, fun n hn => ?_⟩
  rw [EH_three_toReal_eq, Dfct_eq_exact hK hKc hK1 hn]
  ring

/-- `E(n) = (8/3) ∫_0^1 ω_n Ψ_K` for `n ≥ 3`. -/
theorem Eerr_eq (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) {n : ℕ} (hn : 3 ≤ n) :
    Eerr K n = 8 / 3 * ∫ z in (0 : ℝ)..1, nextOrderK n z * PsiK K z := by
  rw [Eerr, (thm_exact hK hKc hK1).2.2.2 n hn]
  ring

theorem continuous_nextOrderK (n : ℕ) : Continuous (nextOrderK n) :=
  (by fun_prop : Continuous fun z : ℝ => (n : ℝ) * (1 - z) ^ (n - 2) * (1 + ((n : ℝ) - 2) * z))

/-- `z ↦ ω_n(z) Ψ_K(z)` is integrable on `[0,1]` (`ω_n` is bounded there). -/
theorem intervalIntegrable_K_PsiK (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1)
    (n : ℕ) : IntervalIntegrable (fun z => nextOrderK n z * PsiK K z) volume 0 1 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_nextOrderK n).continuousOn (s := Icc (0 : ℝ) 1)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact ((integrableOn_PsiK hK hKc hK1).mono_set Ioc_subset_Ioi_self).bdd_mul
    (continuous_nextOrderK n).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun z hz => hC z (Ioc_subset_Icc_self hz)))

theorem nextOrderK_nonneg {n : ℕ} (hn : 3 ≤ n) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ nextOrderK n z := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
    (add_nonneg zero_le_one (mul_nonneg (by linarith) hz0))

/-- The chord-function formula, last claim: `D^K(n) ≤ (8π²/3) n`. -/
theorem Dfct_le_exact (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) {n : ℕ}
    (hn : 3 ≤ n) : Dfct K n ≤ 8 * π ^ 2 / 3 * n := by
  have h : 0 ≤ ∫ z in (0 : ℝ)..1, nextOrderK n z * PsiK K z := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_nonneg measurableSet_Ioc fun z hz =>
      mul_nonneg (nextOrderK_nonneg hn hz.1.le hz.2) (PsiK_nonneg hK hKc hz.1)
  rw [Dfct_eq_exact hK hKc hK1 hn]
  linarith

/-- **Explicit bounds on the deficit.** `(8π²/3) n - 140 √n ≤ D^K(n) ≤ (8π²/3) n`. -/
theorem prop_errorexplicit (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) {n : ℕ}
    (hn : 3 ≤ n) : 8 * π ^ 2 / 3 * n - 140 * √(n : ℝ) ≤ Dfct K n ∧ Dfct K n ≤ 8 * π ^ 2 / 3 * n :=
  ⟨by linarith [Dfct_sub_ge hK hK1 hn], Dfct_le_exact hK hKc hK1 hn⟩

end KHoles
