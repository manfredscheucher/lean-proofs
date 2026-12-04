/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.NcDefs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Calculus lemmas for the per-pair domination

Used in the proof of part (b) of the theorem on non-convex regions of the follow-up paper on holes
in random point sets (in preparation). Throughout, `4 ≤ n`, `N = n - 2` and
`m = n - 3` (natural subtraction, cast to `ℝ`), so `m ≥ 1` and `N ≤ 2m`.

* `one_sub_pow_le_exp`: `(1 - A)^m ≤ e^{-m A}` in `ℝ≥0∞`;
* `natSub_two_le`, `one_le_natSub_three`: `N ≤ 2m`, `1 ≤ m`;
* `N_exp_le`: `N e^{-mX} ≤ 2/X`; `N_exp_sq_le`: `N e^{-m h²/4} ≤ 8/h²`;
* `lintegral_exp_height`: `N ∫_0^∞ e^{-m h A} dh ≤ 2/A`;
* `lintegral_inv_sq_Ioi`: `∫_{h₀}^∞ 8/h² dh = 8/h₀`;
* `lintegral_inv_sqrt_Ioc`: `∫_0^H h^{-1/2} dh = 2√H`;
* `rpow_neg_le_mul`: `η^{-a} ≤ Δ^{3/2-a} η^{-3/2}` for `0 < η ≤ Δ`, `0 ≤ a ≤ 3/2`;
  `rpow_neg_three_halves_le`: `η^{-3/2} ≤ (δ₁δ₂)^{-3/4}` for `0 < δᵢ ≤ η`;
* `setLIntegral_strip_exp_le`: the integral of `N e^{-m q₂ A}` over a set contained in
  `I × (0, ∞)` is at most `|I| · 2/A`;
* `setLIntegral_le_of_fiber`: if every horizontal fibre of `R` at height `h ∈ J` lies in a set
  of measure `≤ w(h)` (and `R` lies above `J`), then `∫_R f(q₂) ≤ ∫_J w(h) f(h) dh` (Tonelli).
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-! ### Elementary inequalities -/

/-- `(1 - A)^m ≤ e^{-m A}` in `ℝ≥0∞` (for `A ≥ 1` and `m ≥ 1` the left side vanishes; for
`A = ⊤` the right side is `1`). -/
theorem one_sub_pow_le_exp (A : ℝ≥0∞) (m : ℕ) :
    (1 - A) ^ m ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) * A.toReal)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases le_or_gt A 1 with hA | hA
  · have hAt : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hA
    have ha1 : A.toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hA
      simpa using this
    have h1 : 1 - A = ENNReal.ofReal (1 - A.toReal) := by
      rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hAt]
    rw [h1, ← ENNReal.ofReal_pow (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by linarith)
    linarith [Real.add_one_le_exp (-A.toReal)]
  · rw [tsub_eq_zero_of_le hA.le, zero_pow hm.ne']
    positivity

/-- `N ≤ 2m` for `N = n - 2`, `m = n - 3`, `n ≥ 4`. -/
theorem natSub_two_le {n : ℕ} (hn : 4 ≤ n) : ((n - 2 : ℕ) : ℝ) ≤ 2 * ((n - 3 : ℕ) : ℝ) := by
  have : n - 2 ≤ 2 * (n - 3) := by omega
  exact_mod_cast this

/-- `1 ≤ m` for `m = n - 3`, `n ≥ 4`. -/
theorem one_le_natSub_three {n : ℕ} (hn : 4 ≤ n) : (1 : ℝ) ≤ ((n - 3 : ℕ) : ℝ) := by
  have : 1 ≤ n - 3 := by omega
  exact_mod_cast this

/-- `y e^{-y} ≤ 1` (from `1 + y ≤ e^y`). -/
lemma mul_exp_neg_le_one (y : ℝ) : y * Real.exp (-y) ≤ 1 := by
  have h1 := Real.add_one_le_exp y
  have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_right (show y ≤ Real.exp y - 1 by linarith)
    (Real.exp_pos (-y)).le
  nlinarith [Real.exp_pos (-y)]

/-- `N e^{-mX} ≤ 2/X` (since `m X e^{-mX} ≤ 1` and `N ≤ 2m`). -/
theorem N_exp_le {n : ℕ} (hn : 4 ≤ n) {X : ℝ} (hX : 0 < X) :
    ((n - 2 : ℕ) : ℝ) * Real.exp (-((n - 3 : ℕ) : ℝ) * X) ≤ 2 / X := by
  have hN := natSub_two_le hn
  have key := mul_exp_neg_le_one (((n - 3 : ℕ) : ℝ) * X)
  rw [← neg_mul] at key
  have he := (Real.exp_pos (-((n - 3 : ℕ) : ℝ) * X)).le
  rw [le_div_iff₀ hX]
  nlinarith [mul_le_mul_of_nonneg_right hN he]

/-- `N e^{-m h²/4} ≤ 8/h²`. -/
theorem N_exp_sq_le {n : ℕ} (hn : 4 ≤ n) {h : ℝ} (hh : 0 < h) :
    ((n - 2 : ℕ) : ℝ) * Real.exp (-((n - 3 : ℕ) : ℝ) * (h ^ 2 / 4)) ≤ 8 / h ^ 2 := by
  have := N_exp_le hn (X := h ^ 2 / 4) (by positivity)
  rwa [show 2 / (h ^ 2 / 4) = 8 / h ^ 2 by field_simp; ring] at this

/-! ### One-dimensional integrals -/

/-- `N ∫_0^∞ e^{-m h A} dh ≤ 2/A`. -/
theorem lintegral_exp_height {n : ℕ} (hn : 4 ≤ n) {A : ℝ} (hA : 0 < A) :
    ((n - 2 : ℕ) : ℝ≥0∞) *
        ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((n - 3 : ℕ) : ℝ) * (h * A))) ≤
      ENNReal.ofReal (2 / A) := by
  set m : ℝ := ((n - 3 : ℕ) : ℝ) with hm
  have hm1 : 1 ≤ m := one_le_natSub_three hn
  have hmA : 0 < m * A := mul_pos (by linarith) hA
  have hint : ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-m * (h * A))) =
      ENNReal.ofReal (1 / (m * A)) := by
    have heq : ∀ h : ℝ, -m * (h * A) = (-(m * A)) * h := fun h => by ring
    simp_rw [heq]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) 0)
      (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi (by linarith) 0,
      mul_zero, Real.exp_zero, neg_div_neg_eq]
  rw [hint, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_one_div, div_le_div_iff₀ hmA hA]
  nlinarith [natSub_two_le hn]

/-- `∫_{h₀}^∞ 8/h² dh = 8/h₀`. -/
theorem lintegral_inv_sq_Ioi {h₀ : ℝ} (h0 : 0 < h₀) :
    ∫⁻ h in Ioi h₀, ENNReal.ofReal (8 / h ^ 2) = ENNReal.ofReal (8 / h₀) := by
  have hcongr : EqOn (fun h : ℝ => ENNReal.ofReal (8 / h ^ 2))
      (fun h => ENNReal.ofReal (8 * h ^ (-2 : ℝ))) (Ioi h₀) := by
    intro h hh
    have hpos : 0 < h := h0.trans hh
    simp only
    rw [Real.rpow_neg hpos.le, Real.rpow_two, div_eq_mul_inv]
  have hint : IntegrableOn (fun h : ℝ => 8 * h ^ (-2 : ℝ)) (Ioi h₀) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) h0).const_mul 8
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) h0]
  · congr 1
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun h hh => ?_
    have hpos : 0 < h := h0.trans hh
    positivity

/-- `∫_0^H h^{-1/2} dh = 2√H`. -/
theorem lintegral_inv_sqrt_Ioc {H : ℝ} (hH : 0 ≤ H) :
    ∫⁻ h in Ioc (0 : ℝ) H, ENNReal.ofReal (1 / Real.sqrt h) =
      ENNReal.ofReal (2 * Real.sqrt H) := by
  have hcongr : EqOn (fun h : ℝ => ENNReal.ofReal (1 / Real.sqrt h))
      (fun h => ENNReal.ofReal (h ^ (-(1 / 2) : ℝ))) (Ioc 0 H) := by
    intro h hh
    simp only
    rw [Real.rpow_neg hh.1.le, ← Real.sqrt_eq_rpow, one_div]
  have hr : (-1 : ℝ) < -(1 / 2) := by norm_num
  have hint : IntegrableOn (fun h : ℝ => h ^ (-(1 / 2) : ℝ)) (Ioc 0 H) :=
    (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := H)).1
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint, ← intervalIntegral.integral_of_le hH,
    integral_rpow (Or.inl hr)]
  · congr 1
    rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num),
      ← Real.sqrt_eq_rpow]
    ring
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun h hh => ?_
    exact Real.rpow_nonneg hh.1.le _

/-! ### Powers -/

/-- `η^{-a} ≤ Δ^{3/2-a} η^{-3/2}` for `0 < η ≤ Δ` and `0 ≤ a ≤ 3/2`. -/
theorem rpow_neg_le_mul {η Δ a : ℝ} (hη : 0 < η) (hηΔ : η ≤ Δ) (ha : a ≤ 3 / 2) :
    η ^ (-a) ≤ Δ ^ (3 / 2 - a) * η ^ (-(3 / 2 : ℝ)) := by
  have hsplit : η ^ (-a) = η ^ (3 / 2 - a) * η ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hη]
    ring_nf
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hη.le hηΔ (by linarith))
    (Real.rpow_nonneg hη.le _)

/-- `η^{-3/2} ≤ (δ₁δ₂)^{-3/4}` for `0 < δ₁ ≤ η` and `0 < δ₂ ≤ η`. -/
theorem rpow_neg_three_halves_le {η δ₁ δ₂ : ℝ} (h₁ : 0 < δ₁) (h₁η : δ₁ ≤ η) (h₂ : 0 < δ₂)
    (h₂η : δ₂ ≤ η) : η ^ (-(3 / 2 : ℝ)) ≤ (δ₁ * δ₂) ^ (-(3 / 4 : ℝ)) := by
  have hη : 0 < η := h₁.trans_le h₁η
  have hsq : η ^ (-(3 / 2 : ℝ)) = (η ^ 2) ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hη.le]
    norm_num
  rw [hsq]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos h₁ h₂)
    (by rw [sq]; exact mul_le_mul h₁η h₂η h₂.le hη.le) (by norm_num)

/-! ### Integrals over strips -/

/-- The integral of `N e^{-m q₂ A}` over a set `R ⊆ I × (0, ∞)` with `|I| ≤ w` is at most
`w · 2/A`. -/
theorem setLIntegral_strip_exp_le {n : ℕ} (hn : 4 ≤ n) {A w : ℝ} (hA : 0 < A) {I : Set ℝ}
    (hI : volume I ≤ ENNReal.ofReal w) {R : Set (ℝ × ℝ)} (hR : R ⊆ I ×ˢ Ioi 0) :
    ∫⁻ q in R, ENNReal.ofReal
        (((n - 2 : ℕ) : ℝ) * Real.exp (-((n - 3 : ℕ) : ℝ) * (q.2 * A))) ≤
      ENNReal.ofReal w * ENNReal.ofReal (2 / A) := by
  set g : ℝ → ℝ≥0∞ := fun h => ENNReal.ofReal (Real.exp (-((n - 3 : ℕ) : ℝ) * (h * A)))
  have hg : Measurable g := by unfold g; fun_prop
  have hfac : ∀ q : ℝ × ℝ, ENNReal.ofReal
      (((n - 2 : ℕ) : ℝ) * Real.exp (-((n - 3 : ℕ) : ℝ) * (q.2 * A))) =
      ((n - 2 : ℕ) : ℝ≥0∞) * ((fun _ => (1 : ℝ≥0∞)) q.1 * g q.2) := by
    intro q
    rw [one_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc ∫⁻ q in R, ENNReal.ofReal
        (((n - 2 : ℕ) : ℝ) * Real.exp (-((n - 3 : ℕ) : ℝ) * (q.2 * A)))
      ≤ ∫⁻ q in I ×ˢ Ioi 0, ENNReal.ofReal
        (((n - 2 : ℕ) : ℝ) * Real.exp (-((n - 3 : ℕ) : ℝ) * (q.2 * A))) := lintegral_mono_set hR
    _ = ((n - 2 : ℕ) : ℝ≥0∞) * (volume I * ∫⁻ h in Ioi (0 : ℝ), g h) := by
        simp_rw [hfac]
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), Measure.volume_eq_prod,
          ← Measure.prod_restrict, lintegral_prod_mul aemeasurable_const hg.aemeasurable,
          lintegral_const, Measure.restrict_apply_univ, one_mul]
    _ = volume I * (((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ h in Ioi (0 : ℝ), g h) := by ring
    _ ≤ ENNReal.ofReal w * ENNReal.ofReal (2 / A) := by
        gcongr
        exact lintegral_exp_height hn hA

/-- Tonelli with the horizontal integral inside: if `R` lies above `J` and every horizontal fibre
`{x | (x, h) ∈ R}`, `h ∈ J`, is contained in a set `I h` of measure `≤ w h`, then
`∫_R f(q₂) ≤ ∫_J w(h) f(h) dh`. -/
theorem setLIntegral_le_of_fiber {R : Set (ℝ × ℝ)} (hR : MeasurableSet R) {J : Set ℝ}
    (hJ : MeasurableSet J) {I : ℝ → Set ℝ} {w : ℝ → ℝ} {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hRI : ∀ q ∈ R, q.2 ∈ J ∧ q.1 ∈ I q.2)
    (hI : ∀ h ∈ J, volume (I h) ≤ ENNReal.ofReal (w h)) :
    ∫⁻ q in R, f q.2 ≤ ∫⁻ h in J, ENNReal.ofReal (w h) * f h := by
  have hm : Measurable (R.indicator fun q : ℝ × ℝ => f q.2) :=
    (hf.comp measurable_snd).indicator hR
  rw [← lintegral_indicator hR, ← lintegral_indicator hJ, Measure.volume_eq_prod,
    lintegral_prod_symm' _ hm]
  refine lintegral_mono fun h => ?_
  by_cases hh : h ∈ J
  · rw [indicator_of_mem hh]
    calc ∫⁻ x, R.indicator (fun q => f q.2) (x, h)
        ≤ ∫⁻ x, (toMeasurable volume (I h)).indicator (fun _ => f h) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : (x, h) ∈ R
          · rw [indicator_of_mem hx, indicator_of_mem (subset_toMeasurable _ _ (hRI _ hx).2)]
          · rw [indicator_of_notMem hx]
            positivity
      _ = f h * volume (I h) := by
          rw [lintegral_indicator (measurableSet_toMeasurable _ _), setLIntegral_const,
            measure_toMeasurable]
      _ ≤ ENNReal.ofReal (w h) * f h := by
          rw [mul_comm]
          gcongr
          exact hI h hh
  · rw [indicator_of_notMem hh]
    have h0 : ∀ x, R.indicator (fun q => f q.2) (x, h) = 0 := fun x =>
      indicator_of_notMem (fun hx => hh (hRI _ hx).1) _
    simp [h0]

end KHoles
