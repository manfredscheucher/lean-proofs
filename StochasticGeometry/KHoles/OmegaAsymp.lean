/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.NextOrderAlgebra

/-!
# Asymptotics of the kernel `ω_n`

The final step ("Finally, we substitute `z = u/n`") of the proofs of the theorem on smooth bodies
and the theorem on polygons in the follow-up paper on holes in random point sets (in preparation),
for the kernel
`ω_n(z) = n(1-z)^{n-2}(1+(n-2)z)` (`nextOrderK`, with `∫₀¹ ω_n = 2`).

* `nextOrderK_bounds`: `0 ≤ ω_n(z) ≤ n G(nz)` on `[0,1]` for `n ≥ 3`, where
  `G(u) = (1+u)e^{-u/3}` (`omegaDom`), i.e. `ω_n(u/n)/n ≤ (1+u)e^{-u/3}`;
* `omega_log_sq_bound`: `∫₀¹ ω_n ln²z = 2 ln² n + O(ln n)`;
* `omega_abs_log_bound`: `∫₀¹ ω_n |ln z| = O(ln n)`;
* `omega_poly_asymp` (polygon case): if `Ψ(z) = a ln² z + O(1 + ln(1/z))` on `(0,1/2]` and `Ψ` is
  bounded on `[1/2,1]`, then `∫₀¹ ω_n Ψ = 2a ln² n + O(ln n)`;
* `omega_smooth_asymp` (smooth case): if `z^{1/3}Ψ(z)` is bounded on `(0,1]` and tends to `L` as
  `z → 0⁺`, then `n^{-1/3}∫₀¹ ω_n Ψ → (5/3)Γ(2/3) L`, using
  `∫₀^∞ e^{-u}(1+u)u^{-1/3} du = Γ(2/3) + Γ(5/3)`;
* `omega_poly_intervalIntegrable`, `omega_smooth_intervalIntegrable`: integrability of `ω_n Ψ`.

The paper's bound `∫_{1/2}^1 ω_n ≤ n² 2^{2-n}` is not needed: the region `[1/2,1]` is absorbed
into the `O(ln n)` error via `|Ψ - a ln² z| ≤ (b+|a|)(1+|ln z|)` on all of `(0,1]`.
-/

open MeasureTheory Set Filter Topology Real intervalIntegral

namespace KHoles

/-- The dominating profile `G(u) = (1+u) e^{-u/3}` of `ω_n(u/n)/n`. -/
noncomputable def omegaDom (u : ℝ) : ℝ := (1 + u) * exp (-u / 3)

lemma omegaDom_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ omegaDom u := by
  unfold omegaDom; positivity

lemma continuous_nextOrderK (n : ℕ) : Continuous (nextOrderK n) := by
  unfold nextOrderK; fun_prop

/-- `0 ≤ ω_n(z) ≤ n G(nz)` on `[0,1]`: `(1-z)^{n-2} ≤ e^{-(n-2)z} ≤ e^{-nz/3}` for `n ≥ 3`. -/
lemma nextOrderK_bounds {n : ℕ} (hn : 3 ≤ n) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    0 ≤ nextOrderK n z ∧ nextOrderK n z ≤ n * omegaDom (n * z) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨hz0, hz1⟩ := hz
  have hk : nextOrderK (m + 3) z = ((m : ℝ) + 3) * (1 - z) ^ (m + 1) * (1 + ((m : ℝ) + 1) * z) := by
    unfold nextOrderK
    rw [show m + 3 - 2 = m + 1 by omega]; push_cast; ring
  have hpow : (1 - z) ^ (m + 1) ≤ exp (-(((m : ℝ) + 3) * z) / 3) := by
    calc (1 - z) ^ (m + 1) ≤ exp (-z) ^ (m + 1) :=
          pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg z) _
      _ = exp (((m + 1 : ℕ) : ℝ) * -z) := (exp_nat_mul _ _).symm
      _ ≤ _ := exp_le_exp.2 (by push_cast; nlinarith)
  rw [hk, omegaDom]
  push_cast
  refine ⟨by have := pow_nonneg (sub_nonneg.2 hz1) (m + 1); positivity, ?_⟩
  have h1 : 1 + ((m : ℝ) + 1) * z ≤ 1 + ((m : ℝ) + 3) * z := by nlinarith
  calc ((m : ℝ) + 3) * (1 - z) ^ (m + 1) * (1 + ((m : ℝ) + 1) * z)
      ≤ ((m : ℝ) + 3) * exp (-(((m : ℝ) + 3) * z) / 3) * (1 + ((m : ℝ) + 3) * z) := by
        gcongr
    _ = _ := by ring

/-- `G(u) u^t` is integrable on `(0,∞)` for `t > -1` (Gamma integrals). -/
lemma integrableOn_omegaDom_rpow {t : ℝ} (ht : -1 < t) :
    IntegrableOn (fun u => omegaDom u * u ^ t) (Ioi 0) := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (b := 1 / 3) ht one_pos (by norm_num)
  have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (b := 1 / 3) (s := t + 1)
    (by linarith) one_pos (by norm_num)
  refine (h1.add h2).congr_fun (fun u hu => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, rpow_one, omegaDom]
  rw [rpow_add hu, rpow_one, show -u / 3 = -(1 / 3) * u by ring]
  ring

/-- `∫₀¹ ω_n(z) (nz)^t dz ≤ ∫₀^∞ G(u) u^t du` (substitution `u = nz`), for `t > -1`. -/
lemma omega_rpow_bound {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : -1 < t) :
    IntervalIntegrable (fun z => nextOrderK n z * (n * z) ^ t) volume 0 1 ∧
      ∫ z in (0 : ℝ)..1, nextOrderK n z * (n * z) ^ t ≤ ∫ u in Ioi 0, omegaDom u * u ^ t := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hI := integrableOn_omegaDom_rpow ht
  have hF : IntervalIntegrable (fun u => omegaDom u * u ^ t) volume 0 n :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hn0.le).2 (hI.mono_set Ioc_subset_Ioi_self)
  have hFn : IntervalIntegrable (fun z => n * (omegaDom (n * z) * (n * z) ^ t)) volume 0 1 := by
    have := hF.comp_mul_left (c := n)
    simp only [zero_div, div_self hn0.ne'] at this
    exact this.const_mul _
  have hle : ∀ z ∈ Icc (0 : ℝ) 1,
      nextOrderK n z * (n * z) ^ t ≤ n * (omegaDom (n * z) * (n * z) ^ t) := by
    intro z hz
    have hb := nextOrderK_bounds hn hz
    have : 0 ≤ (n * z : ℝ) ^ t := rpow_nonneg (mul_nonneg hn0.le hz.1) _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb.2 this
  have hint : IntervalIntegrable (fun z => nextOrderK n z * (n * z) ^ t) volume 0 1 := by
    refine hFn.mono_fun' ((continuous_nextOrderK n).measurable.mul
      ((measurable_const.mul measurable_id).pow_const t)).aestronglyMeasurable ?_
    rw [uIoc_of_le zero_le_one]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun z hz => ?_)
    have hz' : z ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hz
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nextOrderK_bounds hn hz').1
      (rpow_nonneg (mul_nonneg hn0.le hz'.1) _))]
    exact hle z hz'
  refine ⟨hint, (integral_mono_on zero_le_one hint hFn hle).trans ?_⟩
  have hsub := mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun u => omegaDom u * u ^ t) (n : ℝ)
  simp only [mul_zero, mul_one] at hsub
  rw [intervalIntegral.integral_const_mul, hsub, integral_of_le hn0.le]
  exact setIntegral_mono_set hI
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu =>
      mul_nonneg (omegaDom_nonneg (le_of_lt hu)) (rpow_nonneg (le_of_lt hu) _)))
    Ioc_subset_Ioi_self.eventuallyLE

/-- `|ln x| ≤ 2(x^{1/2} + x^{-1/2})` and `ln² x ≤ 16(x^{1/2} + x^{-1/2})` for `x > 0`. -/
private lemma log_bounds {x : ℝ} (hx : 0 < x) :
    |log x| ≤ 2 * (x ^ (1 / 2 : ℝ) + x ^ (-(1 / 2) : ℝ)) ∧
      log x ^ 2 ≤ 16 * (x ^ (1 / 2 : ℝ) + x ^ (-(1 / 2) : ℝ)) := by
  have up : ∀ ε : ℝ, 0 < ε → log x ≤ x ^ ε / ε := fun ε hε => log_le_rpow_div hx.le hε
  have down : ∀ ε : ℝ, 0 < ε → -log x ≤ x ^ (-ε) / ε := fun ε hε => by
    rw [← log_inv, rpow_neg hx.le, ← inv_rpow hx.le]
    exact log_le_rpow_div (inv_nonneg.2 hx.le) hε
  have p2 := rpow_nonneg hx.le (1 / 2 : ℝ)
  have m2 := rpow_nonneg hx.le (-(1 / 2) : ℝ)
  have sq2 : ∀ s : ℝ, (x ^ s) ^ 2 = x ^ (2 * s) := fun s => by
    rw [sq, ← rpow_add hx]; ring_nf
  constructor
  · have := up (1 / 2) (by norm_num)
    have := down (1 / 2) (by norm_num)
    rw [abs_le]; constructor <;> linarith
  · have h1 := up (1 / 4) (by norm_num)
    have h2 := down (1 / 4) (by norm_num)
    rcases le_total 0 (log x) with h | h
    · calc log x ^ 2 ≤ (4 * x ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ h (by linarith) 2
        _ = 16 * x ^ (1 / 2 : ℝ) := by rw [mul_pow, sq2]; norm_num
        _ ≤ _ := by linarith
    · calc log x ^ 2 = (-log x) ^ 2 := by ring
        _ ≤ (4 * x ^ (-(1 / 4) : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ = 16 * x ^ (-(1 / 2) : ℝ) := by rw [mul_pow, sq2]; norm_num
        _ ≤ _ := by linarith

private lemma one_le_log_nat {n : ℕ} (hn : 3 ≤ n) : 1 ≤ log n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [le_log_iff_exp_le (by linarith)]
  linarith [exp_one_lt_d9]

/-- `∫₀^∞ G(u) (u^{1/2} + u^{-1/2}) du` with `G = omegaDom`. -/
noncomputable def logConst : ℝ :=
  (∫ u in Ioi 0, omegaDom u * u ^ (1 / 2 : ℝ)) + ∫ u in Ioi 0, omegaDom u * u ^ (-(1 / 2) : ℝ)

/-- If `|f(z)| ≤ c((nz)^{1/2} + (nz)^{-1/2})` on `(0,1]`, then `ω_n f` is integrable and
`|∫₀¹ ω_n f| ≤ c · logConst`, uniformly in `n ≥ 3`. -/
lemma omega_dominated {n : ℕ} (hn : 3 ≤ n) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 1))) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ z ∈ Ioc (0 : ℝ) 1, |f z| ≤ c * ((n * z) ^ (1 / 2 : ℝ) + (n * z) ^ (-(1 / 2) : ℝ))) :
    IntervalIntegrable (fun z => nextOrderK n z * f z) volume 0 1 ∧
      |∫ z in (0 : ℝ)..1, nextOrderK n z * f z| ≤ c * logConst := by
  obtain ⟨i1, b1⟩ := omega_rpow_bound hn (t := 1 / 2) (by norm_num)
  obtain ⟨i2, b2⟩ := omega_rpow_bound hn (t := -(1 / 2)) (by norm_num)
  set K := fun z : ℝ => nextOrderK n z * (n * z) ^ (1 / 2 : ℝ) + nextOrderK n z * (n * z) ^ (-(1 / 2) : ℝ)
  have iK : IntervalIntegrable (fun z => c * K z) volume 0 1 := (i1.add i2).const_mul c
  have hle : ∀ z ∈ Ioc (0 : ℝ) 1, ‖nextOrderK n z * f z‖ ≤ c * K z := by
    intro z hz
    have h0 := (nextOrderK_bounds hn (Ioc_subset_Icc_self hz)).1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    calc nextOrderK n z * |f z| ≤ nextOrderK n z * (c * ((n * z) ^ (1 / 2 : ℝ) + (n * z) ^ (-(1 / 2) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hb z hz) h0
      _ = c * K z := by simp only [K]; ring
  have hint : IntervalIntegrable (fun z => nextOrderK n z * f z) volume 0 1 := by
    refine iK.mono_fun' ?_ ?_
    · rw [uIoc_of_le zero_le_one]
      exact (continuous_nextOrderK n).aestronglyMeasurable.mul hf
    · rw [uIoc_of_le zero_le_one]
      exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hle)
  refine ⟨hint, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall hle) iK).trans ?_
  rw [intervalIntegral.integral_const_mul, integral_add i1 i2, logConst]
  gcongr

private lemma measurable_log_scaled (n : ℕ) : Measurable fun z : ℝ => log (n * z) :=
  measurable_log.comp (measurable_const.mul measurable_id)

/-- `∫₀¹ ω_n(z) (ln z)² dz = 2 ln² n + O(ln n)`, with explicit constant. -/
theorem omega_log_sq_bound {n : ℕ} (hn : 3 ≤ n) :
    IntervalIntegrable (fun z => nextOrderK n z * log z ^ 2) volume 0 1 ∧
      |(∫ z in (0 : ℝ)..1, nextOrderK n z * log z ^ 2) - 2 * log n ^ 2| ≤ 20 * logConst * log n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog := one_le_log_nat hn
  obtain ⟨i1, b1⟩ := omega_dominated hn (measurable_log_scaled n).aestronglyMeasurable
    (c := 2) (by norm_num) (fun z hz => (log_bounds (mul_pos hn0 hz.1)).1)
  obtain ⟨i2, b2⟩ := omega_dominated hn ((measurable_log_scaled n).pow_const 2).aestronglyMeasurable
    (c := 16) (by norm_num) (fun z hz => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact (log_bounds (mul_pos hn0 hz.1)).2)
  have hL : 0 ≤ logConst := by nlinarith [abs_nonneg (∫ z in (0 : ℝ)..1, nextOrderK n z * log (n * z))]
  have i0 : IntervalIntegrable (nextOrderK n) volume 0 1 := (continuous_nextOrderK n).intervalIntegrable _ _
  set g := fun z => nextOrderK n z * log (n * z) ^ 2 - 2 * log n * (nextOrderK n z * log (n * z)) +
    log n ^ 2 * nextOrderK n z
  have ig : IntervalIntegrable g volume 0 1 := (i2.sub (i1.const_mul _)).add (i0.const_mul _)
  have heq : ∀ᵐ z ∂volume, z ∈ uIoc (0 : ℝ) 1 → nextOrderK n z * log z ^ 2 = g z := by
    refine Eventually.of_forall fun z hz => ?_
    rw [uIoc_of_le zero_le_one] at hz
    simp only [g, log_mul hn0.ne' hz.1.ne']
    ring
  refine ⟨ig.congr_ae ?_, ?_⟩
  · rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact heq.mono fun z h hz => (h hz).symm
  rw [integral_congr_ae heq, integral_add (i2.sub (i1.const_mul _)) (i0.const_mul _),
    integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, nextOrder_integral_kn n hn]
  rw [abs_le] at b1 b2 ⊢
  constructor <;> nlinarith

/-- `∫₀¹ ω_n(z) |ln z| dz = O(ln n)`, with explicit constant. -/
theorem omega_abs_log_bound {n : ℕ} (hn : 3 ≤ n) :
    IntervalIntegrable (fun z => nextOrderK n z * |log z|) volume 0 1 ∧
      ∫ z in (0 : ℝ)..1, nextOrderK n z * |log z| ≤ (2 + 2 * logConst) * log n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog := one_le_log_nat hn
  obtain ⟨i1, b1⟩ := omega_dominated hn (measurable_log_scaled n).aestronglyMeasurable
    (c := 2) (by norm_num) (fun z hz => (log_bounds (mul_pos hn0 hz.1)).1)
  have hL : 0 ≤ logConst := by nlinarith [abs_nonneg (∫ z in (0 : ℝ)..1, nextOrderK n z * log (n * z))]
  have i0 : IntervalIntegrable (nextOrderK n) volume 0 1 := (continuous_nextOrderK n).intervalIntegrable _ _
  set g := fun z => log n * nextOrderK n z - nextOrderK n z * log (n * z)
  have ig : IntervalIntegrable g volume 0 1 := (i0.const_mul _).sub i1
  have heq : ∀ᵐ z ∂volume, z ∈ uIoc (0 : ℝ) 1 → nextOrderK n z * |log z| = g z := by
    refine Eventually.of_forall fun z hz => ?_
    rw [uIoc_of_le zero_le_one] at hz
    simp only [g, log_mul hn0.ne' hz.1.ne', abs_of_nonpos (log_nonpos hz.1.le hz.2)]
    ring
  refine ⟨ig.congr_ae ?_, ?_⟩
  · rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact heq.mono fun z h hz => (h hz).symm
  rw [integral_congr_ae heq, integral_sub (i0.const_mul _) i1, intervalIntegral.integral_const_mul,
    nextOrder_integral_kn n hn]
  rw [abs_le] at b1
  nlinarith

/-- The error `Ψ - a ln² z` is `O(1 + |ln z|)` on all of `(0,1]`. -/
private lemma poly_err_bound {a b : ℝ} {Ψ : ℝ → ℝ}
    (h1 : ∀ z ∈ Ioc (0 : ℝ) (1 / 2), |Ψ z - a * log z ^ 2| ≤ b * (1 - log z))
    (h2 : ∀ z ∈ Icc (1 / 2 : ℝ) 1, |Ψ z| ≤ b) :
    ∀ z ∈ Ioc (0 : ℝ) 1, |Ψ z - a * log z ^ 2| ≤ (b + |a|) * (1 + |log z|) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (h2 1 ⟨by norm_num, le_rfl⟩)
  have ha := abs_nonneg a
  intro z hz
  have hl : log z ≤ 0 := log_nonpos hz.1.le hz.2
  rw [abs_of_nonpos hl]
  rcases le_total z (1 / 2) with h | h
  · have := h1 z ⟨hz.1, h⟩
    nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ 1 - log z)]
  · have hl2 : -1 < log z := by
      have : log (1 / 2) ≤ log z := log_le_log (by norm_num) h
      rw [one_div, log_inv] at this
      linarith [log_two_lt_d9]
    have hsq : |a * log z ^ 2| ≤ |a| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (log z))]
      exact mul_le_of_le_one_right ha (by nlinarith)
    have := abs_le.1 (h2 z ⟨h, hz.2⟩)
    have := abs_le.1 hsq
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (add_nonneg hb ha) (neg_nonneg.2 hl)]

/-- `∫₀¹ ω_n (Ψ - a ln² z) = O(ln n)`. -/
private lemma poly_err_integral {n : ℕ} (hn : 3 ≤ n) {a b : ℝ} {Ψ : ℝ → ℝ}
    (hm : AEStronglyMeasurable Ψ (volume.restrict (Ioc (0 : ℝ) 1)))
    (h1 : ∀ z ∈ Ioc (0 : ℝ) (1 / 2), |Ψ z - a * log z ^ 2| ≤ b * (1 - log z))
    (h2 : ∀ z ∈ Icc (1 / 2 : ℝ) 1, |Ψ z| ≤ b) :
    IntervalIntegrable (fun z => nextOrderK n z * (Ψ z - a * log z ^ 2)) volume 0 1 ∧
      |∫ z in (0 : ℝ)..1, nextOrderK n z * (Ψ z - a * log z ^ 2)| ≤
        (b + |a|) * ((4 + 2 * logConst) * log n) := by
  have hE := poly_err_bound h1 h2
  have hab : 0 ≤ b + |a| := add_nonneg ((abs_nonneg _).trans (h2 1 ⟨by norm_num, le_rfl⟩)) (abs_nonneg a)
  obtain ⟨iA, bA⟩ := omega_abs_log_bound hn
  have i0 : IntervalIntegrable (nextOrderK n) volume 0 1 := (continuous_nextOrderK n).intervalIntegrable _ _
  set g := fun z => (b + |a|) * (nextOrderK n z + nextOrderK n z * |log z|)
  have ig : IntervalIntegrable g volume 0 1 := (i0.add iA).const_mul _
  have hle : ∀ z ∈ Ioc (0 : ℝ) 1, ‖nextOrderK n z * (Ψ z - a * log z ^ 2)‖ ≤ g z := by
    intro z hz
    have h0 := (nextOrderK_bounds hn (Ioc_subset_Icc_self hz)).1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    calc nextOrderK n z * |Ψ z - a * log z ^ 2| ≤ nextOrderK n z * ((b + |a|) * (1 + |log z|)) :=
          mul_le_mul_of_nonneg_left (hE z hz) h0
      _ = g z := by simp only [g]; ring
  have hmE : AEStronglyMeasurable (fun z => nextOrderK n z * (Ψ z - a * log z ^ 2))
      (volume.restrict (Ioc 0 1)) :=
    (continuous_nextOrderK n).aestronglyMeasurable.mul
      (hm.sub ((measurable_log.pow_const 2).const_mul a).aestronglyMeasurable)
  have iE : IntervalIntegrable (fun z => nextOrderK n z * (Ψ z - a * log z ^ 2)) volume 0 1 := by
    refine ig.mono_fun' ?_ ?_ <;> rw [uIoc_of_le zero_le_one]
    · exact hmE
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hle)
  refine ⟨iE, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall hle) ig).trans ?_
  rw [intervalIntegral.integral_const_mul, integral_add i0 iA, nextOrder_integral_kn n hn]
  have hlog := one_le_log_nat hn
  gcongr
  nlinarith

/-- Integrability of `ω_n Ψ` on `[0,1]` under the hypotheses of the theorem on polygons. -/
theorem omega_poly_intervalIntegrable {n : ℕ} (hn : 3 ≤ n) {a b : ℝ} {Ψ : ℝ → ℝ}
    (hm : AEStronglyMeasurable Ψ (volume.restrict (Ioc (0 : ℝ) 1)))
    (h1 : ∀ z ∈ Ioc (0 : ℝ) (1 / 2), |Ψ z - a * log z ^ 2| ≤ b * (1 - log z))
    (h2 : ∀ z ∈ Icc (1 / 2 : ℝ) 1, |Ψ z| ≤ b) :
    IntervalIntegrable (fun z => nextOrderK n z * Ψ z) volume 0 1 := by
  refine (((omega_log_sq_bound hn).1.const_mul a).add (poly_err_integral hn hm h1 h2).1).congr_ae ?_
  exact Eventually.of_forall fun z => by dsimp only; ring

/-- End of the proof of the theorem on polygons: if `Ψ(z) = a ln²(1/z) + O(ln(1/z))` on `(0,1/2]`
and `Ψ` is bounded on `[1/2,1]`, then `∫₀¹ ω_n Ψ = 2a ln² n + O(ln n)`. -/
theorem omega_poly_asymp (a b : ℝ) (Ψ : ℝ → ℝ)
    (hm : AEStronglyMeasurable Ψ (volume.restrict (Ioc (0 : ℝ) 1)))
    (h1 : ∀ z ∈ Ioc (0 : ℝ) (1 / 2), |Ψ z - a * (log z) ^ 2| ≤ b * (1 - log z))
    (h2 : ∀ z ∈ Icc (1 / 2 : ℝ) 1, |Ψ z| ≤ b) :
    ∃ C, ∀ n : ℕ, 3 ≤ n →
      |(∫ z in (0 : ℝ)..1, nextOrderK n z * Ψ z) - 2 * a * (log n) ^ 2| ≤ C * log n := by
  refine ⟨|a| * (20 * logConst) + (b + |a|) * (4 + 2 * logConst), fun n hn => ?_⟩
  obtain ⟨iS, bS⟩ := omega_log_sq_bound hn
  obtain ⟨iE, bE⟩ := poly_err_integral hn hm h1 h2
  set S := ∫ z in (0 : ℝ)..1, nextOrderK n z * log z ^ 2
  set E := ∫ z in (0 : ℝ)..1, nextOrderK n z * (Ψ z - a * log z ^ 2)
  have hsplit : (∫ z in (0 : ℝ)..1, nextOrderK n z * Ψ z) = a * S + E := by
    rw [← intervalIntegral.integral_const_mul, ← integral_add (iS.const_mul a) iE]
    congr 1; ext z; ring
  rw [hsplit]
  calc |a * S + E - 2 * a * log n ^ 2| = |a * (S - 2 * log n ^ 2) + E| := by congr 1; ring
    _ ≤ |a| * |S - 2 * log n ^ 2| + |E| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ ≤ |a| * (20 * logConst * log n) + (b + |a|) * ((4 + 2 * logConst) * log n) :=
        add_le_add (mul_le_mul_of_nonneg_left bS (abs_nonneg a)) bE
    _ = _ := by ring

/-- `ω_n(u/n)/n → e^{-u}(1+u)` as `n → ∞`. -/
lemma tendsto_nextOrderK_scaled (u : ℝ) :
    Tendsto (fun n : ℕ => nextOrderK n (u / n) / n) atTop (𝓝 (exp (-u) * (1 + u))) := by
  have h0 := tendsto_const_div_atTop_nhds_zero_nat u
  have hA := tendsto_one_add_div_pow_exp (-u)
  have hB : Tendsto (fun n : ℕ => (1 - u / n) ^ 2) atTop (𝓝 1) := by
    simpa using (h0.const_sub 1).pow 2
  have hC : Tendsto (fun n : ℕ => 1 + u - 2 * (u / n)) atTop (𝓝 (1 + u)) := by
    simpa using (h0.const_mul 2).const_sub (1 + u)
  have := (hA.div hB one_ne_zero).mul hC
  rw [div_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (max 2 ⌈u⌉₊)] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hn0 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hu : u < ((m + 2 : ℕ) : ℝ) :=
    (Nat.le_ceil u).trans_lt (by exact_mod_cast (le_max_right _ _).trans_lt hn)
  have h1 : 1 - u / ((m + 2 : ℕ) : ℝ) ≠ 0 := by
    rw [sub_ne_zero, ne_comm]; exact div_ne_one_of_ne hu.ne
  simp only [Pi.div_apply]
  rw [show (1 + -u / ((m + 2 : ℕ) : ℝ)) = 1 - u / ((m + 2 : ℕ) : ℝ) by ring, pow_add,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 h1)]
  unfold nextOrderK
  rw [Nat.add_sub_cancel]
  field_simp
  push_cast
  ring

private lemma rpow_third_mul {z : ℝ} (hz : 0 < z) (y : ℝ) : z ^ (-(1 / 3) : ℝ) * (z ^ (1 / 3 : ℝ) * y) = y := by
  rw [← mul_assoc, ← rpow_add hz]; norm_num

/-- Integrability of `ω_n Ψ` on `[0,1]` under the hypotheses of the theorem on smooth bodies. -/
theorem omega_smooth_intervalIntegrable (n : ℕ) {Ψ : ℝ → ℝ}
    (hm : AEStronglyMeasurable Ψ (volume.restrict (Ioc (0 : ℝ) 1))) {B : ℝ}
    (hB : ∀ z ∈ Ioc (0 : ℝ) 1, |z ^ (1 / 3 : ℝ) * Ψ z| ≤ B) :
    IntervalIntegrable (fun z => nextOrderK n z * Ψ z) volume 0 1 := by
  have ig : IntervalIntegrable (fun z => |nextOrderK n z| * (B * z ^ (-(1 / 3) : ℝ))) volume 0 1 :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul B).continuousOn_mul
      (continuous_nextOrderK n).abs.continuousOn
  refine ig.mono_fun' ?_ ?_ <;> rw [uIoc_of_le zero_le_one]
  · exact (continuous_nextOrderK n).aestronglyMeasurable.mul hm
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun z hz => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, ← rpow_third_mul hz.1 (Ψ z), abs_mul,
    abs_of_nonneg (rpow_nonneg hz.1.le _)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hB z hz) (rpow_nonneg hz.1.le _)

/-- `∫₀^∞ e^{-u}(1+u) u^{-1/3} du = Γ(2/3) + Γ(5/3) = (5/3) Γ(2/3)`. -/
lemma integral_exp_mul_one_add_rpow :
    ∫ u in Ioi 0, exp (-u) * (1 + u) * u ^ (-(1 / 3) : ℝ) = 5 / 3 * Gamma (2 / 3) := by
  have hc : ∀ s : ℝ, 0 < s → IntegrableOn (fun u => exp (-u) * u ^ (s - 1)) (Ioi 0) :=
    fun s hs => GammaIntegral_convergent hs
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun u => exp (-u) * u ^ ((2 / 3 : ℝ) - 1) +
      exp (-u) * u ^ ((5 / 3 : ℝ) - 1)) (fun u hu => ?_),
    integral_add (hc _ (by norm_num)) (hc _ (by norm_num)), ← Gamma_eq_integral (by norm_num),
    ← Gamma_eq_integral (by norm_num), show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num,
    Gamma_add_one (by norm_num)]
  · ring
  · dsimp only
    rw [show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num, show (5 / 3 : ℝ) - 1 = 1 + -(1 / 3) by norm_num,
      rpow_add hu, rpow_one]
    ring

/-- End of the proof of the theorem on smooth bodies: if `z^{1/3} Ψ(z)` is bounded on `(0,1]` and
tends to `L` as `z → 0⁺`, then `n^{-1/3} ∫₀¹ ω_n Ψ → (5/3) Γ(2/3) L` (substitution `z = u/n` and
dominated convergence with the bound `B (1+u) e^{-u/3} u^{-1/3}`). -/
theorem omega_smooth_asymp (L : ℝ) (Ψ : ℝ → ℝ)
    (hm : AEStronglyMeasurable Ψ (volume.restrict (Ioc (0 : ℝ) 1)))
    (hb : ∃ B, ∀ z ∈ Ioc (0 : ℝ) 1, |z ^ (1 / 3 : ℝ) * Ψ z| ≤ B)
    (hl : Tendsto (fun z => z ^ (1 / 3 : ℝ) * Ψ z) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 3) : ℝ) * ∫ z in (0 : ℝ)..1, nextOrderK n z * Ψ z) atTop
      (𝓝 (5 / 3 * Gamma (2 / 3) * L)) := by
  obtain ⟨B, hB⟩ := hb
  -- `φ = z^{1/3} Ψ` on `(0,1]`, extended by zero
  set φ := indicator (Ioc (0 : ℝ) 1) fun z => z ^ (1 / 3 : ℝ) * Ψ z with hφ
  have hφm : AEStronglyMeasurable φ volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioc).2
      ((measurable_id.pow_const _).aestronglyMeasurable.mul hm)
  have hφB : ∀ x, |φ x| ≤ B := by
    intro x
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · rw [hφ, indicator_of_mem hx]; exact hB x hx
    · rw [hφ, indicator_of_notMem hx, abs_zero]
      exact (abs_nonneg _).trans (hB 1 ⟨one_pos, le_rfl⟩)
  set F : ℕ → ℝ → ℝ := fun n u => nextOrderK n (u / n) / n * u ^ (-(1 / 3) : ℝ) * φ (u / n)
  -- the substitution `z = u/n`
  have hrep : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (-(1 / 3) : ℝ) * ∫ z in (0 : ℝ)..1, nextOrderK n z * Ψ z = ∫ u in Ioi 0, F n u := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ∫ z in (0 : ℝ)..1, nextOrderK n z * Ψ z =
        ∫ z in (0 : ℝ)..1, nextOrderK n z * (z ^ (-(1 / 3) : ℝ) * φ z) := by
      refine integral_congr_ae (Eventually.of_forall fun z hz => ?_)
      rw [uIoc_of_le zero_le_one] at hz
      rw [hφ, indicator_of_mem hz, rpow_third_mul hz.1]
    have h2 := intervalIntegral.integral_comp_div (a := 0) (b := n)
      (fun z => nextOrderK n z * (z ^ (-(1 / 3) : ℝ) * φ z)) hn0.ne'
    simp only [zero_div, div_self hn0.ne', smul_eq_mul] at h2
    have h3 : ∫ z in (0 : ℝ)..1, nextOrderK n z * (z ^ (-(1 / 3) : ℝ) * φ z) =
        (n : ℝ)⁻¹ * ∫ u in (0 : ℝ)..n, nextOrderK n (u / n) * ((u / n) ^ (-(1 / 3) : ℝ) * φ (u / n)) := by
      rw [h2, inv_mul_cancel_left₀ hn0.ne']
    rw [h1, h3, ← mul_assoc,
      ← intervalIntegral.integral_const_mul, integral_of_le hn0.le,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self]
    · refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      simp only [F]
      rw [div_rpow hu.1.le hn0.le]
      have : (n : ℝ) ^ (-(1 / 3) : ℝ) ≠ 0 := (rpow_pos_of_pos hn0 _).ne'
      field_simp
    · intro u hu
      have : u / n ∉ Ioc (0 : ℝ) 1 := fun h =>
        hu.2 ⟨hu.1, (div_le_one hn0).1 h.2⟩
      simp only [F, hφ, indicator_of_notMem this, mul_zero]
  -- dominated convergence on `(0,∞)`
  have hlim : Tendsto (fun n => ∫ u in Ioi 0, F n u) atTop
      (𝓝 (∫ u in Ioi 0, exp (-u) * (1 + u) * u ^ (-(1 / 3) : ℝ) * L)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => B * (omegaDom u * u ^ (-(1 / 3) : ℝ))) ?_ ?_
      ((integrableOn_omegaDom_rpow (by norm_num)).const_mul B) ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hcomp : AEStronglyMeasurable (fun u => φ (u / n)) volume := by
        have := hφm.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hn0))
        refine this.congr (Eventually.of_forall fun u => ?_)
        simp [div_eq_inv_mul]
      refine ((((continuous_nextOrderK n).comp (continuous_id.div_const _)).div_const
        _).aestronglyMeasurable.mul (measurable_id.pow_const _).aestronglyMeasurable).mul
        hcomp.restrict
    · filter_upwards [eventually_ge_atTop 3] with n hn
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hr := rpow_nonneg (le_of_lt hu) (-(1 / 3) : ℝ)
      by_cases h : u / n ∈ Ioc (0 : ℝ) 1
      · obtain ⟨k0, k1⟩ := nextOrderK_bounds hn (Ioc_subset_Icc_self h)
        rw [mul_div_cancel₀ _ hn0.ne'] at k1
        have hk : nextOrderK n (u / n) / n ≤ omegaDom u := by rwa [div_le_iff₀' hn0]
        simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg k0 hn0.le),
          abs_of_nonneg hr]
        calc nextOrderK n (u / n) / n * u ^ (-(1 / 3) : ℝ) * |φ (u / n)|
            ≤ omegaDom u * u ^ (-(1 / 3) : ℝ) * B := 
              mul_le_mul (mul_le_mul_of_nonneg_right hk hr) (hφB _) (abs_nonneg _)
                (mul_nonneg (omegaDom_nonneg hu.le) hr)
          _ = _ := by ring
      · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hφB 0)
        rw [show F n u = 0 by simp only [F, hφ, indicator_of_notMem h, mul_zero], norm_zero]
        exact mul_nonneg hB0 (mul_nonneg (omegaDom_nonneg hu.le) hr)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
      have hu0 : Tendsto (fun n : ℕ => u / n) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat u,
          (eventually_ge_atTop 1).mono fun n hn =>
            show (0 : ℝ) < u / n from div_pos hu (Nat.cast_pos.2 hn)⟩
      have hφl : Tendsto (fun n : ℕ => φ (u / n)) atTop (𝓝 L) := by
        refine (hl.comp hu0).congr' ?_
        filter_upwards [eventually_ge_atTop ⌈u⌉₊, eventually_ge_atTop 1] with n hn hn1
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
        have : u / n ∈ Ioc (0 : ℝ) 1 :=
          ⟨div_pos hu hn0, (div_le_one hn0).2 ((Nat.le_ceil u).trans (by exact_mod_cast hn))⟩
        simp only [Function.comp, hφ, indicator_of_mem this]
      exact ((tendsto_nextOrderK_scaled u).mul_const _).mul hφl
  rw [MeasureTheory.integral_mul_const, integral_exp_mul_one_add_rpow] at hlim
  exact hlim.congr' ((eventually_ge_atTop 1).mono fun n hn => (hrep n hn).symm)

end KHoles
