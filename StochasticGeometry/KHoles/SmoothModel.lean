/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ChordDefs

/-!
# The constant `M` of the smooth model

The model integral of the follow-up paper on holes in random point sets (in preparation),
Section "Smooth bodies", paragraph "The model": for a circle of radius `ρ`,

  `∫_0^∞ (4√2/3) ρ^{1/2} ((X+H)^{3/2} - 2X^{3/2} + (X-H)_+^{3/2}) H^{-3} dH = M ρ^{2/3}`,
  `X = 1/(2ρH²)`, with `M = (9·2^{8/3}/80) Γ(1/3)Γ(1/6)/√π`,

and `(8/3)(5/3)Γ(2/3) M = C_ap = Cap`.

* `modelInt ρ H` is the integrand, `Mconst = ∫_0^∞ modelInt 1`.
* `integrableOn_modelInt`, `modelInt_nonneg`, `integral_modelInt` (scaling `H ↦ ρ^{1/3} H`).
* `Mconst_eq`, `Mconst_pos`, `cap_eq_Mconst`.

Proof route (avoiding improper integration by parts): with `w = 2H³`,
`modelInt 1 H = (2/3) χ(w)/H⁶` where `χ(w) = (1+w)^{3/2} + (1-w)_+^{3/2} - 2 = χ₁ + χ₂`, and
`χ_i(w) = ∫_0^∞ (w-u)_+ χ_i''(u) du` (FTC on `[0, min(w,1)]` resp. `[0,w]`). By Tonelli and
`∫_0^∞ (2/3) H^{-6} (2H³-u)_+ dH = (2/5) 2^{2/3} u^{-2/3}`, `M` is a sum of the Beta integrals
`∫_0^∞ u^{-2/3}(1+u)^{-1/2} du = B(1/3,1/6)` (via the Gamma integral and Tonelli) and
`∫_0^1 u^{-2/3}(1-u)^{-1/2} du = B(1/3,1/2)` (via `Complex.betaIntegral`); the reflection formula
`Γ(1/6)Γ(5/6) = 2π` and `Γ(1/2) = √π` give this closed form of `M`.
-/

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

namespace KHoles

/-! ### Calculus helpers -/

/-- FTC for a nonnegative derivative, as a lintegral over `(a, b]`. -/
lemma lintegral_Ioc_eq_sub_of_hasDerivAt {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn F (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (hf : ∀ x ∈ Ioc a b, 0 ≤ f x) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (F b - F a) := by
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv fun x hx => hf x (Ioo_subset_Ioc_self hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hf)),
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont
      (fun x hx => (hderiv x hx).hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint)]

/-- FTC for a nonnegative derivative, as a lintegral over `(a, ∞)`. -/
lemma lintegral_Ioi_eq_sub_of_hasDerivAt {F f : ℝ → ℝ} {a l : ℝ}
    (hderiv : ∀ x ∈ Ici a, HasDerivAt F (f x) x) (hf : ∀ x ∈ Ioi a, 0 ≤ f x)
    (hlim : Tendsto F atTop (𝓝 l)) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (f x) = ENNReal.ofReal (l - F a) := by
  rw [← integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hf hlim,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' hderiv hf hlim)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hf))]

/-- A lintegral over `(0, ∞)` of a function vanishing on `(b, ∞)` is the lintegral over `(0, b]`. -/
lemma lintegral_Ioi_zero_eq_Ioc {f : ℝ → ℝ≥0∞} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ x ∈ Ioi b, f x = 0) : ∫⁻ x in Ioi 0, f x = ∫⁻ x in Ioc 0 b, f x := by
  rw [← Ioc_union_Ioi_eq_Ioi hb, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_congr_fun measurableSet_Ioi hf, lintegral_zero, add_zero]

/-- A lintegral over `(0, ∞)` of a function vanishing on `(0, b]` is the lintegral over `(b, ∞)`. -/
lemma lintegral_Ioi_zero_eq_Ioi {f : ℝ → ℝ≥0∞} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ x ∈ Ioc 0 b, f x = 0) : ∫⁻ x in Ioi 0, f x = ∫⁻ x in Ioi b, f x := by
  rw [← Ioc_union_Ioi_eq_Ioi hb, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_congr_fun measurableSet_Ioc hf, lintegral_zero, zero_add]

/-! ### Gamma and Beta integrals -/

/-- The Gamma integral `∫_0^∞ t^{a-1} e^{-rt} dt = r^{-a} Γ(a)` as a lintegral. -/
lemma lintegral_rpow_mul_exp_neg_mul {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (a - 1) * exp (-(r * t))) =
      ENNReal.ofReal ((1 / r) ^ a * Gamma a) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi ha hr
  have hint : IntegrableOn (fun t : ℝ => t ^ (a - 1) * exp (-(r * t))) (Ioi 0) :=
    Integrable.of_integral_ne_zero
      (by rw [h]; exact (mul_pos (by positivity) (Gamma_pos_of_pos ha)).ne')
  rw [← h, ofReal_integral_eq_lintegral_ofReal hint]
  exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
    mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le)

/-- `∫_0^∞ u^{s-1} (1+u)^{-(s+t)} du = Γ(s)Γ(t)/Γ(s+t)`, via
`Γ(s+t)(1+u)^{-(s+t)} = ∫_0^∞ x^{s+t-1} e^{-(1+u)x} dx` and Tonelli. -/
lemma lintegral_beta_Ioi {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫⁻ u in Ioi 0, ENNReal.ofReal (u ^ (s - 1) * (1 + u) ^ (-(s + t))) =
      ENNReal.ofReal (Gamma s * Gamma t / Gamma (s + t)) := by
  have hst : 0 < s + t := add_pos hs ht
  have hG := Gamma_pos_of_pos hst
  set F : ℝ → ℝ → ℝ≥0∞ := fun u x =>
    ENNReal.ofReal (u ^ (s - 1) * (x ^ (s + t - 1) * exp (-((1 + u) * x)))) with hF
  have hu : ∀ u ∈ Ioi (0 : ℝ), ENNReal.ofReal (u ^ (s - 1) * (1 + u) ^ (-(s + t))) =
      ENNReal.ofReal (Gamma (s + t))⁻¹ * ∫⁻ x in Ioi 0, F u x := by
    intro u hu
    have hu1 : 0 < 1 + u := by linarith [hu.out]
    have hsplit : ∀ x, F u x = ENNReal.ofReal (u ^ (s - 1)) *
        ENNReal.ofReal (x ^ (s + t - 1) * exp (-((1 + u) * x))) := fun x =>
      ENNReal.ofReal_mul (rpow_nonneg (le_of_lt hu) _)
    simp_rw [hsplit]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_rpow_mul_exp_neg_mul hst hu1,
      ← ENNReal.ofReal_mul (rpow_nonneg (le_of_lt hu) _), ← ENNReal.ofReal_mul (inv_nonneg.mpr hG.le)]
    congr 1
    rw [one_div, inv_rpow hu1.le, ← rpow_neg hu1.le]
    field_simp
  have hx : ∀ x ∈ Ioi (0 : ℝ), ∫⁻ u in Ioi 0, F u x =
      ENNReal.ofReal (Gamma s) * ENNReal.ofReal (x ^ (t - 1) * exp (-(1 * x))) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have e : ∀ u, F u x = ENNReal.ofReal (x ^ (s + t - 1) * exp (-x)) *
        ENNReal.ofReal (u ^ (s - 1) * exp (-(x * u))) := by
      intro u
      simp only [hF]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show -((1 + u) * x) = -x + -(x * u) by ring, exp_add]
      ring
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_rpow_mul_exp_neg_mul hs hx0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Gamma_pos_of_pos hs).le]
    congr 1
    have : x ^ (s + t - 1) * (1 / x) ^ s = x ^ (t - 1) := by
      rw [one_div, inv_rpow hx0.le, ← rpow_neg hx0.le, ← rpow_add hx0]; ring_nf
    rw [one_mul]
    linear_combination (exp (-x) * Gamma s) * this
  have hmeas : Measurable (Function.uncurry F) := by
    simp only [hF]
    fun_prop
  rw [setLIntegral_congr_fun measurableSet_Ioi hu, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap hmeas.aemeasurable, setLIntegral_congr_fun measurableSet_Ioi hx,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_rpow_mul_exp_neg_mul ht one_pos,
    ← ENNReal.ofReal_mul (Gamma_pos_of_pos hs).le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hG.le)]
  congr 1
  rw [div_one, one_rpow]
  field_simp

/-- The Beta integral `∫_0^1 u^{s-1} (1-u)^{t-1} du = Γ(s)Γ(t)/Γ(s+t)` (from
`Complex.Gamma_mul_Gamma_eq_betaIntegral`). -/
lemma lintegral_beta_Ioc {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫⁻ u in Ioc 0 1, ENNReal.ofReal (u ^ (s - 1) * (1 - u) ^ (t - 1)) =
      ENNReal.ofReal (Gamma s * Gamma t / Gamma (s + t)) := by
  set I := ∫ u in (0 : ℝ)..1, u ^ (s - 1) * (1 - u) ^ (t - 1) with hI
  have hb : Complex.betaIntegral s t = I := by
    rw [Complex.betaIntegral, hI, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.1, Complex.ofReal_cpow (by linarith [hu.2])]
    push_cast
    ring_nf
  have hc := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := s) (t := t) (by simpa) (by simpa)
  rw [hb, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj] at hc
  have hG := Gamma_pos_of_pos (add_pos hs ht)
  have hIval : I = Gamma s * Gamma t / Gamma (s + t) := by
    rw [hc]; field_simp
  have hIpos : 0 < I := by
    rw [hIval]; exact div_pos (mul_pos (Gamma_pos_of_pos hs) (Gamma_pos_of_pos ht)) hG
  rw [hI, intervalIntegral.integral_of_le zero_le_one] at hIpos hIval
  rw [← hIval, ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero hIpos.ne')
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu =>
      mul_nonneg (rpow_nonneg hu.1.le _) (rpow_nonneg (by linarith [hu.2]) _)))]

/-! ### The model integrand -/

/-- The second difference `(X+H)^{3/2} - 2X^{3/2} + (X-H)_+^{3/2}` of `x ↦ x_+^{3/2}`. -/
noncomputable def sdiff32 (X H : ℝ) : ℝ :=
  (X + H) ^ (3 / 2 : ℝ) - 2 * X ^ (3 / 2 : ℝ) + max (X - H) 0 ^ (3 / 2 : ℝ)

/-- The integrand of the model integral for a circle of radius `ρ`:
`(4√2/3) ρ^{1/2} ((X+H)^{3/2} - 2X^{3/2} + (X-H)_+^{3/2}) / H³` with `X = 1/(2ρH²)`. -/
noncomputable def modelInt (ρ H : ℝ) : ℝ :=
  4 * √2 / 3 * ρ ^ (1 / 2 : ℝ) * sdiff32 (1 / (2 * ρ * H ^ 2)) H / H ^ 3

/-- The constant `M = ∫_0^∞ modelInt 1 H dH` of the smooth model. -/
noncomputable def Mconst : ℝ := ∫ H in Ioi 0, modelInt 1 H

/-- Homogeneity of degree `3/2` of the second difference. -/
lemma sdiff32_mul {l X H : ℝ} (hl : 0 ≤ l) (hX : 0 ≤ X) (hXH : 0 ≤ X + H) :
    sdiff32 (l * X) (l * H) = l ^ (3 / 2 : ℝ) * sdiff32 X H := by
  have hmax : max (l * X - l * H) 0 = l * max (X - H) 0 := by
    rw [mul_max_of_nonneg _ _ hl, mul_sub, mul_zero]
  unfold sdiff32
  rw [← mul_add, hmax, mul_rpow hl hXH, mul_rpow hl hX, mul_rpow hl (le_max_right _ _)]
  ring

/-- Scaling in the radius: `modelInt ρ H = ρ · modelInt 1 (ρ^{1/3} H)`. -/
lemma modelInt_scale {ρ H : ℝ} (hρ : 0 < ρ) (hH : 0 < H) :
    modelInt ρ H = ρ * modelInt 1 (ρ ^ (1 / 3 : ℝ) * H) := by
  set c := ρ ^ (1 / 3 : ℝ) with hc
  have hc0 : 0 < c := rpow_pos_of_pos hρ _
  have hc3 : c ^ 3 = ρ := by rw [hc, ← rpow_natCast, ← rpow_mul hρ.le]; norm_num
  have hc32 : c ^ (3 / 2 : ℝ) = ρ ^ (1 / 2 : ℝ) := by rw [hc, ← rpow_mul hρ.le]; norm_num
  have hX : 1 / (2 * 1 * (c * H) ^ 2) = c * (1 / (2 * ρ * H ^ 2)) := by
    rw [← hc3]; field_simp
  unfold modelInt
  rw [hX, sdiff32_mul hc0.le (by positivity) (by positivity), hc32, one_rpow, ← hc3]
  field_simp

/-- The pieces `χ = χ₁ + χ₂` of `χ(w) = (1+w)^{3/2} + (1-w)_+^{3/2} - 2`. -/
noncomputable def chiA (w : ℝ) : ℝ := (1 + w) ^ (3 / 2 : ℝ) - 1 - 3 / 2 * w

/-- See `chiA`. -/
noncomputable def chiB (w : ℝ) : ℝ := max (1 - w) 0 ^ (3 / 2 : ℝ) - 1 + 3 / 2 * w

lemma sdiff32_one (w : ℝ) : sdiff32 1 w = chiA w + chiB w := by
  unfold sdiff32 chiA chiB; rw [one_rpow]; ring

lemma chiA_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ chiA w := by
  have := one_add_mul_self_le_rpow_one_add (by linarith : (-1 : ℝ) ≤ w) (by norm_num : (1 : ℝ) ≤ 3 / 2)
  unfold chiA; linarith

lemma chiB_nonneg (w : ℝ) : 0 ≤ chiB w := by
  unfold chiB
  rcases le_total w 1 with h | h
  · have := one_add_mul_self_le_rpow_one_add (by linarith : (-1 : ℝ) ≤ -w)
      (by norm_num : (1 : ℝ) ≤ 3 / 2)
    rw [max_eq_left (by linarith)]
    rw [← sub_eq_add_neg] at this
    linarith
  · rw [max_eq_right (by linarith), zero_rpow (by norm_num)]; linarith

/-- For `H > 0` (with `w = 2H³`): `modelInt 1 H = (2/3) χ(2H³) / H⁶`. -/
lemma modelInt_one {H : ℝ} (hH : 0 < H) :
    modelInt 1 H = 2 / 3 / H ^ 6 * (chiA (2 * H ^ 3) + chiB (2 * H ^ 3)) := by
  unfold modelInt
  set X := 1 / (2 * 1 * H ^ 2) with hXdef
  have hX : 0 < X := by positivity
  have hkey : sdiff32 X H = X ^ (3 / 2 : ℝ) * sdiff32 1 (2 * H ^ 3) := by
    have h := sdiff32_mul (l := X) (X := 1) (H := 2 * H ^ 3) hX.le zero_le_one (by positivity)
    rwa [mul_one, show X * (2 * H ^ 3) = H by rw [hXdef]; field_simp] at h
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hsq : √X = 1 / (√2 * H) := by
    rw [show X = (1 / (√2 * H)) ^ 2 by rw [hXdef, div_pow, mul_pow, h2]; ring]
    exact sqrt_sq (by positivity)
  have h32 : X ^ (3 / 2 : ℝ) = X * (1 / (√2 * H)) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hX, rpow_one, ← sqrt_eq_rpow, hsq]
  rw [hkey, h32, one_rpow, sdiff32_one, hXdef]
  have : √2 ≠ 0 := by positivity
  field_simp
  ring

lemma modelInt_nonneg {ρ H : ℝ} (hρ : 0 < ρ) (hH : 0 < H) : 0 ≤ modelInt ρ H := by
  have h1 : ∀ {H : ℝ}, 0 < H → 0 ≤ modelInt 1 H := fun {H} hH => by
    rw [modelInt_one hH]
    exact mul_nonneg (by positivity) (add_nonneg (chiA_nonneg (by positivity))
      (chiB_nonneg _))
  rw [modelInt_scale hρ hH]
  exact mul_nonneg hρ.le (h1 (mul_pos (rpow_pos_of_pos hρ _) hH))

/-! ### `χ` as a superposition of hinges `(w-u)_+` -/

/-- The parts of `χ''(u) = (3/4)((1+u)^{-1/2} + 1[u<1](1-u)^{-1/2})`. -/
noncomputable def kerA (u : ℝ) : ℝ := 3 / 4 * (1 + u) ^ (-1 / 2 : ℝ)

/-- See `kerA`. -/
noncomputable def kerB (u : ℝ) : ℝ := if u < 1 then 3 / 4 * (1 - u) ^ (-1 / 2 : ℝ) else 0

lemma measurable_kerA : Measurable kerA := by unfold kerA; fun_prop

lemma measurable_kerB : Measurable kerB := by
  unfold kerB
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop)
    measurable_const

/-- `d/du (c ± u)^p` for `c ± u > 0`, in the two forms used below. -/
lemma hasDerivAt_one_add_rpow (p : ℝ) {u : ℝ} (hu : 0 < 1 + u) :
    HasDerivAt (fun u => (1 + u) ^ p) (p * (1 + u) ^ (p - 1)) u := by
  simpa using ((hasDerivAt_id u).const_add 1).rpow_const (p := p) (Or.inl hu.ne')

lemma hasDerivAt_one_sub_rpow (p : ℝ) {u : ℝ} (hu : 0 < 1 - u) :
    HasDerivAt (fun u => (1 - u) ^ p) (-(p * (1 - u) ^ (p - 1))) u := by
  simpa using ((hasDerivAt_id u).const_sub 1).rpow_const (p := p) (Or.inl hu.ne')

/-- `χ₁(w) = ∫_0^∞ (w-u)_+ (3/4)(1+u)^{-1/2} du`. -/
lemma lintegral_hinge_kerA {w : ℝ} (hw : 0 ≤ w) :
    ∫⁻ u in Ioi 0, ENNReal.ofReal (max (w - u) 0 * kerA u) = ENNReal.ofReal (chiA w) := by
  rw [lintegral_Ioi_zero_eq_Ioc hw fun u hu => by
      rw [max_eq_right (by linarith [hu.out]), zero_mul, ENNReal.ofReal_zero],
    setLIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [max_eq_left (by linarith [hu.2])]]
  have hc : ∀ p : ℝ, 0 ≤ p → Continuous fun u : ℝ => (1 + u) ^ p := fun p hp =>
    (continuous_const.add continuous_id).rpow_const fun _ => Or.inr hp
  rw [lintegral_Ioc_eq_sub_of_hasDerivAt (F := fun u => (w - u) * (3 / 2 * (1 + u) ^ (1 / 2 : ℝ))
      + (1 + u) ^ (3 / 2 : ℝ)) hw
    (((continuous_const.sub continuous_id).mul (continuous_const.mul (hc _ (by norm_num)))).add
      (hc _ (by norm_num))).continuousOn]
  · congr 1
    unfold chiA
    simp only [sub_self, zero_mul, zero_add, add_zero, one_rpow, sub_zero]
    ring
  · intro u hu
    have hu1 : 0 < 1 + u := by linarith [hu.1]
    refine ((((hasDerivAt_id' u).const_sub w).mul
      ((hasDerivAt_one_add_rpow (1 / 2) hu1).const_mul (3 / 2))).add
      (hasDerivAt_one_add_rpow (3 / 2) hu1)).congr_deriv ?_
    rw [kerA, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    ring
  · intro u hu
    exact mul_nonneg (by linarith [hu.2]) (mul_nonneg (by norm_num) (rpow_nonneg (by linarith [hu.1]) _))

/-- For `u ≤ 1`, `kerB u = (3/4)(1-u)^{-1/2}` (at `u = 1` both sides vanish, as `0^{-1/2} = 0`
in Lean). -/
lemma kerB_of_le_one {u : ℝ} (hu : u ≤ 1) : kerB u = 3 / 4 * (1 - u) ^ (-1 / 2 : ℝ) := by
  unfold kerB
  rcases hu.lt_or_eq with h | h
  · rw [if_pos h]
  · rw [if_neg (by linarith), h, sub_self, zero_rpow (by norm_num), mul_zero]

/-- `χ₂(w) = ∫_0^∞ (w-u)_+ 1[u<1] (3/4)(1-u)^{-1/2} du`. -/
lemma lintegral_hinge_kerB {w : ℝ} (hw : 0 ≤ w) :
    ∫⁻ u in Ioi 0, ENNReal.ofReal (max (w - u) 0 * kerB u) = ENNReal.ofReal (chiB w) := by
  set b := min w 1 with hb
  have hb0 : 0 ≤ b := le_min hw zero_le_one
  have hb1 : b ≤ 1 := min_le_right _ _
  have hbw : b ≤ w := min_le_left _ _
  have hc : ∀ p : ℝ, 0 ≤ p → Continuous fun u : ℝ => (1 - u) ^ p := fun p hp =>
    (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hp
  rw [lintegral_Ioi_zero_eq_Ioc hb0 fun u hu => by
      rcases min_choice w 1 with h | h <;> rw [h] at hb <;> rw [hb] at hu
      · rw [max_eq_right (by linarith [hu.out]), zero_mul, ENNReal.ofReal_zero]
      · rw [kerB, if_neg (by linarith [hu.out]), mul_zero, ENNReal.ofReal_zero],
    setLIntegral_congr_fun measurableSet_Ioc fun u hu => by
      rw [max_eq_left (by linarith [hu.2]), kerB_of_le_one (hu.2.trans hb1)]]
  rw [lintegral_Ioc_eq_sub_of_hasDerivAt (F := fun u => (w - u) * (-(3 / 2) * (1 - u) ^ (1 / 2 : ℝ))
      + (1 - u) ^ (3 / 2 : ℝ)) hb0
    (((continuous_const.sub continuous_id).mul (continuous_const.mul (hc _ (by norm_num)))).add
      (hc _ (by norm_num))).continuousOn]
  · congr 1
    unfold chiB
    rcases min_choice w 1 with h | h <;> rw [h] at hb <;> rw [hb]
    · rw [max_eq_left (by linarith [min_eq_left_iff.mp h])]
      simp only [sub_self, zero_mul, zero_add, one_rpow, sub_zero]
      ring
    · rw [max_eq_right (by linarith [min_eq_right_iff.mp h])]
      simp only [sub_self, zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
        zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), one_rpow, sub_zero]
      ring
  · intro u hu
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    refine ((((hasDerivAt_id' u).const_sub w).mul
      ((hasDerivAt_one_sub_rpow (1 / 2) hu1).const_mul (-(3 / 2)))).add
      (hasDerivAt_one_sub_rpow (3 / 2) hu1)).congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    ring
  · intro u hu
    exact mul_nonneg (by linarith [hu.2]) (mul_nonneg (by norm_num) (rpow_nonneg (by linarith [hu.2]) _))

/-! ### The `H`-integral of a hinge -/

/-- `∫_0^∞ (2/3) H^{-6} (2H³ - 2a³)_+ dH = (2/5) a^{-2}`. -/
lemma lintegral_hinge_H {a : ℝ} (ha : 0 < a) :
    ∫⁻ H in Ioi 0, ENNReal.ofReal (2 / 3 / H ^ 6 * max (2 * H ^ 3 - 2 * a ^ 3) 0) =
      ENNReal.ofReal (2 / 5 / a ^ 2) := by
  rw [lintegral_Ioi_zero_eq_Ioi ha.le fun H hH => by
      rw [max_eq_right (by nlinarith [pow_le_pow_left₀ hH.1.le hH.2 3]), mul_zero,
        ENNReal.ofReal_zero]]
  have hF : ∀ H ∈ Ici a, HasDerivAt (fun H => 2 / 3 * (2 * a ^ 3 / 5 * (H ^ 5)⁻¹ - (H ^ 2)⁻¹))
      (2 / 3 / H ^ 6 * (2 * H ^ 3 - 2 * a ^ 3)) H := by
    intro H hH
    have hH0 : H ≠ 0 := (ha.trans_le hH).ne'
    refine ((((hasDerivAt_pow 5 H).inv (pow_ne_zero _ hH0)).const_mul (2 * a ^ 3 / 5) |>.sub
      ((hasDerivAt_pow 2 H).inv (pow_ne_zero _ hH0))).const_mul (2 / 3)).congr_deriv ?_
    field_simp
    ring
  have hlim : Tendsto (fun H : ℝ => 2 / 3 * (2 * a ^ 3 / 5 * (H ^ 5)⁻¹ - (H ^ 2)⁻¹)) atTop (𝓝 0) := by
    have h5 := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (by norm_num : 5 ≠ 0))
    have h2 := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0))
    simpa using ((h5.const_mul (2 * a ^ 3 / 5)).sub h2).const_mul (2 / 3)
  have hpos : ∀ H ∈ Ioi a, 0 ≤ 2 / 3 / H ^ 6 * max (2 * H ^ 3 - 2 * a ^ 3) 0 := fun H hH =>
    mul_nonneg (by have := ha.trans hH.out; positivity) (le_max_right _ _)
  rw [setLIntegral_congr_fun measurableSet_Ioi fun H hH => by
      rw [max_eq_left (by nlinarith [pow_le_pow_left₀ ha.le hH.out.le 3])],
    lintegral_Ioi_eq_sub_of_hasDerivAt hF (fun H hH => by
      have := hpos H hH; rwa [max_eq_left (by nlinarith [pow_le_pow_left₀ ha.le hH.out.le 3])]
        at this) hlim]
  congr 1
  field_simp
  ring

/-- `∫_0^∞ (2/3) H^{-6} (2H³ - u)_+ dH = (2/5) 2^{2/3} u^{-2/3}` for `u > 0`. -/
lemma lintegral_hinge_H' {u : ℝ} (hu : 0 < u) :
    ∫⁻ H in Ioi 0, ENNReal.ofReal (2 / 3 / H ^ 6 * max (2 * H ^ 3 - u) 0) =
      ENNReal.ofReal (2 / 5 * 2 ^ (2 / 3 : ℝ) * u ^ (-2 / 3 : ℝ)) := by
  set a := (u / 2) ^ (1 / 3 : ℝ) with hadef
  have ha : 0 < a := by positivity
  have ha3 : 2 * a ^ 3 = u := by
    rw [hadef, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num; ring
  have ha2 : a ^ 2 = u ^ (2 / 3 : ℝ) / 2 ^ (2 / 3 : ℝ) := by
    rw [hadef, ← rpow_natCast, ← rpow_mul (by positivity), div_rpow hu.le zero_le_two]; norm_num
  rw [← ha3, lintegral_hinge_H ha, ha3, ha2, show (-2 / 3 : ℝ) = -(2 / 3) by norm_num,
    rpow_neg hu.le]
  congr 1
  field_simp

/-! ### Tonelli: the value of `M` -/

/-- `∫_0^∞ (2/3) H^{-6} χ_i(2H³) dH = (2/5) 2^{2/3} ∫_0^∞ u^{-2/3} χ_i''(u) du`, for a kernel `k`
with `χ_i(w) = ∫_0^∞ (w-u)_+ k(u) du`. -/
lemma lintegral_chi_eq {χ k : ℝ → ℝ} (hk : Measurable k)
    (hχ : ∀ w, 0 ≤ w →
      ∫⁻ u in Ioi 0, ENNReal.ofReal (max (w - u) 0 * k u) = ENNReal.ofReal (χ w)) :
    ∫⁻ H in Ioi 0, ENNReal.ofReal (2 / 3 / H ^ 6 * χ (2 * H ^ 3)) =
      ENNReal.ofReal (2 / 5 * 2 ^ (2 / 3 : ℝ)) *
        ∫⁻ u in Ioi 0, ENNReal.ofReal (u ^ (-2 / 3 : ℝ) * k u) := by
  set F : ℝ → ℝ → ℝ≥0∞ := fun H u =>
    ENNReal.ofReal (2 / 3 / H ^ 6 * max (2 * H ^ 3 - u) 0) * ENNReal.ofReal (k u) with hF
  have hH : ∀ H ∈ Ioi (0 : ℝ), ENNReal.ofReal (2 / 3 / H ^ 6 * χ (2 * H ^ 3)) =
      ∫⁻ u in Ioi 0, F H u := by
    intro H hH
    have hH0 : (0 : ℝ) < H := hH
    have hw : 0 ≤ 2 * H ^ 3 := by positivity
    rw [ENNReal.ofReal_mul (by positivity), ← hχ _ hw, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [hF]
    rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (le_max_right _ _)), mul_assoc]
    exact (ENNReal.ofReal_mul (by positivity)).symm
  have hmeas : Measurable (Function.uncurry F) := by
    have : Measurable fun p : ℝ × ℝ => k p.2 := hk.comp measurable_snd
    simp only [hF]
    fun_prop
  rw [setLIntegral_congr_fun measurableSet_Ioi hH, lintegral_lintegral_swap hmeas.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  simp only [hF]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_hinge_H' hu,
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (rpow_nonneg (le_of_lt hu) _)),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / 5 * 2 ^ (2 / 3 : ℝ))]
  congr 1
  ring

/-- `∫_0^∞ u^{-2/3} χ₁''(u) du = (3/4) Γ(1/3)Γ(1/6)/Γ(1/2)`. -/
lemma lintegral_kerA :
    ∫⁻ u in Ioi 0, ENNReal.ofReal (u ^ (-2 / 3 : ℝ) * kerA u) =
      ENNReal.ofReal (3 / 4 * (Gamma (1 / 3) * Gamma (1 / 6) / Gamma (1 / 2))) := by
  have h := lintegral_beta_Ioi (s := 1 / 3) (t := 1 / 6) (by norm_num) (by norm_num)
  norm_num at h
  rw [ENNReal.ofReal_mul (by norm_num), ← h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [kerA, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  norm_num
  ring

/-- `∫_0^∞ u^{-2/3} χ₂''(u) du = (3/4) Γ(1/3)Γ(1/2)/Γ(5/6)`. -/
lemma lintegral_kerB :
    ∫⁻ u in Ioi 0, ENNReal.ofReal (u ^ (-2 / 3 : ℝ) * kerB u) =
      ENNReal.ofReal (3 / 4 * (Gamma (1 / 3) * Gamma (1 / 2) / Gamma (5 / 6))) := by
  have h := lintegral_beta_Ioc (s := 1 / 3) (t := 1 / 2) (by norm_num) (by norm_num)
  norm_num at h
  rw [lintegral_Ioi_zero_eq_Ioc zero_le_one fun u hu => by
      rw [kerB, if_neg (by linarith [hu.out]), mul_zero, ENNReal.ofReal_zero],
    ENNReal.ofReal_mul (by norm_num), ← h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  rw [kerB_of_le_one hu.2, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  norm_num
  ring

/-- The closed form of `M` before simplification by the reflection formula. -/
lemma lintegral_modelInt_one :
    ∫⁻ H in Ioi 0, ENNReal.ofReal (modelInt 1 H) =
      ENNReal.ofReal (9 * 2 ^ (8 / 3 : ℝ) / 80 * Gamma (1 / 3) * Gamma (1 / 6) / √π) := by
  rw [setLIntegral_congr_fun measurableSet_Ioi fun H (hH : 0 < H) => by
      rw [modelInt_one hH, mul_add, ENNReal.ofReal_add
        (mul_nonneg (by positivity) (chiA_nonneg (by positivity)))
        (mul_nonneg (by positivity) (chiB_nonneg _))]]
  rw [lintegral_add_left (by unfold chiA; fun_prop),
    lintegral_chi_eq measurable_kerA fun w hw => lintegral_hinge_kerA hw,
    lintegral_chi_eq measurable_kerB fun w hw => lintegral_hinge_kerB hw,
    lintegral_kerA, lintegral_kerB, ← mul_add,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  -- reflection: Γ(1/6) Γ(5/6) = 2π, and Γ(1/2) = √π
  have h56 : Gamma (5 / 6) = 2 * π / Gamma (1 / 6) := by
    have h := Gamma_mul_Gamma_one_sub (1 / 6)
    rw [show π * (1 / 6) = π / 6 by ring, sin_pi_div_six,
      show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num] at h
    have := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 6)
    field_simp at h ⊢
    linarith
  have h83 : (2 : ℝ) ^ (8 / 3 : ℝ) = 4 * 2 ^ (2 / 3 : ℝ) := by
    rw [show (8 / 3 : ℝ) = 2 + 2 / 3 by norm_num, rpow_add two_pos]; norm_num
  have hpi : √π ^ 2 = π := sq_sqrt pi_pos.le
  have := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 6)
  have : 0 < √π := sqrt_pos.mpr pi_pos
  rw [h56, Gamma_one_half_eq, h83]
  field_simp
  rw [hpi]
  ring

/-! ### Main statements -/

lemma measurable_modelInt (ρ : ℝ) : Measurable (modelInt ρ) := by
  unfold modelInt sdiff32; fun_prop

theorem integrableOn_modelInt_one : IntegrableOn (modelInt 1) (Ioi 0) := by
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi 0)] modelInt 1 :=
    (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun H hH => modelInt_nonneg one_pos hH)
  refine ⟨(measurable_modelInt 1).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal h0, lintegral_modelInt_one]
  exact ENNReal.ofReal_lt_top

theorem Mconst_eq : Mconst = 9 * 2 ^ (8 / 3 : ℝ) / 80 * Gamma (1 / 3) * Gamma (1 / 6) / √π := by
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi 0)] modelInt 1 :=
    (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun H hH => modelInt_nonneg one_pos hH)
  rw [Mconst, integral_eq_lintegral_of_nonneg_ae h0
      (measurable_modelInt 1).aestronglyMeasurable, lintegral_modelInt_one,
    ENNReal.toReal_ofReal]
  have := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  have := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 6)
  positivity

theorem Mconst_pos : 0 < Mconst := by
  rw [Mconst_eq]
  have := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  have := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 6)
  have : 0 < √π := sqrt_pos.mpr pi_pos
  positivity

theorem integrableOn_modelInt {ρ : ℝ} (hρ : 0 < ρ) : IntegrableOn (modelInt ρ) (Ioi 0) := by
  have hc : 0 < ρ ^ (1 / 3 : ℝ) := rpow_pos_of_pos hρ _
  have h := (integrableOn_Ioi_comp_mul_left_iff (modelInt 1) 0 hc).mpr
    (by rw [mul_zero]; exact integrableOn_modelInt_one)
  exact IntegrableOn.congr_fun (h.const_mul ρ) (fun H hH => (modelInt_scale hρ hH).symm)
    measurableSet_Ioi

theorem integral_modelInt {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ H in Ioi 0, modelInt ρ H = Mconst * ρ ^ (2 / 3 : ℝ) := by
  have hc : 0 < ρ ^ (1 / 3 : ℝ) := rpow_pos_of_pos hρ _
  rw [setIntegral_congr_fun measurableSet_Ioi fun H hH => modelInt_scale hρ hH, integral_const_mul,
    integral_comp_mul_left_Ioi _ _ hc, mul_zero, smul_eq_mul, ← Mconst,
    show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num, rpow_sub hρ, rpow_one]
  field_simp

theorem cap_eq_Mconst : 8 / 3 * (5 / 3 * Gamma (2 / 3)) * Mconst = Cap := by
  have h23 : Gamma (1 / 3) * Gamma (2 / 3) = 2 * π / √3 := by
    have h := Gamma_mul_Gamma_one_sub (1 / 3)
    rw [show π * (1 / 3) = π / 3 by ring, sin_pi_div_three,
      show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h
    rw [h]
    field_simp
  have : 0 < √π := sqrt_pos.mpr pi_pos
  have : 0 < √3 := by positivity
  rw [Mconst_eq, Cap, sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 3)]
  calc 8 / 3 * (5 / 3 * Gamma (2 / 3)) *
        (9 * 2 ^ (8 / 3 : ℝ) / 80 * Gamma (1 / 3) * Gamma (1 / 6) / √π)
      = 2 ^ (8 / 3 : ℝ) * Gamma (1 / 6) * (Gamma (1 / 3) * Gamma (2 / 3)) / (2 * √π) := by ring
    _ = _ := by
      rw [h23]
      field_simp
      rw [sq_sqrt pi_pos.le]

end KHoles
