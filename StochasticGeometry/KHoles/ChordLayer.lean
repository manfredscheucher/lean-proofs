/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.PsiBasic
import KHoles.ChordBP
import KHoles.ErrorTerm

/-!
# The layer form of `G_n` and `EH_3 + 8 binom(n,3) ∫ W_n Ψ_K = 4 binom(n,2)`

The layer formula for `G_n` and the proof of the chord-function formula in the follow-up paper on
holes in random point sets (in preparation).
Throughout `K` is a convex body (convex, compact, of area one), `c = c_θ = chord K θ`,
`W_n = nextOrderW n`, `G̃_n = Gt n = G_n/2`.

* Layer formula: `G̃_n(c,h) = (4/h³) ∫_0^∞ W_n(τ) 1[τ < ch/2] dτ` for `h > 0`
  (`Gt_eq_layer`; substitution `u = 2y/h` and `g_n(x) = ∫_0^x W_n`, with the convention
  `wcut` for `n = 3`).
* Level sets: for measurable `c`, `{c = t}` is null for almost every `t`
  (`ae_volume_level_eq_zero`), so `∫_{c > t} = ∫_{c ≥ t}` for almost every `t`.
* For fixed `θ` and `h > 0` (Tonelli in `ℝ≥0∞`):
  `∫ 2c G̃_n(c,h) = ∫ (c(s+h) + c(s-h)) G̃_n(c,h) + (4/h³) ∫_0^∞ W_n(τ) Φ_θ(h, 2τ/h) dτ`
  (`lintegral_two_chord_Gt`).
* Assembly (`EH_add_W_Psi`): `EH_3 + 8 binom(n,3) ∫_0^∞ W_n Ψ_K = 4 binom(n,2)`, i.e.
  `D^K(n) = 8 binom(n,3) ∫_0^∞ W_n Ψ_K` (`ofReal_Dfct_eq`), from the chord formula
  `EH_three_chord` (symmetrised in `h`), `four_choose_two_chord`, and folding the directions
  `φ ∈ (-π,0)` onto `(0,π)` (`Φ_{φ-π} = Φ_φ`).
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace KHoles

variable {K : Set (ℝ × ℝ)}

/-! ### The layer formula for `G_n` -/

theorem continuous_nextOrderW (n : ℕ) : Continuous (nextOrderW n) :=
  continuous_const.mul ((intervalIntegral.continuous_primitive (fun a b =>
    (by fun_prop : Continuous fun y : ℝ => y * (1 - y) ^ (n - 3)).intervalIntegrable a b) 0).comp
    (continuous_id.min continuous_const))

theorem nextOrderW_nonneg (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ nextOrderW n τ :=
  mul_nonneg zero_le_two (intervalIntegral.integral_nonneg (le_min hτ zero_le_one) fun y hy =>
    mul_nonneg hy.1 (pow_nonneg (by linarith [hy.2, min_le_right τ 1]) _))

/-- `W_n(τ) = ∫_0^τ 2y (1-y)_+^{n-3} dy` for `τ ≥ 0` (with the convention `wcut`). -/
theorem ofReal_nextOrderW (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ENNReal.ofReal (nextOrderW n τ) =
      ∫⁻ y in Ioo 0 τ, ENNReal.ofReal (2 * y) * wcut (n - 3) y := by
  have hm : 0 ≤ min τ 1 := le_min hτ zero_le_one
  have hpt : ∀ y ∈ Ioo 0 τ, ENNReal.ofReal (2 * y) * wcut (n - 3) y =
      (Iio 1).indicator (fun y => ENNReal.ofReal (2 * (y * (1 - y) ^ (n - 3)))) y := by
    intro y hy
    by_cases h1 : y < 1
    · rw [indicator_of_mem (show y ∈ Iio 1 from h1), wcut, if_pos h1,
        ← ENNReal.ofReal_mul (by linarith [hy.1]), mul_assoc]
    · rw [indicator_of_notMem (show y ∉ Iio 1 from h1), wcut, if_neg h1, mul_zero]
  have hset : Iio 1 ∩ Ioo 0 τ = Ioo 0 (min τ 1) := by
    ext y; simp only [mem_inter_iff, mem_Iio, mem_Ioo, lt_min_iff]; tauto
  have hint : IntegrableOn (fun y => 2 * (y * (1 - y) ^ (n - 3))) (Ioc 0 (min τ 1)) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt, lintegral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, hset, restrict_Ioo_eq_restrict_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun y hy =>
        mul_nonneg zero_le_two (mul_nonneg hy.1.le
          (pow_nonneg (by linarith [hy.2, min_le_right τ 1]) _)))),
    ← intervalIntegral.integral_of_le hm, intervalIntegral.integral_const_mul, nextOrderW]

/-- Tonelli: `∫_0^x ∫_0^τ F(y) dy dτ = ∫_0^x (x - y) F(y) dy`. -/
theorem lintegral_Ioo_Ioo {F : ℝ → ℝ≥0∞} (hF : Measurable F) (x : ℝ) :
    ∫⁻ τ in Ioo 0 x, ∫⁻ y in Ioo 0 τ, F y = ∫⁻ y in Ioo 0 x, ENNReal.ofReal (x - y) * F y := by
  have hind : ∀ τ y, (Ioo 0 τ).indicator F y = (Ioi 0).indicator F y * (Ioi y).indicator 1 τ := by
    intro τ y
    by_cases h0 : 0 < y
    · by_cases h1 : y < τ
      · simp [h0, h1]
      · simp [h1]
    · simp [h0]
  have hm2 : Measurable fun p : ℝ × ℝ => (Ioi p.2).indicator (1 : ℝ → ℝ≥0∞) p.1 := by
    have : (fun p : ℝ × ℝ => (Ioi p.2).indicator (1 : ℝ → ℝ≥0∞) p.1) =
        {p : ℝ × ℝ | p.2 < p.1}.indicator 1 := by
      funext p; simp [indicator]
    rw [this]
    exact measurable_one.indicator (measurableSet_lt measurable_snd measurable_fst)
  have hin : ∀ y, ∫⁻ τ in Ioo 0 x, (Ioi 0).indicator F y * (Ioi y).indicator 1 τ =
      (Ioo 0 x).indicator (fun y => ENNReal.ofReal (x - y) * F y) y := by
    intro y
    rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Ioi),
      lintegral_indicator_one measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi]
    by_cases h0 : 0 < y
    · have hI : Ioi y ∩ Ioo 0 x = Ioo y x := by
        ext τ; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
        constructor
        · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h0.trans h1, h2⟩
      rw [hI, Real.volume_Ioo, indicator_of_mem (show y ∈ Ioi 0 from h0), mul_comm]
      by_cases h1 : y < x
      · rw [indicator_of_mem (show y ∈ Ioo 0 x from ⟨h0, h1⟩)]
      · rw [indicator_of_notMem (show y ∉ Ioo 0 x from fun h => h1 h.2),
          ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
    · rw [indicator_of_notMem (show y ∉ Ioi 0 from h0), zero_mul,
        indicator_of_notMem (show y ∉ Ioo 0 x from fun h => h0 h.1)]
  calc ∫⁻ τ in Ioo 0 x, ∫⁻ y in Ioo 0 τ, F y
      = ∫⁻ τ in Ioo 0 x, ∫⁻ y, (Ioi 0).indicator F y * (Ioi y).indicator 1 τ :=
        lintegral_congr fun τ =>
          (lintegral_indicator measurableSet_Ioo _).symm.trans (lintegral_congr fun y => hind τ y)
    _ = ∫⁻ y, ∫⁻ τ in Ioo 0 x, (Ioi 0).indicator F y * (Ioi y).indicator 1 τ :=
        lintegral_lintegral_swap
          (((hF.indicator measurableSet_Ioi).comp measurable_snd).mul hm2).aemeasurable
    _ = ∫⁻ y, (Ioo 0 x).indicator (fun y => ENNReal.ofReal (x - y) * F y) y := lintegral_congr hin
    _ = ∫⁻ y in Ioo 0 x, ENNReal.ofReal (x - y) * F y := lintegral_indicator measurableSet_Ioo _

/-- Layer formula: `G̃_n(c,h) = (4/h³) ∫_0^∞ W_n(τ) 1[τ < ch/2] dτ` for `h > 0`. -/
theorem Gt_eq_layer (n : ℕ) {c h : ℝ} (hh : 0 < h) :
    Gt n c h = ENNReal.ofReal (4 / h ^ 3) *
      ∫⁻ τ in Ioi 0, ENNReal.ofReal (nextOrderW n τ) * (Iio (c * h / 2)).indicator 1 τ := by
  have hh2 : (0 : ℝ) < 2 / h := by positivity
  have himg : (fun y => y * (2 / h)) '' Ioo 0 (c * h / 2) = Ioo 0 c := by
    rw [image_mul_right_Ioo _ _ hh2, zero_mul]
    congr 1
    field_simp
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo 0 (c * h / 2)) measurableSet_Ioo
    (fun y _ => (hasDerivAt_mul_const (2 / h)).hasDerivWithinAt)
    (mul_left_injective₀ hh2.ne').injOn
    (fun u => ENNReal.ofReal ((c - u) * u) * wcut (n - 3) (u * h / 2))
  rw [himg] at hsub
  have hF : Measurable fun y : ℝ => ENNReal.ofReal (2 * y) * wcut (n - 3) y :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (measurable_wcut _)
  have hpt : ∀ y ∈ Ioo 0 (c * h / 2), ENNReal.ofReal |2 / h| *
      (ENNReal.ofReal ((c - y * (2 / h)) * (y * (2 / h))) * wcut (n - 3) (y * (2 / h) * h / 2)) =
      ENNReal.ofReal (4 / h ^ 3) *
        (ENNReal.ofReal (c * h / 2 - y) * (ENNReal.ofReal (2 * y) * wcut (n - 3) y)) := by
    intro y hy
    have e1 : y * (2 / h) * h / 2 = y := by field_simp
    have e2 : |2 / h| * ((c - y * (2 / h)) * (y * (2 / h))) =
        4 / h ^ 3 * ((c * h / 2 - y) * (2 * y)) := by
      rw [abs_of_pos hh2]; field_simp; ring
    rw [e1, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), e2,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by linarith [hy.2])]
    ring
  have hW : ∀ τ ∈ Ioo 0 (c * h / 2),
      ∫⁻ y in Ioo 0 τ, ENNReal.ofReal (2 * y) * wcut (n - 3) y = ENNReal.ofReal (nextOrderW n τ) :=
    fun τ hτ => (ofReal_nextOrderW n hτ.1.le).symm
  have hind : ∀ τ, ENNReal.ofReal (nextOrderW n τ) * (Iio (c * h / 2)).indicator 1 τ =
      (Iio (c * h / 2)).indicator (fun τ => ENNReal.ofReal (nextOrderW n τ)) τ := by
    intro τ
    by_cases h' : τ < c * h / 2 <;> simp [indicator, h']
  have hset : Iio (c * h / 2) ∩ Ioi 0 = Ioo 0 (c * h / 2) := by
    ext τ; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]; tauto
  rw [Gt, hsub, setLIntegral_congr_fun measurableSet_Ioo hpt,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_Ioo_Ioo hF,
    setLIntegral_congr_fun measurableSet_Ioo hW]
  simp_rw [hind]
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hset]

/-! ### Level sets and the layer identity for fixed `θ`, `h` -/

/-- For measurable `c`, the level set `{c = 2τ/h}` is null for almost every `τ`. -/
theorem ae_volume_level_eq_zero {c : ℝ → ℝ} (hc : Measurable c) {h : ℝ} (hh : h ≠ 0) :
    ∀ᵐ τ : ℝ, volume {s | c s = 2 * τ / h} = 0 := by
  have hinj : Function.Injective fun τ : ℝ => 2 * τ / h := fun a b hab => by
    simpa [hh] using hab
  have hcount := (Measure.countable_meas_level_set_pos (μ := volume) hc).preimage hinj
  refine (measure_eq_zero_iff_ae_notMem.mp (hcount.measure_zero volume)).mono fun τ hτ => ?_
  simpa using hτ

/-- Tonelli for the layer form: `∫ A(s) G̃_n(c(s),h) ds = (4/h³) ∫_0^∞ W_n(τ) ∫_{c > 2τ/h} A`. -/
theorem lintegral_mul_Gt (n : ℕ) {c : ℝ → ℝ} (hc : Measurable c) {A : ℝ → ℝ≥0∞}
    (hA : Measurable A) {h : ℝ} (hh : 0 < h) :
    ∫⁻ s, A s * Gt n (c s) h = ENNReal.ofReal (4 / h ^ 3) *
      ∫⁻ τ in Ioi 0, ENNReal.ofReal (nextOrderW n τ) * ∫⁻ s in {s | 2 * τ / h < c s}, A s := by
  have hiff : ∀ s τ, τ < c s * h / 2 ↔ 2 * τ / h < c s := fun s τ => by
    rw [div_lt_iff₀ hh]; constructor <;> intro h' <;> linarith
  have hind : ∀ s τ, (Iio (c s * h / 2)).indicator (1 : ℝ → ℝ≥0∞) τ =
      {s | 2 * τ / h < c s}.indicator 1 s := by
    intro s τ
    by_cases h' : τ < c s * h / 2
    · rw [indicator_of_mem (show τ ∈ Iio (c s * h / 2) from h'),
        indicator_of_mem (show s ∈ {s | 2 * τ / h < c s} from (hiff s τ).mp h'), Pi.one_apply,
        Pi.one_apply]
    · rw [indicator_of_notMem (show τ ∉ Iio (c s * h / 2) from h'),
        indicator_of_notMem (show s ∉ {s | 2 * τ / h < c s} from fun h'' => h' ((hiff s τ).mpr h''))]
  have hW := (continuous_nextOrderW n).measurable
  have hm : Measurable (Function.uncurry fun s τ => A s * (ENNReal.ofReal (nextOrderW n τ) *
      {s | 2 * τ / h < c s}.indicator (1 : ℝ → ℝ≥0∞) s)) := by
    have hS : MeasurableSet {p : ℝ × ℝ | 2 * p.2 / h < c p.1} :=
      measurableSet_lt (by fun_prop) (hc.comp measurable_fst)
    have : (Function.uncurry fun s τ => A s * (ENNReal.ofReal (nextOrderW n τ) *
        {s | 2 * τ / h < c s}.indicator (1 : ℝ → ℝ≥0∞) s)) =
        fun p => A p.1 * (ENNReal.ofReal (nextOrderW n p.2) *
          {p : ℝ × ℝ | 2 * p.2 / h < c p.1}.indicator 1 p) := by
      funext p; rfl
    rw [this]
    exact (hA.comp measurable_fst).mul ((ENNReal.measurable_ofReal.comp
      (hW.comp measurable_snd)).mul (measurable_one.indicator hS))
  calc ∫⁻ s, A s * Gt n (c s) h
      = ∫⁻ s, ENNReal.ofReal (4 / h ^ 3) * ∫⁻ τ in Ioi 0, A s * (ENNReal.ofReal (nextOrderW n τ) *
          {s | 2 * τ / h < c s}.indicator 1 s) := by
        refine lintegral_congr fun s => ?_
        have hmτ : Measurable fun τ => ENNReal.ofReal (nextOrderW n τ) *
            (Iio (c s * h / 2)).indicator (1 : ℝ → ℝ≥0∞) τ :=
          (ENNReal.measurable_ofReal.comp hW).mul (measurable_one.indicator measurableSet_Iio)
        rw [Gt_eq_layer n hh, mul_left_comm, ← lintegral_const_mul (A s) hmτ]
        simp_rw [hind s]
    _ = ENNReal.ofReal (4 / h ^ 3) * ∫⁻ s, ∫⁻ τ in Ioi 0, A s *
          (ENNReal.ofReal (nextOrderW n τ) * {s | 2 * τ / h < c s}.indicator 1 s) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (4 / h ^ 3) * ∫⁻ τ in Ioi 0, ∫⁻ s, A s *
          (ENNReal.ofReal (nextOrderW n τ) * {s | 2 * τ / h < c s}.indicator 1 s) := by
        rw [lintegral_lintegral_swap hm.aemeasurable]
    _ = _ := by
        congr 1
        refine lintegral_congr fun τ => ?_
        have hSτ : MeasurableSet {s | 2 * τ / h < c s} := measurableSet_lt measurable_const hc
        rw [← lintegral_indicator hSτ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun s => ?_
        by_cases hs : s ∈ {s | 2 * τ / h < c s}
        · rw [indicator_of_mem hs, indicator_of_mem hs, Pi.one_apply, mul_one, mul_comm]
        · rw [indicator_of_notMem hs, indicator_of_notMem hs]
          simp

/-- The layer identity for fixed `θ` and `h > 0`:
`∫ 2c G̃_n(c,h) = ∫ (c(s+h) + c(s-h)) G̃_n(c,h) + (4/h³) ∫_0^∞ W_n(τ) Φ_θ(h, 2τ/h) dτ`. -/
theorem lintegral_two_chord_Gt (hK : Convex ℝ K) (hKc : IsCompact K) (n : ℕ) (θ : ℝ) {h : ℝ}
    (hh : 0 < h) :
    ∫⁻ s, ENNReal.ofReal (2 * chord K θ s) * Gt n (chord K θ s) h =
      (∫⁻ s, ENNReal.ofReal (chord K θ (s + h) + chord K θ (s - h)) * Gt n (chord K θ s) h) +
        ENNReal.ofReal (4 / h ^ 3) * ∫⁻ τ in Ioi 0,
          ENNReal.ofReal (nextOrderW n τ) * ENNReal.ofReal (PhiK K θ h (2 * τ / h)) := by
  have hcm := measurable_chord_right hKc.isClosed.measurableSet θ
  have hci := integrable_chord hKc θ
  have e1 := lintegral_mul_Gt n hcm (A := fun s => ENNReal.ofReal (2 * chord K θ s))
    (ENNReal.measurable_ofReal.comp (hcm.const_mul 2)) hh
  have e2 := lintegral_mul_Gt n hcm
    (A := fun s => ENNReal.ofReal (chord K θ (s + h) + chord K θ (s - h)))
    (ENNReal.measurable_ofReal.comp ((hcm.comp (measurable_add_const h)).add
      (hcm.comp (measurable_sub_const h)))) hh
  beta_reduce at e1 e2
  rw [e1, e2, ← mul_add]
  congr 1
  have hPhim : Measurable fun τ => ENNReal.ofReal (nextOrderW n τ) *
      ENNReal.ofReal (PhiK K θ h (2 * τ / h)) :=
    (ENNReal.measurable_ofReal.comp (continuous_nextOrderW n).measurable).mul
      (ENNReal.measurable_ofReal.comp ((measurable_PhiK hKc).comp
        (f := fun τ : ℝ => (θ, h, 2 * τ / h)) (by fun_prop)))
  rw [← lintegral_add_right _ hPhim]
  refine setLIntegral_congr_fun_ae measurableSet_Ioi ?_
  filter_upwards [ae_volume_level_eq_zero hcm hh.ne'] with τ hτ hτpos
  rw [← mul_add]
  congr 1
  have ht : 0 < 2 * τ / h := div_pos (mul_pos two_pos hτpos) hh
  have hS' : MeasurableSet {s | 2 * τ / h ≤ chord K θ s} := measurableSet_le measurable_const hcm
  have hae : {s | 2 * τ / h < chord K θ s} =ᵐ[volume] {s | 2 * τ / h ≤ chord K θ s} := by
    refine ae_eq_set.mpr ⟨?_, measure_mono_null (fun s hs => ?_) hτ⟩
    · exact measure_mono_null (fun s hs => (hs.2 (show 2 * τ / h ≤ chord K θ s from le_of_lt hs.1)).elim) measure_empty
    · exact le_antisymm (not_lt.mp hs.2) hs.1
  rw [Measure.restrict_congr_set hae]
  have hint1 : IntegrableOn (fun s => 2 * chord K θ s) {s | 2 * τ / h ≤ chord K θ s} :=
    (hci.const_mul 2).integrableOn
  have hint2 : IntegrableOn (fun s => chord K θ (s + h) + chord K θ (s - h))
      {s | 2 * τ / h ≤ chord K θ s} :=
    ((hci.comp_add_right h).add (hci.comp_sub_right h)).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hint1
      (ae_of_all _ fun s => mul_nonneg zero_le_two (chord_nonneg K θ s)),
    ← ofReal_integral_eq_lintegral_ofReal hint2
      (ae_of_all _ fun s => add_nonneg (chord_nonneg K θ _) (chord_nonneg K θ _)),
    ← ENNReal.ofReal_add (setIntegral_nonneg hS' fun s _ =>
      add_nonneg (chord_nonneg K θ _) (chord_nonneg K θ _)) (PhiK_nonneg hK hKc θ hh.le ht)]
  congr 1
  rw [PhiK, ← integral_add hint2 (integrable_d2 hKc θ h).integrableOn]
  refine setIntegral_congr_fun hS' fun s _ => ?_
  simp only [d2]
  ring

/-! ### Symmetrisation and folding -/

/-- `∫_ℝ f = ∫_0^∞ (f(h) + f(-h)) dh`. -/
theorem lintegral_eq_Ioi_add_neg {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ h, f h = ∫⁻ h in Ioi 0, (f h + f (-h)) := by
  have hneg : ∫⁻ h in Ioi 0, f (-h) = ∫⁻ h in Iio 0, f h := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (s := Iio 0) measurableSet_Iio hf
    have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext; simp
    rwa [hpre] at this
  calc ∫⁻ h, f h = (∫⁻ h in Ioi 0, f h) + ∫⁻ h in (Ioi 0)ᶜ, f h :=
        (lintegral_add_compl f measurableSet_Ioi).symm
    _ = (∫⁻ h in Ioi 0, f h) + ∫⁻ h in Ioi 0, f (-h) := by
        rw [compl_Ioi, hneg, Measure.restrict_congr_set Iio_ae_eq_Iic]
    _ = _ := by rw [lintegral_add_left hf]

/-- `∫_{(-π,π)} G = ∫_{(0,π)} (G(φ) + G(φ - π))`. -/
theorem lintegral_Ioo_neg_pi_pi {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ φ in Ioo (-π) π, G φ = ∫⁻ φ in Ioo 0 π, (G φ + G (φ - π)) := by
  have hsub : ∫⁻ φ in Ioo 0 π, G (φ - π) = ∫⁻ φ in Ioo (-π) 0, G φ := by
    have := (measurePreserving_sub_right (volume : Measure ℝ) π).setLIntegral_comp_preimage
      (s := Ioo (-π) 0) measurableSet_Ioo hG
    have hpre : (fun φ => φ - π) ⁻¹' Ioo (-π) 0 = Ioo 0 π := by
      ext φ; simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rwa [hpre] at this
  rw [lintegral_add_left hG, hsub, ← Ioc_union_Ioo_eq_Ioo (neg_nonpos.mpr pi_pos.le) pi_pos,
    lintegral_union measurableSet_Ioo (disjoint_left.mpr fun x hx hx' => absurd hx.2
      (not_le.mpr hx'.1)), ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := -π) (b := 0)),
    add_comm]

/-! ### Assembly -/

/-- The direction-wise layer term `∫_0^∞ W_n(τ) ∫_0^∞ Φ_φ(h, 2τ/h) h⁻³ dh dτ`. -/
noncomputable def layerTerm (K : Set (ℝ × ℝ)) (n : ℕ) (φ : ℝ) : ℝ≥0∞ :=
  ∫⁻ τ in Ioi 0, ENNReal.ofReal (nextOrderW n τ) *
    ∫⁻ h in Ioi 0, ENNReal.ofReal (PhiK K φ h (2 * τ / h) / h ^ 3)

theorem measurable_layerTerm_integrand (hKc : IsCompact K) (n : ℕ) :
    Measurable fun p : ℝ × ℝ => ENNReal.ofReal (nextOrderW n p.2) *
      ∫⁻ h in Ioi 0, ENNReal.ofReal (PhiK K p.1 h (2 * p.2 / h) / h ^ 3) :=
  (ENNReal.measurable_ofReal.comp ((continuous_nextOrderW n).measurable.comp measurable_snd)).mul
    (Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi 0))
      (f := fun x : (ℝ × ℝ) × ℝ => ENNReal.ofReal (PhiK K x.1.1 x.2 (2 * x.1.2 / x.2) / x.2 ^ 3))
      (ENNReal.measurable_ofReal.comp ((measurable_PhiK_div hKc).comp
        (f := fun x : (ℝ × ℝ) × ℝ => (x.1.2, x.1.1, x.2)) (by fun_prop))))

theorem measurable_layerTerm (hKc : IsCompact K) (n : ℕ) : Measurable (layerTerm K n) :=
  Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi 0))
    (measurable_layerTerm_integrand hKc n)

theorem layerTerm_sub_pi (hKc : IsCompact K) (n : ℕ) (φ : ℝ) :
    layerTerm K n (φ - π) = layerTerm K n φ := by
  simp only [layerTerm, PhiK_sub_pi hKc]

/-- For fixed `φ`: `∫∫_{h>0} 2c G̃_n = ∫∫ c(s+h) G̃_n(c,|h|) + 4 (layer term)`. -/
theorem lintegral_four_inner (hK : Convex ℝ K) (hKc : IsCompact K) (n : ℕ) (φ : ℝ) :
    ∫⁻ s, ∫⁻ h in Ioi 0, ENNReal.ofReal (2 * chord K φ s) * Gt n (chord K φ s) h =
      (∫⁻ s, ∫⁻ h, ENNReal.ofReal (chord K φ (s + h)) * Gt n (chord K φ s) |h|) +
        4 * layerTerm K n φ := by
  have hcm := measurable_chord_right hKc.isClosed.measurableSet φ
  have hGm : Measurable fun p : ℝ × ℝ => Gt n (chord K φ p.1) p.2 :=
    (measurable_Gt n).comp ((hcm.comp measurable_fst).prodMk measurable_snd)
  have hm2 : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (2 * chord K φ p.1) * Gt n (chord K φ p.1) p.2 :=
    (ENNReal.measurable_ofReal.comp ((hcm.comp measurable_fst).const_mul 2)).mul hGm
  have hmg : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (chord K φ (p.1 + p.2) + chord K φ (p.1 - p.2)) * Gt n (chord K φ p.1) p.2 :=
    (ENNReal.measurable_ofReal.comp ((hcm.comp (measurable_fst.add measurable_snd)).add
      (hcm.comp (measurable_fst.sub measurable_snd)))).mul hGm
  have hΦm : Measurable fun p : ℝ × ℝ => 4 * (ENNReal.ofReal (nextOrderW n p.2) *
      ENNReal.ofReal (PhiK K φ p.1 (2 * p.2 / p.1) / p.1 ^ 3)) :=
    ((ENNReal.measurable_ofReal.comp ((continuous_nextOrderW n).measurable.comp
      measurable_snd)).mul (ENNReal.measurable_ofReal.comp ((measurable_PhiK_div hKc).comp
        (f := fun p : ℝ × ℝ => (p.2, φ, p.1)) (by fun_prop)))).const_mul 4
  have hI1 : ∫⁻ s, ∫⁻ h, ENNReal.ofReal (chord K φ (s + h)) * Gt n (chord K φ s) |h| =
      ∫⁻ h in Ioi 0, ∫⁻ s, ENNReal.ofReal (chord K φ (s + h) + chord K φ (s - h)) *
        Gt n (chord K φ s) h := by
    calc ∫⁻ s, ∫⁻ h, ENNReal.ofReal (chord K φ (s + h)) * Gt n (chord K φ s) |h|
        = ∫⁻ s, ∫⁻ h in Ioi 0, ENNReal.ofReal (chord K φ (s + h) + chord K φ (s - h)) *
            Gt n (chord K φ s) h := by
          refine lintegral_congr fun s => ?_
          refine (lintegral_eq_Ioi_add_neg
            (f := fun h => ENNReal.ofReal (chord K φ (s + h)) * Gt n (chord K φ s) |h|)
            ((ENNReal.measurable_ofReal.comp (hcm.comp (measurable_const_add s))).mul
              ((measurable_Gt n).comp (measurable_const.prodMk continuous_abs.measurable)))).trans ?_
          refine setLIntegral_congr_fun measurableSet_Ioi fun h hh => ?_
          rw [abs_neg, abs_of_pos (mem_Ioi.mp hh), ← sub_eq_add_neg,
            ENNReal.ofReal_add (chord_nonneg K φ _) (chord_nonneg K φ _), add_mul]
      _ = _ := lintegral_lintegral_swap hmg.aemeasurable
  have hmeas : Measurable fun h => ∫⁻ s, ENNReal.ofReal (chord K φ (s + h) + chord K φ (s - h)) *
      Gt n (chord K φ s) h := hmg.lintegral_prod_left'
  rw [hI1, lintegral_lintegral_swap hm2.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi (fun h hh => lintegral_two_chord_Gt hK hKc n φ hh),
    lintegral_add_left hmeas]
  congr 1
  calc ∫⁻ h in Ioi 0, ENNReal.ofReal (4 / h ^ 3) * ∫⁻ τ in Ioi 0,
        ENNReal.ofReal (nextOrderW n τ) * ENNReal.ofReal (PhiK K φ h (2 * τ / h))
      = ∫⁻ h in Ioi 0, ∫⁻ τ in Ioi 0, 4 * (ENNReal.ofReal (nextOrderW n τ) *
          ENNReal.ofReal (PhiK K φ h (2 * τ / h) / h ^ 3)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun h hh => ?_
        have hh' : 0 < h := hh
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
        have hW := nextOrderW_nonneg n (le_of_lt hτ)
        rw [← ENNReal.ofReal_mul hW, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hW,
          ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
    _ = ∫⁻ τ in Ioi 0, ∫⁻ h in Ioi 0, 4 * (ENNReal.ofReal (nextOrderW n τ) *
          ENNReal.ofReal (PhiK K φ h (2 * τ / h) / h ^ 3)) :=
        lintegral_lintegral_swap hΦm.aemeasurable
    _ = 4 * layerTerm K n φ := by
        rw [layerTerm, ← lintegral_const_mul' 4 _ (by norm_num)]
        refine lintegral_congr fun τ => ?_
        rw [lintegral_const_mul' 4 _ (by norm_num), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- `EH_3 + 8 binom(n,3) ∫_0^∞ W_n Ψ_K = 4 binom(n,2)` (proof of the chord-function formula). -/
theorem EH_add_W_Psi (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) {n : ℕ}
    (hn : 3 ≤ n) :
    EH K n 3 + 8 * n.choose 3 * ∫⁻ τ in Ioi 0,
      ENNReal.ofReal (nextOrderW n τ) * ENNReal.ofReal (PsiK K τ) = 4 * n.choose 2 := by
  have hJm := measurable_layerTerm hKc n
  have hfold : ∫⁻ φ in Ioo (-π) π, layerTerm K n φ = 2 * ∫⁻ φ in Ioo 0 π, layerTerm K n φ := by
    rw [lintegral_Ioo_neg_pi_pi hJm]
    simp_rw [layerTerm_sub_pi hKc, ← two_mul]
    exact lintegral_const_mul' 2 _ (by norm_num)
  have hPsi : ∫⁻ φ in Ioo 0 π, layerTerm K n φ =
      ∫⁻ τ in Ioi 0, ENNReal.ofReal (nextOrderW n τ) * ENNReal.ofReal (PsiK K τ) := by
    unfold layerTerm
    rw [lintegral_lintegral_swap (measurable_layerTerm_integrand hKc n).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ofReal_PsiK hK hKc hK1 hτ]
  have hsum := four_choose_two_chord hK hKc hK1 hn
  simp_rw [lintegral_four_inner hK hKc n] at hsum
  rw [lintegral_add_right _ (hJm.const_mul 4), lintegral_const_mul 4 hJm, hfold, hPsi, mul_add,
    ← EH_three_chord hK hKc hK1 n] at hsum
  rw [hsum]
  ring

/-- `D^K(n) = 8 binom(n,3) ∫_0^∞ W_n Ψ_K` (in `ℝ≥0∞`). -/
theorem ofReal_Dfct_eq (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) {n : ℕ}
    (hn : 3 ≤ n) :
    ENNReal.ofReal (Dfct K n) = 8 * n.choose 3 * ∫⁻ τ in Ioi 0,
      ENNReal.ofReal (nextOrderW n τ) * ENNReal.ofReal (PsiK K τ) := by
  have h := EH_add_W_Psi hK hKc hK1 hn
  have hEH := EH_three_ne_top hK hK1 hn
  have hX : 8 * (n.choose 3 : ℝ≥0∞) * ∫⁻ τ in Ioi 0,
      ENNReal.ofReal (nextOrderW n τ) * ENNReal.ofReal (PsiK K τ) ≠ ⊤ :=
    ne_top_of_le_ne_top (four_choose_two_ne_top n) (h ▸ le_add_self)
  have h4 : (4 * (n.choose 2 : ℝ≥0∞)).toReal = 4 * (n.choose 2 : ℝ) := by
    rw [ENNReal.toReal_mul]; simp
  rw [Dfct, ← h4, ← h, ENNReal.toReal_add hEH hX, add_sub_cancel_left,
    ENNReal.ofReal_toReal hX]

end KHoles
