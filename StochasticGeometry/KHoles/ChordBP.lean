/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ChordBasic
import KHoles.ExactIn
import KHoles.ExactRep

/-!
# Blaschke–Petkantschin in polar form, the chord formula for `EH_3`, and Crofton

The Crofton-type lemma in Section "The chord-function formula" of the follow-up paper on holes
in random point sets (in preparation), and its proof.

* `lintegral_pairLaw_polar` (formalisation choice: polar coordinates with `φ ∈ (-π,π)` instead of
  the paper's `θ ∈ [0,π)` and `t₁, t₂`, so each line is counted twice): for a pair `(p₁, p₂)` of
  points of `K`, `p₁ = rot φ (t,s)`, `p₂ = p₁ + r e_φ` with `φ ∈ (-π,π)`, `r > 0`:
  `∫ F(p₁,p₂) = ∫_{(-π,π)} ∫_s ∫_t ∫_{r>0} r 1_K(p₁) 1_K(p₂) F(p₁,p₂)`
  (substitution `p₂ = p₁ + v`, polar coordinates for `v`, then a rotation of `p₁`).
* `lintegral_chordPair`: `∫_t ∫_{r>0} r 1_K 1_K W(r) = ∫_{r>0} r (c_φ(s) - r)_+ W(r)`.
* `EH_three_chord`: `EH_3 = binom(n,3) ∫_{(-π,π)} ∫_s ∫_h c_φ(s+h) G̃_n(c_φ(s), |h|)`
  (the area of `p₁p₂p₃` is `r |⟨p₃,ν_φ⟩ - s| / 2`).
* `crofton_chord`: `∫_{(-π,π)} ∫ c_φ³ = 6` (Crofton's chord power formula, each line twice).
* `four_choose_two_chord`: `4 binom(n,2) = binom(n,3) ∫_{(-π,π)} ∫_s ∫_{h>0} 2 c G̃_n(c, h)`
  (`∫_{h>0} G̃_n(c,h) dh = c²/(n-2)`).
* Measurability: `measurable_wcut`, `measurable_Gt`, `measurable_Gt_chord`.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace KHoles

variable {K : Set (ℝ × ℝ)}

/-! ### Measurability -/

theorem measurable_wcut (N : ℕ) : Measurable (wcut N) :=
  Measurable.ite measurableSet_Iio (ENNReal.measurable_ofReal.comp (by fun_prop))
    measurable_const

lemma Gt_eq_lintegral_indicator (n : ℕ) (c h : ℝ) :
    Gt n c h = ∫⁻ u, {x : (ℝ × ℝ) × ℝ | 0 < x.2 ∧ x.2 < x.1.1}.indicator
      (fun x => ENNReal.ofReal ((x.1.1 - x.2) * x.2) * wcut (n - 3) (x.2 * x.1.2 / 2))
      ((c, h), u) := by
  rw [Gt, ← lintegral_indicator measurableSet_Ioo]
  rfl

/-- `(c, h) ↦ G̃_n(c, h)` is measurable. -/
theorem measurable_Gt (n : ℕ) : Measurable fun x : ℝ × ℝ => Gt n x.1 x.2 := by
  have hS : MeasurableSet {x : (ℝ × ℝ) × ℝ | 0 < x.2 ∧ x.2 < x.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.fst)
  have hg : Measurable ({x : (ℝ × ℝ) × ℝ | 0 < x.2 ∧ x.2 < x.1.1}.indicator
      fun x => ENNReal.ofReal ((x.1.1 - x.2) * x.2) * wcut (n - 3) (x.2 * x.1.2 / 2)) :=
    ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      ((measurable_wcut _).comp (by fun_prop))).indicator hS
  have e : (fun x : ℝ × ℝ => Gt n x.1 x.2) = fun x => ∫⁻ u,
      {x : (ℝ × ℝ) × ℝ | 0 < x.2 ∧ x.2 < x.1.1}.indicator
        (fun x => ENNReal.ofReal ((x.1.1 - x.2) * x.2) * wcut (n - 3) (x.2 * x.1.2 / 2))
        (x, u) :=
    funext fun x => Gt_eq_lintegral_indicator n x.1 x.2
  rw [e]
  exact hg.lintegral_prod_right'

/-- `(φ, s, h) ↦ G̃_n(c_φ(s), h)` is measurable. -/
theorem measurable_Gt_chord (hKm : MeasurableSet K) (n : ℕ) :
    Measurable fun x : ℝ × ℝ × ℝ => Gt n (chord K x.1 x.2.1) x.2.2 :=
  (measurable_Gt n).comp (f := fun x : ℝ × ℝ × ℝ => (chord K x.1 x.2.1, x.2.2))
    (((measurable_chord hKm).comp (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) (by fun_prop)).prodMk
      (by fun_prop))

lemma continuous_eDir : Continuous eDir := by
  unfold eDir
  fun_prop

lemma measurable_indicator_rot (hKm : MeasurableSet K) (φ : ℝ) {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {g : X → ℝ × ℝ} (hg : Continuous g) :
    Measurable fun x => K.indicator (1 : ℝ × ℝ → ℝ≥0∞) (rot φ (g x)) :=
  (measurable_one.indicator hKm).comp ((continuous_rot φ).comp hg).measurable

/-! ### Blaschke–Petkantschin in polar coordinates -/

/-- Polar Blaschke–Petkantschin: `p₁ = rot φ (t,s)`, `p₂ = rot φ (t+r,s) = p₁ + r e_φ`. -/
theorem lintegral_pairLaw_polar (hKm : MeasurableSet K) {F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ p, F p.1 p.2 ∂pairLaw K = ∫⁻ φ in Ioo (-π) π, ∫⁻ s, ∫⁻ t, ∫⁻ r in Ioi 0,
      ENNReal.ofReal r * K.indicator 1 (rot φ (t, s)) * K.indicator 1 (rot φ (t + r, s)) *
        F (rot φ (t, s)) (rot φ (t + r, s)) := by
  set H : (ℝ × ℝ) → (ℝ × ℝ) → ℝ≥0∞ := fun a b => K.indicator 1 a * K.indicator 1 b * F a b
    with hHdef
  have hH : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => H p.1 p.2 :=
    (((measurable_one.indicator hKm).comp measurable_fst).mul
      ((measurable_one.indicator hKm).comp measurable_snd)).mul hF
  -- the integrand in the variables `(a, (r, φ))`, `a = p₁`, `p₂ = a + r e_φ`
  set G : (ℝ × ℝ) × ℝ × ℝ → ℝ≥0∞ :=
    fun x => ENNReal.ofReal x.2.1 * H x.1 (x.1 + x.2.1 • eDir x.2.2) with hGdef
  have hG : Measurable G :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hH.comp (measurable_fst.prodMk
      (measurable_fst.add (measurable_snd.fst.smul (continuous_eDir.measurable.comp
        measurable_snd.snd)))))
  -- Step 1: `pairLaw` and the shear `(a, v) ↦ (a, a + v)`
  have h1 : ∫⁻ p, F p.1 p.2 ∂pairLaw K = ∫⁻ a, ∫⁻ v, H a (a + v) := by
    have hind : (K ×ˢ K).indicator (fun p : (ℝ × ℝ) × (ℝ × ℝ) => F p.1 p.2) =
        fun p => H p.1 p.2 := by
      funext p
      by_cases h₁ : p.1 ∈ K <;> by_cases h₂ : p.2 ∈ K <;> simp [hHdef, h₁, h₂]
    rw [pairLaw_def, Measure.prod_restrict, ← lintegral_indicator (hKm.prod hKm), hind,
      ← (measurePreserving_prod_add (volume : Measure (ℝ × ℝ)) volume).lintegral_comp hH]
    exact lintegral_prod (fun p : (ℝ × ℝ) × (ℝ × ℝ) => H p.1 (p.1 + p.2))
      (hH.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).aemeasurable
  -- Step 2: polar coordinates for `v`
  have h2 : ∀ a, ∫⁻ v, H a (a + v) = ∫⁻ φ in Ioo (-π) π, ∫⁻ r in Ioi 0, G (a, r, φ) := by
    intro a
    have hpol : ∀ p : ℝ × ℝ,
        ENNReal.ofReal p.1 • H a (a + polarCoord.symm p) = G (a, p.1, p.2) := fun p => by
      simp [hGdef, eDir, polarCoord_symm_apply, smul_eq_mul]
    rw [← lintegral_comp_polarCoord_symm (fun v => H a (a + v))]
    simp_rw [hpol]
    rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact lintegral_prod_symm (fun p : ℝ × ℝ => G (a, p.1, p.2))
      (hG.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (a, p.1, p.2))).aemeasurable
  -- Step 3: `φ` outermost
  have h3 : ∫⁻ a, ∫⁻ φ in Ioo (-π) π, ∫⁻ r in Ioi 0, G (a, r, φ) =
      ∫⁻ φ in Ioo (-π) π, ∫⁻ a, ∫⁻ r in Ioi 0, G (a, r, φ) :=
    lintegral_lintegral_swap ((hG.comp (by fun_prop : Measurable fun x : ((ℝ × ℝ) × ℝ) × ℝ =>
      (x.1.1, x.2, x.1.2))).lintegral_prod_right').aemeasurable
  -- Step 4: rotate `a = rot φ (t, s)`
  have h4 : ∀ φ, ∫⁻ a, ∫⁻ r in Ioi 0, G (a, r, φ) = ∫⁻ s, ∫⁻ t, ∫⁻ r in Ioi 0,
      ENNReal.ofReal r * K.indicator 1 (rot φ (t, s)) * K.indicator 1 (rot φ (t + r, s)) *
        F (rot φ (t, s)) (rot φ (t + r, s)) := by
    intro φ
    have hg : Measurable fun a => ∫⁻ r in Ioi 0, G (a, r, φ) :=
      (hG.comp (by fun_prop : Measurable fun x : (ℝ × ℝ) × ℝ => (x.1, x.2, φ))).lintegral_prod_right'
    rw [← (measurePreserving_rot φ).lintegral_comp hg, Measure.volume_eq_prod,
      lintegral_prod_symm (fun q : ℝ × ℝ => ∫⁻ r in Ioi 0, G (rot φ q, r, φ))
        (hg.comp (continuous_rot φ).measurable).aemeasurable]
    refine lintegral_congr fun s => lintegral_congr fun t => lintegral_congr fun r => ?_
    simp only [hGdef, hHdef, rot_add_eDir, mul_assoc]
  rw [h1]
  simp_rw [h2]
  rw [h3]
  exact lintegral_congr fun φ => h4 φ

/-! ### The `t`-integral of a chord pair -/

/-- `∫_t 1_C(t) 1_C(t+r) dt = (c - r)_+` for the chord `C` of length `c` (`r ≥ 0`). -/
theorem lintegral_indicator_chord_shift (hK : Convex ℝ K) (hKc : IsCompact K) (φ s : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ t, K.indicator 1 (rot φ (t, s)) * K.indicator 1 (rot φ (t + r, s)) =
      ENNReal.ofReal (chord K φ s - r) := by
  have hKm := hKc.isClosed.measurableSet
  set C := chordSet K φ s
  have hm : MeasurableSet {t | t ∈ C ∧ t + r ∈ C} :=
    (measurableSet_chordSet hKm φ s).inter
      ((measurableSet_chordSet hKm φ s).preimage (measurable_id.add_const r))
  have hpt : ∀ t, K.indicator (1 : ℝ × ℝ → ℝ≥0∞) (rot φ (t, s)) *
      K.indicator 1 (rot φ (t + r, s)) = {t | t ∈ C ∧ t + r ∈ C}.indicator 1 t := fun t => by
    by_cases h₁ : t ∈ C <;> by_cases h₂ : t + r ∈ C
    · rw [indicator_of_mem (show rot φ (t, s) ∈ K from h₁),
        indicator_of_mem (show rot φ (t + r, s) ∈ K from h₂), indicator_of_mem (show t ∈ {t | t ∈ C ∧ t + r ∈ C} from ⟨h₁, h₂⟩)]
      simp
    all_goals
      first
      | rw [indicator_of_notMem (show rot φ (t, s) ∉ K from h₁), zero_mul,
          indicator_of_notMem (show t ∉ {t | t ∈ C ∧ t + r ∈ C} from fun h => h₁ h.1)]
      | rw [indicator_of_notMem (show rot φ (t + r, s) ∉ K from h₂), mul_zero,
          indicator_of_notMem (show t ∉ {t | t ∈ C ∧ t + r ∈ C} from fun h => h₂ h.2)]
  simp_rw [hpt]
  rw [lintegral_indicator_one hm]
  rcases chordSet_cases hK hKc φ s with ⟨hC, hc⟩ | ⟨a, b, hab, hC, hc⟩
  · have : {t | t ∈ C ∧ t + r ∈ C} = ∅ := by simp [C, hC]
    rw [this, measure_empty, hc, zero_sub, ENNReal.ofReal_of_nonpos (by linarith)]
  · have : {t | t ∈ C ∧ t + r ∈ C} = Icc a (b - r) := by
      ext t
      simp only [C, hC, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨⟨h1, -⟩, -, h2⟩
        exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩
    rw [this, Real.volume_Icc, hc]
    ring_nf

/-- `∫_t ∫_{r>0} r 1_K(p₁) 1_K(p₂) W(r) = ∫_{r>0} r (c_φ(s) - r)_+ W(r)`. -/
theorem lintegral_chordPair (hK : Convex ℝ K) (hKc : IsCompact K) (φ s : ℝ) {W : ℝ → ℝ≥0∞}
    (hW : Measurable W) :
    ∫⁻ t, ∫⁻ r in Ioi 0, ENNReal.ofReal r * K.indicator 1 (rot φ (t, s)) *
        K.indicator 1 (rot φ (t + r, s)) * W r =
      ∫⁻ r in Ioi 0, ENNReal.ofReal (r * (chord K φ s - r)) * W r := by
  have hKm := hKc.isClosed.measurableSet
  have hm : Measurable fun x : ℝ × ℝ => ENNReal.ofReal x.2 * K.indicator 1 (rot φ (x.1, s)) *
      K.indicator 1 (rot φ (x.1 + x.2, s)) * W x.2 :=
    (((ENNReal.measurable_ofReal.comp measurable_snd).mul
      (measurable_indicator_rot hKm φ (g := fun x : ℝ × ℝ => (x.1, s)) (by fun_prop))).mul
      (measurable_indicator_rot hKm φ (g := fun x : ℝ × ℝ => (x.1 + x.2, s)) (by fun_prop))).mul
      (hW.comp measurable_snd)
  rw [lintegral_lintegral_swap (f := fun t r => ENNReal.ofReal r * K.indicator 1 (rot φ (t, s)) *
    K.indicator 1 (rot φ (t + r, s)) * W r) hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
  have : ∀ t, ENNReal.ofReal r * K.indicator 1 (rot φ (t, s)) *
      K.indicator 1 (rot φ (t + r, s)) * W r = ENNReal.ofReal r * W r *
        (K.indicator 1 (rot φ (t, s)) * K.indicator 1 (rot φ (t + r, s))) := fun t => by ring
  simp_rw [this]
  rw [lintegral_const_mul (ENNReal.ofReal r * W r)
      (f := fun t => K.indicator 1 (rot φ (t, s)) * K.indicator 1 (rot φ (t + r, s)))
      ((measurable_indicator_rot hKm φ (g := fun t : ℝ => (t, s)) (by fun_prop)).mul
      (measurable_indicator_rot hKm φ (g := fun t : ℝ => (t + r, s)) (by fun_prop))),
    lintegral_indicator_chord_shift hK hKc φ s hr0, ENNReal.ofReal_mul hr0]
  ring

/-! ### One-dimensional integrals -/

/-- `G̃_n(c,h) = ∫_{r>0} r (c-r)_+ (1 - rh/2)_+^{n-3} dr`. -/
theorem Gt_eq_Ioi (n : ℕ) (c h : ℝ) :
    Gt n c h = ∫⁻ r in Ioi 0, ENNReal.ofReal (r * (c - r)) * wcut (n - 3) (r * h / 2) := by
  rw [Gt, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r => ?_
  by_cases h0 : 0 < r
  · rw [indicator_of_mem (show r ∈ Ioi 0 from h0)]
    by_cases hc : r < c
    · rw [indicator_of_mem (show r ∈ Ioo 0 c from ⟨h0, hc⟩), mul_comm (c - r)]
    · rw [indicator_of_notMem (show r ∉ Ioo 0 c from fun h => hc h.2),
        ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith)), zero_mul]
  · rw [indicator_of_notMem (show r ∉ Ioo 0 c from fun h => h0 h.1),
      indicator_of_notMem (show r ∉ Ioi 0 from h0)]

lemma wcut_zero (N : ℕ) : wcut N 0 = 1 := by
  simp [wcut]

/-- `∫_0^c (c-u) u du = c³/6`. -/
theorem lintegral_Ioo_mul_sub {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ u in Ioo 0 c, ENNReal.ofReal ((c - u) * u) = ENNReal.ofReal (c ^ 3 / 6) := by
  have hint : IntegrableOn (fun u => (c - u) * u) (Ioc 0 c) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu =>
      mul_nonneg (by linarith [hu.2]) hu.1.le)),
    ← intervalIntegral.integral_of_le hc]
  congr 1
  have : (fun u : ℝ => (c - u) * u) = fun u => c * u - u ^ 2 := by funext u; ring
  rw [this, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  ring

/-- `∫_{h>0} (1 - uh/2)_+^N dh = 2 / (u (N+1))`. -/
theorem lintegral_wcut {u : ℝ} (hu : 0 < u) (N : ℕ) :
    ∫⁻ h in Ioi 0, wcut N (u * h / 2) = ENNReal.ofReal (2 / (u * (N + 1))) := by
  have hpt : ∀ h ∈ Ioi (0 : ℝ), wcut N (u * h / 2) =
      (Ioo 0 (2 / u)).indicator (fun h => ENNReal.ofReal ((1 - u * h / 2) ^ N)) h := by
    intro h hh
    by_cases h2 : h < 2 / u
    · rw [indicator_of_mem (show h ∈ Ioo 0 (2 / u) from ⟨hh, h2⟩), wcut, if_pos]
      rw [lt_div_iff₀ hu] at h2
      linarith
    · rw [indicator_of_notMem (fun h' => h2 h'.2), wcut, if_neg]
      rw [not_lt, div_le_iff₀ hu] at h2
      linarith
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self]
  have hint : IntegrableOn (fun h => (1 - u * h / 2) ^ N) (Ioc 0 (2 / u)) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have h2u : 0 ≤ 2 / u := by positivity
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun h hh => by
      have := hh.2
      rw [le_div_iff₀ hu] at this
      exact pow_nonneg (by linarith) N)),
    ← intervalIntegral.integral_of_le h2u]
  congr 1
  have hf : (fun h : ℝ => (1 - u * h / 2) ^ N) = fun h => (fun y : ℝ => (1 - y) ^ N) (u / 2 * h) := by
    funext h; ring_nf
  rw [hf, intervalIntegral.integral_comp_mul_left (fun y : ℝ => (1 - y) ^ N) (by positivity),
    intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ N), integral_pow]
  have hu0 : u ≠ 0 := hu.ne'
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have h1 : u / 2 * (2 / u) = 1 := by field_simp
  simp only [mul_zero, sub_zero, h1, sub_self, smul_eq_mul, one_pow]
  rw [zero_pow (Nat.succ_ne_zero N), sub_zero]
  field_simp

/-- `∫_{h>0} G̃_n(c,h) dh = c² / (n - 2)`. -/
theorem lintegral_Gt {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ h in Ioi 0, Gt n c h = ENNReal.ofReal (c ^ 2 / (n - 2)) := by
  have hm : Measurable fun x : ℝ × ℝ =>
      ENNReal.ofReal ((c - x.2) * x.2) * wcut (n - 3) (x.2 * x.1 / 2) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul ((measurable_wcut _).comp (by fun_prop))
  simp only [Gt]
  rw [lintegral_lintegral_swap (f := fun h u => ENNReal.ofReal ((c - u) * u) *
    wcut (n - 3) (u * h / 2)) hm.aemeasurable]
  have hN : ((n - 3 : ℕ) : ℝ) + 1 = n - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hn2 : (0 : ℝ) < n - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpt : ∀ u ∈ Ioo 0 c, ∫⁻ h in Ioi 0, ENNReal.ofReal ((c - u) * u) *
      wcut (n - 3) (u * h / 2) = ENNReal.ofReal (2 * (c - u) / (n - 2)) := by
    intro u hu
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_wcut hu.1,
      ← ENNReal.ofReal_mul (mul_nonneg (by linarith [hu.2]) hu.1.le), hN]
    have hu0 : u ≠ 0 := hu.1.ne'
    congr 1
    field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
  have hint : IntegrableOn (fun u => 2 * (c - u) / (n - 2)) (Ioc 0 c) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu =>
      div_nonneg (by linarith [hu.2]) hn2.le)),
    ← intervalIntegral.integral_of_le hc]
  congr 1
  have : (fun u : ℝ => 2 * (c - u) / (n - 2)) = fun u => (2 / (n - 2)) * (c - u) := by
    funext u; ring
  rw [this, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), integral_id, intervalIntegral.integral_const]
  field_simp
  ring

/-- `∫_{r>0} r (c - r)_+ dr = c³/6`. -/
theorem lintegral_Ioi_mul_sub {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ r in Ioi 0, ENNReal.ofReal (r * (c - r)) = ENNReal.ofReal (c ^ 3 / 6) := by
  have h := Gt_eq_Ioi 0 c 0
  simp only [Gt, mul_zero, zero_div, wcut_zero, mul_one] at h
  rw [← h, lintegral_Ioo_mul_sub hc]

/-! ### Crofton's chord power formula -/

/-- Crofton: `∫_{(-π,π)} ∫ c_φ(s)³ ds dφ = 6` (each line is counted twice). -/
theorem crofton_chord (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) :
    ∫⁻ φ in Ioo (-π) π, ∫⁻ s, ENNReal.ofReal (chord K φ s ^ 3) = 6 := by
  have hKm := hKc.isClosed.measurableSet
  have hBP := lintegral_pairLaw_polar hKm (F := fun _ _ => 1) measurable_const
  rw [lintegral_one, pairLaw_univ hK1] at hBP
  have hin : ∀ φ s, ∫⁻ t, ∫⁻ r in Ioi 0, ENNReal.ofReal r * K.indicator 1 (rot φ (t, s)) *
      K.indicator 1 (rot φ (t + r, s)) * 1 = ENNReal.ofReal (chord K φ s ^ 3) * 6⁻¹ := by
    intro φ s
    rw [lintegral_chordPair hK hKc φ s (W := fun _ => 1) measurable_const]
    simp only [mul_one]
    rw [lintegral_Ioi_mul_sub (chord_nonneg K φ s), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, div_eq_mul_inv]
  have e : (1 : ℝ≥0∞) = (∫⁻ φ in Ioo (-π) π, ∫⁻ s, ENNReal.ofReal (chord K φ s ^ 3)) * 6⁻¹ := by
    rw [hBP, ← lintegral_mul_const' _ _ (by simp)]
    refine lintegral_congr fun φ => ?_
    rw [← lintegral_mul_const' _ _ (by simp)]
    exact lintegral_congr fun s => hin φ s
  rw [← div_eq_mul_inv] at e
  exact (ENNReal.div_eq_one_iff (by norm_num) (by norm_num)).mp e.symm

/-- `4 binom(n,2) = binom(n,3) ∫_{(-π,π)} ∫_s ∫_{h>0} 2 c_φ(s) G̃_n(c_φ(s), h)`. -/
theorem four_choose_two_chord (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1)
    {n : ℕ} (hn : 3 ≤ n) :
    4 * (n.choose 2 : ℝ≥0∞) = n.choose 3 * ∫⁻ φ in Ioo (-π) π, ∫⁻ s, ∫⁻ h in Ioi 0,
      ENNReal.ofReal (2 * chord K φ s) * Gt n (chord K φ s) h := by
  have hn2 : (0 : ℝ) < n - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hin : ∀ φ s, ∫⁻ h in Ioi 0, ENNReal.ofReal (2 * chord K φ s) * Gt n (chord K φ s) h =
      ENNReal.ofReal (chord K φ s ^ 3) * ENNReal.ofReal (2 / (n - 2)) := by
    intro φ s
    have hc := chord_nonneg K φ s
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Gt hn hc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hX : ∫⁻ φ in Ioo (-π) π, ∫⁻ s, ∫⁻ h in Ioi 0,
      ENNReal.ofReal (2 * chord K φ s) * Gt n (chord K φ s) h =
      6 * ENNReal.ofReal (2 / (n - 2)) := by
    simp_rw [hin]
    rw [← crofton_chord hK hKc hK1, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun φ => (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top)
  have hN : ENNReal.ofReal ((n : ℝ) - 2) = ((n - 3 : ℕ) : ℝ≥0∞) + 1 := by
    rw [show (n : ℝ) - 2 = ((n - 3 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub (by omega)]; push_cast; ring,
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  have h12 : (6 : ℝ≥0∞) * (2 / (((n - 3 : ℕ) : ℝ≥0∞) + 1)) =
      3 * (4 / (((n - 3 : ℕ) : ℝ≥0∞) + 1)) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    norm_num
  rw [hX, ENNReal.ofReal_div_of_pos hn2, ENNReal.ofReal_ofNat, hN, h12,
    ← three_choose_mul_div hn, mul_comm 3 (n.choose 3 : ℝ≥0∞), mul_assoc]

/-! ### The chord formula for `EH_3` -/

/-- `triDet p₁ p₂ x = r (⟨x, ν_φ⟩ - s)` for `p₁ = rot φ (t,s)`, `p₂ = rot φ (t+r,s)`. -/
lemma triDet_rot (φ t s r : ℝ) (x : ℝ × ℝ) :
    triDet (rot φ (t, s)) (rot φ (t + r, s)) x = r * (nCoord φ x - s) := by
  simp only [triDet, rot_apply, nCoord]
  linear_combination (-r * s) * sin_sq_add_cos_sq φ

/-- `EH_3 = binom(n,3) ∫_{(-π,π)} ∫_s ∫_h c_φ(s+h) G̃_n(c_φ(s), |h|)`. -/
theorem EH_three_chord (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) (n : ℕ) :
    EH K n 3 = n.choose 3 * ∫⁻ φ in Ioo (-π) π, ∫⁻ s, ∫⁻ h,
      ENNReal.ofReal (chord K φ (s + h)) * Gt n (chord K φ s) |h| := by
  have hKm := hKc.isClosed.measurableSet
  set N := n - 3 with hNdef
  set f : (Fin 3 → ℝ × ℝ) → ℝ≥0∞ :=
    (ciSet (Fin 3)).indicator fun q => (1 - hullArea q) ^ N with hfdef
  have hf : Measurable f := ((measurable_const.sub (measurable_hullArea _)).pow_const N).indicator
    (measurableSet_ciSet _)
  set F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ≥0∞ := fun a b => ∫⁻ x in K, f (tri3 a b x) with hFdef
  have hF : Measurable (Function.uncurry F) :=
    (hf.comp (continuous_tri3.measurable.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd)))).lintegral_prod_right'
  set W : ℝ → ℝ → ℝ → ℝ≥0∞ :=
    fun φ s r => ∫⁻ h, ENNReal.ofReal (chord K φ (s + h)) * wcut N (r * |h| / 2) with hWdef
  have hWm : ∀ φ s, Measurable fun x : ℝ × ℝ =>
      ENNReal.ofReal (chord K φ (s + x.2)) * wcut N (x.1 * |x.2| / 2) := fun φ s =>
    (ENNReal.measurable_ofReal.comp ((measurable_chord_right hKm φ).comp
      (measurable_const.add measurable_snd))).mul ((measurable_wcut N).comp (by fun_prop))
  -- the inner `p₃`-integral for a pair in `K`
  have hFW : ∀ φ s t r, 0 < r → rot φ (t, s) ∈ K → rot φ (t + r, s) ∈ K →
      F (rot φ (t, s)) (rot φ (t + r, s)) = W φ s r := by
    intro φ s t r hr h₁ h₂
    have hae : ∀ᵐ x ∂volume.restrict K, f (tri3 (rot φ (t, s)) (rot φ (t + r, s)) x) =
        wcut N (r * |nCoord φ x - s| / 2) := by
      filter_upwards [ae_restrict_mem hKm, ae_restrict_of_ae (ae_nCoord_ne φ s),
        ae_restrict_of_ae (ae_nCoord_ne φ (s + 2 / r)),
        ae_restrict_of_ae (ae_nCoord_ne φ (s - 2 / r))] with x hx h0 hp hm
      have hdet : triDet (tri3 (rot φ (t, s)) (rot φ (t + r, s)) x 0)
          (tri3 (rot φ (t, s)) (rot φ (t + r, s)) x 1)
          (tri3 (rot φ (t, s)) (rot φ (t + r, s)) x 2) = r * (nCoord φ x - s) := by
        rw [tri3_zero, tri3_one, tri3_two, triDet_rot]
      have hci : tri3 (rot φ (t, s)) (rot φ (t + r, s)) x ∈ ciSet (Fin 3) :=
        convexIndependent_of_triDet_ne_zero
          (by rw [hdet]; exact mul_ne_zero hr.ne' (sub_ne_zero.mpr h0))
      have harea : hullArea (tri3 (rot φ (t, s)) (rot φ (t + r, s)) x) =
          ENNReal.ofReal (r * |nCoord φ x - s| / 2) := by
        rw [hullArea_fin3, hdet, abs_mul, abs_of_pos hr]
      have hle : r * |nCoord φ x - s| / 2 ≤ 1 := by
        have h := (hullArea_le hK (q := tri3 (rot φ (t, s)) (rot φ (t + r, s)) x)
          fun i => by fin_cases i; exacts [h₁, h₂, hx]).trans hK1.le
        rwa [harea, ENNReal.ofReal_le_one] at h
      have hne : r * |nCoord φ x - s| / 2 ≠ 1 := by
        intro heq
        have habs : |nCoord φ x - s| = 2 / r := by
          field_simp
          linarith
        rcases (abs_eq (by positivity)).mp habs with h | h
        · exact hp (by linarith)
        · exact hm (by linarith)
      rw [hfdef, indicator_of_mem hci, harea, wcut, if_pos (lt_of_le_of_ne hle hne),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
        ENNReal.ofReal_pow (by linarith)]
    calc F (rot φ (t, s)) (rot φ (t + r, s))
        = ∫⁻ x in K, wcut N (r * |nCoord φ x - s| / 2) := lintegral_congr_ae hae
      _ = ∫⁻ y, ENNReal.ofReal (chord K φ y) * wcut N (r * |y - s| / 2) :=
          setLIntegral_nCoord hKc φ (F := fun y => wcut N (r * |y - s| / 2))
            ((measurable_wcut N).comp (by fun_prop))
      _ = W φ s r := by
          rw [← lintegral_add_left_eq_self _ s]
          simp only [hWdef, add_sub_cancel_left]
  have hE : emptyProb K 3 N = ∫⁻ p, F p.1 p.2 ∂pairLaw K := lintegral_ptLaw_three K f hf
  rw [EH_eq_choose_mul hK hKm hK1 n 3, hE, lintegral_pairLaw_polar hKm hF]
  congr 1
  refine lintegral_congr fun φ => lintegral_congr fun s => ?_
  have hW : Measurable (W φ s) := (hWm φ s).lintegral_prod_right'
  calc ∫⁻ t, ∫⁻ r in Ioi 0, ENNReal.ofReal r * K.indicator 1 (rot φ (t, s)) *
        K.indicator 1 (rot φ (t + r, s)) * F (rot φ (t, s)) (rot φ (t + r, s))
      = ∫⁻ t, ∫⁻ r in Ioi 0, ENNReal.ofReal r * K.indicator 1 (rot φ (t, s)) *
        K.indicator 1 (rot φ (t + r, s)) * W φ s r := by
        refine lintegral_congr fun t => setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        by_cases h₁ : rot φ (t, s) ∈ K
        · by_cases h₂ : rot φ (t + r, s) ∈ K
          · rw [hFW φ s t r hr h₁ h₂]
          · rw [indicator_of_notMem h₂, mul_zero, zero_mul, zero_mul]
        · rw [indicator_of_notMem h₁, mul_zero, zero_mul, zero_mul, zero_mul]
    _ = ∫⁻ r in Ioi 0, ENNReal.ofReal (r * (chord K φ s - r)) * W φ s r :=
        lintegral_chordPair hK hKc φ s hW
    _ = ∫⁻ r in Ioi 0, ∫⁻ h, ENNReal.ofReal (r * (chord K φ s - r)) *
          (ENNReal.ofReal (chord K φ (s + h)) * wcut N (r * |h| / 2)) :=
        lintegral_congr fun r => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ h, ∫⁻ r in Ioi 0, ENNReal.ofReal (r * (chord K φ s - r)) *
          (ENNReal.ofReal (chord K φ (s + h)) * wcut N (r * |h| / 2)) :=
        lintegral_lintegral_swap (f := fun r h => ENNReal.ofReal (r * (chord K φ s - r)) *
          (ENNReal.ofReal (chord K φ (s + h)) * wcut N (r * |h| / 2)))
          (((ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hWm φ s))).aemeasurable
    _ = ∫⁻ h, ENNReal.ofReal (chord K φ (s + h)) * Gt n (chord K φ s) |h| := by
        refine lintegral_congr fun h => ?_
        rw [Gt_eq_Ioi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun r => ?_
        ring

end KHoles
