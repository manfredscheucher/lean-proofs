/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ErrDefs
import KHoles.PiLinear
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Calculus lemmas for the boundary bound

Calculus part of the bound on the boundary term `D_B` (`BoundaryBound.lean`).

* `lintegral_exp_neg_mul_abs`: `∫ e^{-a|x|} dx = 2 / a`;
* `lintegral_exp_neg_eucDist_le`: `∫_{ℝ²} e^{-a|v|} dv ≤ 8 / a²` (via `|v| ≥ (|v₁| + |v₂|)/√2`);
* `lintegral_slab_exp_le`: the integral of `e^{-a|v|}` over the slab `α ≤ ⟨u, v⟩ ≤ β`
  (`u` a unit vector) is at most `(β - α) · 2 / a` (rotation `v = w₁ u + w₂ u^⊥`);
* `lintegral_inv_sqrt_mul_one_sub`: `∫_0^1 dt / √(t(1-t)) = π` (antiderivative `arcsin (2t-1)`);
* `lintegral_min_div_sq_le`: `∫_0^∞ min(A/r², c) dr ≤ 2 √(A c)` (split at `√(A/c)`);
* `lintegral_comp_shear`: the shear `(p₁, p₂) ↦ (p₁ + t (p₂ - p₁), p₂ - p₁)` preserves
  Lebesgue measure on `(ℝ × ℝ) × (ℝ × ℝ)`.

Helpers: `integrable_exp_neg_mul_abs`, `eucDist_zero_left`, `abs_add_abs_le_sqrt_two_mul`,
`lintegral_comp_linearMap_det_one`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KHoles

/-! ### One-dimensional exponential integral -/

lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-(a * |x|))) := by
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-(a * |x|))) (Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 ha).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp [abs_of_pos (mem_Ioi.mp hx), neg_mul]
  have hIic : IntegrableOn (fun x : ℝ => Real.exp (-(a * |x|))) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hIoi
  have h := hIic.union hIoi
  rwa [Iic_union_Ioi, integrableOn_univ] at h

theorem lintegral_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * |x|))) = ENNReal.ofReal (2 / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_abs ha)
    (ae_of_all _ fun x => (Real.exp_pos _).le)]
  congr 1
  rw [integral_comp_abs (f := fun y => Real.exp (-(a * y)))]
  have h := integral_exp_mul_Ioi (a := -a) (by linarith) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at h
  rw [h]
  field_simp

/-! ### Euclidean distance -/

lemma measurable_ofReal_exp_neg_mul_abs (b : ℝ) :
    Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-(b * |x|))) :=
  ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (by fun_prop)).measurable

lemma eucDist_zero_left (v : ℝ × ℝ) : eucDist 0 v = Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := by
  simp only [eucDist, sqDist, Prod.fst_zero, Prod.snd_zero]
  congr 1
  ring

lemma abs_add_abs_le_sqrt_two_mul (x y : ℝ) :
    |x| + |y| ≤ Real.sqrt 2 * Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_mul (by norm_num)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x| - |y|)]

theorem lintegral_exp_neg_eucDist_le {a : ℝ} (ha : 0 < a) :
    ∫⁻ v : ℝ × ℝ, ENNReal.ofReal (Real.exp (-(a * eucDist 0 v))) ≤
      ENNReal.ofReal (8 / a ^ 2) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hss : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set b := a / Real.sqrt 2 with hb
  have hb0 : 0 < b := div_pos ha hs
  have hpt : ∀ v : ℝ × ℝ, ENNReal.ofReal (Real.exp (-(a * eucDist 0 v))) ≤
      ENNReal.ofReal (Real.exp (-(b * |v.1|))) * ENNReal.ofReal (Real.exp (-(b * |v.2|))) := by
    intro v
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [eucDist_zero_left]
    have h1 := mul_le_mul_of_nonneg_left (abs_add_abs_le_sqrt_two_mul v.1 v.2) ha.le
    have h2 : b * (|v.1| + |v.2|) ≤ a * Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := by
      rw [hb, div_mul_eq_mul_div, div_le_iff₀ hs]
      linarith
    linarith
  calc ∫⁻ v : ℝ × ℝ, ENNReal.ofReal (Real.exp (-(a * eucDist 0 v)))
      ≤ ∫⁻ v : ℝ × ℝ, ENNReal.ofReal (Real.exp (-(b * |v.1|))) *
          ENNReal.ofReal (Real.exp (-(b * |v.2|))) := lintegral_mono hpt
    _ = (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(b * |x|)))) *
          ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(b * |y|))) := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul (measurable_ofReal_exp_neg_mul_abs b).aemeasurable
          (measurable_ofReal_exp_neg_mul_abs b).aemeasurable
    _ = ENNReal.ofReal (8 / a ^ 2) := by
        rw [lintegral_exp_neg_mul_abs hb0, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hb]
        field_simp
        rw [hss]
        ring

/-! ### Slabs -/

/-- A linear map of `ℝ × ℝ` with determinant `1` preserves Lebesgue integrals. -/
lemma lintegral_comp_linearMap_det_one (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    (hL : LinearMap.det L = 1) (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ w, g (L w) = ∫⁻ v, g v := by
  have hL0 : LinearMap.det L ≠ 0 := by rw [hL]; exact one_ne_zero
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := L.equivOfDetNeZero hL0
  let E : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hE : ∀ w, E w = L w := fun w => rfl
  calc ∫⁻ w, g (L w) = ∫⁻ w, g (E w) := by simp only [hE]
    _ = ∫⁻ v, g v ∂(Measure.map E volume) := (lintegral_map_equiv g E).symm
    _ = ∫⁻ v, g v := by
      have : (Measure.map E volume) = Measure.map L (volume : Measure (ℝ × ℝ)) := rfl
      rw [this, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL0, hL, inv_one, abs_one,
        ENNReal.ofReal_one, one_smul]

theorem lintegral_slab_exp_le {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (α β : ℝ) :
    ∫⁻ v : ℝ × ℝ, {v : ℝ × ℝ | α ≤ u.1 * v.1 + u.2 * v.2 ∧ u.1 * v.1 + u.2 * v.2 ≤ β}.indicator
      (fun v => ENNReal.ofReal (Real.exp (-(a * eucDist 0 v)))) v ≤
      ENNReal.ofReal ((β - α) * (2 / a)) := by
  set L := pairLin 0 u 1 with hLdef
  have hdet : LinearMap.det L = 1 := by
    rw [det_pairLin]
    simp only [sqDist, Prod.fst_zero, Prod.snd_zero]
    linear_combination hu
  have hL1 : ∀ w, (L w).1 = w.1 * u.1 - w.2 * u.2 := by
    intro w; simp [hLdef, pairLin_apply, perp]; ring
  have hL2 : ∀ w, (L w).2 = w.1 * u.2 + w.2 * u.1 := by
    intro w; simp [hLdef, pairLin_apply, perp]
  rw [← lintegral_comp_linearMap_det_one L hdet]
  set S := {v : ℝ × ℝ | α ≤ u.1 * v.1 + u.2 * v.2 ∧ u.1 * v.1 + u.2 * v.2 ≤ β} with hS
  have hpt : ∀ w : ℝ × ℝ,
      S.indicator (fun v => ENNReal.ofReal (Real.exp (-(a * eucDist 0 v)))) (L w) ≤
        (Icc α β).indicator 1 w.1 * ENNReal.ofReal (Real.exp (-(a * |w.2|))) := by
    intro w
    have hdot : u.1 * (L w).1 + u.2 * (L w).2 = w.1 := by
      rw [hL1, hL2]; linear_combination w.1 * hu
    by_cases hw : L w ∈ S
    · rw [indicator_of_mem hw]
      have hw' : w.1 ∈ Icc α β := by
        simp only [hS, mem_ofPred_eq, hdot] at hw
        exact hw
      rw [indicator_of_mem hw', Pi.one_apply, one_mul]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hn : (L w).1 ^ 2 + (L w).2 ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
        rw [hL1, hL2]; linear_combination (w.1 ^ 2 + w.2 ^ 2) * hu
      have hle : |w.2| ≤ eucDist 0 (L w) := by
        rw [eucDist_zero_left, hn]
        apply Real.abs_le_sqrt
        nlinarith [sq_nonneg w.1]
      nlinarith [mul_le_mul_of_nonneg_left hle ha.le]
    · rw [indicator_of_notMem hw]
      exact bot_le
  calc ∫⁻ w : ℝ × ℝ,
        S.indicator (fun v => ENNReal.ofReal (Real.exp (-(a * eucDist 0 v)))) (L w)
      ≤ ∫⁻ w : ℝ × ℝ, (Icc α β).indicator 1 w.1 * ENNReal.ofReal (Real.exp (-(a * |w.2|))) :=
        lintegral_mono hpt
    _ = (∫⁻ x : ℝ, (Icc α β).indicator 1 x) *
          ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(a * |y|))) := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul (measurable_one.indicator measurableSet_Icc).aemeasurable
          (measurable_ofReal_exp_neg_mul_abs a).aemeasurable
    _ = ENNReal.ofReal ((β - α) * (2 / a)) := by
        rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc,
          lintegral_exp_neg_mul_abs ha, ← ENNReal.ofReal_mul' (by positivity)]

/-! ### The arcsine integral -/

theorem lintegral_inv_sqrt_mul_one_sub :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / Real.sqrt (t * (1 - t))) =
      ENNReal.ofReal Real.pi := by
  have hcont : ContinuousOn (fun t : ℝ => Real.arcsin (2 * t - 1)) (Icc 0 1) :=
    (Real.continuous_arcsin.comp (by fun_prop)).continuousOn
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.arcsin (2 * t - 1)) (1 / Real.sqrt (x * (1 - x))) x := by
    intro x hx
    obtain ⟨h0, h1⟩ := hx
    have hd := (Real.hasDerivAt_arcsin (x := 2 * x - 1) (by intro h; linarith)
      (by intro h; linarith)).comp x (((hasDerivAt_id x).const_mul 2).sub_const 1)
    refine HasDerivAt.congr_deriv (f := fun t : ℝ => Real.arcsin (2 * t - 1)) hd ?_
    have hpos : 0 < Real.sqrt (x * (1 - x)) := Real.sqrt_pos.mpr (mul_pos h0 (by linarith))
    have hsq : Real.sqrt (1 - (2 * x - 1) ^ 2) = 2 * Real.sqrt (x * (1 - x)) := by
      rw [show 1 - (2 * x - 1) ^ 2 = 2 ^ 2 * (x * (1 - x)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsq]
    field_simp
  have hint : IntegrableOn (fun t : ℝ => 1 / Real.sqrt (t * (1 - t))) (Ioc 0 1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv (fun x _ => by positivity)
  have hval : ∫ t in Ioc (0 : ℝ) 1, 1 / Real.sqrt (t * (1 - t)) = Real.pi := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint)]
    norm_num [Real.arcsin_one, Real.arcsin_neg_one]
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x => by positivity), hval]

/-! ### `min (A / r²) c` -/

theorem lintegral_min_div_sq_le {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    ∫⁻ r in Ioi (0 : ℝ), min (ENNReal.ofReal A / ENNReal.ofReal r ^ 2) (ENNReal.ofReal c) ≤
      ENNReal.ofReal (2 * Real.sqrt (A * c)) := by
  set s := Real.sqrt (A / c) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (div_pos hA hc)
  have hss : s ^ 2 = A / c := Real.sq_sqrt (div_pos hA hc).le
  rw [← Ioc_union_Ioi_eq_Ioi hs0.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have h1 : ∫⁻ r in Ioc 0 s, min (ENNReal.ofReal A / ENNReal.ofReal r ^ 2) (ENNReal.ofReal c) ≤
      ENNReal.ofReal (c * s) := by
    calc ∫⁻ r in Ioc 0 s, min (ENNReal.ofReal A / ENNReal.ofReal r ^ 2) (ENNReal.ofReal c)
        ≤ ∫⁻ _ in Ioc 0 s, ENNReal.ofReal c := lintegral_mono fun r => min_le_right _ _
      _ = ENNReal.ofReal (c * s) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hc.le]
  have h2 : ∫⁻ r in Ioi s, min (ENNReal.ofReal A / ENNReal.ofReal r ^ 2) (ENNReal.ofReal c) ≤
      ENNReal.ofReal (A / s) := by
    calc ∫⁻ r in Ioi s, min (ENNReal.ofReal A / ENNReal.ofReal r ^ 2) (ENNReal.ofReal c)
        ≤ ∫⁻ r in Ioi s, ENNReal.ofReal (A * r ^ (-2 : ℝ)) := by
          apply setLIntegral_mono' measurableSet_Ioi
          intro r hr
          have hr0 : 0 < r := hs0.trans hr
          refine (min_le_left _ _).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_div_of_pos (by positivity),
            Real.rpow_neg hr0.le, Real.rpow_two, div_eq_mul_inv]
      _ = ENNReal.ofReal (∫ r in Ioi s, A * r ^ (-2 : ℝ)) :=
          (ofReal_integral_eq_lintegral_ofReal
            ((integrableOn_Ioi_rpow_of_lt (by norm_num) hs0).const_mul A)
            ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr =>
              mul_nonneg hA.le (Real.rpow_nonneg (hs0.trans hr).le _)))).symm
      _ = ENNReal.ofReal (A / s) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hs0]
          congr 1
          norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  have hcs : c * s = Real.sqrt (A * c) := by
    rw [show A * c = (c * s) ^ 2 by rw [mul_pow, hss]; field_simp, Real.sqrt_sq (by positivity)]
  have hAs : A / s = c * s := by
    rw [div_eq_iff hs0.ne', mul_assoc, ← sq, hss]
    field_simp
  calc _ ≤ ENNReal.ofReal (c * s) + ENNReal.ofReal (A / s) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.sqrt (A * c)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), hAs, hcs]
      ring_nf

/-! ### Shear -/

theorem lintegral_comp_shear (t : ℝ) {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p : (ℝ × ℝ) × (ℝ × ℝ), f (p.1 + t • (p.2 - p.1), p.2 - p.1) = ∫⁻ z, f z := by
  have hm : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => f (p.1 + t • (p.2 - p.1), p.2 - p.1) := by
    fun_prop
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable, lintegral_prod _ hf.aemeasurable]
  dsimp only
  have step1 : ∀ x : ℝ × ℝ, ∫⁻ y : ℝ × ℝ, f (x + t • (y - x), y - x) =
      ∫⁻ v : ℝ × ℝ, f (x + t • v, v) := fun x =>
    lintegral_sub_right_eq_self (fun v => f (x + t • v, v)) x
  simp_rw [step1]
  have hm2 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => f (p.1 + t • p.2, p.2) := by fun_prop
  rw [lintegral_lintegral_swap (f := fun x v : ℝ × ℝ => f (x + t • v, v)) hm2.aemeasurable]
  have step2 : ∀ v : ℝ × ℝ, ∫⁻ x : ℝ × ℝ, f (x + t • v, v) = ∫⁻ x : ℝ × ℝ, f (x, v) := fun v =>
    lintegral_add_right_eq_self (fun x => f (x, v)) (t • v)
  simp_rw [step2]
  exact (lintegral_lintegral_swap (f := fun x v : ℝ × ℝ => f (x, v))
    hf.aemeasurable).symm

end KHoles
