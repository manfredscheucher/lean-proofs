/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ErrDefs
import KHoles.ExactRep
import KHoles.PiLinear
import KHoles.Inradius

/-!
# The boundary term: the pointwise strip bound

First step of the bound on the boundary term `D_B` (`BoundaryBound.lean`), in which the strip is
covered by inscribed disks along the segment. For `p₁ ≠ p₂`, `L = sqDist 1 p₁ p₂ = ℓ²` and
`q_x = p₁ + x (p₂ - p₁)`, `d_x = inrad K q_x`:

`secInt M L ((S ∩ L) \ K) ≤ 4 / (M + 1) ∫_0^1 exp (-(M + 1) ℓ d_x / 2) dx`.

A point `w = (x, y)` of `(S ∩ L) \ K` has `0 < x < 1`, `L |y| ≤ 2` and `pairMap w ∉ K`; since
`pairMap w` has Euclidean distance `ℓ |y|` from `q_x`, `d_x ≤ ℓ |y|`. For fixed `x` the
`y`-integral of the weight over `d_x / ℓ ≤ |y| ≤ 2 / L` is `4 (1 - ℓ d_x / 2)^(M+1) / (L (M + 1))`
(`lintegral_strip_tail_le`), and `(1 - z)^(M+1) ≤ exp (-(M + 1) z)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KHoles

/-- A point outside `K` bounds the distance from `q` to the complement. -/
lemma inrad_le_of_notMem {K : Set (ℝ × ℝ)} (q : ℝ × ℝ) {p : ℝ × ℝ} (hp : p ∉ K) :
    inrad K q ≤ ENNReal.ofReal (eucDist q p) :=
  iInf₂_le (f := fun x (_ : x ∈ Kᶜ) => ENNReal.ofReal (eucDist q x)) p hp

/-- The squared distance from `q_x` to `pairMap p₁ p₂ 1 (x, y)` is `L y²`. -/
lemma sqDist_base_pairMap (p₁ p₂ w : ℝ × ℝ) :
    sqDist 1 (p₁ + w.1 • (p₂ - p₁)) (pairMap p₁ p₂ 1 w) = sqDist 1 p₁ p₂ * w.2 ^ 2 := by
  simp only [sqDist, pairMap, perp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

lemma eucDist_base_pairMap (p₁ p₂ w : ℝ × ℝ) :
    eucDist (p₁ + w.1 • (p₂ - p₁)) (pairMap p₁ p₂ 1 w) = eucDist p₁ p₂ * |w.2| := by
  rw [eucDist, sqDist_base_pairMap, Real.sqrt_mul (sqDist_nonneg zero_le_one _ _),
    Real.sqrt_sq_eq_abs, eucDist]

/-- The `y`-integral of the weight over `d ≤ ℓ |y|`, `L |y| ≤ 2` (with `ℓ² = L`). -/
lemma lintegral_strip_tail_le {L ℓ d : ℝ} (hL : 0 < L) (hℓ0 : 0 < ℓ) (hℓ : ℓ ^ 2 = L)
    (hd : 0 ≤ d) (M : ℕ) :
    ∫⁻ y : ℝ, {y : ℝ | d ≤ ℓ * |y| ∧ L * |y| ≤ 2}.indicator
        (fun y => (1 - ENNReal.ofReal (L * |y| / 2)) ^ M) y ≤
      ENNReal.ofReal (4 / (L * ((M : ℝ) + 1)) * Real.exp (-(((M : ℝ) + 1) * ℓ * d / 2))) := by
  set c := d / ℓ with hc
  set b := 2 / L with hb
  set f : ℝ → ℝ := fun t => (1 - L * t / 2) ^ M with hf
  set g : ℝ → ℝ := fun y => (Icc c b).indicator f |y| with hg
  have hpt : ∀ y, {y : ℝ | d ≤ ℓ * |y| ∧ L * |y| ≤ 2}.indicator
      (fun y => (1 - ENNReal.ofReal (L * |y| / 2)) ^ M) y = ENNReal.ofReal (g y) := by
    intro y
    have hiff : (d ≤ ℓ * |y| ∧ L * |y| ≤ 2) ↔ |y| ∈ Icc c b := by
      rw [mem_Icc, hc, hb, div_le_iff₀ hℓ0, le_div_iff₀ hL, mul_comm |y| ℓ, mul_comm |y| L]
    by_cases hy : d ≤ ℓ * |y| ∧ L * |y| ≤ 2
    · rw [indicator_of_mem (show y ∈ {y : ℝ | d ≤ ℓ * |y| ∧ L * |y| ≤ 2} from hy),
        show g y = (1 - L * |y| / 2) ^ M from indicator_of_mem (hiff.mp hy) f,
        ENNReal.ofReal_pow (by linarith [hy.2]), ← ENNReal.ofReal_one,
        ENNReal.ofReal_sub _ (by positivity)]
    · rw [indicator_of_notMem (show y ∉ {y : ℝ | d ≤ ℓ * |y| ∧ L * |y| ≤ 2} from hy),
        show g y = 0 from indicator_of_notMem (fun h => hy (hiff.mpr h)) f, ENNReal.ofReal_zero]
  have hfnn : ∀ t ∈ Icc c b, 0 ≤ f t := by
    intro t ht
    have h2 := ht.2
    rw [hb, le_div_iff₀ hL] at h2
    exact pow_nonneg (by linarith) M
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y => indicator_nonneg hfnn _
  have hfcont : Continuous f := by rw [hf]; fun_prop
  have hg_int : Integrable g := by
    have he : g = ((fun y : ℝ => |y|) ⁻¹' Icc c b).indicator (fun y => f |y|) :=
      funext fun _ => (indicator_comp_right (fun y : ℝ => |y|)).symm
    rw [he, integrable_indicator_iff (measurableSet_Icc.preimage continuous_abs.measurable)]
    refine (hfcont.comp continuous_abs).continuousOn.integrableOn_compact ?_
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_abs) ?_
    exact (Metric.isBounded_Icc (-b) b).subset fun y hy => abs_le.mp hy.2
  have hint : ∫ y, g y ≤
      4 / (L * ((M : ℝ) + 1)) * Real.exp (-(((M : ℝ) + 1) * ℓ * d / 2)) := by
    have h1 : ∫ y, g y = 2 * ∫ t in Ioi 0, (Icc c b).indicator f t :=
      integral_comp_abs (f := (Icc c b).indicator f)
    rw [h1, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
    have h2 : ∫ t in Icc c b ∩ Ioi 0, f t ≤ ∫ t in Icc c b, f t := by
      refine setIntegral_mono_set hfcont.integrableOn_Icc ?_ inter_subset_left.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hfnn t ht
    have hRHS : 0 ≤ 4 / (L * ((M : ℝ) + 1)) * Real.exp (-(((M : ℝ) + 1) * ℓ * d / 2)) := by
      positivity
    by_cases hcb : c ≤ b
    · set z := L / 2 * c with hz
      have hz' : z = ℓ * d / 2 := by
        rw [hz, hc, ← hℓ]; field_simp
      have hz0 : 0 ≤ z := by rw [hz']; positivity
      have hz1 : z ≤ 1 := by
        have : L / 2 * c ≤ L / 2 * b := mul_le_mul_of_nonneg_left hcb (by positivity)
        rw [hb, show L / 2 * (2 / L) = 1 by field_simp] at this
        exact this
      have h3 : ∫ t in Icc c b, f t = 2 / L * ((1 - z) ^ (M + 1) / ((M : ℝ) + 1)) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcb]
        have hc0 : L / 2 ≠ 0 := by positivity
        have := intervalIntegral.integral_comp_sub_mul (fun x : ℝ => x ^ M) hc0 (a := c) (b := b) 1
        have he : f = fun t => (1 - L / 2 * t) ^ M := by funext t; rw [hf]; ring_nf
        rw [he, this, integral_pow, show 1 - L / 2 * b = 0 by rw [hb]; field_simp; ring,
          zero_pow (Nat.succ_ne_zero M), sub_zero, smul_eq_mul, inv_div]
      have hexp : (1 - z) ^ (M + 1) ≤ Real.exp (-(((M : ℝ) + 1) * ℓ * d / 2)) := by
        have h4 := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg z) (M + 1)
        rw [← Real.exp_nat_mul] at h4
        refine h4.trans (le_of_eq ?_)
        congr 1
        rw [hz']; push_cast; ring
      calc 2 * ∫ t in Icc c b ∩ Ioi 0, f t ≤ 2 * ∫ t in Icc c b, f t := by linarith
        _ = 4 / (L * ((M : ℝ) + 1)) * (1 - z) ^ (M + 1) := by
          rw [h3]; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
    · rw [Icc_eq_empty hcb, empty_inter, Measure.restrict_empty, integral_zero_measure, mul_zero]
      exact hRHS
  rw [lintegral_congr hpt, ← ofReal_integral_eq_lintegral_ofReal hg_int
    (Eventually.of_forall fun y => hg_nonneg y)]
  exact ENNReal.ofReal_le_ofReal hint

theorem secInt_diff_pairPre_le (K : Set (ℝ × ℝ)) {p₁ p₂ : ℝ × ℝ} (h : p₁ ≠ p₂) (M : ℕ) :
    secInt M (sqDist 1 p₁ p₂) ((strip (sqDist 1 p₁ p₂) ∩ lens) \ pairPre K p₁ p₂) ≤
      4 / ((M : ℝ≥0∞) + 1) * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.exp
        (-(((M : ℝ) + 1) * eucDist p₁ p₂ * (inrad K (p₁ + t • (p₂ - p₁))).toReal / 2))) := by
  set L := sqDist 1 p₁ p₂ with hLdef
  set ℓ := eucDist p₁ p₂ with hℓdef
  have hL : 0 < L := sqDist_one_pos h
  have hℓ0 : 0 < ℓ := Real.sqrt_pos.mpr hL
  have hℓ : ℓ ^ 2 = L := Real.sq_sqrt hL.le
  set F : ℝ → ℝ := fun x => (inrad K (p₁ + x • (p₂ - p₁))).toReal with hF
  set E : ℝ → ℝ := fun x => Real.exp (-(((M : ℝ) + 1) * ℓ * F x / 2)) with hE
  set B : Set (ℝ × ℝ) := {w | w.1 ∈ Ioo 0 1 ∧ F w.1 ≤ ℓ * |w.2| ∧ L * |w.2| ≤ 2} with hB
  have hFm : Measurable F :=
    ENNReal.measurable_toReal.comp ((measurable_inrad K).comp
      (by fun_prop : Continuous fun x : ℝ => p₁ + x • (p₂ - p₁)).measurable)
  have hBm : MeasurableSet B := by
    have ha : Measurable fun w : ℝ × ℝ => |w.2| := continuous_abs.measurable.comp measurable_snd
    exact (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_le (hFm.comp measurable_fst) (measurable_const.mul ha)).inter
        (measurableSet_le (measurable_const.mul ha) measurable_const))
  have hAB : (strip L ∩ lens) \ pairPre K p₁ p₂ ⊆ B := by
    rintro w ⟨⟨hs, hl⟩, hp⟩
    refine ⟨lens_subset hl, ?_, hs.2.2⟩
    have h1 := inrad_le_of_notMem (K := K) (p₁ + w.1 • (p₂ - p₁))
      (show pairMap p₁ p₂ 1 w ∉ K from hp)
    rw [eucDist_base_pairMap] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (by positivity)] at h2
  have hx : ∀ x : ℝ, ∫⁻ y, B.indicator (wgt M L) (x, y) ≤
      (Ioo (0 : ℝ) 1).indicator
        (fun x => ENNReal.ofReal (4 / (L * ((M : ℝ) + 1)) * E x)) x := by
    intro x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      have he : (fun y => B.indicator (wgt M L) (x, y)) = fun y =>
          {y : ℝ | F x ≤ ℓ * |y| ∧ L * |y| ≤ 2}.indicator
            (fun y => (1 - ENNReal.ofReal (L * |y| / 2)) ^ M) y := by
        funext y
        simp only [indicator, hB, mem_ofPred_eq, hx, true_and, wgt]
      rw [he]
      exact lintegral_strip_tail_le hL hℓ0 hℓ ENNReal.toReal_nonneg M
    · rw [indicator_of_notMem hx]
      have he : (fun y => B.indicator (wgt M L) (x, y)) = fun _ => 0 := by
        funext y
        exact indicator_of_notMem (fun hw => hx hw.1) _
      rw [he, lintegral_zero]
  have hc : ENNReal.ofReal (4 / (L * ((M : ℝ) + 1))) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hconst : ENNReal.ofReal L * ENNReal.ofReal (4 / (L * ((M : ℝ) + 1))) =
      4 / ((M : ℝ≥0∞) + 1) := by
    rw [← ENNReal.ofReal_mul hL.le, show L * (4 / (L * ((M : ℝ) + 1))) = 4 / ((M : ℝ) + 1) by
      field_simp, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_add (by positivity) zero_le_one]
    simp
  calc secInt M L ((strip L ∩ lens) \ pairPre K p₁ p₂)
      ≤ ENNReal.ofReal L * ∫⁻ w in B, wgt M L w := by
        rw [secInt]; gcongr
    _ = ENNReal.ofReal L * ∫⁻ w, B.indicator (wgt M L) w := by
        rw [lintegral_indicator hBm]
    _ ≤ ENNReal.ofReal L * ∫⁻ x, ∫⁻ y, B.indicator (wgt M L) (x, y) := by
        rw [Measure.volume_eq_prod]; gcongr; exact lintegral_prod_le _
    _ ≤ ENNReal.ofReal L * ∫⁻ x, (Ioo (0 : ℝ) 1).indicator
          (fun x => ENNReal.ofReal (4 / (L * ((M : ℝ) + 1)) * E x)) x := by
        gcongr with x; exact hx x
    _ = 4 / ((M : ℝ≥0∞) + 1) * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (E t) := by
        rw [lintegral_indicator measurableSet_Ioo]
        simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 / (L * ((M : ℝ) + 1)))]
        rw [lintegral_const_mul' _ _ hc, ← mul_assoc, hconst]

end KHoles
