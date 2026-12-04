/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The boundary curve of a planar convex body and Cauchy's formula

Let `K ⊆ ℂ` be a compact convex set with nonempty interior (a planar convex body). We show that
its boundary is a closed curve `γ : ℝ → ℂ` (continuous, `2π`-periodic, injective on `[0, 2π)`,
with `γ '' [0, 2π] = frontier K`) whose total variation (length) over one period equals the
integral of the support function `h_K(θ) = sup_{z ∈ K} ⟪z, e^{iθ}⟫` over `[0, 2π]`.
Together with `μH[1] (γ '' [a, b]) = eVariationOn γ [a, b]` for injective continuous curves this
yields Cauchy's formula `per K = ∫₀^{2π} h_K`.

## Main definitions

* `Complex.supportFunction K θ`: the support function `sup_{z ∈ K} ⟪z, e^{iθ}⟫` of `K ⊆ ℂ`.
* `Complex.radialCurve K o θ`: the point of `frontier K` in direction `e^{iθ}` seen from `o`,
  defined through the gauge (Minkowski functional) of `K - o`.

## Main results

* `integral_abs_inner_exp`: Cauchy's formula for a segment, `∫₀^{2π} |⟪v, e^{iφ}⟫| dφ = 4 ‖v‖`.
* `Function.Periodic.eVariationOn_Icc_add_eq`: the variation of a periodic function over a period
  does not depend on the starting point.
* `Complex.eVariationOn_radialCurve`: the variation of the radial boundary curve over `[0, 2π]` is
  `∫₀^{2π} h_K`.
* `Convex.exists_boundary_curve`: the boundary of a planar convex body is a closed curve whose
  length is `∫₀^{2π} h_K`.

## Proof sketch

The curve is `γ θ = o + e^{iθ} / g(e^{iθ})` where `g` is the gauge of `K - o` and `o` is an
interior point. For a fixed direction `u = e^{iφ}`, the function `θ ↦ ⟪γ θ - o, u⟫` is
quasiconcave on the half period `[φ - π/2, φ + π/2]` (by convexity of the gauge), vanishes at the
end points and is bounded by `h_K(φ) - ⟪o, u⟫`; on the other half period the same holds with `-u`.
Hence its variation over a period is at most `2 (h_K(φ) + h_K(φ + π))`. Averaging the segment
formula over `φ` turns this into the upper bound for the length of every inscribed polygon. For
the lower bound, a fine uniform partition visits points close to the maximiser and the minimiser
of every linear functional on `K`.
-/

open Complex Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal NNReal

noncomputable section

/-! ### Generic lemmas on the variation of functions -/

section Variation

variable {α : Type*} [LinearOrder α] {E : Type*} [PseudoEMetricSpace E]

/-- Additivity of the variation over adjacent closed intervals. -/
theorem eVariationOn.Icc_add_Icc' (f : α → E) {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) :
    eVariationOn f (Icc a b) + eVariationOn f (Icc b c) = eVariationOn f (Icc a c) := by
  simpa only [univ_inter] using eVariationOn.Icc_add_Icc f hab hbc (mem_univ b)

/-- The variation of `-f` equals the variation of `f`. -/
theorem eVariationOn.neg {F : Type*} [SeminormedAddCommGroup F] (f : α → F) (s : Set α) :
    eVariationOn (-f) s = eVariationOn f s := by
  simp only [eVariationOn, Pi.neg_apply, edist_neg_neg]

/-- The variation of a periodic function is invariant under translation by multiples of the
period. -/
theorem Function.Periodic.eVariationOn_Icc_add_int_mul {f : ℝ → E} {T : ℝ} (hf : Periodic f T)
    (n : ℤ) (a b : ℝ) :
    eVariationOn f (Icc (a + n * T) (b + n * T)) = eVariationOn f (Icc a b) := by
  have hfn : f ∘ (fun x => x + n * T) = f := funext fun x => hf.int_mul n x
  rw [← image_add_const_Icc, ← eVariationOn.comp_eq_of_monotoneOn f (fun x => x + n * T)
    (fun x _ y _ h => by dsimp only; linarith), hfn]

/-- The variation of a periodic function over a period does not depend on the starting point. -/
theorem Function.Periodic.eVariationOn_Icc_add_eq {f : ℝ → E} {T : ℝ} (hf : Periodic f T)
    (hT : 0 < T) (t s : ℝ) :
    eVariationOn f (Icc t (t + T)) = eVariationOn f (Icc s (s + T)) := by
  have key : ∀ t, eVariationOn f (Icc t (t + T)) = eVariationOn f (Icc 0 T) := by
    intro t
    obtain ⟨r, n, hr, rfl⟩ : ∃ (r : ℝ) (n : ℤ), r ∈ Ico 0 T ∧ t = r + n * T :=
      ⟨_, _, toIcoMod_mem_Ico' hT t, by rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]⟩
    rw [add_right_comm, hf.eVariationOn_Icc_add_int_mul,
      ← eVariationOn.Icc_add_Icc' f hr.1 hr.2.le,
      ← eVariationOn.Icc_add_Icc' f (b := T) hr.2.le (by linarith [hr.1]), add_comm]
    congr 1
    simpa using hf.eVariationOn_Icc_add_int_mul 1 0 r
  rw [key t, key s]

/-- A continuous quasiconcave function on `[a, b]` bounded by `M` has variation at most
`(M - g a) + (M - g b)`: it increases up to a maximiser and decreases afterwards. -/
theorem eVariationOn_Icc_le_of_quasiconcave {g : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b))
    (hq : ∀ x ∈ Icc a b, ∀ z ∈ Icc a b, ∀ y, x ≤ y → y ≤ z → min (g x) (g z) ≤ g y)
    (hM : ∀ x ∈ Icc a b, g x ≤ M) :
    eVariationOn g (Icc a b) ≤ ENNReal.ofReal (M - g a) + ENNReal.ofReal (M - g b) := by
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hg
  have hmax' : ∀ x ∈ Icc a b, g x ≤ g c := isMaxOn_iff.1 hmax
  have hmono : MonotoneOn g (Icc a c) := fun x hx y hy hxy => by
    have := hq x ⟨hx.1, hx.2.trans hc.2⟩ c hc y hxy hy.2
    rwa [min_eq_left (hmax' x ⟨hx.1, hx.2.trans hc.2⟩)] at this
  have hanti : MonotoneOn (-g) (Icc c b) := fun x hx y hy hxy => by
    have := hq c hc y ⟨hc.1.trans hy.1, hy.2⟩ x hx.1 hxy
    rw [min_eq_right (hmax' y ⟨hc.1.trans hy.1, hy.2⟩)] at this
    simpa using this
  have h1 := hmono.eVariationOn_eq (left_mem_Icc.2 hc.1) (right_mem_Icc.2 hc.1)
  have h2 := hanti.eVariationOn_eq (left_mem_Icc.2 hc.2) (right_mem_Icc.2 hc.2)
  rw [inter_self] at h1 h2
  rw [eVariationOn.neg] at h2
  rw [← eVariationOn.Icc_add_Icc' g hc.1 hc.2, h1, h2]
  have hcM := hM c hc
  exact add_le_add (ENNReal.ofReal_le_ofReal (by linarith))
    (ENNReal.ofReal_le_ofReal (by simp only [Pi.neg_apply]; linarith))

end Variation

/-! ### Elementary sums -/

/-- The increment of a sequence over `[m, n]` is bounded by the sum of the absolute values of the
single steps. -/
theorem abs_sub_le_sum_Ico_abs_sub (a : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    |a n - a m| ≤ ∑ i ∈ Finset.Ico m n, |a (i + 1) - a i| := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    linarith [abs_sub_le (a (n + 1)) (a n) (a m)]

/-- For a closed polygon `a 0 = a n`, the sum of the absolute values of the steps is at least
twice the difference of any two values. -/
theorem two_mul_abs_sub_le_sum_range_abs_sub (a : ℕ → ℝ) {n j k : ℕ} (h0 : a 0 = a n)
    (hj : j ≤ n) (hk : k ≤ n) :
    2 * |a j - a k| ≤ ∑ i ∈ Finset.range n, |a (i + 1) - a i| := by
  wlog hjk : j ≤ k generalizing j k
  · rw [abs_sub_comm]; exact this hk hj (le_of_not_ge hjk)
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le j) hj,
    ← Finset.sum_Ico_consecutive _ hjk hk]
  have h1 := abs_sub_le_sum_Ico_abs_sub a (Nat.zero_le j)
  have h2 := abs_sub_le_sum_Ico_abs_sub a hjk
  have h3 := abs_sub_le_sum_Ico_abs_sub a hk
  rw [h0] at h1
  linarith [abs_sub_le (a j) (a n) (a k), abs_sub_comm (a k) (a j), abs_sub_comm (a n) (a j)]

/-! ### Cauchy's formula for a segment -/

theorem integral_abs_cos_sub (α : ℝ) : ∫ φ in (0)..(2 * π), |Real.cos (φ - α)| = 4 := by
  have hper : Periodic (fun x => |Real.cos x|) (2 * π) := fun x => by simp [Real.cos_add_two_pi]
  have hcont : Continuous fun x => |Real.cos x| := continuous_abs.comp Real.continuous_cos
  rw [intervalIntegral.integral_comp_sub_right (fun x => |Real.cos x|), zero_sub,
    show 2 * π - α = -α + 2 * π by ring, hper.intervalIntegral_add_eq (-α) (-(π / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h1 : ∫ x in (-(π / 2))..(π / 2), |Real.cos x| = 2 := by
    rw [intervalIntegral.integral_congr (g := Real.cos) (fun x hx => ?_), integral_cos]
    · norm_num [Real.sin_neg]
    · rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hx)
  have h2 : ∫ x in (π / 2)..(-(π / 2) + 2 * π), |Real.cos x| = 2 := by
    rw [intervalIntegral.integral_congr (g := fun x => -Real.cos x) (fun x hx => ?_),
      intervalIntegral.integral_neg, integral_cos]
    · rw [show -(π / 2) + 2 * π = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
      norm_num
    · rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
      exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2]))
  rw [h1, h2]
  norm_num

namespace Complex

/-- `θ ↦ exp (θ * I)` is `2π`-periodic on `ℝ`. -/
theorem exp_ofReal_add_two_pi_mul_I (θ : ℝ) : exp (↑(θ + 2 * π) * I) = exp (θ * I) := by
  push_cast
  rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]

theorem periodic_exp_ofReal_mul_I : Periodic (fun θ : ℝ => exp (θ * I)) (2 * π) :=
  exp_ofReal_add_two_pi_mul_I

theorem exp_ofReal_add_pi_mul_I (θ : ℝ) : exp (↑(θ + π) * I) = -exp (θ * I) := by
  push_cast
  rw [add_mul, exp_add, exp_pi_mul_I, mul_neg_one]

theorem inner_exp_ofReal_mul_I (z : ℂ) (θ : ℝ) :
    ⟪z, exp (θ * I)⟫_ℝ = z.re * Real.cos θ + z.im * Real.sin θ := by
  rw [Complex.inner]
  simp [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  ring

theorem inner_exp_ofReal_mul_I_exp (θ φ : ℝ) :
    ⟪exp (θ * I), exp (φ * I)⟫_ℝ = Real.cos (θ - φ) := by
  rw [inner_exp_ofReal_mul_I, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_sub]

theorem abs_inner_exp_ofReal_mul_I_le (v : ℂ) (φ : ℝ) : |⟪v, exp (φ * I)⟫_ℝ| ≤ ‖v‖ := by
  simpa [norm_exp_ofReal_mul_I] using abs_real_inner_le_norm v (exp (φ * I))

end Complex

/-- **Cauchy's formula for a segment**: `∫₀^{2π} |⟪v, e^{iφ}⟫| dφ = 4 ‖v‖`. -/
theorem integral_abs_inner_exp (v : ℂ) :
    ∫ φ in (0)..(2 * π), |⟪v, exp (φ * I)⟫_ℝ| = 4 * ‖v‖ := by
  have hv : v = (‖v‖ : ℝ) • exp (arg v * I) := by rw [real_smul, norm_mul_exp_arg_mul_I]
  have h : ∀ φ : ℝ, |⟪v, exp (φ * I)⟫_ℝ| = ‖v‖ * |Real.cos (φ - arg v)| := fun φ => by
    nth_rw 1 [hv]
    rw [real_inner_smul_left, inner_exp_ofReal_mul_I_exp, abs_mul, abs_norm, ← Real.cos_neg,
      neg_sub]
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_abs_cos_sub]
  ring

/-- The length of a polygon is the average of the lengths of its projections:
`∑ ‖Δᵢ‖ = ¼ ∫₀^{2π} ∑ |⟪Δᵢ, e^{iφ}⟫| dφ`. -/
theorem sum_norm_eq_integral_sum_abs_inner (n : ℕ) (Δ : ℕ → ℂ) :
    ∑ i ∈ Finset.range n, ‖Δ i‖ =
      1 / 4 * ∫ φ in (0)..(2 * π), ∑ i ∈ Finset.range n, |⟪Δ i, exp (φ * I)⟫_ℝ| := by
  rw [intervalIntegral.integral_finsetSum fun i _ =>
      (continuous_abs.comp (continuous_const.inner (by fun_prop))).intervalIntegrable _ _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_abs_inner_exp]
  ring

namespace Complex

/-! ### The support function -/

/-- The support function `h_K(θ) = sup_{z ∈ K} ⟪z, e^{iθ}⟫` of a set `K ⊆ ℂ`. -/
def supportFunction (K : Set ℂ) (θ : ℝ) : ℝ :=
  sSup ((fun z => ⟪z, exp (θ * I)⟫_ℝ) '' K)

variable {K : Set ℂ} {o z : ℂ}

theorem continuous_supportFunction (hKc : IsCompact K) : Continuous (supportFunction K) :=
  hKc.continuous_sSup (f := fun (θ : ℝ) (z : ℂ) => ⟪z, exp (θ * I)⟫_ℝ) (by
    show Continuous fun p : ℝ × ℂ => ⟪p.2, exp (p.1 * I)⟫_ℝ
    exact continuous_snd.inner (by fun_prop))

theorem inner_le_supportFunction (hKc : IsCompact K) (hz : z ∈ K) (θ : ℝ) :
    ⟪z, exp (θ * I)⟫_ℝ ≤ supportFunction K θ :=
  le_csSup ((hKc.image (continuous_id.inner continuous_const)).bddAbove) (mem_image_of_mem _ hz)

theorem periodic_supportFunction : Periodic (supportFunction K) (2 * π) := fun θ => by
  simp only [supportFunction, exp_ofReal_add_two_pi_mul_I]

/-- The support function of a compact set is attained at a boundary point. -/
theorem exists_mem_frontier_inner_eq_supportFunction (hKc : IsCompact K) (hne : K.Nonempty)
    (θ : ℝ) : ∃ z ∈ frontier K, ⟪z, exp (θ * I)⟫_ℝ = supportFunction K θ := by
  have hc : Continuous fun z : ℂ => ⟪z, exp (θ * I)⟫_ℝ := continuous_id.inner continuous_const
  obtain ⟨z, hz, hzθ⟩ := (hKc.image hc).sSup_mem (hne.image _)
  have hzθ' : ⟪z, exp (θ * I)⟫_ℝ = supportFunction K θ := hzθ
  have hzi : z ∉ interior K := fun hzi => by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hzi)
    have hw : z + (ε / 2 : ℝ) • exp (θ * I) ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_exp_ofReal_mul_I,
        mul_one, Real.norm_of_nonneg (by positivity)]
      linarith)
    have := inner_le_supportFunction hKc hw θ
    rw [inner_add_left, real_inner_smul_left, inner_exp_ofReal_mul_I_exp, sub_self,
      Real.cos_zero] at this
    linarith
  exact ⟨z, (show z ∈ closure K \ interior K from ⟨subset_closure hz, hzi⟩), hzθ'⟩

/-- `∫₀^{2π} (h_K(φ) + h_K(φ + π)) dφ = 2 ∫₀^{2π} h_K`. -/
theorem integral_supportFunction_add_supportFunction_add_pi (hKc : IsCompact K) :
    ∫ φ in (0)..(2 * π), (supportFunction K φ + supportFunction K (φ + π)) =
      2 * ∫ φ in (0)..(2 * π), supportFunction K φ := by
  have hc := continuous_supportFunction hKc
  have hc' : Continuous fun φ => supportFunction K (φ + π) := hc.comp (continuous_add_const π)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right (supportFunction K), zero_add,
    show 2 * π + π = π + 2 * π by ring, periodic_supportFunction.intervalIntegral_add_eq π 0,
    zero_add]
  ring

/-! ### The radial boundary curve -/

/-- The radial parametrisation of the boundary of a convex body `K ⊆ ℂ` seen from a point `o`:
`θ ↦ o + e^{iθ} / g(e^{iθ})`, where `g` is the gauge of `K - o`. For `o ∈ interior K` and `K`
compact and convex, this is the point of `frontier K` on the ray from `o` in direction `e^{iθ}`. -/
def radialCurve (K : Set ℂ) (o : ℂ) (θ : ℝ) : ℂ :=
  o + (gauge ((fun z => o + z) ⁻¹' K) (exp (θ * I)))⁻¹ • exp (θ * I)

local notation "𝒢[" K "; " o "]" => gauge ((fun z : ℂ => o + z) ⁻¹' K)

theorem preimage_add_left_mem_nhds_zero (ho : o ∈ interior K) :
    (fun z => o + z) ⁻¹' K ∈ 𝓝 0 := by
  have : ContinuousAt (fun z : ℂ => o + z) 0 := by fun_prop
  exact this.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.1 ho)

theorem gauge_preimage_add_left_pos (hKc : IsCompact K) (ho : o ∈ interior K) {v : ℂ}
    (hv : v ≠ 0) : 0 < 𝒢[K; o] v :=
  (gauge_pos (absorbent_nhds_zero (preimage_add_left_mem_nhds_zero ho))
    ((NormedSpace.isVonNBounded_iff ℝ).2
      ((Homeomorph.addLeft o).isCompact_preimage.2 hKc).isBounded)).2 hv

theorem mem_frontier_iff_gauge_sub_eq_one (hK : Convex ℝ K) (ho : o ∈ interior K) :
    z ∈ frontier K ↔ 𝒢[K; o] (z - o) = 1 := by
  rw [gauge_eq_one_iff_mem_frontier (hK.translate_preimage_right o)
    (preimage_add_left_mem_nhds_zero ho)]
  change _ ↔ z - o ∈ frontier ((Homeomorph.addLeft o) ⁻¹' K)
  rw [← Homeomorph.preimage_frontier]
  simp

theorem radialCurve_sub (K : Set ℂ) (o : ℂ) (θ : ℝ) :
    radialCurve K o θ - o = (𝒢[K; o] (exp (θ * I)))⁻¹ • exp (θ * I) := by
  rw [radialCurve, add_sub_cancel_left]

theorem radialCurve_mem_frontier (hK : Convex ℝ K) (hKc : IsCompact K) (ho : o ∈ interior K)
    (θ : ℝ) : radialCurve K o θ ∈ frontier K := by
  rw [mem_frontier_iff_gauge_sub_eq_one hK ho, radialCurve_sub,
    gauge_smul_of_nonneg (inv_nonneg.2 (gauge_nonneg _)), smul_eq_mul,
    inv_mul_cancel₀ (gauge_preimage_add_left_pos hKc ho (exp_ne_zero _)).ne']

theorem continuous_radialCurve (hK : Convex ℝ K) (hKc : IsCompact K) (ho : o ∈ interior K) :
    Continuous (radialCurve K o) := by
  have he : Continuous fun θ : ℝ => exp (θ * I) := by fun_prop
  exact continuous_const.add ((((continuous_gauge (hK.translate_preimage_right o)
    (preimage_add_left_mem_nhds_zero ho)).comp he).inv₀
      fun θ => (gauge_preimage_add_left_pos hKc ho (exp_ne_zero _)).ne').smul he)

theorem periodic_radialCurve : Periodic (radialCurve K o) (2 * π) := fun θ => by
  simp only [radialCurve, exp_ofReal_add_two_pi_mul_I]

theorem radialCurve_image_Icc (hK : Convex ℝ K) (hKc : IsCompact K) (ho : o ∈ interior K) :
    radialCurve K o '' Icc 0 (2 * π) = frontier K := by
  refine (image_subset_iff.2 fun θ _ => radialCurve_mem_frontier hK hKc ho θ).antisymm
    fun z hz => ?_
  obtain ⟨v, rfl⟩ : ∃ v, z = o + v := ⟨z - o, by ring⟩
  have hG := (mem_frontier_iff_gauge_sub_eq_one hK ho).1 hz
  rw [add_sub_cancel_left] at hG
  obtain ⟨θ, hθmem, hθ⟩ : ∃ θ ∈ Ico 0 (2 * π), exp (θ * I) = exp (arg v * I) :=
    ⟨_, toIcoMod_mem_Ico' Real.two_pi_pos (arg v), by
      rw [← self_sub_toIcoDiv_zsmul]; exact periodic_exp_ofReal_mul_I.sub_zsmul_eq _⟩
  have hv : v = (‖v‖ : ℝ) • exp (θ * I) := by rw [hθ, real_smul, norm_mul_exp_arg_mul_I]
  have hGθ : (𝒢[K; o] (exp (θ * I)))⁻¹ = ‖v‖ := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← hG]
    conv_rhs => rw [hv]
    rw [gauge_smul_of_nonneg (norm_nonneg v), smul_eq_mul]
  refine ⟨θ, Ico_subset_Icc_self hθmem, ?_⟩
  rw [radialCurve, hGθ, ← hv]

theorem injOn_radialCurve (hKc : IsCompact K) (ho : o ∈ interior K) :
    InjOn (radialCurve K o) (Ico 0 (2 * π)) := by
  intro s hs t ht hst
  have hpos : ∀ θ : ℝ, 0 < 𝒢[K; o] (exp (θ * I)) := fun θ =>
    gauge_preimage_add_left_pos hKc ho (exp_ne_zero _)
  have h1 : (𝒢[K; o] (exp (s * I)))⁻¹ • exp (s * I) =
      (𝒢[K; o] (exp (t * I)))⁻¹ • exp (t * I) := add_left_cancel hst
  have h2 : (𝒢[K; o] (exp (s * I)))⁻¹ = (𝒢[K; o] (exp (t * I)))⁻¹ := by
    have := congrArg norm h1
    rwa [norm_smul, norm_smul, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, mul_one, mul_one,
      Real.norm_of_nonneg (inv_nonneg.2 (hpos s).le),
      Real.norm_of_nonneg (inv_nonneg.2 (hpos t).le)] at this
  rw [← h2] at h1
  have h3 : exp (s * I) = exp (t * I) := smul_right_injective ℂ (inv_pos.2 (hpos s)).ne' h1
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h3
  have h4 := congrArg im hn
  simp at h4
  have h5 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos, hs.1, hs.2, ht.1, ht.2]
  have h6 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos, hs.1, hs.2, ht.1, ht.2]
  have hn0 : n = 0 := by
    have h5' : n < 1 := by exact_mod_cast h5
    have h6' : -1 < n := by exact_mod_cast h6
    omega
  subst hn0
  simpa using h4

/-! ### Projections of the boundary curve -/

theorem inner_radialCurve_sub (θ φ : ℝ) :
    ⟪radialCurve K o θ - o, exp (φ * I)⟫_ℝ = (𝒢[K; o] (exp (θ * I)))⁻¹ * Real.cos (θ - φ) := by
  rw [radialCurve_sub, real_inner_smul_left, inner_exp_ofReal_mul_I_exp]

theorem exp_ofReal_add_mul_I_eq_cos_smul (φ ψ : ℝ) (hψ : Real.cos ψ ≠ 0) :
    exp (↑(φ + ψ) * I) = Real.cos ψ • (exp (φ * I) + Real.tan ψ • (I * exp (φ * I))) := by
  have hc : (Real.cos ψ : ℂ) ≠ 0 := ofReal_ne_zero.2 hψ
  rw [real_smul, real_smul, Real.tan_eq_sin_div_cos, ofReal_div, ofReal_add, add_mul, exp_add,
    exp_mul_I (ψ : ℂ), ← ofReal_cos, ← ofReal_sin]
  field_simp

/-- On the open half period around `φ`, the projection of `γ - o` onto `e^{iφ}` is the reciprocal
of the gauge along the tangent line `e^{iφ} + t i e^{iφ}`, `t = tan ψ`. -/
theorem inner_radialCurve_sub_add_eq_inv_gauge (hKc : IsCompact K) (ho : o ∈ interior K)
    (φ ψ : ℝ) (hψ : ψ ∈ Ioo (-(π / 2)) (π / 2)) :
    ⟪radialCurve K o (φ + ψ) - o, exp (φ * I)⟫_ℝ =
        (𝒢[K; o] (exp (φ * I) + Real.tan ψ • (I * exp (φ * I))))⁻¹ ∧
      0 < 𝒢[K; o] (exp (φ * I) + Real.tan ψ • (I * exp (φ * I))) := by
  have hc : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ
  have he := exp_ofReal_add_mul_I_eq_cos_smul φ ψ hc.ne'
  have hw : exp (φ * I) + Real.tan ψ • (I * exp (φ * I)) ≠ 0 := by
    intro h
    rw [h, smul_zero] at he
    exact exp_ne_zero _ he
  have hF := gauge_preimage_add_left_pos hKc ho hw
  refine ⟨?_, hF⟩
  rw [inner_radialCurve_sub, he, gauge_smul_of_nonneg hc.le, smul_eq_mul, add_sub_cancel_left]
  field_simp

/-- Quasiconcavity of the projection on the open half period around `φ`. -/
theorem min_le_inner_radialCurve_sub_of_mem_Ioo (hK : Convex ℝ K) (hKc : IsCompact K)
    (ho : o ∈ interior K) (φ : ℝ) {x y z : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2))
    (hz : z ∈ Ioo (-(π / 2)) (π / 2)) (hxy : x < y) (hyz : y < z) :
    min ⟪radialCurve K o (φ + x) - o, exp (φ * I)⟫_ℝ ⟪radialCurve K o (φ + z) - o, exp (φ * I)⟫_ℝ ≤
      ⟪radialCurve K o (φ + y) - o, exp (φ * I)⟫_ℝ := by
  have hy : y ∈ Ioo (-(π / 2)) (π / 2) := ⟨hx.1.trans hxy, hyz.trans hz.2⟩
  obtain ⟨hgx, -⟩ := inner_radialCurve_sub_add_eq_inv_gauge hKc ho φ x hx
  obtain ⟨hgy, hFy⟩ := inner_radialCurve_sub_add_eq_inv_gauge hKc ho φ y hy
  obtain ⟨hgz, -⟩ := inner_radialCurve_sub_add_eq_inv_gauge hKc ho φ z hz
  rw [hgx, hgy, hgz]
  have hab := Real.strictMonoOn_tan hx hy hxy
  have hbc := Real.strictMonoOn_tan hy hz hyz
  set u := exp (φ * I)
  set a := Real.tan x
  set b := Real.tan y
  set c := Real.tan z
  have hca : 0 < c - a := by linarith
  have hca' : (c : ℂ) - a ≠ 0 := by rw [← ofReal_sub]; exact ofReal_ne_zero.2 hca.ne'
  have hcomb : u + b • (I * u) =
      ((c - b) / (c - a)) • (u + a • (I * u)) + ((b - a) / (c - a)) • (u + c • (I * u)) := by
    simp only [real_smul]
    push_cast
    field_simp
    ring
  have hle : 𝒢[K; o] (u + b • (I * u)) ≤
      max (𝒢[K; o] (u + a • (I * u))) (𝒢[K; o] (u + c • (I * u))) := by
    rw [hcomb]
    refine (gauge_add_le (hK.translate_preimage_right o)
      (absorbent_nhds_zero (preimage_add_left_mem_nhds_zero ho)) _ _).trans ?_
    have hl : 0 ≤ (c - b) / (c - a) := div_nonneg (by linarith) hca.le
    have hm : 0 ≤ (b - a) / (c - a) := div_nonneg (by linarith) hca.le
    rw [gauge_smul_of_nonneg hl, gauge_smul_of_nonneg hm, smul_eq_mul, smul_eq_mul]
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ (𝒢[K; o] (u + c • (I * u)))) hl)
      (mul_le_mul_of_nonneg_left (le_max_right (𝒢[K; o] (u + a • (I * u))) _) hm)).trans_eq ?_
    field_simp
    ring
  rcases le_max_iff.1 hle with h | h
  · exact (min_le_left _ _).trans (inv_anti₀ hFy h)
  · exact (min_le_right _ _).trans (inv_anti₀ hFy h)

theorem inner_radialCurve_sub_sub_pi_div_two (φ : ℝ) :
    ⟪radialCurve K o (φ - π / 2) - o, exp (φ * I)⟫_ℝ = 0 := by
  rw [inner_radialCurve_sub, sub_sub_cancel_left, Real.cos_neg, Real.cos_pi_div_two, mul_zero]

theorem inner_radialCurve_sub_add_pi_div_two (φ : ℝ) :
    ⟪radialCurve K o (φ + π / 2) - o, exp (φ * I)⟫_ℝ = 0 := by
  rw [inner_radialCurve_sub, add_sub_cancel_left, Real.cos_pi_div_two, mul_zero]

/-- Quasiconcavity of the projection on the closed half period around `φ`. -/
theorem min_le_inner_radialCurve_sub (hK : Convex ℝ K) (hKc : IsCompact K)
    (ho : o ∈ interior K) (φ : ℝ) :
    ∀ x ∈ Icc (φ - π / 2) (φ + π / 2), ∀ z ∈ Icc (φ - π / 2) (φ + π / 2), ∀ y, x ≤ y → y ≤ z →
      min ⟪radialCurve K o x - o, exp (φ * I)⟫_ℝ ⟪radialCurve K o z - o, exp (φ * I)⟫_ℝ ≤
        ⟪radialCurve K o y - o, exp (φ * I)⟫_ℝ := by
  intro x hx z hz y hxy hyz
  have hy : y ∈ Icc (φ - π / 2) (φ + π / 2) := ⟨hx.1.trans hxy, hyz.trans hz.2⟩
  have hg0 : 0 ≤ ⟪radialCurve K o y - o, exp (φ * I)⟫_ℝ := by
    rw [inner_radialCurve_sub]
    exact mul_nonneg (inv_nonneg.2 (gauge_nonneg _))
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rcases hxy.eq_or_lt with rfl | hxy'
  · exact min_le_left _ _
  rcases hyz.eq_or_lt with rfl | hyz'
  · exact min_le_right _ _
  rcases hx.1.eq_or_lt with hxa | hxa
  · rw [← hxa, inner_radialCurve_sub_sub_pi_div_two]
    exact (min_le_left _ _).trans hg0
  rcases hz.2.eq_or_lt with hzb | hzb
  · rw [hzb, inner_radialCurve_sub_add_pi_div_two]
    exact (min_le_right _ _).trans hg0
  have e : ∀ t, φ + (t - φ) = t := fun t => by ring
  have := min_le_inner_radialCurve_sub_of_mem_Ioo hK hKc ho φ (x := x - φ) (y := y - φ)
    (z := z - φ) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    (by linarith)
  simp only [e] at this
  exact this

/-- The variation of the projection over the half period around `φ` is at most
`2 (h_K(φ) - ⟪o, e^{iφ}⟫)`. -/
theorem eVariationOn_inner_radialCurve_sub_half_le (hK : Convex ℝ K) (hKc : IsCompact K)
    (ho : o ∈ interior K) (φ : ℝ) :
    eVariationOn (fun θ => ⟪radialCurve K o θ - o, exp (φ * I)⟫_ℝ) (Icc (φ - π / 2) (φ + π / 2)) ≤
      ENNReal.ofReal (2 * (supportFunction K φ - ⟪o, exp (φ * I)⟫_ℝ)) := by
  have hab : φ - π / 2 ≤ φ + π / 2 := by linarith [Real.pi_pos]
  have hcont : Continuous fun θ => ⟪radialCurve K o θ - o, exp (φ * I)⟫_ℝ :=
    ((continuous_radialCurve hK hKc ho).sub continuous_const).inner continuous_const
  have hM : ∀ θ ∈ Icc (φ - π / 2) (φ + π / 2),
      ⟪radialCurve K o θ - o, exp (φ * I)⟫_ℝ ≤ supportFunction K φ - ⟪o, exp (φ * I)⟫_ℝ :=
    fun θ _ => by
      rw [inner_sub_left]
      linarith [inner_le_supportFunction hKc
        (hKc.isClosed.frontier_subset (radialCurve_mem_frontier hK hKc ho θ)) φ]
  have hM0 : 0 ≤ supportFunction K φ - ⟪o, exp (φ * I)⟫_ℝ := by
    linarith [inner_le_supportFunction hKc (interior_subset ho) φ]
  refine (eVariationOn_Icc_le_of_quasiconcave hab hcont.continuousOn
    (min_le_inner_radialCurve_sub hK hKc ho φ) hM).trans_eq ?_
  rw [inner_radialCurve_sub_sub_pi_div_two, inner_radialCurve_sub_add_pi_div_two, sub_zero,
    ← ENNReal.ofReal_add hM0 hM0, two_mul]

/-- The variation of the projection of the boundary curve onto `e^{iφ}` over a period is at most
twice the width `h_K(φ) + h_K(φ + π)`. -/
theorem eVariationOn_inner_radialCurve_sub_le (hK : Convex ℝ K) (hKc : IsCompact K)
    (ho : o ∈ interior K) (φ : ℝ) :
    eVariationOn (fun θ => ⟪radialCurve K o θ - o, exp (φ * I)⟫_ℝ) (Icc 0 (2 * π)) ≤
      ENNReal.ofReal (2 * (supportFunction K φ + supportFunction K (φ + π))) := by
  have hper : Periodic (fun θ => ⟪radialCurve K o θ - o, exp (φ * I)⟫_ℝ) (2 * π) := fun θ => by
    simp only [periodic_radialCurve θ]
  have hshift := hper.eVariationOn_Icc_add_eq Real.two_pi_pos 0 (φ - π / 2)
  rw [zero_add] at hshift
  rw [hshift, ← eVariationOn.Icc_add_Icc' _ (b := φ + π / 2) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])]
  have h1 := eVariationOn_inner_radialCurve_sub_half_le hK hKc ho φ
  have h2 := eVariationOn_inner_radialCurve_sub_half_le hK hKc ho (φ + π)
  have hneg : (fun θ => ⟪radialCurve K o θ - o, exp (↑(φ + π) * I)⟫_ℝ) =
      -fun θ => ⟪radialCurve K o θ - o, exp (φ * I)⟫_ℝ := by
    funext θ
    rw [exp_ofReal_add_pi_mul_I, inner_neg_right]
    rfl
  rw [hneg, eVariationOn.neg, exp_ofReal_add_pi_mul_I, inner_neg_right,
    show φ + π - π / 2 = φ + π / 2 by ring, show φ + π + π / 2 = φ - π / 2 + 2 * π by ring] at h2
  have ho' := interior_subset ho
  have hn1 : 0 ≤ 2 * (supportFunction K φ - ⟪o, exp (φ * I)⟫_ℝ) := by
    linarith [inner_le_supportFunction hKc ho' φ]
  have hn2 : 0 ≤ 2 * (supportFunction K (φ + π) - -⟪o, exp (φ * I)⟫_ℝ) := by
    have := inner_le_supportFunction hKc ho' (φ + π)
    rw [exp_ofReal_add_pi_mul_I, inner_neg_right] at this
    linarith
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← ENNReal.ofReal_add hn1 hn2]
  congr 1
  ring

/-! ### The length of the boundary curve -/

/-- Every inscribed polygon of the boundary curve has length at most `∫₀^{2π} h_K`. -/
theorem sum_norm_sub_radialCurve_le (hK : Convex ℝ K) (hKc : IsCompact K) (ho : o ∈ interior K)
    {n : ℕ} {u : ℕ → ℝ} (hmono : Monotone u) (hu : ∀ i, u i ∈ Icc 0 (2 * π)) :
    ∑ i ∈ Finset.range n, ‖radialCurve K o (u (i + 1)) - radialCurve K o (u i)‖ ≤
      ∫ θ in (0)..(2 * π), supportFunction K θ := by
  have hpt : ∀ φ : ℝ, ∑ i ∈ Finset.range n,
      |⟪radialCurve K o (u (i + 1)) - radialCurve K o (u i), exp (φ * I)⟫_ℝ| ≤
        2 * (supportFunction K φ + supportFunction K (φ + π)) := fun φ => by
    have hle := (eVariationOn.sum_le (f := fun θ => ⟪radialCurve K o θ - o, exp (φ * I)⟫_ℝ)
      (n := n) hmono hu).trans (eVariationOn_inner_radialCurve_sub_le hK hKc ho φ)
    have hW : 0 ≤ 2 * (supportFunction K φ + supportFunction K (φ + π)) := by
      have h1 := inner_le_supportFunction hKc (interior_subset ho) φ
      have h2 := inner_le_supportFunction hKc (interior_subset ho) (φ + π)
      rw [exp_ofReal_add_pi_mul_I, inner_neg_right] at h2
      linarith
    rw [← ENNReal.ofReal_le_ofReal_iff hW, ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hle
    rw [edist_dist, Real.dist_eq, ← inner_sub_left, sub_sub_sub_cancel_right]
  have hc := continuous_supportFunction hKc
  have hc' : Continuous fun φ => supportFunction K (φ + π) := hc.comp (continuous_add_const π)
  rw [sum_norm_eq_integral_sum_abs_inner]
  calc 1 / 4 * ∫ φ in (0)..(2 * π), ∑ i ∈ Finset.range n,
        |⟪radialCurve K o (u (i + 1)) - radialCurve K o (u i), exp (φ * I)⟫_ℝ|
      ≤ 1 / 4 * ∫ φ in (0)..(2 * π), 2 * (supportFunction K φ + supportFunction K (φ + π)) := by
        gcongr
        refine intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ ?_ fun φ _ => hpt φ
        · exact Continuous.intervalIntegrable (continuous_finsetSum _ fun i _ =>
            continuous_abs.comp (continuous_const.inner (by fun_prop))) _ _
        · exact ((hc.add hc').const_mul 2).intervalIntegrable _ _
    _ = ∫ θ in (0)..(2 * π), supportFunction K θ := by
        rw [intervalIntegral.integral_const_mul,
          integral_supportFunction_add_supportFunction_add_pi hKc]
        ring

/-- For every `ε > 0` there is an inscribed polygon of the boundary curve of length at least
`∫₀^{2π} h_K - ε`. -/
theorem exists_sum_norm_sub_radialCurve_ge (hK : Convex ℝ K) (hKc : IsCompact K)
    (ho : o ∈ interior K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (u : ℕ → ℝ), Monotone u ∧ (∀ i, u i ∈ Icc 0 (2 * π)) ∧
      (∫ θ in (0)..(2 * π), supportFunction K θ) - ε ≤
        ∑ i ∈ Finset.range n, ‖radialCurve K o (u (i + 1)) - radialCurve K o (u i)‖ := by
  set η := ε / (2 * π) with hη_def
  have hη : 0 < η := div_pos hε Real.two_pi_pos
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (continuous_radialCurve hK hKc ho).continuousOn) η hη
  set n : ℕ := ⌊2 * π / δ⌋₊ + 1 with hn_def
  have hn : (0 : ℝ) < n := by positivity
  have hstep : 2 * π / n < δ := by
    rw [div_lt_iff₀ hn]
    have := Nat.lt_floor_add_one (2 * π / δ)
    rw [div_lt_iff₀ hδ] at this
    push_cast [hn_def]
    linarith
  have hstep0 : 0 < 2 * π / n := div_pos Real.two_pi_pos hn
  set u : ℕ → ℝ := fun i => 2 * π / n * (min i n : ℕ) with hu_def
  have hmono : Monotone u := fun i j hij =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.2 (min_le_min_right n hij)) hstep0.le
  have hu : ∀ i, u i ∈ Icc 0 (2 * π) := fun i => by
    refine ⟨by positivity, ?_⟩
    calc u i ≤ 2 * π / n * n :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.2 (min_le_right i n)) hstep0.le
      _ = 2 * π := div_mul_cancel₀ _ hn.ne'
  have hu0 : u 0 = 0 := by simp [hu_def]
  have hun : u n = 2 * π := by simp only [hu_def, min_self]; exact div_mul_cancel₀ _ hn.ne'
  -- every parameter is close to a partition point
  have hnear : ∀ θ ∈ Icc 0 (2 * π), ∃ j ≤ n,
      ‖radialCurve K o (u j) - radialCurve K o θ‖ < η := by
    intro θ hθ
    set j := ⌊θ / (2 * π / n)⌋₊
    have hj1 : (j : ℝ) ≤ θ / (2 * π / n) := Nat.floor_le (div_nonneg hθ.1 hstep0.le)
    have hj2 : θ / (2 * π / n) < j + 1 := Nat.lt_floor_add_one _
    have hjn : j ≤ n := by
      have : θ / (2 * π / n) ≤ n := by
        rw [div_le_iff₀ hstep0, mul_div_cancel₀ _ hn.ne']
        exact hθ.2
      exact_mod_cast hj1.trans this
    refine ⟨j, hjn, ?_⟩
    have huj : u j = 2 * π / n * j := by simp only [hu_def, min_eq_left hjn]
    rw [le_div_iff₀ hstep0] at hj1
    rw [div_lt_iff₀ hstep0] at hj2
    rw [← dist_eq_norm]
    refine hδ' _ (hu j) _ hθ ?_
    rw [Real.dist_eq, abs_sub_lt_iff, huj]
    constructor <;> nlinarith
  -- pointwise lower bound for the projections
  have hne : K.Nonempty := ⟨o, interior_subset ho⟩
  have hpt : ∀ φ : ℝ, 2 * (supportFunction K φ + supportFunction K (φ + π)) - 4 * η ≤
      ∑ i ∈ Finset.range n,
        |⟪radialCurve K o (u (i + 1)) - radialCurve K o (u i), exp (φ * I)⟫_ℝ| := fun φ => by
    set a : ℕ → ℝ := fun i => ⟪radialCurve K o (u i), exp (φ * I)⟫_ℝ with ha_def
    have ha : ∀ i, |⟪radialCurve K o (u (i + 1)) - radialCurve K o (u i), exp (φ * I)⟫_ℝ| =
        |a (i + 1) - a i| := fun i => by rw [inner_sub_left]
    simp_rw [ha]
    have h0 : a 0 = a n := by
      simp only [ha_def, hu0, hun]
      rw [← zero_add (2 * π), periodic_radialCurve 0]
    obtain ⟨z₁, hz₁, hz₁φ⟩ := exists_mem_frontier_inner_eq_supportFunction hKc hne φ
    obtain ⟨z₂, hz₂, hz₂φ⟩ := exists_mem_frontier_inner_eq_supportFunction hKc hne (φ + π)
    rw [← radialCurve_image_Icc hK hKc ho] at hz₁ hz₂
    obtain ⟨θ₁, hθ₁, rfl⟩ := hz₁
    obtain ⟨θ₂, hθ₂, rfl⟩ := hz₂
    rw [exp_ofReal_add_pi_mul_I, inner_neg_right] at hz₂φ
    obtain ⟨j, hj, hjθ⟩ := hnear θ₁ hθ₁
    obtain ⟨k, hk, hkθ⟩ := hnear θ₂ hθ₂
    have hj' : supportFunction K φ - η ≤ a j := by
      have := abs_inner_exp_ofReal_mul_I_le (radialCurve K o (u j) - radialCurve K o θ₁) φ
      rw [inner_sub_left] at this
      simp only [ha_def]
      linarith [neg_abs_le (⟪radialCurve K o (u j), exp (φ * I)⟫_ℝ -
        ⟪radialCurve K o θ₁, exp (φ * I)⟫_ℝ)]
    have hk' : a k ≤ -supportFunction K (φ + π) + η := by
      have := abs_inner_exp_ofReal_mul_I_le (radialCurve K o (u k) - radialCurve K o θ₂) φ
      rw [inner_sub_left] at this
      simp only [ha_def]
      linarith [le_abs_self (⟪radialCurve K o (u k), exp (φ * I)⟫_ℝ -
        ⟪radialCurve K o θ₂, exp (φ * I)⟫_ℝ)]
    have := two_mul_abs_sub_le_sum_range_abs_sub a h0 hj hk
    linarith [le_abs_self (a j - a k)]
  refine ⟨n, u, hmono, hu, ?_⟩
  have hc := continuous_supportFunction hKc
  have hc' : Continuous fun φ => supportFunction K (φ + π) := hc.comp (continuous_add_const π)
  rw [sum_norm_eq_integral_sum_abs_inner]
  have hint : ∫ φ in (0)..(2 * π), (2 * (supportFunction K φ + supportFunction K (φ + π)) - 4 * η) ≤
      ∫ φ in (0)..(2 * π), ∑ i ∈ Finset.range n,
        |⟪radialCurve K o (u (i + 1)) - radialCurve K o (u i), exp (φ * I)⟫_ℝ| :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((((hc.add hc').const_mul 2).sub continuous_const).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (continuous_finsetSum _ fun i _ =>
      continuous_abs.comp (continuous_const.inner (by fun_prop))) _ _) fun φ _ => hpt φ
  have hi : IntervalIntegrable (fun φ => 2 * (supportFunction K φ + supportFunction K (φ + π)))
      MeasureTheory.volume 0 (2 * π) := ((hc.add hc').const_mul 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const_mul,
    integral_supportFunction_add_supportFunction_add_pi hKc, intervalIntegral.integral_const,
    smul_eq_mul] at hint
  have : ε = 2 * π * η := by rw [hη_def]; field_simp
  rw [this]
  linarith

/-- **Length of the boundary of a planar convex body.** The variation of the radial boundary
curve over one period equals the integral of the support function. -/
theorem eVariationOn_radialCurve (hK : Convex ℝ K) (hKc : IsCompact K) (ho : o ∈ interior K) :
    eVariationOn (radialCurve K o) (Icc 0 (2 * π)) =
      ENNReal.ofReal (∫ θ in (0)..(2 * π), supportFunction K θ) := by
  refine le_antisymm (iSup_le fun ⟨n, u, hmono, hu⟩ => ?_)
    (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  · have hsum : ∑ i ∈ Finset.range n, edist (radialCurve K o (u (i + 1))) (radialCurve K o (u i)) =
        ENNReal.ofReal (∑ i ∈ Finset.range n,
          ‖radialCurve K o (u (i + 1)) - radialCurve K o (u i)‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
      exact Finset.sum_congr rfl fun i _ => by rw [edist_dist, dist_eq_norm]
    rw [hsum]
    exact ENNReal.ofReal_le_ofReal (sum_norm_sub_radialCurve_le hK hKc ho hmono hu)
  · obtain ⟨n, u, hmono, hu, hS⟩ := exists_sum_norm_sub_radialCurve_ge hK hKc ho
      (ε := ε) (by exact_mod_cast hε)
    have hsum : ENNReal.ofReal (∑ i ∈ Finset.range n,
          ‖radialCurve K o (u (i + 1)) - radialCurve K o (u i)‖) =
        ∑ i ∈ Finset.range n, edist (radialCurve K o (u (i + 1))) (radialCurve K o (u i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
      exact Finset.sum_congr rfl fun i _ => by rw [edist_dist, dist_eq_norm]
    calc ENNReal.ofReal (∫ θ in (0)..(2 * π), supportFunction K θ)
        ≤ ENNReal.ofReal ((∑ i ∈ Finset.range n,
            ‖radialCurve K o (u (i + 1)) - radialCurve K o (u i)‖) + ε) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (∑ i ∈ Finset.range n,
            ‖radialCurve K o (u (i + 1)) - radialCurve K o (u i)‖) + ENNReal.ofReal ε :=
          ENNReal.ofReal_add_le
      _ ≤ eVariationOn (radialCurve K o) (Icc 0 (2 * π)) + ε := by
          rw [hsum, ENNReal.ofReal_coe_nnreal]
          exact add_le_add (eVariationOn.sum_le (f := radialCurve K o) hmono hu) le_rfl

end Complex

/-- **The boundary of a planar convex body is a closed curve of length `∫₀^{2π} h_K`.**
For a compact convex `K ⊆ ℂ` with nonempty interior there is a continuous `2π`-periodic curve,
injective on `[0, 2π)`, tracing exactly `frontier K` on `[0, 2π]`, whose variation over `[0, 2π]`
is the integral of the support function `θ ↦ sup_{z ∈ K} ⟪z, e^{iθ}⟫`. -/
theorem Convex.exists_boundary_curve {K : Set ℂ} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) :
    ∃ γ : ℝ → ℂ, Continuous γ ∧ Function.Periodic γ (2 * π) ∧ InjOn γ (Ico 0 (2 * π)) ∧
      γ '' Icc 0 (2 * π) = frontier K ∧
      eVariationOn γ (Icc 0 (2 * π)) =
        ENNReal.ofReal (∫ θ in (0)..(2 * π), sSup ((fun z => ⟪z, exp (θ * I)⟫_ℝ) '' K)) := by
  obtain ⟨o, ho⟩ := hKi
  exact ⟨radialCurve K o, continuous_radialCurve hK hKc ho, periodic_radialCurve,
    injOn_radialCurve hKc ho, radialCurve_image_Icc hK hKc ho, eVariationOn_radialCurve hK hKc ho⟩
