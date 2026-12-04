/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.MathlibCandidates.ConvexBoundaryCurve
import KHoles.MathlibCandidates.HausdorffCurve

/-!
# Cauchy's formula for the perimeter of a planar convex body

For a compact convex set `K ⊆ ℂ` with nonempty interior, the `1`-dimensional Hausdorff measure of
its boundary (its perimeter) is the integral of its support function
`h_K(θ) = sup_{z ∈ K} ⟪z, e^{iθ}⟫` over a period:
`μH[1] (frontier K) = ∫₀^{2π} h_K(θ) dθ`.

## Main results

* `Convex.hausdorffMeasure_frontier_eq_integral_supportFunction`: Cauchy's formula
  `μH[1] (frontier K) = ∫₀^{2π} h_K`.
* `Convex.integral_supportFunction_add_supportFunction_add_pi_eq`: the width form
  `∫₀^{2π} (h_K(θ) + h_K(θ + π)) dθ = 2 μH[1] (frontier K)`, where `h_K(θ) + h_K(θ + π)` is the
  width of `K` in direction `e^{iθ}`.
* `Convex.integral_width_eq_hausdorffMeasure_frontier`: the half-period form
  `∫₀^π (h_K(θ) + h_K(θ + π)) dθ = μH[1] (frontier K)`.

## Implementation notes

The boundary is traced by a closed curve `γ` (`Convex.exists_boundary_curve`), injective on
`[0, 2π)`. Its two halves `γ '' [0, π]` and `γ '' [π, 2π]` are simple arcs, so their Hausdorff
measures are their lengths (`MeasureTheory.hausdorffMeasure_image_Icc_eq_eVariationOn`); they
meet only in `γ 0` and `γ π`, a `μH[1]`-null set, and the lengths add up to the length of `γ`.
-/

open Complex MeasureTheory Set
open scoped Real

/-- **Cauchy's formula.** The perimeter `μH[1] (frontier K)` of a compact convex set `K ⊆ ℂ`
with nonempty interior is the integral of its support function over `[0, 2π]`. -/
theorem Convex.hausdorffMeasure_frontier_eq_integral_supportFunction {K : Set ℂ}
    (hK : Convex ℝ K) (hKc : IsCompact K) (hKi : (interior K).Nonempty) :
    μH[1] (frontier K) = ENNReal.ofReal (∫ θ in (0)..(2 * π), supportFunction K θ) := by
  obtain ⟨γ, hγc, hγp, hγi, hγK, hγV⟩ := hK.exists_boundary_curve hKc hKi
  have := Measure.nullSingletonClass_hausdorff ℂ one_pos
  have hπ : π ≤ 2 * π := by linarith [Real.pi_pos]
  -- Both halves of `[0, 2π]` are mapped injectively.
  have hinj₁ : InjOn γ (Icc 0 π) := hγi.mono (Icc_subset_Ico_right (by linarith [Real.pi_pos]))
  have hinj₂ : InjOn γ (Icc π (2 * π)) := by
    have key : ∀ x ∈ Icc π (2 * π), γ x = γ (2 * π) → x = 2 * π := by
      intro x hx hxy
      rcases hx.2.lt_or_eq with hlt | heq
      · rw [← zero_add (2 * π), hγp 0] at hxy
        have := hγi ⟨by linarith [Real.pi_pos, hx.1], hlt⟩
          ⟨le_rfl, by linarith [Real.pi_pos]⟩ hxy
        linarith [Real.pi_pos, hx.1]
      · exact heq
    intro x hx y hy hxy
    rcases hx.2.lt_or_eq with hx' | rfl
    · rcases hy.2.lt_or_eq with hy' | rfl
      · exact hγi ⟨by linarith [Real.pi_pos, hx.1], hx'⟩
          ⟨by linarith [Real.pi_pos, hy.1], hy'⟩ hxy
      · exact key x hx hxy
    · exact (key y hy hxy.symm).symm
  -- The two halves meet only in `γ 0` and `γ π`.
  have hdisj : AEDisjoint μH[1] (γ '' Icc 0 π) (γ '' Icc π (2 * π)) := by
    refine measure_mono_null ?_ ((Set.toFinite {γ 0, γ π}).measure_zero _)
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    rcases hy.2.lt_or_eq with hy' | rfl
    · have := hγi ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos, hy.1], hy'⟩ hxy.symm
      have hxπ : x = π := le_antisymm hx.2 (this ▸ hy.1)
      exact Or.inr (congrArg γ hxπ)
    · rw [← zero_add (2 * π), hγp 0] at hxy
      exact Or.inl hxy.symm
  have hmeas : MeasurableSet (γ '' Icc π (2 * π)) :=
    (isCompact_Icc.image hγc).isClosed.measurableSet
  rw [← hγK, ← Icc_union_Icc_eq_Icc Real.pi_pos.le hπ, image_union,
    measure_union₀ hmeas.nullMeasurableSet hdisj,
    hausdorffMeasure_image_Icc_eq_eVariationOn hγc.continuousOn hinj₁,
    hausdorffMeasure_image_Icc_eq_eVariationOn hγc.continuousOn hinj₂,
    eVariationOn.Icc_add_Icc' γ Real.pi_pos.le hπ]
  exact hγV

/-- **Cauchy's formula, width form.** For a compact convex set `K ⊆ ℂ` with nonempty interior,
the integral of the width `h_K(θ) + h_K(θ + π)` over `[0, 2π]` is twice the perimeter. -/
theorem Convex.integral_supportFunction_add_supportFunction_add_pi_eq {K : Set ℂ}
    (hK : Convex ℝ K) (hKc : IsCompact K) (hKi : (interior K).Nonempty) :
    ∫ θ in (0)..(2 * π), (supportFunction K θ + supportFunction K (θ + π)) =
      2 * (μH[1] (frontier K)).toReal := by
  obtain ⟨z, hz⟩ := hKi.mono interior_subset
  -- The width is nonnegative, hence so is `∫₀^{2π} h_K`.
  have hnn : 0 ≤ ∫ θ in (0)..(2 * π), (supportFunction K θ + supportFunction K (θ + π)) := by
    refine intervalIntegral.integral_nonneg (by positivity) fun θ _ => ?_
    have h₁ := inner_le_supportFunction hKc hz θ
    have h₂ := inner_le_supportFunction hKc hz (θ + π)
    rw [exp_ofReal_add_pi_mul_I, inner_neg_right] at h₂
    linarith
  rw [integral_supportFunction_add_supportFunction_add_pi hKc] at hnn ⊢
  rw [hK.hausdorffMeasure_frontier_eq_integral_supportFunction hKc hKi,
    ENNReal.toReal_ofReal (by linarith)]

/-- **Cauchy's formula, half-period form.** For a compact convex set `K ⊆ ℂ` with nonempty
interior, the perimeter is the integral over `[0, π]` of the width `h_K(θ) + h_K(θ + π)` of `K`
in direction `e^{iθ}`. -/
theorem Convex.integral_width_eq_hausdorffMeasure_frontier {K : Set ℂ}
    (hK : Convex ℝ K) (hKc : IsCompact K) (hKi : (interior K).Nonempty) :
    ∫ θ in (0)..π, (supportFunction K θ + supportFunction K (θ + π)) =
      (μH[1] (frontier K)).toReal := by
  have h₂ := hK.integral_supportFunction_add_supportFunction_add_pi_eq hKc hKi
  set w : ℝ → ℝ := fun θ => supportFunction K θ + supportFunction K (θ + π)
  have hc : Continuous w := (continuous_supportFunction hKc).add
    ((continuous_supportFunction hKc).comp (continuous_add_const π))
  have hw : Function.Periodic w π := fun θ => by
    simp only [w]
    rw [add_assoc, ← two_mul, periodic_supportFunction θ, add_comm]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), show 2 * π = π + π by ring, hw.intervalIntegral_add_eq π 0,
    zero_add] at h₂
  linarith
