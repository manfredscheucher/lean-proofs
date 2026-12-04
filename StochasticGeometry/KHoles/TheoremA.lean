/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.FlatLimit
import KHoles.AeSegment
import KHoles.FrameGeom
import KHoles.LipschitzNull

/-!
# Non-convex regions (a): the lower bound `liminf n⁻² EH₃(n) ≥ c(K)`

Part (a) of the theorem on non-convex regions in the follow-up paper on holes in random point sets
(in preparation). Unlike the paper, the inequality is proved under the weaker hypothesis
`volume (frontier K) = 0`:

* `le_liminf_EH_three`: for compact `K` of unit area with null frontier,
  `c(K) ≤ liminf EH K n 3 / n²`;
* `le_liminf_EH_three_of_lipschitz`: the same if `frontier K` is covered by finitely many
  Lipschitz images of `[0, 1]`.

Proof: `EH K n 3 = binom(n,2) ∫ f_n` (`EH_three_eq_in`); for a.e. pair the segment meets
`frontier K` in a null set (`ae_segment_frontier`), so in the frame of the pair
`liminf f_n ≥ 2 F(E(p₁,p₂))` (`le_liminf_gP`, `segSet_eq_frame`); Fatou and
`binom(n,2)/n² → 1/2`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KHoles

/-- `binom(n,2)/n² → 1/2`. -/
lemma tendsto_choose_two_div_sq :
    Tendsto (fun n : ℕ => (n.choose 2 : ℝ≥0∞) / (n : ℝ≥0∞) ^ 2) atTop (𝓝 2⁻¹) := by
  have hR : Tendsto (fun n : ℕ => (1 - (n : ℝ)⁻¹) / 2) atTop (𝓝 ((1 - 0) / 2)) :=
    (tendsto_const_nhds.sub tendsto_inv_atTop_nhds_zero_nat).div_const 2
  have h2 : ENNReal.ofReal ((1 - 0) / 2) = 2⁻¹ := by
    rw [sub_zero, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [← h2]
  refine (ENNReal.tendsto_ofReal hR).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← ENNReal.ofReal_natCast (n.choose 2), ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_div_of_pos (by positivity),
    Nat.cast_choose_two]
  congr 1
  field_simp

/-- A null set of parameters `s ∈ [0,1]` on the axis gives a null set of `x = ℓ s ∈ [0,ℓ]`. -/
lemma volume_axis_eq_zero {A : Set (ℝ × ℝ)} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : volume {s : ℝ | s ∈ Icc 0 1 ∧ (ℓ * s, (0 : ℝ)) ∈ A} = 0) :
    volume {x : ℝ | x ∈ Icc 0 ℓ ∧ (x, (0 : ℝ)) ∈ A} = 0 := by
  have hset : {x : ℝ | x ∈ Icc 0 ℓ ∧ (x, (0 : ℝ)) ∈ A} =
      (fun x => ℓ⁻¹ * x) ⁻¹' {s : ℝ | s ∈ Icc 0 1 ∧ (ℓ * s, (0 : ℝ)) ∈ A} := by
    ext x
    have e : ℓ * (ℓ⁻¹ * x) = x := by field_simp
    simp only [mem_preimage, mem_ofPred_eq, mem_Icc, e]
    rw [inv_mul_eq_div, le_div_iff₀ hℓ, div_le_iff₀ hℓ, zero_mul, one_mul]
  rw [hset, Real.volume_preimage_mul_left (inv_ne_zero hℓ.ne'), h, mul_zero]

/-- For a.e. pair, `liminf f_n(p₁,p₂) ≥ 2 F(E(p₁,p₂))`. -/
theorem ae_le_liminf_fN {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K)
    (hfr : volume (frontier K) = 0) :
    ∀ᵐ p ∂pairLaw K, 2 * Ffun (segSet K p.1 p.2) ≤ liminf (fun n => fN K n p) atTop := by
  filter_upwards [ae_pairLaw_ne K, ae_segment_frontier hfr] with p hne hseg
  have hℓ := eucDist_pos hne
  have hfr₀ : volume {x : ℝ | x ∈ Icc 0 (eucDist p.1 p.2) ∧
      (x, (0 : ℝ)) ∈ frontier (framePre K p.1 p.2)} = 0 := by
    rw [frontier_framePre hne]
    refine volume_axis_eq_zero hℓ ?_
    rw [← segSet_eq_frame hne]
    exact hseg
  rw [segSet_eq_frame hne]
  exact le_liminf_gP (measurableSet_framePre hKm p.1 p.2) hℓ hfr₀

/-- **The theorem on non-convex regions, part (a)**: `c(K) ≤ liminf EH₃(n) / n²` for compact `K` of
unit area whose frontier is a null set. -/
theorem le_liminf_EH_three {K : Set (ℝ × ℝ)} (hKc : IsCompact K) (hK1 : volume K = 1)
    (hfr : volume (frontier K) = 0) :
    cK K ≤ liminf (fun n : ℕ => EH K n 3 / (n : ℝ≥0∞) ^ 2) atTop := by
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hfatou : 2 * cK K ≤ liminf (fun n => ∫⁻ p, fN K n p ∂pairLaw K) atTop :=
    calc 2 * cK K = ∫⁻ p, 2 * Ffun (segSet K p.1 p.2) ∂pairLaw K := by
          rw [cK, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      _ ≤ ∫⁻ p, liminf (fun n => fN K n p) atTop ∂pairLaw K :=
          lintegral_mono_ae (ae_le_liminf_fN hKm hfr)
      _ ≤ liminf (fun n => ∫⁻ p, fN K n p ∂pairLaw K) atTop :=
          lintegral_liminf_le' fun n => (measurable_fN hKm n).aemeasurable
  calc cK K = 2⁻¹ * (2 * cK K) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ liminf (fun n : ℕ => (n.choose 2 : ℝ≥0∞) / (n : ℝ≥0∞) ^ 2) atTop *
          liminf (fun n => ∫⁻ p, fN K n p ∂pairLaw K) atTop := by
        rw [tendsto_choose_two_div_sq.liminf_eq]
        gcongr
    _ ≤ liminf ((fun n : ℕ => (n.choose 2 : ℝ≥0∞) / (n : ℝ≥0∞) ^ 2) *
          fun n => ∫⁻ p, fN K n p ∂pairLaw K) atTop := ENNReal.le_liminf_mul
    _ = liminf (fun n : ℕ => EH K n 3 / (n : ℝ≥0∞) ^ 2) atTop := by
        refine liminf_congr ?_
        filter_upwards [eventually_ge_atTop 3] with n hn
        rw [Pi.mul_apply, EH_three_eq_in hKm hK1 hn, div_eq_mul_inv, div_eq_mul_inv,
          mul_right_comm]

/-- Part (a) of the theorem on non-convex regions when `frontier K` lies in finitely many Lipschitz
curves (e.g. rectifiable curves parametrised by arc length). -/
theorem le_liminf_EH_three_of_lipschitz {K : Set (ℝ × ℝ)} (hKc : IsCompact K)
    (hK1 : volume K = 1) {ι : Type*} [Fintype ι] (γ : ι → ℝ → ℝ × ℝ) (L : ι → ℝ≥0)
    (hγ : ∀ i, LipschitzOnWith (L i) (γ i) (Icc 0 1))
    (hfr : frontier K ⊆ ⋃ i, γ i '' Icc 0 1) :
    cK K ≤ liminf (fun n : ℕ => EH K n 3 / (n : ℝ≥0∞) ^ 2) atTop :=
  le_liminf_EH_three hKc hK1 (volume_eq_zero_of_subset_lipschitz γ L hγ hfr)

end KHoles
