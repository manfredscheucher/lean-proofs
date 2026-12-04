/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.TheoremA
import KHoles.CanonBound
import KHoles.DomIntegrable
import KHoles.SegDiffBall

/-!
# Non-convex regions (b): `n⁻² EH₃(n) → c(K)` for a convex body minus a disk

Part (b) of the theorem on non-convex regions in the follow-up paper on holes in random point sets
(in preparation) (subsection "A convex body minus a disk"). Unlike the paper (`f_n ≤ 112 + R_n` with
`E[R_n] → 0`), it is proved by dominated convergence:

* `volume_frontier_diff_ball`: the frontier of `C \ U` is a null set;
* `ae_tendsto_fN`: for a.e. pair, `f_n(p₁,p₂) → 2 F(E(p₁,p₂))` (`tendsto_gP` in the frame of
  the pair);
* `ae_fN_le`: for a.e. pair and `n ≥ 4`, `f_n ≤ G = B (1 + ℓ^{-3/2} + (δ₁δ₂)^{-3/4})`
  (`canon_bound_le_ball` in the frame of the pair), and `∫ G < ∞` (`lintegral_dom_lt_top`);
* `tendsto_EH_three_diff_ball`: `EH₃(n)/n² → c(C \ U)` and `c(C \ U) ≤ 4`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KHoles

/-- The frontier of `C \ U` (`C` convex, `U` an open disk) is a null set. -/
lemma volume_frontier_diff_ball {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (z : ℝ × ℝ) (r : ℝ) :
    volume (frontier (C \ eucBall z r)) = 0 := by
  have hsph : volume {x : ℝ × ℝ | sqDist 1 x z = r ^ 2} = 0 := by
    refine measure_mono_null (fun x hx => ?_) (volume_quad_eq_zero (A := 1) (B := -2 * z.1)
      (C := -2 * z.2) (D := z.1 ^ 2 + z.2 ^ 2 - r ^ 2) (Or.inl one_ne_zero))
    simp only [mem_ofPred_eq, sqDist] at hx ⊢
    linear_combination hx
  have hB : frontier (eucBall z r) ⊆ {x | sqDist 1 x z = r ^ 2} :=
    frontier_lt_subset_eq (by unfold sqDist; fun_prop) continuous_const
  rw [sdiff_eq]
  refine measure_mono_null ((frontier_inter_subset _ _).trans ?_)
    (measure_union_null (hC.addHaar_frontier volume) hsph)
  rintro x (⟨hx, -⟩ | ⟨-, hx⟩)
  · exact Or.inl hx
  · rw [frontier_compl] at hx
    exact Or.inr (hB hx)

/-- For a.e. pair, `f_n(p₁,p₂) → 2 F(E(p₁,p₂))`. -/
theorem ae_tendsto_fN {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K)
    (hfr : volume (frontier K) = 0) :
    ∀ᵐ p ∂pairLaw K, Tendsto (fun n => fN K n p) atTop (𝓝 (2 * Ffun (segSet K p.1 p.2))) := by
  filter_upwards [ae_pairLaw_ne K, ae_segment_frontier hfr, ae_pairLaw_interior hKm hfr]
    with p hne hseg hint
  have hℓ := eucDist_pos hne
  have hfr₀ : volume {x : ℝ | x ∈ Icc 0 (eucDist p.1 p.2) ∧
      (x, (0 : ℝ)) ∈ frontier (framePre K p.1 p.2)} = 0 := by
    rw [frontier_framePre hne]
    refine volume_axis_eq_zero hℓ ?_
    rw [← segSet_eq_frame hne]
    exact hseg
  rw [segSet_eq_frame hne]
  exact tendsto_gP (measurableSet_framePre hKm p.1 p.2) hℓ hfr₀
    (by rw [interior_framePre hne, mem_framePre, rframe_zero]; exact hint.1)
    (by rw [interior_framePre hne, mem_framePre, rframe_ell hne]; exact hint.2)

/-- Domination: for a.e. pair of `C \ U` and `n ≥ 4`,
`f_n ≤ Bcanon r Δ CK (1 + ℓ^{-3/2} + (δ₁δ₂)^{-3/4})`, `δᵢ = |pᵢ - z| - r`. -/
theorem ae_fN_le {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (hCm : MeasurableSet C) {z : ℝ × ℝ}
    {r Δ CK : ℝ} (hr : 0 < r) (hΔ : DiamLE C Δ) (hLB : LayerBound (C \ eucBall z r) CK)
    (hCK : 0 ≤ CK) :
    ∀ᵐ p ∂pairLaw (C \ eucBall z r), ∀ n, 4 ≤ n →
      fN (C \ eucBall z r) n p ≤ ENNReal.ofReal (Bcanon r Δ CK *
        (1 + eucDist p.1 p.2 ^ (-(3 / 2 : ℝ)) + ((Real.sqrt (sqDist 1 p.1 z) - r) *
          (Real.sqrt (sqDist 1 p.2 z) - r)) ^ (-(3 / 4 : ℝ)))) := by
  set K := C \ eucBall z r with hK
  have hKm : MeasurableSet K := hCm.diff (measurableSet_eucBall z r)
  filter_upwards [ae_pairLaw_ne K, ae_pairLaw_mem hKm, ae_pairLaw_not_sphere K z r]
    with p hne hmem hsph n hn
  obtain ⟨c, hc, hc0, hcℓ⟩ := exists_framePre_eucBall hne z r
  have hout : ∀ x ∈ K, sqDist 1 x z ≠ r ^ 2 → r ^ 2 < sqDist 1 x z :=
    fun x hx hx' => lt_of_le_of_ne (not_lt.1 hx.2) hx'.symm
  have hd0 : r ^ 2 < sqDist 1 (0, 0) c := by
    rw [sqDist_comm, hc0, sqDist_comm]; exact hout _ hmem.1 hsph.1
  have hdℓ : r ^ 2 < sqDist 1 (eucDist p.1 p.2, 0) c := by
    rw [sqDist_comm, hcℓ, sqDist_comm]; exact hout _ hmem.2 hsph.2
  have hK₀ : framePre K p.1 p.2 = framePre C p.1 p.2 \ eucBall c r := by rw [framePre_diff, hc]
  have hΔK : DiamLE K Δ := fun a ha b hb => hΔ a ha.1 b hb.1
  have h := canon_bound_le_ball (C₀ := framePre C p.1 p.2) (eucDist_pos hne)
    (convex_framePre hC _ _) (measurableSet_framePre hCm _ _)
    (by rw [mem_framePre, rframe_zero]; exact hmem.1.1)
    (by rw [mem_framePre, rframe_ell hne]; exact hmem.2.1) hr hd0 hdℓ
    (hK₀ ▸ diamLE_framePre hne hΔK) (hK₀ ▸ hLB.framePre hne)
    hCK hn
  rw [← hK₀, sqDist_comm 1 (0, 0) c, hc0, sqDist_comm 1 _ c, hcℓ, sqDist_comm 1 z,
    sqDist_comm 1 z] at h
  exact h

/-- **The theorem on non-convex regions, part (b)**: for a convex body `C` and an open disk
`U = eucBall z r` with `area(C \ U) = 1`, `EH₃(n)/n² → c(C \ U)`, and `c(C \ U) ≤ 4`. -/
theorem tendsto_EH_three_diff_ball {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (hCc : IsCompact C)
    {z : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hK1 : volume (C \ eucBall z r) = 1) :
    Tendsto (fun n : ℕ => EH (C \ eucBall z r) n 3 / (n : ℝ≥0∞) ^ 2) atTop
      (𝓝 (cK (C \ eucBall z r))) ∧ cK (C \ eucBall z r) ≤ 4 := by
  set K := C \ eucBall z r with hK
  have hcK : cK K ≤ 4 := cK_diff_ball_le_four hC hK1
  refine ⟨?_, hcK⟩
  have hCm : MeasurableSet C := hCc.isClosed.measurableSet
  have hKm : MeasurableSet K := hCm.diff (measurableSet_eucBall z r)
  obtain ⟨Δ, -, hΔ⟩ := exists_diamLE_of_isCompact hCc
  obtain ⟨CK, hCK, hLB⟩ := exists_layerBound_diff_ball hC hCc hr (z := z)
  set G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun p => ENNReal.ofReal (Bcanon r Δ CK) *
    ENNReal.ofReal (1 + eucDist p.1 p.2 ^ (-(3 / 2 : ℝ)) + ((Real.sqrt (sqDist 1 p.1 z) - r) *
      (Real.sqrt (sqDist 1 p.2 z) - r)) ^ (-(3 / 4 : ℝ))) with hG
  have hB : 0 ≤ Bcanon r Δ CK :=
    mul_nonneg zero_le_two (add_nonneg (Bmiss_nonneg hr.le hCK) (Bcross_nonneg hr.le hCK))
  -- dominated convergence for `∫ f_n`
  have hint : Tendsto (fun n => ∫⁻ p, fN K n p ∂pairLaw K) atTop
      (𝓝 (∫⁻ p, 2 * Ffun (segSet K p.1 p.2) ∂pairLaw K)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence G
      (Eventually.of_forall fun n => measurable_fN hKm n) ?_ ?_
      (ae_tendsto_fN hKm (volume_frontier_diff_ball hC z r))
    · filter_upwards [eventually_ge_atTop 4] with n hn
      filter_upwards [ae_fN_le hC hCm hr hΔ hLB hCK] with p hp
      exact (hp n hn).trans_eq (ENNReal.ofReal_mul hB)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_dom_lt_top hCc hr).ne
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top] at hint
  have hlim := ENNReal.Tendsto.mul tendsto_choose_two_div_sq
    (Or.inl (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)) hint
    (Or.inr (ENNReal.inv_ne_top.2 two_ne_zero))
  rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [EH_three_eq_in hKm hK1 hn, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

end KHoles
