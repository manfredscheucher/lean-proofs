/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.PolyPsiAux

/-!
# `Ψ_K` for convex polygons

The asymptotics of `Ψ_K` in the proof of the theorem on polygons (Section "Polygons" of the
follow-up paper on holes in random point sets (in preparation)),
`Ψ_K(z) = (3r/4) ln²(1/z) + O(ln(1/z))` on `(0, 1/2]` and `Ψ_K = O(1)` on `[1/2, 1]`.
Conventions as in `PolyGeom.lean` (direction `φ`, chord direction `θ = φ - π/2`).

The estimates are organised slightly differently from the paper (same ideas, explicit bounds):

* `IsPolygon.PsiK_eq_sum`: `Ψ_K(z) = ∑_{k<r} ∫_{α k}^{α (k+1)} ψ_φ(z) dφ` (periodicity in `φ`).
* The model of the main term `(3/4) m_φ ln₊(Q_φ/(16z))` near both ends of the arc is
  `(3/4)(β'⁻¹ ln₊(β'/z) + β''⁻¹ ln₊(β''/z))` (`endModel`), with
  `∫₀^G β⁻¹ ln₊(β/z) dβ = ln₊²(G/z)/2` (`integral_endModel`). The pointwise error
  (`IsPolygon.exists_abs_main_sub_model_le`) uses `m_φ = 1/β' + O(1)` (`abs_cot_add_cot_sub_inv_le`)
  and `Q_φ ≍ β'` (`ln(Q_φ/(16z)) = ln(β'/z) + O(1)`) near the end `β' ≤ β''`; the shift by `O(1)`
  inside `ln₊` costs `C₀ / max(β', z e^{-C₀})` (`abs_end_sub_le`), which integrates to `O(L)`.
* The error `O(1 + 1/δ(φ))` of the lemma on ends of chords where `δ ≥ z`, and its first bound
  (`|ψ_φ(z)| ≤ μ_max²/z`) where `δ < z`, are both bounded by a multiple of
  `1/max(δ(φ), z) ≤ deltaSum` (`IsPolygon.inv_max_polyDelta_le`), a finite sum of
  `1/max(|φ - e|, z)` over the points `e` of `E` (and translates by `2πn`), each of which
  integrates to `O(L)` (`integral_inv_max_le`).
* `IsPolygon.exists_abs_integral_arc_sub_le`: every arc contributes `(3/4)L² + O(1 + L)`.
* Final statements: `IsPolygon.exists_abs_PsiK_sub_le` (`|Ψ_K(z) - (3r/4) ln² z| ≤ b(1 - ln z)`
  on `(0, 1/2]`) and `IsPolygon.exists_abs_PsiK_le` (`|Ψ_K| ≤ b` on `[1/2, 1]`).
-/

open MeasureTheory Set Real

namespace KHoles

namespace IsPolygon

variable {r : ℕ} {α hp : ℕ → ℝ}

lemma intervalIntegrable_psiEnd (hP : IsPolygon r α hp) {z : ℝ} (hz : 0 < z) (a b : ℝ) :
    IntervalIntegrable (fun φ => psiEnd (polyOf r α hp) (φ - π / 2) z) volume a b := by
  have h := ((integrableOn_psiEnd (convex_polyOf r α hp) hP.isCompact hz
    (s := uIcc (a - π / 2) (b - π / 2))
    isCompact_uIcc.measure_lt_top.ne).intervalIntegrable).comp_sub_right (π / 2)
  simpa using h

/-- `Ψ_K(z) = ∑_{k<r} ∫_{α k}^{α (k+1)} ψ_φ(z) dφ`. -/
theorem PsiK_eq_sum (hP : IsPolygon r α hp) {z : ℝ} (hz : 0 < z) :
    PsiK (polyOf r α hp) z =
      ∑ k ∈ Finset.range r, ∫ φ in α k..α (k + 1), psiEnd (polyOf r α hp) (φ - π / 2) z := by
  have hper : Function.Periodic (fun φ => psiEnd (polyOf r α hp) (φ - π / 2) z) (2 * π) := by
    intro φ
    have h := psiEnd_add_int_mul (polyOf r α hp) (φ - π / 2) z 1
    rw [Int.cast_one, one_mul] at h
    simp only
    rw [show φ + 2 * π - π / 2 = φ - π / 2 + 2 * π by ring]
    exact h
  have h2 : α r = α 0 + 2 * π := by simpa using hP.shift_α 0
  rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
      hP.intervalIntegrable_psiEnd hz _ _, h2, hper.intervalIntegral_add_eq (α 0) (-(π / 2)),
    PsiK_eq_psiEnd (convex_polyOf r α hp) hP.isCompact hz, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]),
    intervalIntegral.integral_comp_sub_right (fun θ => psiEnd (polyOf r α hp) θ z) (π / 2),
    show -(π / 2) - π / 2 = -π by ring, show -(π / 2) + 2 * π - π / 2 = π by ring]

/-- Every normal arc contributes `(3/4) ln² z + O(1 - ln z)` to `Ψ_K(z)`. -/
theorem exists_abs_integral_arc_sub_le (hP : IsPolygon r α hp)
    (hK1 : volume (polyOf r α hp) = 1) {k : ℕ} (hk : k < r) :
    ∃ B, ∀ z ∈ Ioc (0 : ℝ) (1 / 2),
      |(∫ φ in α k..α (k + 1), psiEnd (polyOf r α hp) (φ - π / 2) z) - 3 / 4 * log z ^ 2| ≤
        B * (1 - log z) := by
  obtain ⟨C, hC, hCb⟩ := hP.abs_psiEnd_sub_main_le
  obtain ⟨M, hM, hMb⟩ := exists_chordMax_le hP.isCompact
  obtain ⟨A, C₀, hA, hC₀, hAb⟩ := hP.exists_abs_main_sub_model_le hK1 hk
  have hG0 : 0 < α (k + 1) - α k := sub_pos.mpr (hP.gap_pos k)
  have hGπ : α (k + 1) - α k < π := hP.gap_lt k
  have hα0 : α 0 ≤ α k := hP.α_mono (Nat.zero_le k)
  have hαr : α (k + 1) ≤ α 0 + 2 * π := hP.α_le_add_two_pi hk
  have hπ := pi_gt_three
  have hlπ : 0 ≤ log π := log_nonneg (by linarith)
  have hl10 : 0 ≤ log (10 * π) := log_nonneg (by linarith)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = r * (Finset.Icc (-2 : ℤ) 2).card := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  obtain ⟨c₄, hc₄⟩ : ∃ c₄ : ℝ, c₄ = C + M ^ 2 + 3 / 2 := ⟨_, rfl⟩
  have hc₄0 : 0 ≤ c₄ := by rw [hc₄]; positivity
  have hc₄C : C ≤ c₄ := by rw [hc₄]; nlinarith [sq_nonneg M]
  obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = c₄ * (α (k + 1) - α k) + 3 / 2 * log π +
      4 * c₄ * N * (1 + log (10 * π)) + 3 * C₀ * (1 + log π + C₀) := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q : ℝ, Q = 3 / 4 * A * (α (k + 1) - α k) + 3 / 2 + 4 * c₄ * N + 3 * C₀ :=
    ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : ℝ,
      D = 3 / 4 * (log (α (k + 1) - α k) ^ 2 + 2 * |log (α (k + 1) - α k)|) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    have := mul_nonneg hc₄0 hG0.le
    have := mul_nonneg (mul_nonneg hc₄0 hN0) (by linarith : 0 ≤ 1 + log (10 * π))
    have := mul_nonneg hC₀ (by linarith : 0 ≤ 1 + log π + C₀)
    rw [hPd]
    linarith
  have hQ0 : 0 ≤ Q := by
    have := mul_nonneg hA hG0.le
    have := mul_nonneg hc₄0 hN0
    rw [hQd]
    linarith
  refine ⟨P + Q + D, fun z hz => ?_⟩
  obtain ⟨hz0, hz2⟩ := hz
  have hz1 : z ≤ 1 := by linarith
  have hL : 0 ≤ -log z := neg_nonneg.mpr (log_nonpos hz0.le hz1)
  have hz' : 0 < z * exp (-C₀) := by positivity
  have hz'π : z * exp (-C₀) ≤ π := by
    have : exp (-C₀) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    nlinarith
  -- the model `M₀` and its integral
  have h1 := (intervalIntegrable_endModel hz0 hG0.le).comp_sub_right (α k)
  have h2 := ((intervalIntegrable_endModel hz0 hG0.le).comp_sub_left (α (k + 1))).symm
  simp only [zero_add, sub_add_cancel, sub_zero, sub_sub_cancel] at h1 h2
  have hM0I := (h1.add h2).const_mul (3 / 4)
  have hM0 : ∫ φ in α k..α (k + 1), 3 / 4 * (endModel z (φ - α k) + endModel z (α (k + 1) - φ)) =
      3 / 4 * max (log ((α (k + 1) - α k) / z)) 0 ^ 2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_comp_sub_right (endModel z) (α k),
      intervalIntegral.integral_comp_sub_left (endModel z) (α (k + 1)), sub_self, sub_self,
      integral_endModel hz0 hG0]
    ring
  -- the pointwise bound
  have hpt : ∀ φ ∈ Ioo (α k) (α (k + 1)),
      |psiEnd (polyOf r α hp) (φ - π / 2) z -
          3 / 4 * (endModel z (φ - α k) + endModel z (α (k + 1) - φ))| ≤
        (c₄ + 3 / 4 * (A * (-log z) + 2 / (α (k + 1) - α k) * (log π - log z))) +
          c₄ * deltaSum r α z φ +
          3 / 4 * C₀ * (1 / max |φ - α k| (z * exp (-C₀)) +
            1 / max |φ - α (k + 1)| (z * exp (-C₀))) := by
    intro φ hφ
    have hS := hP.inv_max_polyDelta_le hz0 (hα0.trans hφ.1.le) (hφ.2.le.trans hαr)
    have hS0 := deltaSum_nonneg (r := r) (α := α) hz0 φ
    have hmain := hAb φ hφ z hz0 hz1
    have hCI := mul_nonneg hC₀ (add_nonneg (inv_max_nonneg hz' |φ - α k|)
      (inv_max_nonneg hz' |φ - α (k + 1)|))
    have hAL := mul_nonneg hA hL
    have hGL : 0 ≤ 2 / (α (k + 1) - α k) * (log π - log z) :=
      mul_nonneg (by positivity) (by linarith)
    have he₁ := endModel_nonneg (z := z) (sub_pos.mpr hφ.1).le
    have he₁' := endModel_le hz0 (sub_pos.mpr hφ.1).le
    have he₂ := endModel_nonneg (z := z) (sub_pos.mpr hφ.2).le
    have he₂' := endModel_le hz0 (sub_pos.mpr hφ.2).le
    rcases le_or_gt z (polyDelta r α φ) with hδ | hδ
    · -- `δ ≥ z`: the lemma on ends of chords
      have hlem := hCb k hk φ hφ (hz0.trans_le hδ) z hz0
      rw [max_eq_left hδ] at hS
      have h1 : C * (1 + 1 / polyDelta r α φ) ≤ C + C * deltaSum r α z φ := by
        have := mul_le_mul_of_nonneg_left hS hC.le
        linarith
      have h2 : C * deltaSum r α z φ ≤ c₄ * deltaSum r α z φ :=
        mul_le_mul_of_nonneg_right hc₄C hS0
      rw [abs_le] at hlem hmain ⊢
      constructor <;> linarith [hlem.1, hlem.2, hmain.1, hmain.2]
    · -- `δ < z`: the first bound of the lemma on ends of chords
      rw [max_eq_right hδ.le] at hS
      have hg := abs_psiEnd_le hP.isCompact (φ - π / 2) hz0
      have hμ : chordMax (polyOf r α hp) (φ - π / 2) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (chordMax_nonneg hP.isCompact _) (hMb _) 2
      have h1 : chordMax (polyOf r α hp) (φ - π / 2) ^ 2 / z ≤ M ^ 2 * deltaSum r α z φ :=
        calc _ ≤ M ^ 2 / z := div_le_div_of_nonneg_right hμ hz0.le
          _ = M ^ 2 * (1 / z) := by ring
          _ ≤ M ^ 2 * deltaSum r α z φ := mul_le_mul_of_nonneg_left hS (sq_nonneg M)
      have h3 : c₄ * deltaSum r α z φ = C * deltaSum r α z φ + M ^ 2 * deltaSum r α z φ +
          3 / 2 * deltaSum r α z φ := by
        rw [hc₄]
        ring
      have h4 := mul_nonneg hC.le hS0
      rw [abs_le] at hg ⊢
      constructor <;> linarith [hg.1, hg.2]
  -- integrate the pointwise bound
  have hFc : Continuous fun φ =>
      (c₄ + 3 / 4 * (A * (-log z) + 2 / (α (k + 1) - α k) * (log π - log z))) +
        c₄ * deltaSum r α z φ + 3 / 4 * C₀ * (1 / max |φ - α k| (z * exp (-C₀)) +
          1 / max |φ - α (k + 1)| (z * exp (-C₀))) :=
    (continuous_const.add (continuous_const.mul (continuous_deltaSum hz0))).add
      (continuous_const.mul ((continuous_inv_max hz' _).add (continuous_inv_max hz' _)))
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ α (k + 1) := by
    rw [ae_iff]
    simp
  have hdiff := intervalIntegral.norm_integral_le_of_norm_le (hP.gap_pos k).le
    (f := fun φ => psiEnd (polyOf r α hp) (φ - π / 2) z -
      3 / 4 * (endModel z (φ - α k) + endModel z (α (k + 1) - φ)))
    (by
      filter_upwards [hne] with t ht hmem
      rw [Real.norm_eq_abs]
      exact hpt t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩)
    (hFc.intervalIntegrable _ _)
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub (hP.intervalIntegrable_psiEnd hz0 _ _) hM0I,
    hM0] at hdiff
  have hci := fun c => continuous_inv_max hz' c
  rw [intervalIntegral.integral_add ?_ ?_, intervalIntegral.integral_add ?_ ?_,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add ?_ ?_] at hdiff
  all_goals try first
    | exact (hci _).intervalIntegrable _ _
    | exact continuous_const.intervalIntegrable _ _
    | exact (continuous_const.mul (continuous_deltaSum hz0)).intervalIntegrable _ _
    | exact (continuous_const.add (continuous_const.mul (continuous_deltaSum hz0))).intervalIntegrable
        _ _
    | exact (continuous_const.mul ((hci _).add (hci _))).intervalIntegrable _ _
  -- the bounds of the three integrals
  have hS := hP.integral_deltaSum_le hz0 hz1 hα0 (hP.gap_pos k).le hαr
  rw [← hN, log_div (by positivity) hz0.ne'] at hS
  have hI1 := integral_inv_max_le (a := α k) (b := α (k + 1)) (c := α k) hz' hz'π
    (hP.gap_pos k).le (by linarith) (by linarith)
  have hI2 := integral_inv_max_le (a := α k) (b := α (k + 1)) (c := α (k + 1)) hz' hz'π
    (hP.gap_pos k).le (by linarith) (by linarith)
  rw [log_div pi_pos.ne' hz'.ne', log_mul hz0.ne' (exp_pos _).ne', log_exp] at hI1 hI2
  have hcS := mul_le_mul_of_nonneg_left hS hc₄0
  have hcI := mul_le_mul_of_nonneg_left (add_le_add hI1 hI2) (by positivity : (0 : ℝ) ≤ 3 / 4 * C₀)
  have hGG : 2 / (α (k + 1) - α k) * (log π - log z) * (α (k + 1) - α k) =
      2 * (log π - log z) := by
    field_simp
  have hint : (c₄ + 3 / 4 * (A * (-log z) + 2 / (α (k + 1) - α k) * (log π - log z))) *
      (α (k + 1) - α k) = c₄ * (α (k + 1) - α k) + 3 / 4 * A * (α (k + 1) - α k) * (-log z) +
        3 / 2 * (log π - log z) := by
    linear_combination 3 / 4 * hGG
  have hF : (c₄ + 3 / 4 * (A * (-log z) + 2 / (α (k + 1) - α k) * (log π - log z))) *
      (α (k + 1) - α k) + c₄ * (∫ φ in α k..α (k + 1), deltaSum r α z φ) +
      3 / 4 * C₀ * ((∫ φ in α k..α (k + 1), 1 / max |φ - α k| (z * exp (-C₀))) +
        ∫ φ in α k..α (k + 1), 1 / max |φ - α (k + 1)| (z * exp (-C₀))) ≤ P + Q * (-log z) := by
    rw [hPd, hQd]
    linarith [hcS, hcI, hint]
  have hsq := abs_max_log_sq_sub_le hG0 hz0 hz1
  have hDs : D * (1 - log z) = 3 / 4 * ((log (α (k + 1) - α k) ^ 2 +
      2 * |log (α (k + 1) - α k)|) * (1 - log z)) := by
    rw [hDd]
    ring
  have hPL := mul_nonneg hP0 hL
  rw [abs_le] at hdiff hsq ⊢
  constructor <;> linarith [hdiff.1, hdiff.2, hsq.1, hsq.2, hF, hDs, hPL, hQ0]

/-- `Ψ_K(z) = (3r/4) ln² z + O(1 - ln z)` on `(0, 1/2]`. -/
theorem exists_abs_PsiK_sub_le (hP : IsPolygon r α hp) (hK1 : volume (polyOf r α hp) = 1) :
    ∃ b, ∀ z ∈ Ioc (0 : ℝ) (1 / 2),
      |PsiK (polyOf r α hp) z - 3 * r / 4 * log z ^ 2| ≤ b * (1 - log z) := by
  have hex : ∀ k, ∃ B, k < r → ∀ z ∈ Ioc (0 : ℝ) (1 / 2),
      |(∫ φ in α k..α (k + 1), psiEnd (polyOf r α hp) (φ - π / 2) z) - 3 / 4 * log z ^ 2| ≤
        B * (1 - log z) := by
    intro k
    by_cases hk : k < r
    · obtain ⟨B, hB⟩ := hP.exists_abs_integral_arc_sub_le hK1 hk
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose B hB using hex
  refine ⟨∑ k ∈ Finset.range r, B k, fun z hz => ?_⟩
  have hsum : 3 * r / 4 * log z ^ 2 = ∑ k ∈ Finset.range r, 3 / 4 * log z ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hP.PsiK_eq_sum hz.1, hsum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k hk => hB k (Finset.mem_range.mp hk) z hz)

/-- `Ψ_K` is bounded on `[1/2, 1]` (first bound of the lemma on ends of chords). -/
theorem exists_abs_PsiK_le (hP : IsPolygon r α hp) :
    ∃ b, ∀ z ∈ Icc (1 / 2 : ℝ) 1, |PsiK (polyOf r α hp) z| ≤ b := by
  obtain ⟨M, hM, hMb⟩ := exists_chordMax_le hP.isCompact
  refine ⟨2 * M ^ 2 * |π - -π|, fun z hz => ?_⟩
  have hz0 : 0 < z := by linarith [hz.1]
  rw [PsiK_eq_psiEnd (convex_polyOf r α hp) hP.isCompact hz0, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]), ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
  rw [Real.norm_eq_abs]
  have hμ : chordMax (polyOf r α hp) θ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (chordMax_nonneg hP.isCompact _) (hMb _) 2
  calc |psiEnd (polyOf r α hp) θ z| ≤ chordMax (polyOf r α hp) θ ^ 2 / z :=
        abs_psiEnd_le hP.isCompact θ hz0
    _ ≤ M ^ 2 / z := div_le_div_of_nonneg_right hμ hz0.le
    _ ≤ 2 * M ^ 2 := by
        rw [div_le_iff₀ hz0]
        nlinarith [hz.1, sq_nonneg M]

end IsPolygon

end KHoles

