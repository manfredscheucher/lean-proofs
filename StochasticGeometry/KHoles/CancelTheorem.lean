/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.LensCancel
import KHoles.DistPerim
import KHoles.PerimCauchy
import KHoles.SmoothTheorem
import KHoles.PolyTheorem

/-!
# Cancellation of the perimeter terms

The remark on the cancellation of the perimeter terms of the follow-up paper on holes in random
point sets (in preparation). For a convex body `K` of
area one, with `per(K) = perim K = H¹(∂K)`:

* `rem_cancel_DL`: `D_L(n) = (8π²/3) n - 3√(2π) c₂ per(K) n^{1/2} + O(ln n)`.
  Proof: the refined distance law `Pr[ℓ ≤ s] = π s² - (1/3)(∫_0^{2π} |I_θ|) s³ + O(min(s⁴, s³))`
  (`pairLaw_sqDist_le_perim`), Cauchy's formula `∫_0^{2π} |I_θ| dθ = 2 per(K)`
  (`integral_Ilen_eq_two_perim`, proved from `μH[1]`, see `MathlibCandidates/`), and the lens
  integrals (`DL_expand_of_pairLaw`).
* `rem_cancel_DB_smooth`, `rem_cancel_DB_poly`: since `D^K(n) = D_L(n) + D_B(n)` (`Dfct_eq`) and
  `D^K(n) = (8π²/3) n - E(n)`, the theorems on smooth bodies and on polygons give
  `D_B(n) = 3√(2π) c₂ per(K) n^{1/2} - C_ap ap(K) n^{1/3} + o(n^{1/3})` and
  `D_B(n) = 3√(2π) c₂ per(K) n^{1/2} - 4r ln² n + O(ln n)`.
-/

open MeasureTheory Set Filter Real Topology
open scoped ENNReal

namespace KHoles

variable {K : Set (ℝ × ℝ)}

/-- **Cancellation remark.** `D_L(n) = (8π²/3) n - 3√(2π) c₂ per(K) √n + O(ln n)`. -/
theorem rem_cancel_DL (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      |(DL K n).toReal - (8 * π ^ 2 / 3 * n - 3 * √(2 * π) * c2 * perim K * √n)| ≤
        C * log n := by
  obtain ⟨C, hC⟩ := pairLaw_sqDist_le_perim hK hKc hK1
  have hI := integral_Ilen_eq_two_perim hK hKc hK1
  have hper : 0 ≤ perim K := ENNReal.toReal_nonneg
  obtain ⟨C', hC'⟩ := DL_expand_of_pairLaw hK hKc.isClosed.measurableSet hK1
    (a := 2 / 3 * perim K) (C := max C 0) (by positivity) (le_max_right _ _) fun s hs => by
      have h := hC s hs
      rw [hI] at h
      refine (le_of_eq_of_le ?_ h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity))
      congr 2
      ring
  refine ⟨C', fun n hn => le_of_eq_of_le ?_ (hC' n hn)⟩
  congr 3
  ring

/-- `D^K(n) = (8π²/3) n - E(n)`. -/
theorem Dfct_eq_sub_Eerr (K : Set (ℝ × ℝ)) (n : ℕ) :
    Dfct K n = 8 * π ^ 2 / 3 * n - Eerr K n := by
  rw [Dfct, Eerr, Nat.cast_choose_two]
  ring

/-- `D_B(n) = 3√(2π) c₂ per(K) √n - E(n) + O(ln n)`. -/
theorem DB_sub_le (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      |(DB K n).toReal - (3 * √(2 * π) * c2 * perim K * √n - Eerr K n)| ≤ C * log n := by
  obtain ⟨C, hC⟩ := rem_cancel_DL hK hKc hK1
  refine ⟨C, fun n hn => ?_⟩
  have h := Dfct_eq hK hKc.isClosed.measurableSet hK1 hn
  rw [Dfct_eq_sub_Eerr] at h
  refine le_of_eq_of_le ?_ (hC n hn)
  rw [← abs_neg]
  congr 1
  linarith

/-- **Cancellation remark, smooth case.**
`D_B(n) = 3√(2π) c₂ per(K) n^{1/2} - C_ap ap(K) n^{1/3} + o(n^{1/3})`. -/
theorem rem_cancel_DB_smooth {f : ℝ → ℝ} (hs : SmoothSupport f) (hK1 : volume (bodyOf f) = 1) :
    Tendsto (fun n : ℕ => ((DB (bodyOf f) n).toReal -
        (3 * √(2 * π) * c2 * perim (bodyOf f) * √n - Cap * affPerim f * (n : ℝ) ^ (1 / 3 : ℝ))) /
        (n : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := DB_sub_le (convex_bodyOf f) (isCompact_bodyOf f) hK1
  have hlog : Tendsto (fun n : ℕ => |C| * log n / (n : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    have := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul |C|
    simpa [Function.comp_def, mul_div_assoc] using this
  have hpos : ∀ n : ℕ, 1 ≤ n → (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := fun n hn =>
    rpow_pos_of_pos (by exact_mod_cast hn) _
  have hE : Tendsto (fun n : ℕ => |Cap * affPerim f * (n : ℝ) ^ (1 / 3 : ℝ) - Eerr (bodyOf f) n| /
      (n : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := Cap * affPerim f)).sub (thm_smooth_moreover hs hK1)).abs
    rw [sub_self, abs_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hm := hpos n hn
    rw [eq_div_iff hm.ne']
    calc |Cap * affPerim f - Eerr (bodyOf f) n / (n : ℝ) ^ (1 / 3 : ℝ)| * (n : ℝ) ^ (1 / 3 : ℝ)
        = |(Cap * affPerim f - Eerr (bodyOf f) n / (n : ℝ) ^ (1 / 3 : ℝ)) *
            (n : ℝ) ^ (1 / 3 : ℝ)| := by rw [abs_mul, abs_of_pos hm]
      _ = _ := by
        congr 1
        field_simp
  have hB := hlog.add hE
  rw [zero_add] at hB
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hm := hpos n (by omega)
  set m := (n : ℝ) ^ (1 / 3 : ℝ)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hm, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hm.le
  calc |(DB (bodyOf f) n).toReal -
        (3 * √(2 * π) * c2 * perim (bodyOf f) * √n - Cap * affPerim f * m)|
      ≤ |(DB (bodyOf f) n).toReal -
          (3 * √(2 * π) * c2 * perim (bodyOf f) * √n - Eerr (bodyOf f) n)| +
        |Cap * affPerim f * m - Eerr (bodyOf f) n| := by
        refine le_of_eq_of_le ?_ (abs_add_le _ _)
        congr 1
        ring
    _ ≤ |C| * log n + |Cap * affPerim f * m - Eerr (bodyOf f) n| := by
        gcongr
        exact (hC n hn).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))

/-- **Cancellation remark, polygon case.**
`D_B(n) = 3√(2π) c₂ per(K) n^{1/2} - 4r ln² n + O(ln n)`. -/
theorem rem_cancel_DB_poly {r : ℕ} {α hp : ℕ → ℝ} (hP : IsPolygon r α hp)
    (hK1 : volume (polyOf r α hp) = 1) :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      |(DB (polyOf r α hp) n).toReal -
        (3 * √(2 * π) * c2 * perim (polyOf r α hp) * √n - 4 * r * (log n) ^ 2)| ≤ C * log n := by
  obtain ⟨C, hC⟩ := DB_sub_le (convex_polyOf r α hp) hP.isCompact hK1
  obtain ⟨C₂, hC₂⟩ := thm_poly_moreover hP hK1
  refine ⟨C + C₂, fun n hn => ?_⟩
  calc _ ≤ |(DB (polyOf r α hp) n).toReal - (3 * √(2 * π) * c2 * perim (polyOf r α hp) * √n -
          Eerr (polyOf r α hp) n)| + |4 * r * (log n) ^ 2 - Eerr (polyOf r α hp) n| := by
        refine le_of_eq_of_le ?_ (abs_add_le _ _)
        congr 1
        ring
    _ ≤ C * log n + C₂ * log n := add_le_add (hC n hn) (by rw [abs_sub_comm]; exact hC₂ n hn)
    _ = (C + C₂) * log n := by ring

end KHoles
