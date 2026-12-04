/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.SmoothLimit
import KHoles.ExactTheorem
import KHoles.OmegaAsymp

/-!
# The theorem on smooth bodies

The end of the proof of the theorem on smooth bodies in Section "Smooth bodies" of the follow-up
paper on holes in random point sets (in preparation) ("Finally, we substitute `z = u/n`"). For a
body `K = bodyOf f` with a smooth support function `f` and area one,
`E(n) = EH_{2,3}^K(n) - (2n² - (2 + 8π²/3) n) = (8/3) ∫_0^1 ω_n Ψ_K` (`Eerr_eq`, the chord-function
formula), `z^{1/3} Ψ_K(z) → M ap(K)` and is bounded on `(0,1]` (`SmoothLimit.lean`), and
`n^{-1/3} ∫_0^1 ω_n Ψ → (5/3) Γ(2/3) L` (`omega_smooth_asymp`). With `(8/3)(5/3)Γ(2/3) M = C_ap`
(`cap_eq_Mconst`):

* `thm_smooth_moreover`: `E(n)/n^{1/3} → C_ap ap(K)`;
* `thm_smooth`: `c n^{1/3} ≤ E(n) ≤ C n^{1/3}` for large `n`, since `C_ap ap(K) > 0`
  (`Cap_pos`, `affPerim_pos`).
-/

open MeasureTheory Set Real Filter Topology

namespace KHoles

variable {f : ℝ → ℝ}

theorem Cap_pos : 0 < Cap := by
  unfold Cap
  have := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 6)
  have : 0 < √(π / 3) := Real.sqrt_pos.2 (by positivity)
  positivity

theorem affPerim_pos (hs : SmoothSupport f) : 0 < affPerim f := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun φ _ => rpow_pos_of_pos
    (rhoS_pos hs φ) _) (by positivity)
  exact (hs.continuous_rhoS.rpow_const fun φ => Or.inl (rhoS_pos hs φ).ne').intervalIntegrable _ _

/-- **The theorem on smooth bodies, "Moreover".** `E(n)/n^{1/3} → C_ap ap(K)`. -/
theorem thm_smooth_moreover (hs : SmoothSupport f) (hK1 : volume (bodyOf f) = 1) :
    Tendsto (fun n : ℕ => Eerr (bodyOf f) n / (n : ℝ) ^ (1 / 3 : ℝ)) atTop
      (𝓝 (Cap * affPerim f)) := by
  have hK := convex_bodyOf f
  have hKc := isCompact_bodyOf f
  have hm : AEStronglyMeasurable (PsiK (bodyOf f)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((thm_exact hK hKc hK1).2.1.mono_set Ioc_subset_Ioi_self).aestronglyMeasurable
  have h := (omega_smooth_asymp (Mconst * affPerim f) (PsiK (bodyOf f)) hm
    (bound_PsiK_smooth hs) (tendsto_PsiK_smooth hs)).const_mul (8 / 3)
  rw [show 8 / 3 * (5 / 3 * Gamma (2 / 3) * (Mconst * affPerim f)) = Cap * affPerim f by
    rw [← cap_eq_Mconst]; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Eerr_eq hK hKc hK1 hn, rpow_neg hn0.le, div_eq_mul_inv]
  ring

/-- **The theorem on smooth bodies.** `E(n) = Θ(n^{1/3})`. -/
theorem thm_smooth (hs : SmoothSupport f) (hK1 : volume (bodyOf f) = 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Eerr (bodyOf f) n ∧
        Eerr (bodyOf f) n ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) := by
  have hL : 0 < Cap * affPerim f := mul_pos Cap_pos (affPerim_pos hs)
  have h := thm_smooth_moreover hs hK1
  refine ⟨Cap * affPerim f / 2, 2 * (Cap * affPerim f), by positivity, by positivity, ?_⟩
  filter_upwards [h.eventually (Ioo_mem_nhds (by linarith : Cap * affPerim f / 2 < Cap * affPerim f)
    (by linarith : Cap * affPerim f < 2 * (Cap * affPerim f))), eventually_ge_atTop 1]
    with n hn hn1
  have hp : 0 < (n : ℝ) ^ (1 / 3 : ℝ) :=
    rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp] at hn
  exact ⟨hn.1.le, hn.2.le⟩

end KHoles
