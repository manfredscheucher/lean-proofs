/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.PolyPsi
import KHoles.ExactTheorem
import KHoles.OmegaAsymp

/-!
# The theorem on polygons

The theorem on polygons of the follow-up paper on holes in random point sets (in preparation)
(Section "Polygons", end of the proof). For a convex polygon `K = polyOf r α hp` with `r`
vertices and area one (given by its outer normal angles, see `PolyGeom.lean`),
`E(n) = EH_{2,3}^K(n) - (2n² - (2 + 8π²/3) n) = 4r ln² n + O(ln n)`.

By the chord-function formula, `E(n) = (8/3) ∫₀¹ ω_n Ψ_K` (`Eerr_eq`); by `PolyPsi.lean`,
`Ψ_K(z) = (3r/4) ln² z + O(1 - ln z)` on `(0, 1/2]` and `Ψ_K = O(1)` on `[1/2, 1]`; and
`omega_poly_asymp` gives `∫₀¹ ω_n Ψ_K = 2 (3r/4) ln² n + O(ln n)`, so `E(n) = 4r ln² n + O(ln n)`.

* `thm_poly_moreover`: `|E(n) - 4r ln² n| ≤ C ln n` for all `n ≥ 3`;
* `thm_poly`: `c ln² n ≤ E(n) ≤ C ln² n` for all large `n`.
-/

open MeasureTheory Set Filter Real

namespace KHoles

variable {r : ℕ} {α hp : ℕ → ℝ}

/-- The theorem on polygons, "Moreover" part: `E(n) = 4r ln² n + O(ln n)`. -/
theorem thm_poly_moreover (hP : IsPolygon r α hp) (hK1 : volume (polyOf r α hp) = 1) :
    ∃ C, ∀ n : ℕ, 3 ≤ n →
      |Eerr (polyOf r α hp) n - 4 * r * (Real.log n) ^ 2| ≤ C * Real.log n := by
  obtain ⟨b₁, hb₁⟩ := hP.exists_abs_PsiK_sub_le hK1
  obtain ⟨b₂, hb₂⟩ := hP.exists_abs_PsiK_le
  obtain ⟨C, hC⟩ := omega_poly_asymp (3 * r / 4) (max b₁ b₂) (PsiK (polyOf r α hp))
    (measurable_PsiK hP.isCompact).aestronglyMeasurable
    (fun z hz => (hb₁ z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith [log_nonpos hz.1.le (by linarith [hz.2] : z ≤ 1)])))
    (fun z hz => (hb₂ z hz).trans (le_max_right _ _))
  refine ⟨8 / 3 * C, fun n hn => ?_⟩
  rw [Eerr_eq (convex_polyOf r α hp) hP.isCompact hK1 hn]
  have e : 8 / 3 * (∫ z in (0 : ℝ)..1, nextOrderK n z * PsiK (polyOf r α hp) z) -
      4 * r * log n ^ 2 = 8 / 3 * ((∫ z in (0 : ℝ)..1, nextOrderK n z * PsiK (polyOf r α hp) z) -
        2 * (3 * r / 4) * log n ^ 2) := by
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3)]
  exact (mul_le_mul_of_nonneg_left (hC n hn) (by norm_num)).trans_eq (by ring)

/-- The theorem on polygons: `E(n) = Θ(ln² n)`. -/
theorem thm_poly (hP : IsPolygon r α hp) (hK1 : volume (polyOf r α hp) = 1) :
    ∃ c C, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * (Real.log n) ^ 2 ≤ Eerr (polyOf r α hp) n ∧
        Eerr (polyOf r α hp) n ≤ C * (Real.log n) ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := thm_poly_moreover hP hK1
  have hr : (0 : ℝ) < r := by exact_mod_cast hP.pos
  refine ⟨2 * r, 6 * r, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (|C₀| / (2 * r))]
    with n hn hlog
  have hlog' : |C₀| / (2 * r) ≤ log n := hlog
  have hL : 0 ≤ log n := (div_nonneg (abs_nonneg C₀) (by positivity)).trans hlog'
  have h1 : |C₀| ≤ 2 * r * log n := by
    have := (div_le_iff₀ (by positivity)).mp hlog'
    linarith
  have h2 : |C₀| * log n ≤ 2 * r * log n * log n := mul_le_mul_of_nonneg_right h1 hL
  have h3 : C₀ * log n ≤ |C₀| * log n := mul_le_mul_of_nonneg_right (le_abs_self C₀) hL
  have h4 : -C₀ * log n ≤ |C₀| * log n := mul_le_mul_of_nonneg_right (neg_le_abs C₀) hL
  have h := abs_le.mp (hC₀ n hn)
  constructor <;> linarith [h.1, h.2]

end KHoles
