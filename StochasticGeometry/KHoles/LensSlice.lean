/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ErrDefs
import KHoles.ExactRep

/-!
# The lens slice integral

The lemma on `γ_n` in Section "The lens term" of the follow-up paper on holes in random point
sets (in preparation):

* `secInt_strip_diff_lens`: `L ∫_{S \ L} w = γ_n(√L)`;
* `phiL_nonneg`, `phiL_le`: `0 ≤ φ(u) ≤ min(1, 2u²)` for `u ≥ 0`.

Proof idea. In normalised coordinates `w = (x, y)` the lens section at height `y` is
`(1 - √(1 - y²), √(1 - y²))` (`mk_mem_lens_iff`; empty for `|y| ≥ √3/2`), so the part of
`[0, 1]` outside the lens has length `φ(|y|)` (`volume_Icc_diff_lens_slice`). Since the weight
depends on `y` only, Fubini (`lintegral_prod_symm`, `x` first) gives
`∫_{S \ L} w = ∫ ψ(|y|) dy` with `ψ(t) = φ(t) (1 - L t / 2)^N 1_{t ≤ 2/L}` (`lensProfile`).
The symmetry `y ↦ -y` (`lintegral_comp_abs_eq_two_mul`) and the substitution `t = (2/L) u`
(`lintegral_eq_ofReal_mul_lintegral_comp_mul`, via `Real.map_volume_mul_left`) turn
`L · 2 ∫_0^{2/L} ψ` into `4 ∫_0^1 φ(2u/L) (1 - u)^N du`; the endpoint `u = 1` is null.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

lemma measurable_phiL : Measurable phiL := by
  unfold phiL
  exact Measurable.ite (measurableSet_Iic : MeasurableSet (Iic (Real.sqrt 3 / 2)))
    (by fun_prop : Continuous fun u : ℝ => 2 - 2 * Real.sqrt (1 - u ^ 2)).measurable
    measurable_const

private lemma sqrt_one_sub_sq_le_one (y : ℝ) : Real.sqrt (1 - y ^ 2) ≤ 1 :=
  (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])).trans_eq Real.sqrt_one

private lemma sq_sqrt_three_div_two : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem phiL_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ phiL u := by
  unfold phiL
  split_ifs
  · linarith [sqrt_one_sub_sq_le_one u]
  · exact zero_le_one

theorem phiL_le {u : ℝ} (hu : 0 ≤ u) : phiL u ≤ min 1 (2 * u ^ 2) := by
  unfold phiL
  split_ifs with h
  · have hu2 : u ^ 2 ≤ 3 / 4 := by
      rw [← sq_sqrt_three_div_two]; exact pow_le_pow_left₀ hu h 2
    have hs : 1 - u ^ 2 ≤ Real.sqrt (1 - u ^ 2) := by
      rw [Real.le_sqrt (by linarith) (by linarith)]; nlinarith [sq_nonneg u]
    have hs2 : 1 / 2 ≤ Real.sqrt (1 - u ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    exact le_min (by linarith) (by linarith)
  · have hu2 : 3 / 4 < u ^ 2 := by
      rw [← sq_sqrt_three_div_two]; exact pow_lt_pow_left₀ (not_le.mp h) (by positivity) two_ne_zero
    exact le_min le_rfl (by linarith)

private lemma sq_add_sq_lt_one_iff (a y : ℝ) : a ^ 2 + y ^ 2 < 1 ↔ |a| < Real.sqrt (1 - y ^ 2) := by
  rw [Real.lt_sqrt (abs_nonneg a), sq_abs]; constructor <;> intro h <;> linarith

/-- The section of the lens at height `y`. -/
lemma mk_mem_lens_iff (x y : ℝ) :
    (x, y) ∈ lens ↔ x ∈ Ioo (1 - Real.sqrt (1 - y ^ 2)) (Real.sqrt (1 - y ^ 2)) := by
  have h1 : sqDist 1 (x, y) (0, 0) = x ^ 2 + y ^ 2 := by simp [sqDist]
  have h2 : sqDist 1 (x, y) (1, 0) = (x - 1) ^ 2 + y ^ 2 := by simp [sqDist]
  rw [mem_lens, h1, h2, sq_add_sq_lt_one_iff, sq_add_sq_lt_one_iff, abs_lt, abs_lt, mem_Ioo]
  constructor
  · rintro ⟨⟨-, h1⟩, ⟨h2, -⟩⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; refine ⟨⟨?_, h2⟩, ⟨?_, ?_⟩⟩ <;> linarith [Real.sqrt_nonneg (1 - y ^ 2)]

/-- The part of `[0, 1]` outside the lens at height `y` has length `φ(|y|)`. -/
lemma volume_Icc_diff_lens_slice (y : ℝ) :
    volume (Icc (0 : ℝ) 1 \ Ioo (1 - Real.sqrt (1 - y ^ 2)) (Real.sqrt (1 - y ^ 2))) =
      ENNReal.ofReal (phiL |y|) := by
  have hs0 := Real.sqrt_nonneg (1 - y ^ 2)
  have hs1 := sqrt_one_sub_sq_le_one y
  have hsub : Ioo (1 - Real.sqrt (1 - y ^ 2)) (Real.sqrt (1 - y ^ 2)) ⊆ Icc 0 1 :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [measure_sdiff hsub measurableSet_Ioo.nullMeasurableSet measure_Ioo_lt_top.ne,
    Real.volume_Icc, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, phiL, sq_abs]
  split_ifs with h
  · have hy : y ^ 2 ≤ 3 / 4 := by
      rw [← sq_abs, ← sq_sqrt_three_div_two]; exact pow_le_pow_left₀ (abs_nonneg y) h 2
    have hs2 : 1 / 2 ≤ Real.sqrt (1 - y ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    congr 1; ring
  · have hy : 3 / 4 < y ^ 2 := by
      rw [← sq_abs, ← sq_sqrt_three_div_two]
      exact pow_lt_pow_left₀ (not_le.mp h) (by positivity) two_ne_zero
    have hs2 : Real.sqrt (1 - y ^ 2) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    rw [ENNReal.ofReal_of_nonpos (by linarith), tsub_zero, ENNReal.ofReal_one]

/-- The excluded profile `t ↦ φ(t) (1 - L t / 2)^N` on `[0, 2/L]`. -/
noncomputable def lensProfile (N : ℕ) (L t : ℝ) : ℝ :=
  (Iic (2 / L)).indicator (fun t => phiL t * (1 - L * t / 2) ^ N) t

lemma measurable_lensProfile (N : ℕ) (L : ℝ) : Measurable (lensProfile N L) :=
  (measurable_phiL.mul (by fun_prop)).indicator measurableSet_Iic

/-- Inner (`x`-) integral of the weight over `strip L \ lens` at height `y`. -/
lemma lintegral_strip_diff_lens_slice {L : ℝ} (hL : 0 < L) (N : ℕ) (y : ℝ) :
    ∫⁻ x, (strip L \ lens).indicator (wgt N L) (x, y) =
      ENNReal.ofReal (lensProfile N L |y|) := by
  unfold lensProfile
  by_cases hy : L * |y| ≤ 2
  · have hy' : |y| ∈ Iic (2 / L) := by rw [mem_Iic, le_div_iff₀ hL]; linarith
    have he : (fun x => (strip L \ lens).indicator (wgt N L) (x, y)) =
        (Icc (0 : ℝ) 1 \ Ioo (1 - Real.sqrt (1 - y ^ 2)) (Real.sqrt (1 - y ^ 2))).indicator
          (fun _ => (1 - ENNReal.ofReal (L * |y| / 2)) ^ N) := by
      funext x
      by_cases hx : x ∈ Icc (0 : ℝ) 1 \ Ioo (1 - Real.sqrt (1 - y ^ 2)) (Real.sqrt (1 - y ^ 2))
      · have hm : (x, y) ∈ strip L \ lens :=
          ⟨⟨hx.1.1, hx.1.2, hy⟩, fun h => hx.2 ((mk_mem_lens_iff x y).1 h)⟩
        simp only [indicator_of_mem hx, indicator_of_mem hm, wgt]
      · have hm : (x, y) ∉ strip L \ lens := by
          rintro ⟨⟨h0, h1, -⟩, h2⟩
          exact hx ⟨⟨h0, h1⟩, fun h => h2 ((mk_mem_lens_iff x y).2 h)⟩
        rw [indicator_of_notMem hx, indicator_of_notMem hm]
    rw [he, lintegral_indicator_const (measurableSet_Icc.diff measurableSet_Ioo),
      volume_Icc_diff_lens_slice, indicator_of_mem hy']
    rw [ENNReal.ofReal_mul (phiL_nonneg (abs_nonneg y)), ENNReal.ofReal_pow (by linarith),
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    exact mul_comm _ _
  · have hy' : |y| ∉ Iic (2 / L) := by rw [mem_Iic, le_div_iff₀ hL]; linarith
    rw [indicator_of_notMem hy', ENNReal.ofReal_zero]
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    exact indicator_of_notMem (fun h => hy h.1.2.2) _

lemma setLIntegral_strip_diff_lens {L : ℝ} (hL : 0 < L) (N : ℕ) :
    ∫⁻ w in strip L \ lens, wgt N L w = ∫⁻ y, ENNReal.ofReal (lensProfile N L |y|) := by
  have hm := (measurableSet_strip L).diff measurableSet_lens
  rw [← lintegral_indicator hm, Measure.volume_eq_prod,
    lintegral_prod_symm _ ((measurable_wgt N L).indicator hm).aemeasurable]
  exact lintegral_congr fun y => lintegral_strip_diff_lens_slice hL N y

/-- Symmetry `y ↦ -y`: `∫ H(|y|) dy = 2 ∫_0^∞ H`. -/
lemma lintegral_comp_abs_eq_two_mul (H : ℝ → ℝ≥0∞) :
    ∫⁻ y, H |y| = 2 * ∫⁻ t in Ioi 0, H t := by
  rw [← lintegral_add_compl (fun y => H |y|) measurableSet_Ioi, compl_Ioi]
  have h1 : ∫⁻ y in Ioi (0 : ℝ), H |y| = ∫⁻ t in Ioi 0, H t :=
    setLIntegral_congr_fun measurableSet_Ioi fun y hy => by rw [abs_of_pos hy]
  have h2 : ∫⁻ y in Iic (0 : ℝ), H |y| = ∫⁻ t in Ioi 0, H t := by
    rw [setLIntegral_congr Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Iic,
      ← lintegral_indicator measurableSet_Ici,
      ← lintegral_neg_eq_self (fun y => (Iic (0 : ℝ)).indicator (fun y => H |y|) y)]
    refine lintegral_congr fun y => ?_
    by_cases hy : 0 ≤ y
    · rw [indicator_of_mem (show -y ∈ Iic 0 by simpa using hy),
        indicator_of_mem (show y ∈ Ici 0 from hy), abs_neg, abs_of_nonneg hy]
    · rw [indicator_of_notMem (show -y ∉ Iic 0 by simpa using hy),
        indicator_of_notMem (show y ∉ Ici (0 : ℝ) from hy)]
  rw [h1, h2, two_mul]

/-- Linear substitution `t = a u`, `a > 0`. -/
lemma lintegral_eq_ofReal_mul_lintegral_comp_mul {a : ℝ} (ha : 0 < a) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ t, F t = ENNReal.ofReal a * ∫⁻ u, F (a * u) := by
  calc ∫⁻ t, F t = ENNReal.ofReal a * (ENNReal.ofReal |a⁻¹| * ∫⁻ t, F t) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le, abs_of_pos (inv_pos.2 ha),
          mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal a * ∫⁻ u, F (a * u) := by
        rw [← smul_eq_mul (ENNReal.ofReal |a⁻¹|), ← lintegral_smul_measure,
          ← Real.map_volume_mul_left ha.ne', lintegral_map hF (measurable_const_mul a)]

theorem secInt_strip_diff_lens {L : ℝ} (hL : 0 < L) (n : ℕ) :
    secInt (n - 3) L (strip L \ lens) = gammaN n (Real.sqrt L) := by
  set N := n - 3
  have hL0 : L ≠ 0 := hL.ne'
  have ha : 0 < 2 / L := div_pos two_pos hL
  have hH : Measurable fun t => ENNReal.ofReal (lensProfile N L t) :=
    ENNReal.measurable_ofReal.comp (measurable_lensProfile N L)
  have hpt : ∀ u : ℝ, (Ioi 0).indicator (fun t => ENNReal.ofReal (lensProfile N L t)) (2 / L * u)
      = (Ioc 0 1).indicator
          (fun t => ENNReal.ofReal (phiL (2 * t / Real.sqrt L ^ 2) * (1 - t) ^ N)) u := by
    intro u
    by_cases hu0 : 0 < u
    · rw [indicator_of_mem (show 2 / L * u ∈ Ioi 0 from mul_pos ha hu0)]
      by_cases hu1 : u ≤ 1
      · rw [indicator_of_mem (show u ∈ Ioc 0 1 from ⟨hu0, hu1⟩), lensProfile,
          indicator_of_mem (show 2 / L * u ∈ Iic (2 / L) from
            mul_le_of_le_one_right ha.le hu1), Real.sq_sqrt hL.le,
          show L * (2 / L * u) / 2 = u by field_simp, show 2 / L * u = 2 * u / L by ring]
      · rw [indicator_of_notMem (show u ∉ Ioc 0 1 from fun h => hu1 h.2), lensProfile,
          indicator_of_notMem (show 2 / L * u ∉ Iic (2 / L) from fun h => hu1 ?_),
          ENNReal.ofReal_zero]
        rw [mem_Iic] at h
        nlinarith
    · rw [indicator_of_notMem (show 2 / L * u ∉ Ioi 0 from fun h => hu0 ?_),
        indicator_of_notMem (show u ∉ Ioc 0 1 from fun h => hu0 h.1)]
      rw [mem_Ioi] at h
      nlinarith [not_lt.mp hu0]
  rw [secInt, setLIntegral_strip_diff_lens hL N,
    lintegral_comp_abs_eq_two_mul (fun t => ENNReal.ofReal (lensProfile N L t)),
    ← lintegral_indicator measurableSet_Ioi,
    lintegral_eq_ofReal_mul_lintegral_comp_mul ha (hH.indicator measurableSet_Ioi)]
  simp_rw [hpt]
  rw [lintegral_indicator measurableSet_Ioc, ← setLIntegral_congr Ioo_ae_eq_Ioc, gammaN]
  set X := ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (phiL (2 * t / Real.sqrt L ^ 2) * (1 - t) ^ N)
  rw [show ENNReal.ofReal L * (2 * (ENNReal.ofReal (2 / L) * X)) =
      ENNReal.ofReal (L * (2 / L)) * 2 * X by rw [ENNReal.ofReal_mul hL.le]; ring,
    show L * (2 / L) = 2 by field_simp, ENNReal.ofReal_ofNat]
  norm_num

end KHoles
