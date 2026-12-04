/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Shadow and gap-point inequalities for a disk

Pure real inequalities about an open disk with centre `(s₀, y₀)` and radius `r > 0`, the
line being the `s`-axis; they are the "Shadow" and "Gap points" steps of the box-sandwich
lemma in the follow-up paper on holes in random point sets (in preparation). When the disk
crosses the axis, `ρ = √(r² - y₀²)` is the half-length of the chord on the axis.

* `epsH r ρ h = min (√(2rh)) (2rh/ρ)`: the widening of the chord within height `h`;
* `shadow_cross`: a disk point at height `t ∈ [0, h]` satisfies `|s - s₀| < ρ + epsH r ρ h`;
* `shadow_miss`: if the disk does not cross the axis (`r ≤ |y₀|`), such a point satisfies
  `|s - s₀| < √(2rh)`;
* `gap_point`, `gap_point_neg`: if `|s - s₀| < ρ` and `(s, h)` (resp. `(s, -h)`), `h > 0`, is not
  in the disk, then `ρ - |s - s₀| ≤ epsH r ρ h`;
* `epsH_nonneg`, `epsH_le_sqrt`, `epsH_mono`, `epsH_strictMono`: basic properties of `epsH`;
* `hgt r ρ ℓ = max (ℓ²/(8r)) (ρℓ/(4r))` with `epsH r ρ (hgt r ρ ℓ) = ℓ/2` (`epsH_hgt`), hence
  `epsH_le_of_le_hgt` and `lt_epsH_of_hgt_lt`.
-/

namespace KHoles

/-- The widening `min (√(2rh)) (2rh/ρ)` of a chord of half-length `ρ` of a disk of radius `r`
within height `h`. -/
noncomputable def epsH (r ρ h : ℝ) : ℝ := min (Real.sqrt (2 * r * h)) (2 * r * h / ρ)

/-- The height at which the widening `epsH r ρ` reaches `ℓ / 2` (see `epsH_hgt`). -/
noncomputable def hgt (r ρ ℓ : ℝ) : ℝ := max (ℓ ^ 2 / (8 * r)) (ρ * ℓ / (4 * r))

/-- If `x² < ρ² + a` with `ρ > 0`, `a ≥ 0`, then `|x| < ρ + min (√a) (a/ρ)`
(from `√(ρ² + a) ≤ ρ + √a` and `√(ρ² + a) ≤ ρ + a/(2ρ)`). -/
theorem abs_lt_add_min_of_sq_lt {x ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a)
    (hx : x ^ 2 < ρ ^ 2 + a) : |x| < ρ + min (Real.sqrt a) (a / ρ) := by
  have hxa : |x| ^ 2 = x ^ 2 := sq_abs x
  have h0 := abs_nonneg x
  rcases min_choice (Real.sqrt a) (a / ρ) with hm | hm <;> rw [hm]
  · have hs := Real.sq_sqrt ha
    have hs0 := Real.sqrt_nonneg a
    by_contra hc
    push_neg at hc
    nlinarith [mul_self_le_mul_self (by positivity) hc]
  · have hd : a / ρ * ρ = a := div_mul_cancel₀ a hρ.ne'
    have hd0 : 0 ≤ a / ρ := div_nonneg ha hρ.le
    by_contra hc
    push_neg at hc
    nlinarith [mul_self_le_mul_self (by positivity) hc]

/-- Shadow of a disk crossing the axis: a disk point at height `t ∈ [0, h]` lies within
`ρ + epsH r ρ h` of the centre's abscissa. -/
theorem shadow_cross {r ρ h s s₀ t y₀ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hρ2 : ρ ^ 2 = r ^ 2 - y₀ ^ 2) (ht0 : 0 ≤ t) (hth : t ≤ h)
    (hU : (s - s₀) ^ 2 + (t - y₀) ^ 2 < r ^ 2) : |s - s₀| < ρ + epsH r ρ h := by
  have hy : |y₀| ≤ r := abs_le_of_sq_le_sq (by nlinarith) hr.le
  have hya := le_abs_self y₀
  have hsq : (s - s₀) ^ 2 < ρ ^ 2 + 2 * r * h := by
    nlinarith [mul_le_mul_of_nonneg_left hy ht0, mul_le_mul_of_nonneg_left hth hr.le]
  exact abs_lt_add_min_of_sq_lt hρ (by nlinarith) hsq

/-- Shadow of a disk not crossing the axis (`r ≤ |y₀|`): a disk point at height `t ∈ [0, h]`
lies within `√(2rh)` of the centre's abscissa. -/
theorem shadow_miss {r h s s₀ t y₀ : ℝ} (hr : 0 < r) (hy : r ≤ |y₀|) (ht0 : 0 ≤ t)
    (hth : t ≤ h) (hU : (s - s₀) ^ 2 + (t - y₀) ^ 2 < r ^ 2) :
    |s - s₀| < Real.sqrt (2 * r * h) := by
  rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
  have hrt : r ^ 2 - (t - y₀) ^ 2 ≤ 2 * r * h := by
    rcases le_or_gt t r with htr | htr
    · -- `|t - y₀| ≥ |y₀| - t ≥ r - t ≥ 0`
      have h1 : r - t ≤ |t - y₀| := by
        have := abs_sub_abs_le_abs_sub y₀ t
        rw [abs_sub_comm] at this
        linarith [abs_of_nonneg ht0]
      have h2 : (r - t) ^ 2 ≤ (t - y₀) ^ 2 := by
        rw [← sq_abs (t - y₀)]; exact pow_le_pow_left₀ (by linarith) h1 2
      nlinarith
    · nlinarith [sq_nonneg (t - y₀)]
  linarith

/-- Gap point: if `|s - s₀| < ρ` and `(s, h)`, `h > 0`, is not in the open disk, then the
chord end is close: `ρ - |s - s₀| ≤ epsH r ρ h`. -/
theorem gap_point {r ρ h s s₀ y₀ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hρ2 : ρ ^ 2 = r ^ 2 - y₀ ^ 2) (hs : |s - s₀| < ρ) (hh : 0 < h)
    (hout : r ^ 2 ≤ (s - s₀) ^ 2 + (h - y₀) ^ 2) : ρ - |s - s₀| ≤ epsH r ρ h := by
  set d := |s - s₀| with hd
  have hd0 : 0 ≤ d := abs_nonneg _
  have hd2 : (s - s₀) ^ 2 = d ^ 2 := (sq_abs _).symm
  rw [hd2] at hout
  set τ := ρ - d with hτ
  have hτ0 : 0 < τ := by linarith
  -- `z = r² - d² - y₀² = τ (ρ + d)`
  have hz : r ^ 2 - d ^ 2 - y₀ ^ 2 = τ * (ρ + d) := by rw [hτ]; nlinarith
  have hy : |y₀| ≤ r := abs_le_of_sq_le_sq (by nlinarith) hr.le
  have hya := le_abs_self y₀
  have hya2 : |y₀| ^ 2 = y₀ ^ 2 := sq_abs y₀
  -- `w = √(r² - d²)` is the half-length of the vertical chord at `s`
  have hw2n : 0 ≤ r ^ 2 - d ^ 2 := by nlinarith
  set w := Real.sqrt (r ^ 2 - d ^ 2) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = r ^ 2 - d ^ 2 := Real.sq_sqrt hw2n
  have hwr : w ≤ r := by nlinarith
  have hwy : |y₀| < w := by nlinarith [mul_pos hτ0 (show 0 < ρ + d by linarith)]
  -- `h ≥ y₀ + w`: the other branch `h ≤ y₀ - w` would force `h < 0`
  have hhw : y₀ + w ≤ h := by
    by_contra hc
    push_neg at hc
    have : h - y₀ < w := by linarith
    have : -w < h - y₀ := by linarith
    nlinarith
  -- `2rh ≥ 2r(w - |y₀|) ≥ (w + |y₀|)(w - |y₀|) = z`
  have hkey : τ * (ρ + d) ≤ 2 * r * h := by
    have h1 : 2 * r * (w - |y₀|) ≤ 2 * r * h :=
      mul_le_mul_of_nonneg_left (by linarith [neg_abs_le y₀]) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right (show w + |y₀| ≤ 2 * r by linarith)
      (show 0 ≤ w - |y₀| by linarith)]
  apply le_min
  · rw [Real.le_sqrt hτ0.le (by positivity)]
    nlinarith
  · rw [le_div_iff₀ hρ]
    nlinarith

/-- Mirror image of `gap_point`: the point `(s, -h)` below the axis is not in the disk. -/
theorem gap_point_neg {r ρ h s s₀ y₀ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hρ2 : ρ ^ 2 = r ^ 2 - y₀ ^ 2) (hs : |s - s₀| < ρ) (hh : 0 < h)
    (hout : r ^ 2 ≤ (s - s₀) ^ 2 + (-h - y₀) ^ 2) : ρ - |s - s₀| ≤ epsH r ρ h :=
  gap_point (y₀ := -y₀) hr hρ (by rw [hρ2]; ring) hs hh (by nlinarith)

theorem epsH_nonneg {r ρ h : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hh : 0 ≤ h) : 0 ≤ epsH r ρ h :=
  le_min (Real.sqrt_nonneg _) (by positivity)

theorem epsH_le_sqrt (r ρ h : ℝ) : epsH r ρ h ≤ Real.sqrt (2 * r * h) := min_le_left _ _

theorem epsH_mono {r ρ h h' : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hhh : h ≤ h') :
    epsH r ρ h ≤ epsH r ρ h' := by
  have h2 : 2 * r * h ≤ 2 * r * h' := by nlinarith
  exact min_le_min (Real.sqrt_le_sqrt h2) (div_le_div_of_nonneg_right h2 hρ.le)

theorem epsH_strictMono {r ρ h h' : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hh : 0 ≤ h) (hhh : h < h') :
    epsH r ρ h < epsH r ρ h' := by
  have h2 : 2 * r * h < 2 * r * h' := by nlinarith
  exact lt_min ((min_le_left _ _).trans_lt (Real.sqrt_lt_sqrt (by positivity) h2))
    ((min_le_right _ _).trans_lt (div_lt_div_of_pos_right h2 hρ))

theorem hgt_nonneg {r ρ ℓ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hℓ : 0 ≤ ℓ) : 0 ≤ hgt r ρ ℓ :=
  le_max_of_le_right (by positivity)

/-- At height `hgt r ρ ℓ` the widening is exactly `ℓ / 2`. -/
theorem epsH_hgt {r ρ ℓ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hℓ : 0 ≤ ℓ) :
    epsH r ρ (hgt r ρ ℓ) = ℓ / 2 := by
  unfold epsH hgt
  rcases le_total ℓ (2 * ρ) with hl | hl
  · have hm : ℓ ^ 2 / (8 * r) ≤ ρ * ℓ / (4 * r) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hℓ hr.le) (sub_nonneg.2 hl)]
    rw [max_eq_right hm, show 2 * r * (ρ * ℓ / (4 * r)) = ρ * ℓ / 2 by field_simp; ring,
      show ρ * ℓ / 2 / ρ = ℓ / 2 by field_simp]
    refine min_eq_right ?_
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith
  · have hm : ρ * ℓ / (4 * r) ≤ ℓ ^ 2 / (8 * r) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hℓ hr.le) (sub_nonneg.2 hl)]
    rw [max_eq_left hm, show 2 * r * (ℓ ^ 2 / (8 * r)) = (ℓ / 2) ^ 2 by field_simp; ring,
      Real.sqrt_sq (by positivity)]
    refine min_eq_left ?_
    rw [le_div_iff₀ hρ]
    nlinarith

theorem epsH_le_of_le_hgt {r ρ ℓ h : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hℓ : 0 ≤ ℓ)
    (hh : h ≤ hgt r ρ ℓ) : epsH r ρ h ≤ ℓ / 2 :=
  (epsH_mono hr hρ hh).trans_eq (epsH_hgt hr hρ hℓ)

theorem lt_epsH_of_hgt_lt {r ρ ℓ h : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hℓ : 0 ≤ ℓ)
    (hh : hgt r ρ ℓ < h) : ℓ / 2 < epsH r ρ h :=
  (epsH_hgt hr hρ hℓ).symm.trans_lt (epsH_strictMono hr hρ (hgt_nonneg hr hρ hℓ) hh)

end KHoles
