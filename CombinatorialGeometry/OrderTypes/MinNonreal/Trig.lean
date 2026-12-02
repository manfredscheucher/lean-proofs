/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.MinNonreal.NonReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Trigonometric sign lemmas for the realizations of the deletions of `χ_l`

* `sign_sin_int_mul`: `sign sin(kπ/l) = sgnS l k`;
* unit vectors `e θ = (cos θ, sin θ)`, `e' θ = (-sin θ, cos θ)` and their cross products and
  determinants (`det3_e`: `det(e A, e B, e C) = 4 sin((B-A)/2) sin((C-B)/2) sin((C-A)/2)`);
* `strictAntiOn_mul_cot`: `y ↦ y cot y` is strictly decreasing on `(0, π)`, and the sign of
  `κ sin(tω) - t cos(tω)` with `κ = (3/2) cot(3ω/2)` (`sign_kappa`).
-/

namespace OrderTypes.MinNonreal

open Real

variable {l : ℕ}

/-! ### `sign sin(kπ/l)` -/

theorem sign_sin_int_mul (hl : 0 < l) (k : ℤ) :
    SignType.sign (sin (k * (π / l))) = sgnS l k := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have h2 : (0 : ℤ) < 2 * l := by omega
  set r := k % (2 * l) with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg k h2.ne'
  have hr1 : r < 2 * l := Int.emod_lt_of_pos k h2
  have hk : k = r + (k / (2 * l)) * (2 * l) := by
    have := Int.mul_ediv_add_emod k (2 * l); linarith
  have hsin : sin (k * (π / l)) = sin (r * (π / l)) := by
    conv_lhs => rw [hk]
    have : ((r + k / (2 * ↑l) * (2 * ↑l) : ℤ) : ℝ) * (π / l) =
        r * (π / l) + ((k / (2 * l) : ℤ) : ℝ) * (2 * π) := by
      push_cast; field_simp
    rw [this, sin_add_int_mul_two_pi]
  have hmod : k % (l : ℤ) = r % l := by
    rw [hr, Int.emod_emod_of_dvd k ⟨2, by ring⟩]
  unfold sgnS sgnP
  rw [hsin, hmod, ← hr]
  rcases lt_trichotomy r l with h | h | h
  · rcases eq_or_lt_of_le hr0 with h0 | h0
    · rw [← h0]; simp
    · rw [if_neg (by rw [Int.emod_eq_of_lt hr0 h]; omega), if_pos h]
      apply sign_pos
      apply sin_pos_of_pos_of_lt_pi
      · have : (0 : ℝ) < r := by exact_mod_cast h0
        positivity
      · have : (r : ℝ) < l := by exact_mod_cast h
        rw [mul_div_assoc', div_lt_iff₀ hl']; nlinarith [pi_pos]
  · rw [h, Int.emod_self, if_pos rfl]
    simp [mul_div_cancel₀ _ hl'.ne']
  · rw [if_neg, if_neg (by omega)]
    · apply sign_neg
      have e : (r : ℝ) * (π / l) = ((r - l : ℤ) : ℝ) * (π / l) + π := by
        push_cast; field_simp; ring
      rw [e, sin_add_pi, neg_lt_zero]
      apply sin_pos_of_pos_of_lt_pi
      · have : (0 : ℝ) < ((r - l : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < r - l)
        positivity
      · have : ((r - l : ℤ) : ℝ) < l := by exact_mod_cast (by omega : r - l < (l : ℤ))
        rw [mul_div_assoc', div_lt_iff₀ hl']; nlinarith [pi_pos]
    · have : r % (l : ℤ) = r - l := by
        have e : r % (l : ℤ) = (r - l) % l := by
          rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod]
        rw [e, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [this]; omega

/-! ### Unit vectors -/

/-- The unit vector `(cos θ, sin θ)`. -/
noncomputable def e (θ : ℝ) : ℝ × ℝ := (cos θ, sin θ)

/-- The unit vector `(-sin θ, cos θ)` (`e` turned by `π/2`). -/
noncomputable def e' (θ : ℝ) : ℝ × ℝ := (-sin θ, cos θ)

theorem cr_e_e (α β : ℝ) : cr (e α) (e β) = sin (β - α) := by
  simp only [cr, e, sin_sub]; ring

theorem cr_e_e' (α β : ℝ) : cr (e α) (e' β) = cos (β - α) := by
  simp only [cr, e, e', cos_sub]; ring

theorem sin_two_add_sin_two_sub (u v : ℝ) :
    sin (2 * u) + sin (2 * v) - sin (2 * u + 2 * v) = 4 * sin u * sin v * sin (u + v) := by
  rw [show 2 * u + 2 * v = 2 * (u + v) by ring, sin_two_mul, sin_two_mul, sin_two_mul, sin_add,
    cos_add]
  linear_combination (-2 * sin u * cos u) * sin_sq_add_cos_sq v +
    (-2 * sin v * cos v) * sin_sq_add_cos_sq u

/-- `det(e A, e B, e C) = 4 sin((B-A)/2) sin((C-B)/2) sin((C-A)/2)`. -/
theorem det3_e (A B C : ℝ) :
    det3 (e A) (e B) (e C) = 4 * sin ((B - A) / 2) * sin ((C - B) / 2) * sin ((C - A) / 2) := by
  have h1 : det3 (e A) (e B) (e C) = sin (B - A) + sin (C - B) - sin (C - A) := by
    rw [det3_eq]; simp only [e, sin_sub]; ring
  have := sin_two_add_sin_two_sub ((B - A) / 2) ((C - B) / 2)
  rw [show 2 * ((B - A) / 2) = B - A by ring, show 2 * ((C - B) / 2) = C - B by ring,
    show B - A + (C - B) = C - A by ring,
    show (B - A) / 2 + (C - B) / 2 = (C - A) / 2 by ring] at this
  rw [h1, this]

/-! ### `y cot y` is strictly decreasing on `(0, π)` -/

/-- `y ↦ y cos y / sin y`. -/
noncomputable def ycot (y : ℝ) : ℝ := y * cos y / sin y

theorem strictAntiOn_ycot : StrictAntiOn ycot (Set.Ioo 0 π) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 π)
  · intro y hy
    have : sin y ≠ 0 := (sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'
    exact ((continuousAt_id.mul continuous_cos.continuousAt).div continuous_sin.continuousAt
      this).continuousWithinAt
  · intro y hy
    rw [interior_Ioo] at hy
    have hs : 0 < sin y := sin_pos_of_pos_of_lt_pi hy.1 hy.2
    have hd : HasDerivAt ycot (((1 * cos y + y * -sin y) * sin y - y * cos y * cos y) / sin y ^ 2)
        y := by
      have := ((hasDerivAt_id y).mul (hasDerivAt_cos y)).div (hasDerivAt_sin y) hs.ne'
      exact this
    rw [hd.deriv]
    apply div_neg_of_neg_of_pos _ (by positivity)
    have h2 : sin y * cos y < y := by
      have := sin_lt (by linarith [hy.1] : 0 < 2 * y)
      rw [sin_two_mul] at this; linarith
    have e : (1 * cos y + y * -sin y) * sin y - y * cos y * cos y =
        sin y * cos y - y * (sin y ^ 2 + cos y ^ 2) := by ring
    rw [e, sin_sq_add_cos_sq]; linarith

variable (l) in
/-- `κ = (3/2) cot(3ω/2)`, `ω = π / l`; the far points are turned by `εκ/2` (first order). -/
noncomputable def kappa : ℝ := 3 / 2 * cos (3 / 2 * (π / l)) / sin (3 / 2 * (π / l))

/-- The sign of the first-order coefficient at a parallel chord: for `0 < |t| < l`,
`sign (κ sin(tω) - t cos(tω)) = sign t`, negated iff `|t| = 1`. -/
theorem sign_kappa (hl : 2 ≤ l) {t : ℤ} (ht0 : t ≠ 0) (ht : |t| < l) :
    SignType.sign (kappa l * sin (t * (π / l)) - t * cos (t * (π / l))) =
      SignType.sign t * (if |t| = 1 then -1 else 1) := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hω : 0 < π / l := div_pos pi_pos (by linarith)
  set ω := π / l with hωdef
  have hlω : (l : ℝ) * ω = π := by rw [hωdef]; field_simp
  -- the positive case
  have pos : ∀ s : ℤ, 0 < s → s < l →
      SignType.sign (kappa l * sin (s * ω) - s * cos (s * ω)) = if s = 1 then -1 else 1 := by
    intro s hs0 hs1
    have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
    have hs1' : (s : ℝ) < l := by exact_mod_cast hs1
    set y := (s : ℝ) * ω with hydef
    set y0 := 3 / 2 * ω with hy0def
    have hy0 : 0 < y := by positivity
    have hy1 : y < π := by rw [← hlω]; exact mul_lt_mul_of_pos_right hs1' hω
    have hz0 : 0 < y0 := by positivity
    have hz1 : y0 < π := by
      rw [← hlω]; exact mul_lt_mul_of_pos_right (by linarith) hω
    have hsy : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 hy1
    have hsz : 0 < sin y0 := sin_pos_of_pos_of_lt_pi hz0 hz1
    have key : kappa l * sin y - s * cos y = sin y / ω * (ycot y0 - ycot y) := by
      have hk : kappa l = y0 * cos y0 / sin y0 / ω := by
        rw [kappa, hy0def, hωdef]; field_simp
      rw [hk, ycot, ycot]
      have hsy0 := hsy.ne'
      field_simp
      rw [hydef]
      ring
    rw [key, sign_mul, sign_pos (div_pos hsy hω), one_mul]
    split_ifs with h1
    · subst h1
      apply sign_neg
      have : ycot y0 < ycot y := strictAntiOn_ycot ⟨hy0, hy1⟩ ⟨hz0, hz1⟩
        (by rw [hydef, hy0def, Int.cast_one, one_mul]; linarith)
      linarith
    · apply sign_pos
      have h2 : (2 : ℝ) ≤ s := by exact_mod_cast (by omega : (2 : ℤ) ≤ s)
      have : ycot y < ycot y0 := strictAntiOn_ycot ⟨hz0, hz1⟩ ⟨hy0, hy1⟩
        (by rw [hydef, hy0def]; nlinarith)
      linarith
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have h := pos (-t) (by omega) (by rw [abs_of_neg hneg] at ht; omega)
    have e : kappa l * sin (t * ω) - t * cos (t * ω) =
        -(kappa l * sin (((-t : ℤ) : ℝ) * ω) - ((-t : ℤ) : ℝ) * cos (((-t : ℤ) : ℝ) * ω)) := by
      push_cast; rw [neg_mul, sin_neg, cos_neg]; ring
    rw [e, Left.sign_neg, h, sign_neg (by exact_mod_cast hneg), abs_of_neg hneg]
    split_ifs <;> rfl
  · rw [pos t hpos (by rw [abs_of_pos hpos] at ht; exact ht), sign_pos (by exact_mod_cast hpos),
      abs_of_pos hpos, one_mul]

end OrderTypes.MinNonreal
