/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.MinNonreal.Trig
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.ContinuousOn

/-!
# Signs of far points and of small perturbations

Two limits used for the realizations of the deletions of `χ_l`:
* far points `R u`, `R → ∞`: `det(p, q, R u) = R cross(q - p, u) + cross(p, q)`,
  `det(p, R u, R v) = R² cross(u, v) - R (cross(u, p) + cross(p, v))`,
  `det(R u, R v, R w) = R² det(u, v, w)`; the sign is eventually the sign of the leading
  coefficient (`orient_far_vvf`, `orient_far_vff`, `orient_far_fff`);
* perturbations `ε → 0⁺`: a continuous function with `f 0 ≠ 0` eventually has the sign of
  `f 0`, and `ε g(ε)` eventually the sign of `g 0` (`eventually_sign_nhds`,
  `eventually_sign_mul_self`).
-/

namespace OrderTypes.MinNonreal

open Filter Topology

/-! ### `R → ∞` -/

theorem eventually_sign_lin {A : ℝ} (B : ℝ) (hA : 0 < A) :
    ∀ᶠ R in atTop, SignType.sign (R * A + B) = 1 := by
  filter_upwards [eventually_ge_atTop ((|B| + 1) / A)] with R hR
  rw [div_le_iff₀ hA] at hR
  apply sign_pos
  nlinarith [neg_abs_le B]

theorem eventually_sign_quad {A : ℝ} (B C : ℝ) (hA : 0 < A) :
    ∀ᶠ R in atTop, SignType.sign (R ^ 2 * A + R * B + C) = 1 := by
  filter_upwards [eventually_ge_atTop (1 + (|B| + |C|) / A)] with R hR
  have hR1 : 1 ≤ R := by
    have : 0 ≤ (|B| + |C|) / A := by positivity
    linarith
  have hR2 : |B| + |C| + A ≤ R * A := by
    have := (le_sub_iff_add_le'.2 hR)
    rw [div_le_iff₀ hA] at this
    nlinarith
  apply sign_pos
  have hb : -(R * |B|) ≤ R * B := by nlinarith [neg_abs_le B]
  have hc : -|C| ≤ C := neg_abs_le C
  nlinarith [abs_nonneg B, abs_nonneg C]

/-- `R A + B` eventually has the sign of `A ≠ 0`. -/
theorem eventually_sign_lin' {A : ℝ} (B : ℝ) (hA : A ≠ 0) :
    ∀ᶠ R in atTop, SignType.sign (R * A + B) = SignType.sign A := by
  rcases lt_or_gt_of_ne hA with h | h
  · filter_upwards [eventually_sign_lin (-B) (neg_pos.2 h)] with R hR
    rw [sign_neg h]
    have : R * A + B = -(R * -A + -B) := by ring
    rw [this, Left.sign_neg, hR]
  · filter_upwards [eventually_sign_lin B h] with R hR
    rw [hR, sign_pos h]

/-- `R² A + R B + C` eventually has the sign of `A ≠ 0`. -/
theorem eventually_sign_quad' {A : ℝ} (B C : ℝ) (hA : A ≠ 0) :
    ∀ᶠ R in atTop, SignType.sign (R ^ 2 * A + R * B + C) = SignType.sign A := by
  rcases lt_or_gt_of_ne hA with h | h
  · filter_upwards [eventually_sign_quad (-B) (-C) (neg_pos.2 h)] with R hR
    rw [sign_neg h]
    have : R ^ 2 * A + R * B + C = -(R ^ 2 * -A + R * -B + -C) := by ring
    rw [this, Left.sign_neg, hR]
  · filter_upwards [eventually_sign_quad B C h] with R hR
    rw [hR, sign_pos h]

theorem orient_far_vvf (p q u : ℝ × ℝ) (h : cr (q - p) u ≠ 0) :
    ∀ᶠ R : ℝ in atTop, orient p q (R • u) = SignType.sign (cr (q - p) u) := by
  filter_upwards [eventually_sign_lin' (cr p q) h] with R hR
  rw [orient, ← hR]
  congr 1
  simp only [det3_eq, cr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub,
    Prod.snd_sub]
  ring

theorem orient_far_vff (p u v : ℝ × ℝ) (h : cr u v ≠ 0) :
    ∀ᶠ R : ℝ in atTop, orient p (R • u) (R • v) = SignType.sign (cr u v) := by
  filter_upwards [eventually_sign_quad' (-(cr u p + cr p v)) 0 h] with R hR
  rw [orient, ← hR]
  congr 1
  simp only [det3_eq, cr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem orient_far_fff (u v w : ℝ × ℝ) :
    ∀ᶠ R : ℝ in atTop, orient (R • u) (R • v) (R • w) = orient u v w := by
  filter_upwards [eventually_gt_atTop 0] with R hR
  have : det3 (R • u) (R • v) (R • w) = R ^ 2 * det3 u v w := by
    simp only [det3_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [orient, orient, this, sign_mul, sign_pos (by positivity), one_mul]

/-! ### `ε → 0⁺` -/

theorem eventually_sign_nhds {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h0 : f 0 ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), SignType.sign (f ε) = SignType.sign (f 0) := by
  apply nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne h0 with h | h
  · filter_upwards [hf.eventually (gt_mem_nhds h)] with ε hε
    rw [sign_neg hε, sign_neg h]
  · filter_upwards [hf.eventually (lt_mem_nhds h)] with ε hε
    rw [sign_pos hε, sign_pos h]

theorem eventually_sign_mul_self {g : ℝ → ℝ} (hg : ContinuousAt g 0) (h0 : g 0 ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), SignType.sign (ε * g ε) = SignType.sign (g 0) := by
  filter_upwards [eventually_sign_nhds hg h0, self_mem_nhdsWithin] with ε hε hpos
  rw [sign_mul, sign_pos (Set.mem_Ioi.1 hpos), one_mul, hε]

end OrderTypes.MinNonreal
