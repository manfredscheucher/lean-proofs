/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.Sandwich
import KHoles.CanonCalc
import KHoles.DiskShadow
import KHoles.Layer

/-!
# Per-pair domination for crossing pairs

Cases (i)-(iii) ("Crossing pairs") of the proof of part (b) of the theorem on non-convex regions
of the follow-up paper on holes in random point sets (in preparation). In the frame of a pair
(base `(0,0)`, `(ℓ,0)`) the open set `U₀` agrees with the disk `eucBall c r` in the box
`[0,ℓ] × [0,H]` and the segment crosses the disk: with `ρ = √(r² - c.2²)` the chord on the axis
is `(ℓ₁, ℓ - ℓ₂)`, `ℓ₁ = c.1 - ρ > 0`, `ℓ₂ = ℓ - c.1 - ρ ≥ ℓ₁`. Let `hᵢ = hgt r ρ ℓᵢ`,
`ε(h) = epsH r ρ h`, `K₀ = C₀ \ U₀`, `N = n - 2`, `m = n - 3`, `a = aP K₀ ℓ`.

* Tent integrals at the ends of the base: `cross_tent_right`, `cross_tent_left`, with the
  consequences `min_tent_ge_sixth` and `min_tent_ge_ratio`.
* `cross_pow_le`, `cross_N_pow_le`: `(1 - a)^m ≤ e^{-mX}` and `N (1 - a)^m ≤ 2/X` for `a ≥ X`;
  `cross_strip`: the integral over a set of apexes with `a ≥ hA` above an interval.
* Geometry: `cross_not_mem` (shadow), `cross_apex` (gap points), `cross_base`;
  `cross_aP_ge_right`, `cross_aP_ge_left`: free-set lower bounds for `a`.
* The five regions of the apex `q = (x,h)`:
  (i) `cross_region_right` (`h ≤ h₂`, `x ≥ ℓ - 3ℓ₂/2`, bound 36) and `cross_region_left`
  (`h ≤ h₁`, `x ≤ 3ℓ₁/2`, bound 36); (ii) `cross_region_mid` (`h₁ < h ≤ h₂`, `x ≤ ℓ₁ + ε(h)`,
  bound `96 √(2r) ℓ √h₂ / ℓ₂²`); (iii) `cross_region_sector` (`h > h₂`, `d(q) ≥ h`, bound
  `(ℓ₁ + ℓ₂) 8/h₂`) and `cross_region_layer` (`h > h₂`, `d(q) < h`, bound
  `8 (CK + 1) / √(ℓ₂³/(256 r))`); `cross_cover`: they cover the domain.
* `Bcross r Δ CK = 72 + 48 |Δ|^{3/2} + 128 r |Δ|^{1/2} + 128 (CK + 1) √r` and the main theorem
  `canon_cross_le`: `N ∫_{lensP ℓ ∩ K₀ ∩ {q₂ > 0}} (1 - a)^m ≤ Bcross (1 + ℓ₂^{-3/2})`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-! ### Tent integrals at the ends of the base -/

section Tent

variable {ℓ x : ℝ}

/-- `∫_{ℓ-L}^ℓ τ_x ≥ min (L/2) (L²/(2(ℓ-x)))` for `0 < L ≤ ℓ`. -/
lemma cross_tent_right (hx : 0 < x) (hxℓ : x < ℓ) {L : ℝ} (hL : 0 < L) (hLℓ : L ≤ ℓ) :
    ENNReal.ofReal (min (L / 2) (L ^ 2 / (2 * (ℓ - x)))) ≤
      ∫⁻ s in Icc (ℓ - L) ℓ, ENNReal.ofReal (tentP ℓ x s) := by
  rcases le_or_gt (ℓ - L) x with hc | hc
  · refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
    have := lintegral_tentP_Icc_ge hx hxℓ (α := ℓ - L) (β := ℓ) (by linarith) hc hxℓ.le le_rfl
    rwa [show (ℓ - (ℓ - L)) / 2 = L / 2 by ring] at this
  · refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (le_of_eq ?_)
    have hl : 0 < ℓ - x := sub_pos.2 hxℓ
    rw [setLIntegral_congr_fun measurableSet_Icc
      (g := fun s => ENNReal.ofReal ((ℓ - s) / (ℓ - x)))
      (fun s hs => by rw [tentP_eq_right hx hxℓ (by linarith [hs.1])]),
      lintegral_Icc_ofReal (by fun_prop) (by linarith)
        (fun s hs => div_nonneg (by linarith [hs.2]) hl.le),
      intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    congr 1
    field_simp
    ring

/-- `∫_0^L τ_x ≥ min (L/2) (L²/(2x))` for `0 < L ≤ ℓ`. -/
lemma cross_tent_left (hx : 0 < x) (hxℓ : x < ℓ) {L : ℝ} (hL : 0 < L) (hLℓ : L ≤ ℓ) :
    ENNReal.ofReal (min (L / 2) (L ^ 2 / (2 * x))) ≤
      ∫⁻ s in Icc 0 L, ENNReal.ofReal (tentP ℓ x s) := by
  rcases le_or_gt x L with hc | hc
  · refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
    have := lintegral_tentP_Icc_ge hx hxℓ (α := 0) (β := L) le_rfl hx.le hc hLℓ
    rwa [sub_zero] at this
  · refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (le_of_eq ?_)
    rw [setLIntegral_congr_fun measurableSet_Icc (g := fun s => ENNReal.ofReal (s / x))
      (fun s hs => by rw [tentP_eq_left (hs.2.trans hc.le)]),
      lintegral_Icc_ofReal (by fun_prop) hL.le (fun s hs => div_nonneg hs.1 hx.le),
      intervalIntegral.integral_div, integral_id]
    congr 1
    field_simp
    ring

end Tent

/-- If `y ≤ 3L` then `min (L/2) (L²/(2y)) ≥ L/6`. -/
lemma min_tent_ge_sixth {L y : ℝ} (hL : 0 < L) (hy : 0 < y) (hyL : y ≤ 3 * L) :
    L / 6 ≤ min (L / 2) (L ^ 2 / (2 * y)) :=
  le_min (by linarith) (by rw [le_div_iff₀ (by positivity)]; nlinarith)

/-- If `y ≤ ℓ` and `L ≤ ℓ` then `min (L/2) (L²/(2y)) ≥ L²/(2ℓ)`. -/
lemma min_tent_ge_ratio {L y ℓ : ℝ} (hL : 0 < L) (hy : 0 < y) (hyℓ : y ≤ ℓ) (hLℓ : L ≤ ℓ) :
    L ^ 2 / (2 * ℓ) ≤ min (L / 2) (L ^ 2 / (2 * y)) :=
  le_min (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))

/-! ### From lower bounds on `a` to the integrand -/

/-- `(1 - A)^m ≤ e^{-mX}` for `A ≥ X ≥ 0`. -/
lemma cross_pow_le {A : ℝ≥0∞} {X : ℝ} (hX : 0 ≤ X) (hA : ENNReal.ofReal X ≤ A) (m : ℕ) :
    (1 - A) ^ m ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) * X)) := by
  calc (1 - A) ^ m ≤ (1 - ENNReal.ofReal X) ^ m := by gcongr
    _ ≤ _ := by simpa [ENNReal.toReal_ofReal hX] using one_sub_pow_le_exp (ENNReal.ofReal X) m

/-- `N (1 - A)^m ≤ 2/X` for `A ≥ X > 0`. -/
lemma cross_N_pow_le {n : ℕ} (hn : 4 ≤ n) {A : ℝ≥0∞} {X : ℝ} (hX : 0 < X)
    (hA : ENNReal.ofReal X ≤ A) :
    ((n - 2 : ℕ) : ℝ≥0∞) * (1 - A) ^ (n - 3) ≤ ENNReal.ofReal (2 / X) := by
  calc ((n - 2 : ℕ) : ℝ≥0∞) * (1 - A) ^ (n - 3)
      ≤ ((n - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((n - 3 : ℕ) : ℝ) * X)) := by
        gcongr
        exact cross_pow_le hX.le hA _
    _ = ENNReal.ofReal (((n - 2 : ℕ) : ℝ) * Real.exp (-((n - 3 : ℕ) : ℝ) * X)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (N_exp_le hn hX)

/-- Strip bound: if `a(q) ≥ q₂ A` on a set `R ⊆ I × (0, ∞)` with `|I| ≤ w`, then
`N ∫_R (1 - a)^m ≤ w · 2/A`. -/
lemma cross_strip {n : ℕ} (hn : 4 ≤ n) {a : ℝ × ℝ → ℝ≥0∞} {R : Set (ℝ × ℝ)} {I : Set ℝ}
    {A w : ℝ} (hA : 0 < A) (hI : volume I ≤ ENNReal.ofReal w) (hR : R ⊆ I ×ˢ Ioi 0)
    (ha : ∀ q ∈ R, ENNReal.ofReal (q.2 * A) ≤ a q) :
    ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in R, (1 - a q) ^ (n - 3) ≤
      ENNReal.ofReal w * ENNReal.ofReal (2 / A) := by
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine le_trans (setLIntegral_mono (by fun_prop) fun q hq => ?_)
    (setLIntegral_strip_exp_le hn hA hI hR)
  have h2 : 0 ≤ q.2 * A := mul_nonneg (le_of_lt (hR hq).2) hA.le
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  gcongr
  exact cross_pow_le h2 (ha q hq) _

/-! ### Geometry of the crossing disk -/

section Geometry

variable {U₀ : Set (ℝ × ℝ)} {c : ℝ × ℝ} {r ρ ℓ H : ℝ}

/-- Shadow: a point of `U₀` in the box `[0, ℓ] × [0, h]`, `h ≤ H`, lies within
`ρ + ε(h)` of `c.1`. -/
lemma cross_not_mem (hr : 0 < r) (hρ : 0 < ρ) (hρ2 : ρ ^ 2 = r ^ 2 - c.2 ^ 2)
    (hloc : ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ ℓ → 0 ≤ q.2 → q.2 ≤ H → (q ∈ U₀ ↔ q ∈ eucBall c r))
    {h : ℝ} (hhH : h ≤ H) {s t : ℝ} (hs : s ∈ Icc 0 ℓ) (ht : t ∈ Icc 0 h) (hU : (s, t) ∈ U₀) :
    |s - c.1| < ρ + epsH r ρ h := by
  have hb := (hloc (s, t) hs.1 hs.2 ht.1 (ht.2.trans hhH)).1 hU
  simp only [mem_eucBall, sqDist, one_mul] at hb
  exact shadow_cross hr hρ hρ2 ht.1 ht.2 hb

/-- Gap points: an apex `(x, h) ∉ U₀`, `0 < h ≤ H`, satisfies `x ≤ c.1 - ρ + ε(h)` or
`x ≥ c.1 + ρ - ε(h)`. -/
lemma cross_apex (hr : 0 < r) (hρ : 0 < ρ) (hρ2 : ρ ^ 2 = r ^ 2 - c.2 ^ 2)
    (hloc : ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ ℓ → 0 ≤ q.2 → q.2 ≤ H → (q ∈ U₀ ↔ q ∈ eucBall c r))
    {x h : ℝ} (hx0 : 0 ≤ x) (hxℓ : x ≤ ℓ) (hh : 0 < h) (hhH : h ≤ H) (hq : (x, h) ∉ U₀) :
    x ≤ c.1 - ρ + epsH r ρ h ∨ c.1 + ρ - epsH r ρ h ≤ x := by
  have hb : (x, h) ∉ eucBall c r := fun hb => hq ((hloc (x, h) hx0 hxℓ hh.le hhH).2 hb)
  simp only [mem_eucBall, sqDist, one_mul, not_lt] at hb
  have hε := epsH_nonneg hr.le hρ.le hh.le
  by_cases hs : |x - c.1| < ρ
  · have := gap_point hr hρ hρ2 hs hh hb
    rcases le_total x c.1 with h1 | h1
    · left; rw [abs_of_nonpos (by linarith)] at this; linarith
    · right; rw [abs_of_nonneg (by linarith)] at this; linarith
  · push Not at hs
    rcases le_total x c.1 with h1 | h1
    · left; rw [abs_of_nonpos (by linarith)] at hs; linarith
    · right; rw [abs_of_nonneg (by linarith)] at hs; linarith

/-- A base point `(x, 0) ∉ U₀` lies outside the chord: `x ≤ c.1 - ρ` or `x ≥ c.1 + ρ`. -/
lemma cross_base (hρ2 : ρ ^ 2 = r ^ 2 - c.2 ^ 2)
    (hloc : ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ ℓ → 0 ≤ q.2 → q.2 ≤ H → (q ∈ U₀ ↔ q ∈ eucBall c r))
    (hH : 0 ≤ H) {x : ℝ} (hx0 : 0 ≤ x) (hxℓ : x ≤ ℓ) (hq : (x, (0 : ℝ)) ∉ U₀) :
    x ≤ c.1 - ρ ∨ c.1 + ρ ≤ x := by
  have hb : (x, (0 : ℝ)) ∉ eucBall c r := fun hb => hq ((hloc (x, 0) hx0 hxℓ le_rfl hH).2 hb)
  simp only [mem_eucBall, sqDist, one_mul, not_lt] at hb
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.2 hc.1) (sub_pos.2 hc.2)]

/-- Free set on the right: for `h ≤ h₂ = hgt r ρ ℓ₂`, `a(x,h) ≥ h ∫_{ℓ-ℓ₂/2}^ℓ τ_x`. -/
lemma cross_aP_ge_right {C₀ : Set (ℝ × ℝ)} (hC₀ : MeasurableSet C₀) (hU₀ : IsOpen U₀)
    (hr : 0 < r) (hρ : 0 < ρ) (hρ2 : ρ ^ 2 = r ^ 2 - c.2 ^ 2)
    (hloc : ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ ℓ → 0 ≤ q.2 → q.2 ≤ H → (q ∈ U₀ ↔ q ∈ eucBall c r))
    {ℓ₂ : ℝ} (hℓ₂ : ℓ₂ = ℓ - c.1 - ρ) (h0ℓ₂ : 0 < ℓ₂) (hℓ₂ℓ : ℓ₂ ≤ ℓ) {x h : ℝ} (hx : 0 < x)
    (hxℓ : x < ℓ) (hh : 0 < h) (hhH : h ≤ H) (hh₂ : h ≤ hgt r ρ ℓ₂)
    (hT : triP ℓ (x, h) ⊆ C₀) :
    ENNReal.ofReal h * ENNReal.ofReal (min (ℓ₂ / 2 / 2) ((ℓ₂ / 2) ^ 2 / (2 * (ℓ - x)))) ≤
      aP (C₀ \ U₀) ℓ (x, h) := by
  have hε : epsH r ρ h ≤ ℓ₂ / 2 := epsH_le_of_le_hgt hr hρ h0ℓ₂.le hh₂
  have hfree : ∀ s ∈ Icc 0 ℓ, s ∉ Ioo (c.1 - ρ - epsH r ρ h) (c.1 + ρ + epsH r ρ h) →
      ∀ t ∈ Icc 0 h, (s, t) ∉ U₀ := by
    intro s hs hS t ht hU
    have := cross_not_mem hr hρ hρ2 hloc hhH hs ht hU
    exact hS ⟨by linarith [neg_abs_le (s - c.1)], by linarith [le_abs_self (s - c.1)]⟩
  refine le_trans ?_ (aP_ge_of_free hC₀ hU₀.measurableSet hx hxℓ hh hT hfree)
  gcongr
  refine le_trans (cross_tent_right hx hxℓ (by linarith) (by linarith)) (lintegral_mono_set ?_)
  intro s hs
  exact ⟨⟨by linarith [hs.1], hs.2⟩, fun hS => by linarith [hS.2, hs.1]⟩

/-- Free set on the left: for `h ≤ h₁ = hgt r ρ ℓ₁`, `a(x,h) ≥ h ∫_0^{ℓ₁/2} τ_x`. -/
lemma cross_aP_ge_left {C₀ : Set (ℝ × ℝ)} (hC₀ : MeasurableSet C₀) (hU₀ : IsOpen U₀)
    (hr : 0 < r) (hρ : 0 < ρ) (hρ2 : ρ ^ 2 = r ^ 2 - c.2 ^ 2)
    (hloc : ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ ℓ → 0 ≤ q.2 → q.2 ≤ H → (q ∈ U₀ ↔ q ∈ eucBall c r))
    {ℓ₁ : ℝ} (hℓ₁ : ℓ₁ = c.1 - ρ) (h0ℓ₁ : 0 < ℓ₁) (hℓ₁ℓ : ℓ₁ ≤ ℓ) {x h : ℝ} (hx : 0 < x)
    (hxℓ : x < ℓ) (hh : 0 < h) (hhH : h ≤ H) (hh₁ : h ≤ hgt r ρ ℓ₁)
    (hT : triP ℓ (x, h) ⊆ C₀) :
    ENNReal.ofReal h * ENNReal.ofReal (min (ℓ₁ / 2 / 2) ((ℓ₁ / 2) ^ 2 / (2 * x))) ≤
      aP (C₀ \ U₀) ℓ (x, h) := by
  have hε : epsH r ρ h ≤ ℓ₁ / 2 := epsH_le_of_le_hgt hr hρ h0ℓ₁.le hh₁
  have hfree : ∀ s ∈ Icc 0 ℓ, s ∉ Ioo (c.1 - ρ - epsH r ρ h) (c.1 + ρ + epsH r ρ h) →
      ∀ t ∈ Icc 0 h, (s, t) ∉ U₀ := by
    intro s hs hS t ht hU
    have := cross_not_mem hr hρ hρ2 hloc hhH hs ht hU
    exact hS ⟨by linarith [neg_abs_le (s - c.1)], by linarith [le_abs_self (s - c.1)]⟩
  refine le_trans ?_ (aP_ge_of_free hC₀ hU₀.measurableSet hx hxℓ hh hT hfree)
  gcongr
  refine le_trans (cross_tent_left hx hxℓ (by linarith) (by linarith)) (lintegral_mono_set ?_)
  intro s hs
  exact ⟨⟨hs.1, by linarith [hs.2]⟩, fun hS => by linarith [hS.1, hs.2]⟩

end Geometry

/-- `hgt r ρ` is monotone. -/
lemma cross_hgt_mono {r ρ a b : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hab : a ≤ b) :
    hgt r ρ a ≤ hgt r ρ b :=
  max_le_max (by gcongr) (by gcongr)

/-- `hgt r ρ ℓ ≥ ℓ²/(8r)`. -/
lemma cross_hgt_ge_sq {r ρ ℓ : ℝ} : ℓ ^ 2 / (8 * r) ≤ hgt r ρ ℓ := le_max_left _ _
/-- `ℓ₂³/(256r) ≤ h₂ (ℓ₂/2)²/(2ℓ)` for `h₂ = hgt r ρ ℓ₂`, `ℓ = ℓ₁ + ℓ₂ + 2ρ`, `ℓ₁ ≤ ℓ₂`
(uses `ℓ ≤ 2ℓ₂ + 2ρ`). -/
lemma cross_alpha_le {r ρ ℓ ℓ₁ ℓ₂ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (h0ℓ₁ : 0 < ℓ₁)
    (hℓ₁₂ : ℓ₁ ≤ ℓ₂) (hℓ : ℓ = ℓ₁ + ℓ₂ + 2 * ρ) :
    ℓ₂ ^ 3 / (256 * r) ≤ hgt r ρ ℓ₂ * ((ℓ₂ / 2) ^ 2 / (2 * ℓ)) := by
  have h0ℓ₂ : 0 < ℓ₂ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have e1 : ℓ₂ ^ 2 ≤ 8 * r * hgt r ρ ℓ₂ := by
    have := (le_max_left (ℓ₂ ^ 2 / (8 * r)) (ρ * ℓ₂ / (4 * r)))
    rw [div_le_iff₀ (by positivity)] at this
    unfold hgt; linarith
  have e2 : ρ * ℓ₂ ≤ 4 * r * hgt r ρ ℓ₂ := by
    have := (le_max_right (ℓ₂ ^ 2 / (8 * r)) (ρ * ℓ₂ / (4 * r)))
    rw [div_le_iff₀ (by positivity)] at this
    unfold hgt; linarith
  have key : ℓ₂ * ℓ ≤ 32 * r * hgt r ρ ℓ₂ := by nlinarith
  rw [show hgt r ρ ℓ₂ * ((ℓ₂ / 2) ^ 2 / (2 * ℓ)) = hgt r ρ ℓ₂ * ℓ₂ ^ 2 / (8 * ℓ) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg ℓ₂)]

/-! ### The five regions of the apex -/

section Regions

variable {C₀ U₀ : Set (ℝ × ℝ)} {c : ℝ × ℝ} {ℓ r ρ ℓ₁ ℓ₂ H : ℝ} {n : ℕ}
  (hℓ : 0 < ℓ) (hCvx : Convex ℝ C₀) (hC₀ : MeasurableSet C₀) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ C₀)
  (hℓC : (ℓ, (0 : ℝ)) ∈ C₀) (hU₀ : IsOpen U₀) (hr : 0 < r) (hρ : 0 < ρ)
  (hρ2 : ρ ^ 2 = r ^ 2 - c.2 ^ 2)
  (hloc : ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ ℓ → 0 ≤ q.2 → q.2 ≤ H → (q ∈ U₀ ↔ q ∈ eucBall c r))
  (hℓ₁ : ℓ₁ = c.1 - ρ) (hℓ₂ : ℓ₂ = ℓ - c.1 - ρ) (h0ℓ₁ : 0 < ℓ₁) (hℓ₁₂ : ℓ₁ ≤ ℓ₂)
  (hH : hgt r ρ ℓ₂ ≤ H) (hn : 4 ≤ n)

include hℓ hCvx hC₀ h0 hℓC hU₀ hr hρ hρ2 hloc hℓ₁ hℓ₂ h0ℓ₁ hℓ₁₂ hH hn

/-- Region (i), right end: `h ≤ h₂`, `x ≥ ℓ - 3ℓ₂/2`; here `a ≥ h ℓ₂/12`. -/
theorem cross_region_right :
    ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in {q : ℝ × ℝ | q ∈ lensP ℓ ∩ (C₀ \ U₀) ∧ 0 < q.2 ∧
        q.2 ≤ hgt r ρ ℓ₂ ∧ ℓ - 3 * ℓ₂ / 2 ≤ q.1}, (1 - aP (C₀ \ U₀) ℓ q) ^ (n - 3) ≤
      ENNReal.ofReal 36 := by
  have h0ℓ₂ : 0 < ℓ₂ := by linarith
  have hℓ₂ℓ : ℓ₂ ≤ ℓ := by linarith
  have hfin := cross_strip hn (A := ℓ₂ / 12) (w := 3 * ℓ₂ / 2) (I := Icc (ℓ - 3 * ℓ₂ / 2) ℓ)
    (a := aP (C₀ \ U₀) ℓ)
    (R := {q : ℝ × ℝ | q ∈ lensP ℓ ∩ (C₀ \ U₀) ∧ 0 < q.2 ∧ q.2 ≤ hgt r ρ ℓ₂ ∧
      ℓ - 3 * ℓ₂ / 2 ≤ q.1}) (by positivity)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith))
    (fun q hq => ⟨⟨hq.2.2.2, (lensP_bounds hℓ hq.1.1).2.1.le⟩, hq.2.1⟩) ?_
  · rw [← ENNReal.ofReal_mul (by positivity)] at hfin
    refine hfin.trans_eq (congrArg ENNReal.ofReal ?_)
    field_simp
    ring
  · rintro ⟨x, h⟩ ⟨⟨hL, hC, hU⟩, hh, hh₂, hx3⟩
    obtain ⟨hx, hxℓ, -⟩ := lensP_bounds hℓ hL
    refine le_trans ?_ (cross_aP_ge_right hC₀ hU₀ hr hρ hρ2 hloc hℓ₂ h0ℓ₂ hℓ₂ℓ hx hxℓ hh
      (hh₂.trans hH) hh₂ (triP_subset hCvx h0 hℓC hC))
    rw [← ENNReal.ofReal_mul hh.le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hh.le)
    have := min_tent_ge_sixth (L := ℓ₂ / 2) (y := ℓ - x) (by positivity) (by linarith)
      (by simp only at hx3; linarith)
    linarith

/-- Region (i), left end: `h ≤ h₁`, `x ≤ 3ℓ₁/2`; here `a ≥ h ℓ₁/12`. -/
theorem cross_region_left :
    ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in {q : ℝ × ℝ | q ∈ lensP ℓ ∩ (C₀ \ U₀) ∧ 0 < q.2 ∧
        q.2 ≤ hgt r ρ ℓ₁ ∧ q.1 ≤ 3 * ℓ₁ / 2}, (1 - aP (C₀ \ U₀) ℓ q) ^ (n - 3) ≤
      ENNReal.ofReal 36 := by
  have hℓ₁ℓ : ℓ₁ ≤ ℓ := by linarith
  have hh₁₂ : hgt r ρ ℓ₁ ≤ hgt r ρ ℓ₂ := cross_hgt_mono hr hρ.le h0ℓ₁.le hℓ₁₂
  have hfin := cross_strip hn (A := ℓ₁ / 12) (w := 3 * ℓ₁ / 2) (I := Icc 0 (3 * ℓ₁ / 2))
    (a := aP (C₀ \ U₀) ℓ)
    (R := {q : ℝ × ℝ | q ∈ lensP ℓ ∩ (C₀ \ U₀) ∧ 0 < q.2 ∧ q.2 ≤ hgt r ρ ℓ₁ ∧
      q.1 ≤ 3 * ℓ₁ / 2}) (by positivity)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith))
    (fun q hq => ⟨⟨(lensP_bounds hℓ hq.1.1).1.le, hq.2.2.2⟩, hq.2.1⟩) ?_
  · rw [← ENNReal.ofReal_mul (by positivity)] at hfin
    refine hfin.trans_eq (congrArg ENNReal.ofReal ?_)
    field_simp
    ring
  · rintro ⟨x, h⟩ ⟨⟨hL, hC, hU⟩, hh, hh₁, hx3⟩
    obtain ⟨hx, hxℓ, -⟩ := lensP_bounds hℓ hL
    refine le_trans ?_ (cross_aP_ge_left hC₀ hU₀ hr hρ hρ2 hloc hℓ₁ h0ℓ₁ hℓ₁ℓ hx hxℓ hh
      ((hh₁.trans hh₁₂).trans hH) hh₁ (triP_subset hCvx h0 hℓC hC))
    rw [← ENNReal.ofReal_mul hh.le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hh.le)
    have := min_tent_ge_sixth (L := ℓ₁ / 2) (y := x) (by positivity) hx
      (by simp only at hx3; linarith)
    linarith

/-- Region (ii): `h₁ < h ≤ h₂`, `x ≤ ℓ₁ + ε(h)`; here `a ≥ h ℓ₂²/(8ℓ)` and the fibre has length
`≤ 3 ε(h) ≤ 3 √(2rh)`. -/
theorem cross_region_mid :
    ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in {q : ℝ × ℝ | q ∈ lensP ℓ ∩ (C₀ \ U₀) ∧ hgt r ρ ℓ₁ < q.2 ∧
        q.2 ≤ hgt r ρ ℓ₂ ∧ q.1 ≤ ℓ₁ + epsH r ρ q.2}, (1 - aP (C₀ \ U₀) ℓ q) ^ (n - 3) ≤
      ENNReal.ofReal (96 * Real.sqrt (2 * r) * ℓ * Real.sqrt (hgt r ρ ℓ₂) / ℓ₂ ^ 2) := by
  have h0ℓ₂ : 0 < ℓ₂ := by linarith
  have hℓ₂ℓ : ℓ₂ ≤ ℓ := by linarith
  have hh₁0 : 0 ≤ hgt r ρ ℓ₁ := hgt_nonneg hr hρ h0ℓ₁.le
  have hf : Measurable fun h : ℝ => ENNReal.ofReal (16 * ℓ / (h * ℓ₂ ^ 2)) := by fun_prop
  have hε : Measurable fun h : ℝ => epsH r ρ h := by unfold epsH; fun_prop
  set S' : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioc (hgt r ρ ℓ₁) (hgt r ρ ℓ₂) ∩
    ({q | 0 ≤ q.1} ∩ {q | q.1 ≤ ℓ₁ + epsH r ρ q.2}) with hS'_def
  have hS' : MeasurableSet S' :=
    (measurableSet_Ioc.preimage measurable_snd).inter
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst (measurable_const.add (hε.comp measurable_snd))))
  set C := 48 * Real.sqrt (2 * r) * ℓ / ℓ₂ ^ 2 with hC_def
  calc ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in {q : ℝ × ℝ | q ∈ lensP ℓ ∩ (C₀ \ U₀) ∧
          hgt r ρ ℓ₁ < q.2 ∧ q.2 ≤ hgt r ρ ℓ₂ ∧ q.1 ≤ ℓ₁ + epsH r ρ q.2},
          (1 - aP (C₀ \ U₀) ℓ q) ^ (n - 3)
      ≤ ∫⁻ q in {q : ℝ × ℝ | q ∈ lensP ℓ ∩ (C₀ \ U₀) ∧ hgt r ρ ℓ₁ < q.2 ∧
          q.2 ≤ hgt r ρ ℓ₂ ∧ q.1 ≤ ℓ₁ + epsH r ρ q.2},
          ENNReal.ofReal (16 * ℓ / (q.2 * ℓ₂ ^ 2)) := by
        rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
        refine setLIntegral_mono (hf.comp measurable_snd) ?_
        rintro ⟨x, h⟩ ⟨⟨hL, hC, hU⟩, hh₁, hh₂, -⟩
        obtain ⟨hx, hxℓ, -⟩ := lensP_bounds hℓ hL
        have hh : 0 < h := lt_of_le_of_lt hh₁0 hh₁
        have ha := cross_aP_ge_right hC₀ hU₀ hr hρ hρ2 hloc hℓ₂ h0ℓ₂ hℓ₂ℓ hx hxℓ hh
          (hh₂.trans hH) hh₂ (triP_subset hCvx h0 hℓC hC)
        have ha' : ENNReal.ofReal (h * (ℓ₂ ^ 2 / (8 * ℓ))) ≤ aP (C₀ \ U₀) ℓ (x, h) := by
          refine le_trans ?_ ha
          rw [← ENNReal.ofReal_mul hh.le]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hh.le)
          have := min_tent_ge_ratio (L := ℓ₂ / 2) (y := ℓ - x) (ℓ := ℓ) (by positivity)
            (by linarith) (by linarith) (by linarith)
          calc ℓ₂ ^ 2 / (8 * ℓ) = (ℓ₂ / 2) ^ 2 / (2 * ℓ) := by ring
            _ ≤ _ := this
        refine (cross_N_pow_le hn (by positivity) ha').trans_eq (congrArg ENNReal.ofReal ?_)
        field_simp
        ring
    _ ≤ ∫⁻ q in S', ENNReal.ofReal (16 * ℓ / (q.2 * ℓ₂ ^ 2)) := by
        refine lintegral_mono_set ?_
        rintro ⟨x, h⟩ ⟨⟨hL, -, -⟩, hh₁, hh₂, hx⟩
        exact ⟨⟨hh₁, hh₂⟩, (lensP_bounds hℓ hL).1.le, hx⟩
    _ ≤ ∫⁻ h in Ioc (hgt r ρ ℓ₁) (hgt r ρ ℓ₂),
          ENNReal.ofReal (ℓ₁ + epsH r ρ h) * ENNReal.ofReal (16 * ℓ / (h * ℓ₂ ^ 2)) :=
        setLIntegral_le_of_fiber hS' measurableSet_Ioc hf
          (I := fun h => Icc 0 (ℓ₁ + epsH r ρ h)) (w := fun h => ℓ₁ + epsH r ρ h)
          (fun q hq => ⟨hq.1, hq.2.1, hq.2.2⟩)
          (fun h _ => by rw [Real.volume_Icc, sub_zero])
    _ ≤ ∫⁻ h in Ioc (hgt r ρ ℓ₁) (hgt r ρ ℓ₂),
          ENNReal.ofReal C * ENNReal.ofReal (1 / Real.sqrt h) := by
        refine setLIntegral_mono (by fun_prop) ?_
        rintro h ⟨hh₁, -⟩
        have hh : 0 < h := lt_of_le_of_lt hh₁0 hh₁
        have hε1 := lt_epsH_of_hgt_lt hr hρ h0ℓ₁.le hh₁
        have hε2 := epsH_le_sqrt r ρ h
        have hε0 := epsH_nonneg hr.le hρ.le hh.le
        obtain ⟨u, hu, rfl⟩ : ∃ u, 0 < u ∧ h = u ^ 2 :=
          ⟨Real.sqrt h, Real.sqrt_pos.2 hh, (Real.sq_sqrt hh.le).symm⟩
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hu.le] at hε2
        rw [Real.sqrt_sq hu.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (ℓ₁ + epsH r ρ (u ^ 2)) * (16 * ℓ / (u ^ 2 * ℓ₂ ^ 2))
            ≤ (3 * (Real.sqrt (2 * r) * u)) * (16 * ℓ / (u ^ 2 * ℓ₂ ^ 2)) := by
              gcongr
              linarith
          _ = C * (1 / u) := by
              rw [hC_def]
              field_simp
              ring
    _ ≤ ∫⁻ h in Ioc 0 (hgt r ρ ℓ₂), ENNReal.ofReal C * ENNReal.ofReal (1 / Real.sqrt h) :=
        lintegral_mono_set (Ioc_subset_Ioc_left hh₁0)
    _ = ENNReal.ofReal (96 * Real.sqrt (2 * r) * ℓ * Real.sqrt (hgt r ρ ℓ₂) / ℓ₂ ^ 2) := by
        rw [lintegral_const_mul _ (by fun_prop),
          lintegral_inv_sqrt_Ioc (hgt_nonneg hr hρ h0ℓ₂.le),
          ← ENNReal.ofReal_mul (by rw [hC_def]; have := hℓ₂ℓ; positivity)]
        congr 1
        rw [hC_def]
        ring

omit hCvx hC₀ h0 hℓC in
/-- Region (iii), sector part: `h > h₂` and `d(q) ≥ h`; then `(x, 0) ∉ U₀`, so `x` lies outside
the chord, and `a ≥ h²/4`. -/
theorem cross_region_sector :
    ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in {q : ℝ × ℝ | q ∈ lensP ℓ ∩ (C₀ \ U₀) ∧
        hgt r ρ ℓ₂ < q.2 ∧ ENNReal.ofReal q.2 ≤ inrad (C₀ \ U₀) q},
        (1 - aP (C₀ \ U₀) ℓ q) ^ (n - 3) ≤
      ENNReal.ofReal ((ℓ₁ + ℓ₂) * (8 / hgt r ρ ℓ₂)) := by
  have h0ℓ₂ : 0 < ℓ₂ := by linarith
  have hh₂0 : 0 < hgt r ρ ℓ₂ :=
    lt_of_lt_of_le (by positivity : 0 < ρ * ℓ₂ / (4 * r)) (le_max_right _ _)
  have hf : Measurable fun h : ℝ => ENNReal.ofReal (8 / h ^ 2) := by fun_prop
  set S' : Set (ℝ × ℝ) :=
    Prod.snd ⁻¹' Ioi (hgt r ρ ℓ₂) ∩ Prod.fst ⁻¹' (Icc 0 ℓ₁ ∪ Icc (ℓ - ℓ₂) ℓ) with hS'_def
  have hS' : MeasurableSet S' := (measurableSet_Ioi.preimage measurable_snd).inter
    ((measurableSet_Icc.union measurableSet_Icc).preimage measurable_fst)
  calc ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in {q : ℝ × ℝ | q ∈ lensP ℓ ∩ (C₀ \ U₀) ∧
          hgt r ρ ℓ₂ < q.2 ∧ ENNReal.ofReal q.2 ≤ inrad (C₀ \ U₀) q},
          (1 - aP (C₀ \ U₀) ℓ q) ^ (n - 3)
      ≤ ∫⁻ q in {q : ℝ × ℝ | q ∈ lensP ℓ ∩ (C₀ \ U₀) ∧
          hgt r ρ ℓ₂ < q.2 ∧ ENNReal.ofReal q.2 ≤ inrad (C₀ \ U₀) q},
          ENNReal.ofReal (8 / q.2 ^ 2) := by
        rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
        refine setLIntegral_mono (hf.comp measurable_snd) ?_
        rintro ⟨x, h⟩ ⟨⟨hL, -, -⟩, hh₂, hd⟩
        have hh : 0 < h := hh₂0.trans hh₂
        have ha := aP_ge_sector (K₀ := C₀ \ U₀) hℓ hL hh
        rw [min_eq_right hd] at ha
        have ha' : ENNReal.ofReal (h ^ 2 / 4) ≤ aP (C₀ \ U₀) ℓ (x, h) := by
          refine le_trans (le_of_eq ?_) ha
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_pow hh.le]
          norm_num
        refine (cross_N_pow_le hn (by positivity) ha').trans_eq (congrArg ENNReal.ofReal ?_)
        field_simp
        ring
    _ ≤ ∫⁻ q in S', ENNReal.ofReal (8 / q.2 ^ 2) := by
        refine lintegral_mono_set ?_
        rintro ⟨x, h⟩ ⟨⟨hL, hC, hU⟩, hh₂, hd⟩
        obtain ⟨hx, hxℓ, -⟩ := lensP_bounds hℓ hL
        have hh : 0 < h := hh₂0.trans hh₂
        have hdist : eucDist (x, h) (x, 0) ≤ h := by
          simp [eucDist, sqDist, Real.sqrt_sq hh.le]
        have hb : (x, (0 : ℝ)) ∉ U₀ :=
          not_mem_of_le_inrad disjoint_sdiff_left hU₀ hh hdist hd
        rcases cross_base hρ2 hloc (hh₂0.le.trans hH) hx.le hxℓ.le hb with h1 | h1
        · exact ⟨hh₂, Or.inl ⟨hx.le, by linarith⟩⟩
        · exact ⟨hh₂, Or.inr ⟨by linarith, hxℓ.le⟩⟩
    _ ≤ ∫⁻ h in Ioi (hgt r ρ ℓ₂), ENNReal.ofReal (ℓ₁ + ℓ₂) * ENNReal.ofReal (8 / h ^ 2) :=
        setLIntegral_le_of_fiber hS' measurableSet_Ioi hf
          (I := fun _ => Icc 0 ℓ₁ ∪ Icc (ℓ - ℓ₂) ℓ) (w := fun _ => ℓ₁ + ℓ₂)
          (fun q hq => ⟨hq.1, hq.2⟩)
          (fun h _ => (measure_union_le _ _).trans (by
            rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith)
              (by linarith)]
            exact ENNReal.ofReal_le_ofReal (by linarith)))
    _ = ENNReal.ofReal ((ℓ₁ + ℓ₂) * (8 / hgt r ρ ℓ₂)) := by
        rw [lintegral_const_mul _ hf, lintegral_inv_sq_Ioi hh₂0,
          ← ENNReal.ofReal_mul (by linarith)]

/-- Region (iii), layer part: `h > h₂` and `d(q) < h`; then `a ≥ max(α, d²/4)` with
`α = ℓ₂³/(256 r)` (from `a(x,h) ≥ a(x,h₂)`), and the layer bound applies. -/
theorem cross_region_layer {CK : ℝ} (hball : eucBall c r ⊆ U₀)
    (hLB : LayerBound (C₀ \ U₀) CK) (hCK : 0 ≤ CK) :
    ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in {q : ℝ × ℝ | q ∈ lensP ℓ ∩ (C₀ \ U₀) ∧
        hgt r ρ ℓ₂ < q.2 ∧ inrad (C₀ \ U₀) q < ENNReal.ofReal q.2},
        (1 - aP (C₀ \ U₀) ℓ q) ^ (n - 3) ≤
      ENNReal.ofReal (8 * (CK + 1) / Real.sqrt (ℓ₂ ^ 3 / (256 * r))) := by
  have h0ℓ₂ : 0 < ℓ₂ := by linarith
  have hℓ₂ℓ : ℓ₂ ≤ ℓ := by linarith
  have hh₂0 : 0 < hgt r ρ ℓ₂ :=
    lt_of_lt_of_le (by positivity : 0 < ρ * ℓ₂ / (4 * r)) (le_max_right _ _)
  have hα : 0 < ℓ₂ ^ 3 / (256 * r) := by positivity
  have hKm : MeasurableSet (C₀ \ U₀) := hC₀.diff hU₀.measurableSet
  have hKc : (C₀ \ U₀)ᶜ.Nonempty :=
    ⟨c, fun hc => hc.2 (hball (by rw [mem_eucBall, sqDist_self]; positivity))⟩
  have hd : Measurable fun q : ℝ × ℝ => (inrad (C₀ \ U₀) q).toReal :=
    (measurable_inrad _).ennreal_toReal
  have hg : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (Real.exp (-((n - 3 : ℕ) : ℝ) *
      max (ℓ₂ ^ 3 / (256 * r)) ((inrad (C₀ \ U₀) q).toReal ^ 2 / 4))) := by
    fun_prop
  refine le_trans (mul_le_mul' le_rfl ?_) (lintegral_layer_le hLB hCK hKm hKc hα hn)
  refine le_trans (setLIntegral_mono hg ?_) (lintegral_mono_set fun q hq => hq.1.2)
  rintro ⟨x, h⟩ ⟨⟨hL, hC, hU⟩, hh₂, hdh⟩
  obtain ⟨hx, hxℓ, -⟩ := lensP_bounds hℓ hL
  have hh : 0 < h := hh₂0.trans hh₂
  refine cross_pow_le (le_max_of_le_left hα.le) ?_ _
  rw [ENNReal.ofReal_max]
  refine max_le ?_ ?_
  · -- `a(x,h) ≥ a(x,h₂) ≥ h₂ (ℓ₂/2)²/(2ℓ) ≥ α`
    have hT2 : triP ℓ (x, hgt r ρ ℓ₂) ⊆ C₀ :=
      (triP_mono hx hxℓ hh₂0 hh₂.le).trans (triP_subset hCvx h0 hℓC hC)
    have ha := cross_aP_ge_right hC₀ hU₀ hr hρ hρ2 hloc hℓ₂ h0ℓ₂ hℓ₂ℓ hx hxℓ hh₂0 hH le_rfl hT2
    refine le_trans ?_ (ha.trans (aP_mono hx hxℓ hh₂0 hh₂.le))
    rw [← ENNReal.ofReal_mul hh₂0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm := min_tent_ge_ratio (L := ℓ₂ / 2) (y := ℓ - x) (ℓ := ℓ) (by positivity)
      (by linarith) (by linarith) (by linarith)
    calc ℓ₂ ^ 3 / (256 * r) ≤ hgt r ρ ℓ₂ * ((ℓ₂ / 2) ^ 2 / (2 * ℓ)) :=
          cross_alpha_le hr hρ h0ℓ₁ hℓ₁₂ (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hh₂0.le
  · -- sector bound with `d < h`
    have ha := aP_ge_sector (K₀ := C₀ \ U₀) hℓ hL hh
    rw [min_eq_left hdh.le] at ha
    refine le_trans (le_of_eq ?_) ha
    have hne : inrad (C₀ \ U₀) (x, h) ≠ ⊤ := ne_top_of_lt hdh
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hne]
    norm_num

/-- Assembly: the five regions cover the domain of integration. -/
theorem cross_main {CK : ℝ} (hball : eucBall c r ⊆ U₀) (hLB : LayerBound (C₀ \ U₀) CK)
    (hCK : 0 ≤ CK) :
    ((n - 2 : ℕ) : ℝ≥0∞) *
        ∫⁻ q in lensP ℓ ∩ (C₀ \ U₀) ∩ {q | 0 < q.2}, (1 - aP (C₀ \ U₀) ℓ q) ^ (n - 3) ≤
      ENNReal.ofReal (36 + 36 + 96 * Real.sqrt (2 * r) * ℓ * Real.sqrt (hgt r ρ ℓ₂) / ℓ₂ ^ 2 +
        (ℓ₁ + ℓ₂) * (8 / hgt r ρ ℓ₂) + 8 * (CK + 1) / Real.sqrt (ℓ₂ ^ 3 / (256 * r))) := by
  have h0ℓ₂ : 0 < ℓ₂ := by linarith
  have hh₂0 : 0 < hgt r ρ ℓ₂ :=
    lt_of_lt_of_le (by positivity : 0 < ρ * ℓ₂ / (4 * r)) (le_max_right _ _)
  set F : ℝ × ℝ → ℝ≥0∞ := fun q => (1 - aP (C₀ \ U₀) ℓ q) ^ (n - 3) with hF
  set S1 := {q : ℝ × ℝ | q ∈ lensP ℓ ∩ (C₀ \ U₀) ∧ 0 < q.2 ∧
    q.2 ≤ hgt r ρ ℓ₂ ∧ ℓ - 3 * ℓ₂ / 2 ≤ q.1}
  set S2 := {q : ℝ × ℝ | q ∈ lensP ℓ ∩ (C₀ \ U₀) ∧ 0 < q.2 ∧
    q.2 ≤ hgt r ρ ℓ₁ ∧ q.1 ≤ 3 * ℓ₁ / 2}
  set S3 := {q : ℝ × ℝ | q ∈ lensP ℓ ∩ (C₀ \ U₀) ∧ hgt r ρ ℓ₁ < q.2 ∧
    q.2 ≤ hgt r ρ ℓ₂ ∧ q.1 ≤ ℓ₁ + epsH r ρ q.2}
  set S4 := {q : ℝ × ℝ | q ∈ lensP ℓ ∩ (C₀ \ U₀) ∧
    hgt r ρ ℓ₂ < q.2 ∧ ENNReal.ofReal q.2 ≤ inrad (C₀ \ U₀) q}
  set S5 := {q : ℝ × ℝ | q ∈ lensP ℓ ∩ (C₀ \ U₀) ∧
    hgt r ρ ℓ₂ < q.2 ∧ inrad (C₀ \ U₀) q < ENNReal.ofReal q.2}
  have hcov : lensP ℓ ∩ (C₀ \ U₀) ∩ {q | 0 < q.2} ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
    rintro ⟨x, h⟩ ⟨⟨hL, hC, hU⟩, hh⟩
    obtain ⟨hx, hxℓ, -⟩ := lensP_bounds hℓ hL
    have hq : ((x, h) : ℝ × ℝ) ∈ lensP ℓ ∩ (C₀ \ U₀) := ⟨hL, hC, hU⟩
    simp only [mem_ofPred_eq] at hh
    rcases le_or_gt h (hgt r ρ ℓ₂) with hh₂ | hh₂
    · have hε₂ := epsH_le_of_le_hgt hr hρ h0ℓ₂.le hh₂
      rcases cross_apex hr hρ hρ2 hloc hx.le hxℓ.le hh (hh₂.trans hH) hU with h1 | h1
      · rcases le_or_gt h (hgt r ρ ℓ₁) with hh₁ | hh₁
        · have hε₁ := epsH_le_of_le_hgt hr hρ h0ℓ₁.le hh₁
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hq, hh, hh₁, by simp only; linarith⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨hq, hh₁, hh₂, by simp only; linarith⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hq, hh, hh₂, by simp only; linarith⟩)))
    · rcases le_or_gt (ENNReal.ofReal h) (inrad (C₀ \ U₀) (x, h)) with hd | hd
      · exact Or.inl (Or.inr ⟨hq, hh₂, hd⟩)
      · exact Or.inr ⟨hq, hh₂, hd⟩
  have hunion : ∫⁻ q in lensP ℓ ∩ (C₀ \ U₀) ∩ {q | 0 < q.2}, F q ≤
      (∫⁻ q in S1, F q) + (∫⁻ q in S2, F q) + (∫⁻ q in S3, F q) + (∫⁻ q in S4, F q) +
        ∫⁻ q in S5, F q := by
    refine (lintegral_mono_set hcov).trans ?_
    refine (lintegral_union_le _ _ _).trans ?_
    gcongr
    refine (lintegral_union_le _ _ _).trans ?_
    gcongr
    refine (lintegral_union_le _ _ _).trans ?_
    gcongr
    exact lintegral_union_le _ _ _
  have h1 := cross_region_right hℓ hCvx hC₀ h0 hℓC hU₀ hr hρ hρ2 hloc hℓ₁ hℓ₂ h0ℓ₁ hℓ₁₂ hH hn
  have h2 := cross_region_left hℓ hCvx hC₀ h0 hℓC hU₀ hr hρ hρ2 hloc hℓ₁ hℓ₂ h0ℓ₁ hℓ₁₂ hH hn
  have h3 := cross_region_mid hℓ hCvx hC₀ h0 hℓC hU₀ hr hρ hρ2 hloc hℓ₁ hℓ₂ h0ℓ₁ hℓ₁₂ hH hn
  have h4 := cross_region_sector (C₀ := C₀) hℓ hU₀ hr hρ hρ2 hloc hℓ₁ hℓ₂ h0ℓ₁ hℓ₁₂ hH hn
  have h5 := cross_region_layer hℓ hCvx hC₀ h0 hℓC hU₀ hr hρ hρ2 hloc hℓ₁ hℓ₂ h0ℓ₁ hℓ₁₂ hH hn
    hball hLB hCK
  have hP3 : 0 ≤ 96 * Real.sqrt (2 * r) * ℓ * Real.sqrt (hgt r ρ ℓ₂) / ℓ₂ ^ 2 := by
    have := hℓ.le; positivity
  have hP4 : 0 ≤ (ℓ₁ + ℓ₂) * (8 / hgt r ρ ℓ₂) :=
    mul_nonneg (by linarith) (div_nonneg (by norm_num) hh₂0.le)
  have hP5 : 0 ≤ 8 * (CK + 1) / Real.sqrt (ℓ₂ ^ 3 / (256 * r)) := by
    have := hCK; positivity
  rw [ENNReal.ofReal_add (by linarith) hP5, ENNReal.ofReal_add (by linarith) hP4,
    ENNReal.ofReal_add (by norm_num) hP3, ENNReal.ofReal_add (by norm_num) (by norm_num)]
  calc ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in lensP ℓ ∩ (C₀ \ U₀) ∩ {q | 0 < q.2}, F q
      ≤ ((n - 2 : ℕ) : ℝ≥0∞) * ((∫⁻ q in S1, F q) + (∫⁻ q in S2, F q) + (∫⁻ q in S3, F q) +
          (∫⁻ q in S4, F q) + ∫⁻ q in S5, F q) := mul_le_mul' le_rfl hunion
    _ = ((n - 2 : ℕ) : ℝ≥0∞) * (∫⁻ q in S1, F q) + ((n - 2 : ℕ) : ℝ≥0∞) * (∫⁻ q in S2, F q) +
          ((n - 2 : ℕ) : ℝ≥0∞) * (∫⁻ q in S3, F q) + ((n - 2 : ℕ) : ℝ≥0∞) * (∫⁻ q in S4, F q) +
          ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in S5, F q := by ring
    _ ≤ _ := by gcongr

end Regions

/-! ### The constant and the main theorem -/

/-- The constant of the crossing case:
`Bcross r Δ CK = 72 + 48 |Δ|^{3/2} + 128 r |Δ|^{1/2} + 128 (CK + 1) √r`. -/
noncomputable def Bcross (r Δ CK : ℝ) : ℝ :=
  72 + 48 * |Δ| * Real.sqrt |Δ| + 128 * r * Real.sqrt |Δ| + 128 * (CK + 1) * Real.sqrt r

/-- `η^{-3/2} = 1/u³` for `η = u²`, `u > 0`. -/
lemma cross_rpow_sq {u : ℝ} (hu : 0 < u) : (u ^ 2) ^ (-(3 / 2 : ℝ)) = 1 / u ^ 3 := by
  rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le,
    show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]

/-- The final real inequality: the five region bounds sum to at most
`Bcross (1 + ℓ₂^{-3/2})` (with `D = |Δ| ≥ ℓ`). -/
lemma cross_final {r ρ ℓ ℓ₁ ℓ₂ D CK : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (h0ℓ₁ : 0 < ℓ₁)
    (hℓ₁₂ : ℓ₁ ≤ ℓ₂) (hℓ : ℓ = ℓ₁ + ℓ₂ + 2 * ρ) (hℓD : ℓ ≤ D) (hCK : 0 ≤ CK) :
    36 + 36 + 96 * Real.sqrt (2 * r) * ℓ * Real.sqrt (hgt r ρ ℓ₂) / ℓ₂ ^ 2 +
        (ℓ₁ + ℓ₂) * (8 / hgt r ρ ℓ₂) + 8 * (CK + 1) / Real.sqrt (ℓ₂ ^ 3 / (256 * r)) ≤
      (72 + 48 * D * Real.sqrt D + 128 * r * Real.sqrt D + 128 * (CK + 1) * Real.sqrt r) *
        (1 + ℓ₂ ^ (-(3 / 2 : ℝ))) := by
  have h0ℓ₂ : 0 < ℓ₂ := by linarith
  have hD : 0 < D := by linarith
  have hh₂0 : 0 < hgt r ρ ℓ₂ :=
    lt_of_lt_of_le (by positivity : 0 < ρ * ℓ₂ / (4 * r)) (le_max_right _ _)
  have hh₂D : hgt r ρ ℓ₂ ≤ ℓ₂ * D / (8 * r) := by
    refine max_le ?_ ?_
    · exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos h0ℓ₂ hr]
  have hh₂ge := cross_hgt_ge_sq (r := r) (ρ := ρ) (ℓ := ℓ₂)
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 < u ∧ ℓ₂ = u ^ 2 :=
    ⟨Real.sqrt ℓ₂, Real.sqrt_pos.2 h0ℓ₂, (Real.sq_sqrt h0ℓ₂.le).symm⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 < v ∧ D = v ^ 2 :=
    ⟨Real.sqrt D, Real.sqrt_pos.2 hD, (Real.sq_sqrt hD.le).symm⟩
  obtain ⟨w, hw, rfl⟩ : ∃ w, 0 < w ∧ r = w ^ 2 :=
    ⟨Real.sqrt r, Real.sqrt_pos.2 hr, (Real.sq_sqrt hr.le).symm⟩
  set h₂ := hgt (w ^ 2) ρ (u ^ 2) with hh₂def
  have huv : u ≤ v := by nlinarith
  rw [cross_rpow_sq hu, Real.sqrt_sq hv.le, Real.sqrt_sq hw.le]
  -- region (ii)
  have hA : Real.sqrt (2 * w ^ 2) * Real.sqrt h₂ ≤ u * v / 2 := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ u * v / 2)]
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_left hh₂D (by positivity : (0 : ℝ) ≤ 2 * w ^ 2)
    calc 2 * w ^ 2 * h₂ ≤ 2 * w ^ 2 * (u ^ 2 * v ^ 2 / (8 * w ^ 2)) := this
      _ = (u * v / 2) ^ 2 := by field_simp; ring
  have hP3 : 96 * Real.sqrt (2 * w ^ 2) * ℓ * Real.sqrt h₂ / (u ^ 2) ^ 2 ≤
      48 * v ^ 2 * v * (1 / u ^ 3) := by
    calc 96 * Real.sqrt (2 * w ^ 2) * ℓ * Real.sqrt h₂ / (u ^ 2) ^ 2
        = 96 * ℓ * (Real.sqrt (2 * w ^ 2) * Real.sqrt h₂) / (u ^ 2) ^ 2 := by ring
      _ ≤ 96 * v ^ 2 * (u * v / 2) / (u ^ 2) ^ 2 := by
          gcongr
      _ = 48 * v ^ 2 * v * (1 / u ^ 3) := by field_simp; ring
  -- region (iii), sector part
  have hP4 : (ℓ₁ + u ^ 2) * (8 / h₂) ≤ 128 * w ^ 2 * v * (1 / u ^ 3) := by
    have h8 : 8 / h₂ ≤ 8 / ((u ^ 2) ^ 2 / (8 * w ^ 2)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hh₂ge
    calc (ℓ₁ + u ^ 2) * (8 / h₂) ≤ (2 * u ^ 2) * (8 / ((u ^ 2) ^ 2 / (8 * w ^ 2))) := by
          gcongr
          linarith
      _ = 128 * w ^ 2 * u * (1 / u ^ 3) := by field_simp; ring
      _ ≤ 128 * w ^ 2 * v * (1 / u ^ 3) := by gcongr
  -- region (iii), layer part
  have hP5 : 8 * (CK + 1) / Real.sqrt ((u ^ 2) ^ 3 / (256 * w ^ 2)) =
      128 * (CK + 1) * w * (1 / u ^ 3) := by
    rw [show (u ^ 2) ^ 3 / (256 * w ^ 2) = (u ^ 3 / (16 * w)) ^ 2 by field_simp; ring,
      Real.sqrt_sq (by positivity)]
    field_simp
    ring
  rw [hP5]
  have hT : 0 ≤ 1 / u ^ 3 := by positivity
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 48 * v ^ 2 * v + 128 * w ^ 2 * v +
    128 * (CK + 1) * w) hT]

/-- **Per-pair domination, crossing pairs** (cases (i)-(iii) of the proof of
part (b) of the theorem on non-convex regions). With `ρ = √(r² - c.2²)` and `ℓ₂ = ℓ - c.1 - ρ`:
`N ∫_{lensP ℓ ∩ K₀ ∩ {q₂ > 0}} (1 - a)^m ≤ Bcross r Δ CK (1 + ℓ₂^{-3/2})`. -/
theorem canon_cross_le {C₀ U₀ : Set (ℝ × ℝ)} {c : ℝ × ℝ} {ℓ r H Δ CK : ℝ} {n : ℕ}
    (hℓ : 0 < ℓ) (hCvx : Convex ℝ C₀) (hC₀ : MeasurableSet C₀)
    (h0 : ((0 : ℝ), (0 : ℝ)) ∈ C₀) (hℓC : (ℓ, (0 : ℝ)) ∈ C₀) (hU₀ : IsOpen U₀)
    (hball : eucBall c r ⊆ U₀) (hr : 0 < r) (hd0 : r ^ 2 < sqDist 1 (0, 0) c)
    (hdℓ : r ^ 2 < sqDist 1 (ℓ, 0) c)
    (hloc : ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ ℓ → 0 ≤ q.2 → q.2 ≤ H → (q ∈ U₀ ↔ q ∈ eucBall c r))
    (hΔ : DiamLE (C₀ \ U₀) Δ) (hLB : LayerBound (C₀ \ U₀) CK) (hCK : 0 ≤ CK) (hn : 4 ≤ n)
    (hcross : c.2 ^ 2 < r ^ 2 ∧ 0 < c.1 ∧ c.1 < ℓ) (hhalf : c.1 ≤ ℓ / 2)
    (hH : hgt r (Real.sqrt (r ^ 2 - c.2 ^ 2)) (ℓ - c.1 - Real.sqrt (r ^ 2 - c.2 ^ 2)) ≤ H) :
    ((n - 2 : ℕ) : ℝ≥0∞) *
        ∫⁻ q in lensP ℓ ∩ (C₀ \ U₀) ∩ {q | 0 < q.2}, (1 - aP (C₀ \ U₀) ℓ q) ^ (n - 3) ≤
      ENNReal.ofReal (Bcross r Δ CK *
        (1 + (ℓ - c.1 - Real.sqrt (r ^ 2 - c.2 ^ 2)) ^ (-(3 / 2 : ℝ)))) := by
  obtain ⟨hc2, hc1, hc1ℓ⟩ := hcross
  set ρ := Real.sqrt (r ^ 2 - c.2 ^ 2) with hρdef
  have hρ2 : ρ ^ 2 = r ^ 2 - c.2 ^ 2 := Real.sq_sqrt (by linarith)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  have hd0' : r ^ 2 < c.1 ^ 2 + c.2 ^ 2 := by simp only [sqDist] at hd0; nlinarith
  have hρc : ρ < c.1 := lt_of_pow_lt_pow_left₀ 2 hc1.le (by linarith)
  have h0ℓ₁ : 0 < c.1 - ρ := by linarith
  have hℓ₁₂ : c.1 - ρ ≤ ℓ - c.1 - ρ := by linarith
  have hH0 : 0 ≤ H := (hgt_nonneg hr hρ (by linarith)).trans hH
  have hmain := cross_main (ℓ₁ := c.1 - ρ) (ℓ₂ := ℓ - c.1 - ρ) hℓ hCvx hC₀ h0 hℓC hU₀ hr hρ
    hρ2 hloc rfl rfl h0ℓ₁ hℓ₁₂ hH hn hball hLB hCK
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  -- `ℓ ≤ |Δ|` since `(0,0), (ℓ,0) ∈ K₀`
  have hnot : ∀ x : ℝ, 0 ≤ x → x ≤ ℓ → r ^ 2 < sqDist 1 (x, 0) c → (x, (0 : ℝ)) ∉ U₀ :=
    fun x hx0 hxℓ hd hU => (not_lt.2 (le_of_lt hd))
      (by simpa [mem_eucBall] using (hloc (x, 0) hx0 hxℓ le_rfl hH0).1 hU)
  have hΔℓ := hΔ (0, 0) ⟨h0, hnot 0 le_rfl hℓ.le hd0⟩ (ℓ, 0) ⟨hℓC, hnot ℓ hℓ.le le_rfl hdℓ⟩
  simp only [sqDist] at hΔℓ
  have hℓD : ℓ ≤ |Δ| := by
    have : |ℓ| ≤ |Δ| := sq_le_sq.1 (by nlinarith)
    rwa [abs_of_pos hℓ] at this
  unfold Bcross
  exact cross_final hr hρ h0ℓ₁ hℓ₁₂ (by ring) hℓD hCK

end KHoles
