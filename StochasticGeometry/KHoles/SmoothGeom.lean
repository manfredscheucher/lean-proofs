/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.SmoothSupport
import KHoles.ChordEnds

/-!
# Smooth bodies: chords near the support line

For Section "Smooth bodies" of the follow-up paper on holes in random point sets (in preparation)
(first paragraphs: the chord bounds from Blaschke's rolling theorem, the local asymptotics of
the chord and the constant `d₀`). Formalisation choice: instead of the paper's direction `φ`,
we use the chord direction `θ` with depth coordinate: `cDepth K θ x` is the chord at depth `x`
below the support line with outer normal `ν_θ = u_{θ+π/2}`.

General convex bodies (convex, compact, nonempty):
* `width K θ = suppN K θ + suppN K (θ + π)`; `cDepth K θ x = 0` for `x < 0` or `x > width`;
  `cDepth_eq_cDepth_add_pi` (the other end); `concaveOn_cDepth_Icc` on `[0, width]`;
  `abs_cDepth_sub_le`, `lipschitzOnWith_cDepth`: Lipschitz with constant `μ/η` on
  `[η, width - η]` (`μ = chordMax K θ`); `continuousOn_cDepth_Ioo`.

Smooth bodies `K = bodyOf f`, with `m ≤ ρ ≤ M` and `0 < m` (`m = ρ₋`, `M = ρ₊`):
* disk comparisons `Icc_subset_chordSet`, `chordSet_subset_Icc`, hence
  `2√(2mx - x²) ≤ c(x)` for `0 ≤ x ≤ 2m` and `c(x) ≤ 2√(2Mx - x²)`, and the rolling bounds:
  `√(4mx) ≤ c(x) ≤ √(8Mx)` for `0 ≤ x ≤ m` (`rolling`);
* `2m ≤ chordMax ≤ 2M`, `2m ≤ width`;
* `d₀ = m²/(2M)`: `c` is nondecreasing on `(-∞, d₀]` and nonincreasing on `[width - d₀, ∞)`
  (`monotoneOn_cDepth_smooth`, `antitoneOn_cDepth_smooth`);
* `cDepth_zero`, `continuousAt_cDepth_zero`, `continuousOn_cDepth_smooth` (on `[0, width)`);
* local asymptotics of the chord: `c(x) / √(8 ρ(θ+π/2) x) → 1` as `x → 0⁺`
  (`tendsto_cDepth_div_sqrt`), via local disk comparisons (`exists_gap_local`,
  `eventually_cDepth_sq_bounds`).
-/

open MeasureTheory Set Real Filter Topology

namespace KHoles

variable {f : ℝ → ℝ}

/-! ### Chords in the depth coordinate (general convex bodies) -/

section General

variable {K : Set (ℝ × ℝ)}

/-- The width of `K` in direction `ν_θ` (`b_φ` of the paper). -/
noncomputable def width (K : Set (ℝ × ℝ)) (θ : ℝ) : ℝ := suppN K θ + suppN K (θ + π)

lemma suppN_eq (K : Set (ℝ × ℝ)) (θ : ℝ) : suppN K θ = sSup (nCoord θ '' K) := rfl


lemma nCoord_add_pi (θ : ℝ) (p : ℝ × ℝ) : nCoord (θ + π) p = -nCoord θ p := by
  simp only [nCoord, sin_add_pi, cos_add_pi]
  ring

/-- Every point of a compact `K` lies below the support line. -/
theorem nCoord_le_suppN (hKc : IsCompact K) {θ : ℝ} {p : ℝ × ℝ} (hp : p ∈ K) :
    nCoord θ p ≤ suppN K θ := by
  rw [suppN_eq]
  exact le_csSup (hKc.image (continuous_nCoord θ)).bddAbove (mem_image_of_mem _ hp)

/-- Every point of a compact `K` lies above the opposite support line. -/
theorem neg_suppN_le_nCoord (hKc : IsCompact K) {θ : ℝ} {p : ℝ × ℝ} (hp : p ∈ K) :
    -suppN K (θ + π) ≤ nCoord θ p := by
  have := nCoord_le_suppN hKc (θ := θ + π) hp
  rw [nCoord_add_pi] at this
  linarith

/-- The support value is attained. -/
theorem exists_nCoord_eq_suppN (hKc : IsCompact K) (hne : K.Nonempty) (θ : ℝ) :
    ∃ p ∈ K, nCoord θ p = suppN K θ := by
  obtain ⟨p, hp, hmax⟩ := hKc.exists_isMaxOn hne (continuous_nCoord θ).continuousOn
  refine ⟨p, hp, (IsGreatest.csSup_eq ⟨mem_image_of_mem _ hp, ?_⟩).symm⟩
  rintro _ ⟨q, hq, rfl⟩
  exact isMaxOn_iff.1 hmax q hq

lemma nCoord_mem_chordSupp {θ : ℝ} {p : ℝ × ℝ} (hp : p ∈ K) : nCoord θ p ∈ chordSupp K θ :=
  ⟨eCoord θ p, by rwa [rot_coords]⟩

/-- Depths in `[0, width]` correspond to lines meeting `K`. -/
theorem sub_mem_chordSupp (hK : Convex ℝ K) (hKc : IsCompact K) (hne : K.Nonempty) {θ x : ℝ}
    (hx : x ∈ Icc 0 (width K θ)) : suppN K θ - x ∈ chordSupp K θ := by
  obtain ⟨p, hp, hpe⟩ := exists_nCoord_eq_suppN hKc hne θ
  obtain ⟨q, hq, hqe⟩ := exists_nCoord_eq_suppN hKc hne (θ + π)
  rw [nCoord_add_pi] at hqe
  refine (convex_iff_ordConnected.1 (convex_chordSupp hK θ)).out (nCoord_mem_chordSupp hq)
    (nCoord_mem_chordSupp hp) ⟨?_, ?_⟩
  · have := hx.2
    unfold width at this
    linarith
  · rw [hpe]
    linarith [hx.1]

/-- `c(x) = 0` below the opposite support line (`x > width`). -/
theorem cDepth_eq_zero_of_width_lt (hKc : IsCompact K) {θ x : ℝ} (hx : width K θ < x) :
    cDepth K θ x = 0 :=
  chord_eq_zero_of_not_mem fun ⟨t, ht⟩ => by
    have := neg_suppN_le_nCoord hKc (θ := θ) ht
    rw [nCoord_rot] at this
    unfold width at hx
    linarith

/-- The other end: depth `x` from `ν_θ` is depth `width - x` from `ν_{θ+π}`. -/
theorem cDepth_eq_cDepth_add_pi (K : Set (ℝ × ℝ)) (θ x : ℝ) :
    cDepth K θ x = cDepth K (θ + π) (width K θ - x) := by
  unfold cDepth width
  have := chord_sub_pi K (θ + π) (suppN K θ - x)
  rw [add_sub_cancel_right] at this
  rw [this]
  congr 1
  ring

/-- The chord function is concave on `[0, width]` in the depth coordinate. -/
theorem concaveOn_cDepth_Icc (hK : Convex ℝ K) (hKc : IsCompact K) (hne : K.Nonempty) (θ : ℝ) :
    ConcaveOn ℝ (Icc 0 (width K θ)) (cDepth K θ) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have h := (concaveOn_chord hK hKc θ).2 (sub_mem_chordSupp hK hKc hne hx)
    (sub_mem_chordSupp hK hKc hne hy) ha hb hab
  simp only [smul_eq_mul, cDepth] at h ⊢
  rwa [show suppN K θ - (a * x + b * y) = a * (suppN K θ - x) + b * (suppN K θ - y) by
    linear_combination (-suppN K θ) * hab]

private lemma abs_cDepth_sub_le_of_lt (hK : Convex ℝ K) (hKc : IsCompact K) (hne : K.Nonempty)
    {θ η x y : ℝ} (hη : 0 < η) (hx : x ∈ Icc η (width K θ - η)) (hy : y ∈ Icc η (width K θ - η))
    (hxy : x < y) : |cDepth K θ x - cDepth K θ y| ≤ chordMax K θ / η * |x - y| := by
  have hc := concaveOn_cDepth_Icc hK hKc hne θ
  set c := cDepth K θ
  set w := width K θ
  set μ := chordMax K θ
  have hμ : ∀ z, c z ≤ μ := fun z => chord_le_chordMax hKc θ _
  have hc0 : ∀ z, 0 ≤ c z := fun z => cDepth_nonneg (K := K) θ z
  have hμ0 : 0 ≤ μ := chordMax_nonneg hKc θ
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hyx : 0 < y - x := sub_pos.2 hxy
  have hx0 : 0 < x - 0 := by linarith
  have hwy : 0 < w - y := by linarith
  have s1 := hc.slope_anti_adjacent (x := 0) (y := x) (z := y) ⟨le_rfl, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith) hxy
  have s2 := hc.slope_anti_adjacent (x := x) (y := y) (z := w) ⟨by linarith, by linarith⟩
    ⟨by linarith, le_rfl⟩ hxy (by linarith)
  rw [div_le_div_iff₀ hyx hx0] at s1
  rw [div_le_div_iff₀ hwy hyx] at s2
  have hA : (c y - c x) * η ≤ μ * (y - x) := by
    by_cases hD : 0 ≤ c y - c x
    · nlinarith [mul_le_mul_of_nonneg_left hx1 hD,
        mul_le_mul_of_nonneg_right (show c x - c 0 ≤ μ by linarith [hμ x, hc0 0]) hyx.le]
    · nlinarith [mul_neg_of_neg_of_pos (not_le.1 hD) hη, mul_nonneg hμ0 hyx.le]
  have hB : (c x - c y) * η ≤ μ * (y - x) := by
    by_cases hD : 0 ≤ c y - c x
    · nlinarith [mul_nonneg hD hη.le, mul_nonneg hμ0 hyx.le]
    · nlinarith [mul_le_mul_of_nonpos_left (show η ≤ w - y by linarith) (not_le.1 hD).le,
        mul_le_mul_of_nonneg_right (show -μ ≤ c w - c y by linarith [hμ y, hc0 w]) hyx.le]
  rw [abs_sub_comm x y, abs_of_pos hyx, div_mul_eq_mul_div, le_div_iff₀ hη]
  rcases abs_cases (c x - c y) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- Lipschitz bound from concavity: `|c(x) - c(y)| ≤ (μ/η)|x - y|` on `[η, width - η]`. -/
theorem abs_cDepth_sub_le (hK : Convex ℝ K) (hKc : IsCompact K) (hne : K.Nonempty)
    {θ η x y : ℝ} (hη : 0 < η) (hx : x ∈ Icc η (width K θ - η)) (hy : y ∈ Icc η (width K θ - η)) :
    |cDepth K θ x - cDepth K θ y| ≤ chordMax K θ / η * |x - y| := by
  rcases lt_trichotomy x y with h | rfl | h
  · exact abs_cDepth_sub_le_of_lt hK hKc hne hη hx hy h
  · simp
  · rw [abs_sub_comm, abs_sub_comm x]
    exact abs_cDepth_sub_le_of_lt hK hKc hne hη hy hx h

/-- `c` is `μ/η`-Lipschitz on `[η, width - η]`. -/
theorem lipschitzOnWith_cDepth (hK : Convex ℝ K) (hKc : IsCompact K) (hne : K.Nonempty)
    {θ η : ℝ} (hη : 0 < η) :
    LipschitzOnWith (Real.toNNReal (chordMax K θ / η)) (cDepth K θ) (Icc η (width K θ - η)) :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (div_nonneg (chordMax_nonneg hKc θ) hη.le)]
    exact abs_cDepth_sub_le hK hKc hne hη hx hy

/-- `c` is continuous on `(0, width)`. -/
theorem continuousOn_cDepth_Ioo (hK : Convex ℝ K) (hKc : IsCompact K) (hne : K.Nonempty)
    (θ : ℝ) : ContinuousOn (cDepth K θ) (Ioo 0 (width K θ)) := by
  intro x hx
  have h3 : 0 < min x (width K θ - x) := lt_min hx.1 (by linarith [hx.2])
  have h1 := min_le_left x (width K θ - x)
  have h2 := min_le_right x (width K θ - x)
  have hI : Icc (min x (width K θ - x) / 2) (width K θ - min x (width K θ - x) / 2) ∈ 𝓝 x :=
    Icc_mem_nhds (by linarith) (by linarith)
  exact ((lipschitzOnWith_cDepth hK hKc hne (by positivity)).continuousOn.continuousAt
    hI).continuousWithinAt

end General

/-! ### Chord length from interval bounds; trigonometric helpers -/

/-- A chord containing `[a,b]` has length at least `b - a`. -/
lemma le_chord_of_Icc_subset {K : Set (ℝ × ℝ)} (hKc : IsCompact K) {θ s a b : ℝ}
    (h : Icc a b ⊆ chordSet K θ s) : b - a ≤ chord K θ s := by
  have := measure_mono (μ := volume) h
  rw [Real.volume_Icc, ← ofReal_chord hKc] at this
  exact (ENNReal.ofReal_le_ofReal_iff (chord_nonneg K θ s)).1 this

/-- A chord contained in `[a,b]` has length at most `b - a`. -/
lemma chord_le_of_subset_Icc {K : Set (ℝ × ℝ)} {θ s a b : ℝ} (hab : a ≤ b)
    (h : chordSet K θ s ⊆ Icc a b) : chord K θ s ≤ b - a := by
  have := ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono (μ := volume) h)
  rwa [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hab), ← chord_def] at this

/-- Cauchy–Schwarz: `a cos α - b sin α ≤ √(a² + b²)`. -/
lemma cos_sub_sin_le_sqrt (a b α : ℝ) : a * cos α - b * sin α ≤ √(a ^ 2 + b ^ 2) := by
  have e : (a * cos α - b * sin α) ^ 2 + (a * sin α + b * cos α) ^ 2 = a ^ 2 + b ^ 2 := by
    linear_combination (a ^ 2 + b ^ 2) * sin_sq_add_cos_sq α
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a * sin α + b * cos α)]))

lemma cos_sub_sin_le (a b α : ℝ) {R : ℝ} (hR : 0 ≤ R) (h : a ^ 2 + b ^ 2 ≤ R ^ 2) :
    a * cos α - b * sin α ≤ R :=
  (cos_sub_sin_le_sqrt a b α).trans ((Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hR))

/-- The bound `cos_sub_sin_le_sqrt` is attained (`α = arg (a - b i)`). -/
lemma exists_cos_sub_sin_eq (a b : ℝ) : ∃ α, a * cos α - b * sin α = √(a ^ 2 + b ^ 2) := by
  by_cases h : a = 0 ∧ b = 0
  · exact ⟨0, by simp [h.1, h.2]⟩
  · have hz : (⟨a, -b⟩ : ℂ) ≠ 0 := fun hz => h (by
      have := Complex.ext_iff.1 hz
      simp at this
      exact this)
    have hn : ‖(⟨a, -b⟩ : ℂ)‖ = √(a ^ 2 + b ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      show √(a ^ 2 + (-b) ^ 2) = _
      rw [neg_sq]
    refine ⟨Complex.arg ⟨a, -b⟩, ?_⟩
    rw [Complex.cos_arg hz, Complex.sin_arg, hn]
    dsimp only
    rw [show a * (a / √(a ^ 2 + b ^ 2)) - b * (-b / √(a ^ 2 + b ^ 2)) =
      (a ^ 2 + b ^ 2) / √(a ^ 2 + b ^ 2) by ring, Real.div_sqrt]

/-- If `a cos α - b sin α ≤ R` for all `α`, then `a² + b² ≤ R²`. -/
lemma sq_add_sq_le_of_forall {a b R : ℝ} (h : ∀ α, a * cos α - b * sin α ≤ R) :
    a ^ 2 + b ^ 2 ≤ R ^ 2 := by
  obtain ⟨α, hα⟩ := exists_cos_sub_sin_eq a b
  have h1 := h α
  rw [hα] at h1
  have h2 := Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity)
  nlinarith [mul_self_le_mul_self (Real.sqrt_nonneg _) h1]

lemma abs_arctan_le (q : ℝ) : |arctan q| ≤ |q| := by
  have key : ∀ q : ℝ, 0 ≤ q → arctan q ≤ q := fun q hq =>
    calc arctan q ≤ tan (arctan q) := le_tan (arctan_nonneg.2 hq) (arctan_lt_pi_div_two q)
      _ = q := tan_arctan q
  rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg (arctan_nonneg.2 hq), abs_of_nonneg hq]
    exact key q hq
  · rw [abs_of_nonpos (arctan_le_zero.2 hq), abs_of_nonpos hq, ← arctan_neg]
    exact key (-q) (by linarith)

/-- Local version: for `a > 0` it suffices to test `|α| ≤ |b|/a` (`α = -arctan (b/a)`). -/
lemma sq_add_sq_le_of_forall_small {a b R δ : ℝ} (ha : 0 < a) (hδ : |b| / a ≤ δ)
    (h : ∀ α, |α| ≤ δ → a * cos α - b * sin α ≤ R) : a ^ 2 + b ^ 2 ≤ R ^ 2 := by
  set q := b / a with hq_def
  have hb : b = q * a := by rw [hq_def, div_mul_cancel₀ b ha.ne']
  set r := √(1 + q ^ 2) with hr_def
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (by positivity)
  have h1 := h (-arctan q) (by
    rw [abs_neg]
    refine (abs_arctan_le q).trans ?_
    rwa [hq_def, abs_div, abs_of_pos ha])
  rw [cos_neg, sin_neg, cos_arctan, sin_arctan, ← hr_def] at h1
  have e : a * (1 / r) - b * -(q / r) = a * r :=
    calc a * (1 / r) - b * -(q / r) = a * (1 + q ^ 2) / r := by rw [hb]; ring
      _ = a * r ^ 2 / r := by rw [hr2]
      _ = a * r := by rw [sq, ← mul_assoc, mul_div_assoc, div_self hr.ne', mul_one]
  rw [e] at h1
  have h3 := mul_self_le_mul_self (by positivity) h1
  have h4 : a ^ 2 * r ^ 2 = a ^ 2 * (1 + q ^ 2) := by rw [hr2]
  rw [hb]
  nlinarith

/-- The disk of radius `c` touching at depth `0`: `b² ≤ 2cx - x²` ⇒ `-x cos α - b sin α ≤ c (1 - cos
α)`. -/
lemma neg_cos_sub_sin_le_of_disk {x b c α : ℝ} (hc : 0 ≤ c) (hb : b ^ 2 ≤ 2 * c * x - x ^ 2) :
    -x * cos α - b * sin α ≤ c * (1 - cos α) := by
  have := cos_sub_sin_le (c - x) b α hc (by nlinarith)
  linarith

/-! ### Smooth bodies -/

section Smooth

variable {m M : ℝ}

lemma rhoS_pos (hs : SmoothSupport f) (φ : ℝ) : 0 < rhoS f φ := hs.pos φ

lemma bodyOf_nonempty (hs : SmoothSupport f) : (bodyOf f).Nonempty := ⟨_, bdryPt_mem hs 0⟩

/-- `c(x) = c_θ(f(θ+π/2) - x)`. -/
lemma cDepth_bodyOf (hs : SmoothSupport f) (θ x : ℝ) :
    cDepth (bodyOf f) θ x = chord (bodyOf f) θ (f (θ + π / 2) - x) := by
  rw [cDepth, suppN_bodyOf hs]

/-- Inner rolling disk: the chord at depth `x ∈ [0, 2m]` contains an interval of length `2√(2mx -
x²)`. -/
theorem Icc_subset_chordSet (hs : SmoothSupport f) (hρm : ∀ φ, m ≤ rhoS f φ) (hm : 0 ≤ m)
    (θ : ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * m) :
    Icc (-deriv f (θ + π / 2) - √(2 * m * x - x ^ 2)) (-deriv f (θ + π / 2) + √(2 * m * x - x ^ 2))
      ⊆ chordSet (bodyOf f) θ (f (θ + π / 2) - x) := by
  intro t ht
  have hv : 0 ≤ 2 * m * x - x ^ 2 := by nlinarith
  have hb2 : (t + deriv f (θ + π / 2)) ^ 2 ≤ 2 * m * x - x ^ 2 := by
    have := sq_le_sq' (by linarith [ht.1] : -√(2 * m * x - x ^ 2) ≤ t + deriv f (θ + π / 2))
      (by linarith [ht.2])
    rwa [Real.sq_sqrt hv] at this
  exact (mem_bodyOf_depth θ t x).2 fun α =>
    (neg_cos_sub_sin_le_of_disk hm hb2).trans (le_gap_global hs hρm _ α)

/-- Outer rolling disk: the chord at depth `x` lies in an interval of length `2√(2Mx - x²)`. -/
theorem chordSet_subset_Icc (hs : SmoothSupport f) (hρM : ∀ φ, rhoS f φ ≤ M) (θ x : ℝ) :
    chordSet (bodyOf f) θ (f (θ + π / 2) - x) ⊆
      Icc (-deriv f (θ + π / 2) - √(2 * M * x - x ^ 2))
        (-deriv f (θ + π / 2) + √(2 * M * x - x ^ 2)) := by
  intro t ht
  have h := (mem_bodyOf_depth θ t x).1 ht
  have hsq := sq_add_sq_le_of_forall (a := M - x) (b := t + deriv f (θ + π / 2)) (R := M)
    fun α => by
      have := (h α).trans (gap_le_global hs hρM _ α)
      linarith
  have hb := Real.abs_le_sqrt
    (show (t + deriv f (θ + π / 2)) ^ 2 ≤ 2 * M * x - x ^ 2 by nlinarith)
  rw [abs_le] at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- `2√(2mx - x²) ≤ c(x)` for `0 ≤ x ≤ 2m`. -/
theorem two_sqrt_le_cDepth (hs : SmoothSupport f) (hρm : ∀ φ, m ≤ rhoS f φ) (hm : 0 ≤ m)
    (θ : ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * m) :
    2 * √(2 * m * x - x ^ 2) ≤ cDepth (bodyOf f) θ x := by
  rw [cDepth_bodyOf hs]
  have := le_chord_of_Icc_subset (isCompact_bodyOf f) (Icc_subset_chordSet hs hρm hm θ hx0 hx)
  linarith

/-- `c(x) ≤ 2√(2Mx - x²)` for all `x`. -/
theorem cDepth_le_two_sqrt (hs : SmoothSupport f) (hρM : ∀ φ, rhoS f φ ≤ M) (θ x : ℝ) :
    cDepth (bodyOf f) θ x ≤ 2 * √(2 * M * x - x ^ 2) := by
  rw [cDepth_bodyOf hs]
  have := chord_le_of_subset_Icc (by linarith [Real.sqrt_nonneg (2 * M * x - x ^ 2)])
    (chordSet_subset_Icc hs hρM θ x)
  linarith

/-- Eq. `(rolling)`: `√(4ρ₋x) ≤ c(x) ≤ √(8ρ₊x)` for `0 ≤ x ≤ ρ₋`. -/
theorem rolling (hs : SmoothSupport f) (hρm : ∀ φ, m ≤ rhoS f φ) (hρM : ∀ φ, rhoS f φ ≤ M)
    (hm : 0 ≤ m) (θ : ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hxm : x ≤ m) :
    √(4 * m * x) ≤ cDepth (bodyOf f) θ x ∧ cDepth (bodyOf f) θ x ≤ √(8 * M * x) := by
  have e : ∀ y, √(4 * y) = 2 * √y := fun y => by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor
  · refine le_trans ?_ (two_sqrt_le_cDepth hs hρm hm θ hx0 (by linarith))
    rw [show 4 * m * x = 4 * (m * x) by ring, e]
    gcongr
    nlinarith
  · refine (cDepth_le_two_sqrt hs hρM θ x).trans ?_
    rw [show 8 * M * x = 4 * (2 * M * x) by ring, e]
    gcongr
    nlinarith

/-- Uniform upper bound `μ ≤ 2ρ₊`. -/
theorem chordMax_le (hs : SmoothSupport f) (hρM : ∀ φ, rhoS f φ ≤ M) (θ : ℝ) :
    chordMax (bodyOf f) θ ≤ 2 * M := by
  have hM : 0 ≤ M := (rhoS_pos hs 0).le.trans (hρM 0)
  refine csSup_le (range_nonempty _) (forall_mem_range.2 fun s => ?_)
  have := cDepth_le_two_sqrt hs hρM θ (f (θ + π / 2) - s)
  rw [cDepth_bodyOf hs, sub_sub_cancel] at this
  refine this.trans ?_
  have : √(2 * M * (f (θ + π / 2) - s) - (f (θ + π / 2) - s) ^ 2) ≤ M :=
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (M - (f (θ + π / 2) - s))])).trans_eq
      (Real.sqrt_sq hM)
  linarith

/-- Uniform lower bound `2ρ₋ ≤ μ`. -/
theorem two_mul_le_chordMax (hs : SmoothSupport f) (hρm : ∀ φ, m ≤ rhoS f φ) (hm : 0 ≤ m)
    (θ : ℝ) : 2 * m ≤ chordMax (bodyOf f) θ := by
  have h := two_sqrt_le_cDepth hs hρm hm θ hm (by linarith)
  rw [show 2 * m * m - m ^ 2 = m ^ 2 by ring, Real.sqrt_sq hm] at h
  exact h.trans (chord_le_chordMax (isCompact_bodyOf f) θ _)

/-- `2ρ₋ ≤ width`. -/
theorem two_mul_le_width (hs : SmoothSupport f) (hρm : ∀ φ, m ≤ rhoS f φ) (hm : 0 ≤ m)
    (θ : ℝ) : 2 * m ≤ width (bodyOf f) θ := by
  have hmem := Icc_subset_chordSet hs hρm hm θ (x := 2 * m) (by linarith) le_rfl
    (show -deriv f (θ + π / 2) ∈ Icc _ _ from
      ⟨by linarith [Real.sqrt_nonneg (2 * m * (2 * m) - (2 * m) ^ 2)],
        by linarith [Real.sqrt_nonneg (2 * m * (2 * m) - (2 * m) ^ 2)]⟩)
  have := neg_suppN_le_nCoord (isCompact_bodyOf f) (θ := θ) hmem
  rw [nCoord_rot] at this
  unfold width
  rw [suppN_bodyOf hs]
  linarith

/-- `x* ≥ d₀ = ρ₋²/(2ρ₊)`: the chord function is nondecreasing on `(-∞, d₀]`. -/
theorem monotoneOn_cDepth_smooth (hs : SmoothSupport f) (hρm : ∀ φ, m ≤ rhoS f φ)
    (hρM : ∀ φ, rhoS f φ ≤ M) (hm : 0 < m) (θ : ℝ) :
    MonotoneOn (cDepth (bodyOf f) θ) (Iic (m ^ 2 / (2 * M))) := by
  have hmM : m ≤ M := (hρm 0).trans (hρM 0)
  have hM : 0 < M := hm.trans_le hmM
  have hd : m ^ 2 / (2 * M) < m := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  intro x hx y hy hxy
  have hy' : y ≤ m ^ 2 / (2 * M) := hy
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [cDepth_eq_zero_of_neg (isCompact_bodyOf f) hx0]
    exact cDepth_nonneg _ _
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  refine le_of_not_gt fun hcon => ?_
  have hw := two_mul_le_width hs hρm hm.le θ
  have slope := (concaveOn_cDepth_Icc (convex_bodyOf f) (isCompact_bodyOf f) (bodyOf_nonempty hs)
    θ).slope_anti_adjacent (x := x) (y := y) (z := m) ⟨hx0, by linarith⟩ ⟨hm.le, by linarith⟩
    hlt (by linarith)
  have h1 : (cDepth (bodyOf f) θ y - cDepth (bodyOf f) θ x) / (y - x) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  have h2 : cDepth (bodyOf f) θ m < cDepth (bodyOf f) θ y := lt_of_not_ge fun h => by
    have : 0 ≤ (cDepth (bodyOf f) θ m - cDepth (bodyOf f) θ y) / (m - y) :=
      div_nonneg (by linarith) (by linarith)
    linarith
  have h3 := two_sqrt_le_cDepth hs hρm hm.le θ hm.le (by linarith)
  rw [show 2 * m * m - m ^ 2 = m ^ 2 by ring, Real.sqrt_sq hm.le] at h3
  have h4 := cDepth_le_two_sqrt hs hρM θ y
  have h6 : y * (2 * M) ≤ m ^ 2 := (le_div_iff₀ (by positivity)).1 hy'
  have h5 : √(2 * M * y - y ^ 2) ≤ m :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hm.le)
  linarith

/-- `b - x* ≥ d₀`: the chord function is nonincreasing on `[width - d₀, ∞)`. -/
theorem antitoneOn_cDepth_smooth (hs : SmoothSupport f) (hρm : ∀ φ, m ≤ rhoS f φ)
    (hρM : ∀ φ, rhoS f φ ≤ M) (hm : 0 < m) (θ : ℝ) :
    AntitoneOn (cDepth (bodyOf f) θ) (Ici (width (bodyOf f) θ - m ^ 2 / (2 * M))) := by
  intro x hx y hy hxy
  have hx' : width (bodyOf f) θ - m ^ 2 / (2 * M) ≤ x := hx
  have hy' : width (bodyOf f) θ - m ^ 2 / (2 * M) ≤ y := hy
  rw [cDepth_eq_cDepth_add_pi _ θ x, cDepth_eq_cDepth_add_pi _ θ y]
  exact monotoneOn_cDepth_smooth hs hρm hρM hm (θ + π)
    (show width (bodyOf f) θ - y ≤ m ^ 2 / (2 * M) by linarith)
    (show width (bodyOf f) θ - x ≤ m ^ 2 / (2 * M) by linarith) (by linarith)

/-- `c(0) = 0`. -/
theorem cDepth_zero (hs : SmoothSupport f) (θ : ℝ) : cDepth (bodyOf f) θ 0 = 0 := by
  obtain ⟨m, M, -, hb⟩ := exists_rhoS_bounds hs
  exact le_antisymm (by simpa using cDepth_le_two_sqrt hs (fun φ => (hb φ).2) θ 0)
    (cDepth_nonneg _ _)

/-- `c` is continuous at `0`. -/
theorem continuousAt_cDepth_zero (hs : SmoothSupport f) (θ : ℝ) :
    ContinuousAt (cDepth (bodyOf f) θ) 0 := by
  obtain ⟨m, M, -, hb⟩ := exists_rhoS_bounds hs
  rw [ContinuousAt, cDepth_zero hs]
  have hc : Continuous fun x : ℝ => 2 * √(2 * M * x - x ^ 2) :=
    continuous_const.mul (Real.continuous_sqrt.comp
      ((continuous_const.mul continuous_id).sub (continuous_pow 2)))
  have hg : Tendsto (fun x : ℝ => 2 * √(2 * M * x - x ^ 2)) (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto 0
  exact squeeze_zero (fun x => cDepth_nonneg _ _)
    (fun x => cDepth_le_two_sqrt hs (fun φ => (hb φ).2) θ x) hg

/-- `c` is continuous on `[0, width)`. -/
theorem continuousOn_cDepth_smooth (hs : SmoothSupport f) (θ : ℝ) :
    ContinuousOn (cDepth (bodyOf f) θ) (Ico 0 (width (bodyOf f) θ)) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx0
  · exact (continuousAt_cDepth_zero hs θ).continuousWithinAt
  · exact ((continuousOn_cDepth_Ioo (convex_bodyOf f) (isCompact_bodyOf f) (bodyOf_nonempty hs)
      θ).continuousAt (Ioo_mem_nhds hx0 hx.2)).continuousWithinAt

/-- Local comparison: by continuity of `ρ`, `(ρ(φ)-ε)(1 - cos α) ≤ g_φ(α) ≤ (ρ(φ)+ε)(1 - cos α)` for
`|α| ≤ δ`. -/
theorem exists_gap_local (hs : SmoothSupport f) (φ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ π ∧ ∀ α, |α| ≤ δ →
      (rhoS f φ - ε) * (1 - cos α) ≤ supGap f φ α ∧ supGap f φ α ≤ (rhoS f φ + ε) * (1 - cos α) := by
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.continuousAt_iff.1 (hs.continuous_rhoS.continuousAt (x := φ)) ε hε
  refine ⟨min (δ₀ / 2) π, lt_min (by linarith) pi_pos, min_le_right _ _, fun α hα => ?_⟩
  have hαπ : |α| ≤ π := hα.trans (min_le_right _ _)
  have hτ : ∀ τ ∈ uIcc φ (φ + α), |rhoS f τ - rhoS f φ| < ε := fun τ hτ => by
    have h1 := abs_sub_left_of_mem_uIcc hτ
    rw [add_sub_cancel_left] at h1
    have := hδ (x := τ) (by rw [Real.dist_eq]; linarith [min_le_left (δ₀ / 2) π])
    rwa [Real.dist_eq] at this
  exact ⟨le_gap hs hαπ fun τ h => by linarith [(abs_lt.1 (hτ τ h)).1],
    gap_le hs hαπ fun τ h => by linarith [(abs_lt.1 (hτ τ h)).2]⟩

private lemma eventually_lt_of_continuous {F : ℝ → ℝ} (hF : Continuous F) (h0 : F 0 = 0) {C : ℝ}
    (hC : 0 < C) : ∀ᶠ x in 𝓝[>] (0 : ℝ), F x < C :=
  mem_nhdsWithin_of_mem_nhds ((hF.tendsto 0).eventually (gt_mem_nhds (by rwa [h0])))

/-- Quantitative local asymptotics: for `0 < ε < ρ = ρ(θ+π/2)` and small `x > 0`, `4(2(ρ-ε)x -
x²) ≤ c(x)² ≤ 8(ρ+ε)x`. -/
theorem eventually_cDepth_sq_bounds (hs : SmoothSupport f) (hρm : ∀ φ, m ≤ rhoS f φ)
    (hρM : ∀ φ, rhoS f φ ≤ M) (hm : 0 < m) (θ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hερ : ε < rhoS f (θ + π / 2)) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ),
      4 * (2 * (rhoS f (θ + π / 2) - ε) * x - x ^ 2) ≤ cDepth (bodyOf f) θ x ^ 2 ∧
        cDepth (bodyOf f) θ x ^ 2 ≤ 8 * (rhoS f (θ + π / 2) + ε) * x := by
  set φ := θ + π / 2 with hφ
  set mε := rhoS f φ - ε with hmε_def
  set Mε := rhoS f φ + ε with hMε_def
  have hmε : 0 < mε := by rw [hmε_def]; linarith
  have hMε : 0 < Mε := by rw [hMε_def]; linarith
  obtain ⟨δ, hδ, hδπ, hloc⟩ := exists_gap_local hs φ hε
  have hcos : 0 < 1 - cos δ := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hδπ hδ
    rw [cos_zero] at this
    linarith
  have hη : 0 < m * (1 - cos δ) := mul_pos hm hcos
  have hsqrt : ∀ c : ℝ, Continuous fun x : ℝ => √(c * x) := fun c =>
    Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
  filter_upwards [self_mem_nhdsWithin,
    eventually_lt_of_continuous (F := fun x => x) continuous_id rfl (lt_min (half_pos hMε) hmε),
    eventually_lt_of_continuous (hsqrt (2 * M)) (by simp) (show 0 < δ * Mε / 2 by positivity),
    eventually_lt_of_continuous (continuous_id.add (hsqrt (2 * mε))) (by simp) hη]
    with x hx h1 h2 h3
  have hx : 0 < x := hx
  have h1 : x < min (Mε / 2) mε := h1
  have h2 : √(2 * M * x) < δ * Mε / 2 := h2
  have h3 : x + √(2 * mε * x) < m * (1 - cos δ) := h3
  have hxM : x < Mε / 2 := h1.trans_le (min_le_left _ _)
  have hxm : x < mε := h1.trans_le (min_le_right _ _)
  -- upper bound
  have hupper : cDepth (bodyOf f) θ x ≤ 2 * √(2 * Mε * x - x ^ 2) := by
    rw [cDepth_bodyOf hs]
    have hsub : chordSet (bodyOf f) θ (f φ - x) ⊆
        Icc (-deriv f φ - √(2 * Mε * x - x ^ 2)) (-deriv f φ + √(2 * Mε * x - x ^ 2)) := by
      intro t ht
      have hmem := (mem_bodyOf_depth θ t x).1 ht
      have hb := chordSet_subset_Icc hs hρM θ x ht
      have hbabs' : |t + deriv f φ| ≤ √(2 * M * x - x ^ 2) :=
        abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
      have hbabs : |t + deriv f φ| ≤ √(2 * M * x) :=
        hbabs'.trans (Real.sqrt_le_sqrt (by nlinarith))
      have hδb : |t + deriv f φ| / (Mε - x) ≤ δ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hsq := sq_add_sq_le_of_forall_small (a := Mε - x) (R := Mε) (by linarith) hδb
        fun α hα => by
          have := (hmem α).trans (hloc α hα).2
          linarith
      have hb2 := Real.abs_le_sqrt (show (t + deriv f φ) ^ 2 ≤ 2 * Mε * x - x ^ 2 by nlinarith)
      rw [abs_le] at hb2
      exact ⟨by linarith [hb2.1], by linarith [hb2.2]⟩
    have := chord_le_of_subset_Icc (by linarith [Real.sqrt_nonneg (2 * Mε * x - x ^ 2)]) hsub
    linarith
  -- lower bound
  have hv : 0 ≤ 2 * mε * x - x ^ 2 := by nlinarith
  have hlower : 2 * √(2 * mε * x - x ^ 2) ≤ cDepth (bodyOf f) θ x := by
    rw [cDepth_bodyOf hs]
    have hsub : Icc (-deriv f φ - √(2 * mε * x - x ^ 2)) (-deriv f φ + √(2 * mε * x - x ^ 2)) ⊆
        chordSet (bodyOf f) θ (f φ - x) := by
      intro t ht
      have hb2 : (t + deriv f φ) ^ 2 ≤ 2 * mε * x - x ^ 2 := by
        have := sq_le_sq' (by linarith [ht.1] : -√(2 * mε * x - x ^ 2) ≤ t + deriv f φ)
          (by linarith [ht.2])
        rwa [Real.sq_sqrt hv] at this
      have hbabs : |t + deriv f φ| ≤ √(2 * mε * x) :=
        (Real.abs_le_sqrt hb2).trans (Real.sqrt_le_sqrt (by nlinarith))
      refine mem_bodyOf_depth_of_Ico hs fun α hα => ?_
      rcases le_or_gt |α| δ with hαδ | hαδ
      · exact (neg_cos_sub_sin_le_of_disk hmε.le hb2).trans (hloc α hαδ).1
      · have hcosα : cos α ≤ cos δ := by
          rw [← cos_abs α]
          exact cos_le_cos_of_nonneg_of_le_pi hδ.le (abs_le.2 ⟨hα.1, hα.2.le⟩) hαδ.le
        have hg := le_gap_global hs hρm φ α
        have e1 : -x * cos α ≤ x := by nlinarith [neg_one_le_cos α]
        have e2 : -(t + deriv f φ) * sin α ≤ |t + deriv f φ| :=
          calc -(t + deriv f φ) * sin α = -((t + deriv f φ) * sin α) := by ring
            _ ≤ |(t + deriv f φ) * sin α| := neg_le_abs _
            _ = |t + deriv f φ| * |sin α| := abs_mul _ _
            _ ≤ |t + deriv f φ| := mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one α)
        have e3 : m * (1 - cos δ) ≤ m * (1 - cos α) :=
          mul_le_mul_of_nonneg_left (by linarith) hm.le
        linarith
    have := le_chord_of_Icc_subset (isCompact_bodyOf f) hsub
    linarith
  have hc0 := cDepth_nonneg (K := bodyOf f) θ x
  have hw : 0 ≤ 2 * Mε * x - x ^ 2 := by nlinarith
  constructor
  · nlinarith [mul_self_le_mul_self (by positivity) hlower, Real.sq_sqrt hv]
  · nlinarith [mul_self_le_mul_self hc0 hupper, Real.sq_sqrt hw]

/-- `c(x)² / (8ρx) → 1` as `x → 0⁺`. -/
theorem tendsto_cDepth_sq_div (hs : SmoothSupport f) (hρm : ∀ φ, m ≤ rhoS f φ)
    (hρM : ∀ φ, rhoS f φ ≤ M) (hm : 0 < m) (θ : ℝ) :
    Tendsto (fun x => cDepth (bodyOf f) θ x ^ 2 / (8 * rhoS f (θ + π / 2) * x)) (𝓝[>] 0)
      (𝓝 1) := by
  set ρ0 := rhoS f (θ + π / 2) with hρ0_def
  have hρ0 : 0 < ρ0 := rhoS_pos hs _
  rw [tendsto_order]
  constructor
  · intro a ha
    have hε : 0 < min (ρ0 / 2) ((1 - a) * ρ0 / 4) := lt_min (by linarith) (by nlinarith)
    have hερ : min (ρ0 / 2) ((1 - a) * ρ0 / 4) < ρ0 := (min_le_left _ _).trans_lt (by linarith)
    have hε' := min_le_right (ρ0 / 2) ((1 - a) * ρ0 / 4)
    filter_upwards [eventually_cDepth_sq_bounds hs hρm hρM hm θ hε hερ, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < (1 - a) * ρ0 by nlinarith))]
      with x hb hx hxa
    have hx : 0 < x := hx
    have hxa : x < (1 - a) * ρ0 := hxa
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [hb.1, mul_le_mul_of_nonneg_right hε' hx.le, mul_lt_mul_of_pos_left hxa hx,
      mul_pos (mul_pos (sub_pos.2 ha) hρ0) hx]
  · intro a ha
    have hε : 0 < min (ρ0 / 2) ((a - 1) * ρ0 / 2) := lt_min (by linarith) (by nlinarith)
    have hερ : min (ρ0 / 2) ((a - 1) * ρ0 / 2) < ρ0 := (min_le_left _ _).trans_lt (by linarith)
    have hε' := min_le_right (ρ0 / 2) ((a - 1) * ρ0 / 2)
    filter_upwards [eventually_cDepth_sq_bounds hs hρm hρM hm θ hε hερ, self_mem_nhdsWithin]
      with x hb hx
    have hx : 0 < x := hx
    rw [div_lt_iff₀ (by positivity)]
    have hlt : ρ0 + min (ρ0 / 2) ((a - 1) * ρ0 / 2) < a * ρ0 := by nlinarith
    nlinarith [hb.2, mul_lt_mul_of_pos_right hlt hx]

/-- Local asymptotics of the chord: `c(x) = √(8ρ(θ+π/2)x)(1 + o(1))` as `x → 0⁺`. -/
theorem tendsto_cDepth_div_sqrt (hs : SmoothSupport f) (θ : ℝ) :
    Tendsto (fun x => cDepth (bodyOf f) θ x / √(8 * rhoS f (θ + π / 2) * x)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨m, M, hm, hb⟩ := exists_rhoS_bounds hs
  have h := (tendsto_cDepth_sq_div hs (fun φ => (hb φ).1) (fun φ => (hb φ).2) hm θ).sqrt
  rw [Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : 0 < x := hx
  rw [Real.sqrt_div' _ (mul_pos (mul_pos (by norm_num) (rhoS_pos hs _)) hx).le,
    Real.sqrt_sq (cDepth_nonneg _ _)]

end Smooth

end KHoles
