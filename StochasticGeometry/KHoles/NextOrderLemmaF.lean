/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib

/-!
# Next-order error term: the lemma on `Φ_θ` and the ends bounds

Building blocks of the section with the proofs of the theorems on smooth bodies and on polygons
in the follow-up paper on holes in random point sets (in preparation):

* The lemma on `Φ_θ ≥ 0` (Section "The chord-function formula"): for `c ≥ 0` concave on an interval
  and zero outside, with a maximum, `0 < t`, and `[a,b] = {c ≥ t}`,
  `∫_a^b Δ_h²c = ∫_0^h (c(a+u) - c(a-u) + c(b-u) - c(b+u)) du ≥ 0`
  (`lemmaF_identity`, `lemmaF_nonneg`). The auxiliary facts are that such a `c` is
  nondecreasing left of a maximiser and nonincreasing right of it (`lemmaF_monotoneOn`,
  `lemmaF_antitoneOn`), hence interval integrable on every interval
  (`lemmaF_intervalIntegrable`); no integrability hypothesis is needed.
* The ends bounds (i)–(iii) of Section "Ends of chords", stated for
  `Λ(a,h) = ∫_0^h (c(a+u) - c(a-u)) du` (`nextOrderEnd`), which equals
  `P(a+h) - 2P(a) + P(a-h)` when `P` is a primitive of `c` (`ends_Lambda_eq`).
  (ii) is stated with a Lipschitz constant `L` on `[a-h, a+h]` in place of
  `sup{|c'(x)| : |x-a| < h}` (the two agree by the mean value theorem when `c` is
  differentiable there); (i) with `|c| ≤ μ` in place of the total variation argument.
  The representation `Λ = ∫ (h - |x-a|)_+ c'(x) dx` is not formalised.
-/

open MeasureTheory Set intervalIntegral

namespace KHoles

section LemmaF

variable {c : ℝ → ℝ} {I : Set ℝ}

/-- A nonnegative function, concave on a convex set `I` and zero outside, is nondecreasing on
`(-∞, x₀]` for a maximiser `x₀` with `c x₀ > 0` (used in the proof of the lemma on `Φ_θ`). -/
theorem lemmaF_monotoneOn (hc : ConcaveOn ℝ I c) (hzero : ∀ x ∉ I, c x = 0)
    (hnn : ∀ x, 0 ≤ c x) {x0 : ℝ} (hmax : ∀ x, c x ≤ c x0) (hpos : 0 < c x0) :
    MonotoneOn c (Iic x0) := by
  have hx0 : x0 ∈ I := by
    by_contra h; rw [hzero x0 h] at hpos; exact lt_irrefl _ hpos
  intro x _ y hy hxy
  by_cases hxI : x ∈ I
  · have := hc.min_le_of_mem_Icc hxI hx0 ⟨hxy, hy⟩
    rwa [min_eq_left (hmax x)] at this
  · rw [hzero x hxI]; exact hnn y

/-- The mirror image of `lemmaF_monotoneOn`: `c` is nonincreasing on `[x₀, ∞)`. -/
theorem lemmaF_antitoneOn (hc : ConcaveOn ℝ I c) (hzero : ∀ x ∉ I, c x = 0)
    (hnn : ∀ x, 0 ≤ c x) {x0 : ℝ} (hmax : ∀ x, c x ≤ c x0) (hpos : 0 < c x0) :
    AntitoneOn c (Ici x0) := by
  have hx0 : x0 ∈ I := by
    by_contra h; rw [hzero x0 h] at hpos; exact lt_irrefl _ hpos
  intro x hx y _ hxy
  by_cases hyI : y ∈ I
  · have := hc.min_le_of_mem_Icc hx0 hyI ⟨hx, hxy⟩
    rwa [min_eq_right (hmax y)] at this
  · rw [hzero y hyI]; exact hnn x

/-- Such a `c` is interval integrable on every interval. -/
theorem lemmaF_intervalIntegrable (hc : ConcaveOn ℝ I c) (hzero : ∀ x ∉ I, c x = 0)
    (hnn : ∀ x, 0 ≤ c x) {x0 : ℝ} (hmax : ∀ x, c x ≤ c x0) (hpos : 0 < c x0) (u v : ℝ) :
    IntervalIntegrable c volume u v := by
  have hmono := lemmaF_monotoneOn hc hzero hnn hmax hpos
  have hanti := lemmaF_antitoneOn hc hzero hnn hmax hpos
  have key : ∀ u, IntervalIntegrable c volume u x0 := by
    intro u
    rcases le_total u x0 with h | h
    · exact (hmono.mono (by rw [uIcc_of_le h]; exact Icc_subset_Iic_self)).intervalIntegrable
    · exact (hanti.mono (by rw [uIcc_of_ge h]; exact Icc_subset_Ici_self)).intervalIntegrable
  exact (key u).trans (key v).symm

/-- The lemma on `Φ_θ`, the identity: with `[a,b] = {c ≥ t}`, `0 < t`, and `h` arbitrary,
`∫_a^b (2c(s) - c(s+h) - c(s-h)) ds = ∫_0^h (c(a+u) - c(a-u) + c(b-u) - c(b+u)) du`.
(`I` is the interval on which `c` is concave; `hmax` says that `max c` exists.) -/
theorem lemmaF_identity (hc : ConcaveOn ℝ I c) (hzero : ∀ x ∉ I, c x = 0)
    (hnn : ∀ x, 0 ≤ c x) (hmax : ∃ x0, ∀ x, c x ≤ c x0) {t a b : ℝ} (ht : 0 < t) (hab : a ≤ b)
    (hlev : {x | t ≤ c x} = Icc a b) (h : ℝ) :
    ∫ s in a..b, (2 * c s - c (s + h) - c (s - h)) =
      ∫ u in (0 : ℝ)..h, (c (a + u) - c (a - u) + c (b - u) - c (b + u)) := by
  obtain ⟨x0, hx0⟩ := hmax
  have ha : t ≤ c a := by
    have : a ∈ {x | t ≤ c x} := by rw [hlev]; exact ⟨le_rfl, hab⟩
    exact this
  have hi := lemmaF_intervalIntegrable hc hzero hnn hx0 (lt_of_lt_of_le ht (ha.trans (hx0 a)))
  have hs1 : ∀ d u v, IntervalIntegrable (fun s => c (s + d)) volume u v := fun d u v => by
    simpa using (hi (u + d) (v + d)).comp_add_right d
  have hs2 : ∀ d u v, IntervalIntegrable (fun s => c (s - d)) volume u v := fun d u v => by
    simpa using (hi (u - d) (v - d)).comp_sub_right d
  have hs3 : ∀ d u v, IntervalIntegrable (fun s => c (d + s)) volume u v := fun d u v => by
    simpa using (hi (u + d) (v + d)).comp_add_left d
  have hs4 : ∀ d u v, IntervalIntegrable (fun s => c (d - s)) volume u v := fun d u v => by
    simpa using (hi (d - u) (d - v)).comp_sub_left d
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, ∀ u v, ∫ s in u..v, c s = Q v - Q u :=
    ⟨fun x => ∫ s in a..x, c s, fun u v => (integral_interval_sub_left (hi a v) (hi a u)).symm⟩
  rw [integral_sub (((hi a b).const_mul 2).sub (hs1 h a b)) (hs2 h a b),
    integral_sub ((hi a b).const_mul 2) (hs1 h a b), intervalIntegral.integral_const_mul,
    integral_comp_add_right, integral_comp_sub_right,
    integral_sub (((hs3 a 0 h).sub (hs4 a 0 h)).add (hs4 b 0 h)) (hs3 b 0 h),
    integral_add ((hs3 a 0 h).sub (hs4 a 0 h)) (hs4 b 0 h),
    integral_sub (hs3 a 0 h) (hs4 a 0 h),
    integral_comp_add_left, integral_comp_sub_left, integral_comp_sub_left, integral_comp_add_left]
  simp only [add_zero, sub_zero, hQ]
  ring

/-- The lemma on `Φ_θ`, nonnegativity: under the hypotheses of `lemmaF_identity` and `0 ≤ h`,
`∫_0^h (c(a+u) - c(a-u) + c(b-u) - c(b+u)) du ≥ 0`. -/
theorem lemmaF_nonneg (hc : ConcaveOn ℝ I c) (hzero : ∀ x ∉ I, c x = 0)
    (hnn : ∀ x, 0 ≤ c x) (hmax : ∃ x0, ∀ x, c x ≤ c x0) {t a b : ℝ} (ht : 0 < t) (hab : a ≤ b)
    (hlev : {x | t ≤ c x} = Icc a b) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ ∫ u in (0 : ℝ)..h, (c (a + u) - c (a - u) + c (b - u) - c (b + u)) := by
  obtain ⟨x0, hx0⟩ := hmax
  have hl : ∀ x, t ≤ c x ↔ x ∈ Icc a b := fun x => Set.ext_iff.mp hlev x
  have ha : t ≤ c a := (hl a).mpr ⟨le_rfl, hab⟩
  have hpos : 0 < c x0 := lt_of_lt_of_le ht (ha.trans (hx0 a))
  have hx0ab : x0 ∈ Icc a b := (hl x0).mp (ha.trans (hx0 a))
  have hmono := lemmaF_monotoneOn hc hzero hnn hx0 hpos
  have hanti := lemmaF_antitoneOn hc hzero hnn hx0 hpos
  refine integral_nonneg hh fun u hu => ?_
  rcases eq_or_lt_of_le hu.1 with hu0 | hu0
  · subst hu0; simp
  rcases le_or_gt u (b - a) with hub | hub
  · -- `c(a+u), c(b-u) ≥ t > c(a-u), c(b+u)`
    have h1 : t ≤ c (a + u) := (hl _).mpr ⟨by linarith, by linarith⟩
    have h2 : t ≤ c (b - u) := (hl _).mpr ⟨by linarith, by linarith⟩
    have h3 : c (a - u) < t := lt_of_not_ge fun h' => by linarith [((hl _).mp h').1]
    have h4 : c (b + u) < t := lt_of_not_ge fun h' => by linarith [((hl _).mp h').2]
    linarith
  · -- `u = b - a + v`: `c(a+u) = c(b+v) ≥ c(b+u)` and `c(b-u) = c(a-v) ≥ c(a-u)`
    have h1 : c (b + u) ≤ c (a + u) :=
      hanti (show x0 ≤ a + u by linarith [hx0ab.2]) (show x0 ≤ b + u by linarith [hx0ab.2])
        (by linarith)
    have h2 : c (a - u) ≤ c (b - u) :=
      hmono (show a - u ≤ x0 by linarith [hx0ab.1]) (show b - u ≤ x0 by linarith [hx0ab.1])
        (by linarith)
    linarith

end LemmaF

section Ends

/-- `Λ(a,h) = ∫_0^h (c(a+u) - c(a-u)) du`, the end term `Λ_φ(h,t)` of Section "Ends of chords"
with `a = a_φ(t)` and `c = c_φ`. -/
noncomputable def nextOrderEnd (c : ℝ → ℝ) (a h : ℝ) : ℝ := ∫ u in (0 : ℝ)..h, (c (a + u) - c (a - u))

/-- Section "Ends of chords": `P(a+h) - 2P(a) + P(a-h) = ∫_0^h (c(a+u) - c(a-u)) du` for a primitive
`P` of a locally integrable `c`. -/
theorem ends_Lambda_eq {c P : ℝ → ℝ} (hi : ∀ u v, IntervalIntegrable c volume u v)
    (hP : ∀ x y, P y - P x = ∫ s in x..y, c s) (a h : ℝ) :
    P (a + h) - 2 * P a + P (a - h) = nextOrderEnd c a h := by
  have hs3 : IntervalIntegrable (fun s => c (a + s)) volume 0 h := by
    simpa using (hi (0 + a) (h + a)).comp_add_left a
  have hs4 : IntervalIntegrable (fun s => c (a - s)) volume 0 h := by
    simpa using (hi (a - 0) (a - h)).comp_sub_left a
  rw [nextOrderEnd, integral_sub hs3 hs4, integral_comp_add_left, integral_comp_sub_left]
  simp only [add_zero, sub_zero]
  rw [← hP a (a + h), ← hP (a - h) a]
  ring

/-- Ends bound (i), first part: `|Λ_φ| ≤ 2`, since `0 ≤ P_φ ≤ 1`. -/
theorem ends_i_two {P : ℝ → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∀ x, P x ≤ 1) (a h : ℝ) :
    |P (a + h) - 2 * P a + P (a - h)| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith [hP0 (a + h), hP0 a, hP0 (a - h), hP1 (a + h), hP1 a, hP1 (a - h)]

/-- Ends bound (i), second part: `|Λ_φ| ≤ 2hμ_φ` when `0 ≤ c ≤ μ`. -/
theorem ends_i_mu {c : ℝ → ℝ} {μ : ℝ} (hnn : ∀ x, 0 ≤ c x) (hμ : ∀ x, c x ≤ μ) (a : ℝ) {h : ℝ}
    (hh : 0 ≤ h) : |nextOrderEnd c a h| ≤ 2 * h * μ := by
  have hb := norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := μ)
    (f := fun u => c (a + u) - c (a - u)) fun u _ => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hnn (a + u), hnn (a - u), hμ (a + u), hμ (a - u)]
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hh] at hb
  have : 0 ≤ μ := (hnn a).trans (hμ a)
  rw [nextOrderEnd]
  nlinarith

/-- Ends bound (ii): `|Λ_φ| ≤ h² L` if `c` is `L`-Lipschitz on `[a-h, a+h]` (the paper uses
`L = sup{|c'(x)| : |x-a| < h}`). -/
theorem ends_ii {c : ℝ → ℝ} {L : NNReal} {a h : ℝ} (hh : 0 ≤ h)
    (hL : LipschitzOnWith L c (Icc (a - h) (a + h))) :
    |nextOrderEnd c a h| ≤ h ^ 2 * L := by
  have hm1 : MapsTo (fun u => a + u) (Icc 0 h) (Icc (a - h) (a + h)) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hm2 : MapsTo (fun u => a - u) (Icc 0 h) (Icc (a - h) (a + h)) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hcont : ContinuousOn (fun u => c (a + u) - c (a - u)) (Icc 0 h) :=
    (hL.continuousOn.comp (by fun_prop) hm1).sub (hL.continuousOn.comp (by fun_prop) hm2)
  rw [nextOrderEnd]
  refine (abs_integral_le_integral_abs hh).trans ?_
  have hmono := integral_mono_on hh (hcont.abs.intervalIntegrable_of_Icc (μ := volume) hh)
    (g := fun u => (2 * (L : ℝ)) * u) (by apply Continuous.intervalIntegrable; fun_prop)
    fun u hu => by
      have hd := hL.dist_le_mul (a + u) (hm1 hu) (a - u) (hm2 hu)
      rw [Real.dist_eq, Real.dist_eq, show a + u - (a - u) = 2 * u by ring,
        abs_of_nonneg (by linarith [hu.1] : (0 : ℝ) ≤ 2 * u)] at hd
      linarith
  refine hmono.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Ends bound (iii), first part: if `c ≥ 0` is nondecreasing on `(-∞, a+h]`, then
`0 ≤ Λ_φ ≤ h c(a+h)`. -/
theorem ends_iii_le {c : ℝ → ℝ} {a h : ℝ} (hnn : ∀ x, 0 ≤ c x) (hmono : MonotoneOn c (Iic (a + h)))
    (hh : 0 ≤ h) : 0 ≤ nextOrderEnd c a h ∧ nextOrderEnd c a h ≤ h * c (a + h) := by
  have hpt : ∀ u ∈ Icc (0 : ℝ) h, 0 ≤ c (a + u) - c (a - u) ∧ c (a + u) - c (a - u) ≤ c (a + h) :=
    fun u hu => by
      have h1 : c (a - u) ≤ c (a + u) :=
        hmono (show a - u ≤ a + h by linarith [hu.1]) (show a + u ≤ a + h by linarith [hu.2])
          (by linarith [hu.1])
      have h2 : c (a + u) ≤ c (a + h) :=
        hmono (show a + u ≤ a + h by linarith [hu.2]) (show a + h ≤ a + h from le_rfl)
          (by linarith [hu.2])
      exact ⟨by linarith, by linarith [hnn (a - u)]⟩
  refine ⟨integral_nonneg hh fun u hu => (hpt u hu).1, ?_⟩
  have hb := norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := c (a + h))
    (f := fun u => c (a + u) - c (a - u)) fun u hu => by
      rw [uIoc_of_le hh] at hu
      have := hpt u ⟨le_of_lt hu.1, hu.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]
      exact this.2
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hh] at hb
  rw [nextOrderEnd]
  linarith [le_abs_self (∫ u in (0 : ℝ)..h, (c (a + u) - c (a - u)))]

/-- Ends bound (iii), second part: if moreover `c` is concave on `[0, a+h]` with `c(0) = 0`,
`c ≤ t` on `(-∞, a)` (as for `a = a_φ(t)`), and `h ≤ a/2`, then `Λ_φ ≤ 2h²t/a`. -/
theorem ends_iii_concave {c : ℝ → ℝ} {a h t : ℝ} (hnn : ∀ x, 0 ≤ c x)
    (hmono : MonotoneOn c (Iic (a + h))) (hcon : ConcaveOn ℝ (Icc 0 (a + h)) c) (hc0 : c 0 = 0)
    (ha : 0 < a) (hh : 0 ≤ h) (hha : h ≤ a / 2) (hbelow : ∀ x < a, c x ≤ t) :
    nextOrderEnd c a h ≤ 2 * h ^ 2 * t / a := by
  have ht : 0 ≤ t := (hnn 0).trans (hbelow 0 ha)
  have hint : IntervalIntegrable (fun u => c (a + u) - c (a - u)) volume 0 h := by
    refine IntervalIntegrable.sub ?_ ?_
    · refine MonotoneOn.intervalIntegrable (fun x hx y hy hxy => ?_)
      rw [uIcc_of_le hh] at hx hy
      exact hmono (show a + x ≤ a + h by linarith [hx.2]) (show a + y ≤ a + h by linarith [hy.2])
        (by linarith)
    · refine AntitoneOn.intervalIntegrable (fun x hx y hy hxy => ?_)
      rw [uIcc_of_le hh] at hx hy
      exact hmono (show a - y ≤ a + h by linarith [hy.1]) (show a - x ≤ a + h by linarith [hx.1])
        (by linarith)
  have hmono' := integral_mono_on hh hint (g := fun u => (2 * u) * (2 * t / a))
    (by apply Continuous.intervalIntegrable; fun_prop) fun u hu => by
      rcases eq_or_lt_of_le hu.1 with hu0 | hu0
      · subst hu0; simp
      have hs := hcon.slope_anti_adjacent (x := 0) (y := a - u) (z := a + u)
        ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith [hu.2]⟩ (by linarith [hu.2]) (by linarith)
      rw [show a + u - (a - u) = 2 * u by ring, hc0, sub_zero, sub_zero,
        div_le_iff₀ (by linarith)] at hs
      have h2 : c (a - u) / (a - u) ≤ 2 * t / a := by
        rw [div_le_div_iff₀ (by linarith [hu.2]) ha]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hbelow (a - u) (by linarith))) ha.le,
          mul_nonneg ht (show (0 : ℝ) ≤ 2 * (a - u) - a by linarith [hu.2])]
      have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * u)
      have : c (a - u) / (a - u) * (2 * u) = 2 * u * (c (a - u) / (a - u)) := by ring
      linarith
  refine hmono'.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
  field_simp
  ring

end Ends

end KHoles
