/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.PsiBasic

/-!
# Ends of chords

Section "Ends of chords" of the follow-up paper on holes in random point sets (in preparation).
Formalisation choice: instead of the paper's angle `φ ∈ [0, 2π)`, every chord direction
`θ ∈ (-π, π)` is used with the right end of `{c_θ ≥ t}`. For a chord direction
`θ`, the depth coordinate is `x = suppN K θ - s` (`suppN` is the support value in direction `ν_θ`),
`cDepth K θ x = c_θ(suppN - x)` is the paper's `c_φ` (`u_φ = ν_θ`), `endA K θ t = a_φ(t)`,
`LamK K θ = Λ_φ` and `psiEnd K θ = ψ_φ`. The left end of `{c_θ ≥ t}` is the right end for the
direction `θ - π` (`c_{θ-π}(s) = c_θ(-s)`).

* Support and depth: `suppN_eq_sSup` (`suppN = sup` of the support `chordSupp K θ` of `c_θ`),
  `cDepth_eq_zero_of_neg`, `cDepth_nonneg`, `cDepth_le_chordMax`, `concaveOn_cDepth` (on its
  support `depthSupp K θ`), `endA_eq` (`a(t) = suppN - b` for `{c_θ ≥ t} = [a',b]`),
  `le_cDepth_endA`, `cDepth_lt_of_lt_endA`, `endA_nonneg`; `chordMax_sub_pi`.
* `PhiK_eq_LamK`: `Φ_θ(h,t) = Λ_θ(h,t) + Λ_{θ-π}(h,t)` for `t > 0` (both sides vanish for
  `t > max c_θ`); hence `LamK_add_nonneg` (the lemma on `Φ_θ ≥ 0` in the paper).
  The single end term is not always nonnegative (e.g. `c(x) = x` on `[0,1]` dropping linearly to
  `0` on `[1, 1+ε]`, `t = h = 0.9`: `Λ = P(1.8) - 2P(0.9) < 0`), as allowed by bound (i);
  it is nonnegative under the monotonicity hypothesis of (iii) (`LamK_iii_le`).
* `PsiK_eq_psiEnd` (`Ψ_K(z) = ∫_{(-π,π)} ψ_θ(z) dθ`), with `integrableOn_LamK_div`,
  `integrableOn_psiEnd`, `measurable_psiEnd` (joint in `(θ,z)`), `measurable_LamK` (joint in
  `(θ,h,t)`), `psiEnd_add_nonneg`.
* The bounds (i)–(iii) of Section "Ends of chords", `h ≥ 0`: (i) `abs_LamK_le_one` (`|Λ| ≤ 1`, a
  difference of two cap areas in `[0,1]`) and `abs_LamK_le_mu` (`|Λ| ≤ 2hμ`); (ii)
  `abs_LamK_le_lipschitz`; (iii) `LamK_iii_le` and `LamK_iii_concave` (the latter without the
  regularity `c(0) = 0`); `abs_psiEnd_le`: `|ψ_θ(z)| ≤ μ_θ²/z`.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace KHoles

variable {K : Set (ℝ × ℝ)}

/-! ### The support value and the depth coordinate -/

lemma chordSupp_eq_image (θ : ℝ) : chordSupp K θ = nCoord θ '' K := by
  ext s
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨_, ht, nCoord_rot θ _⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨eCoord θ p, by rwa [rot_coords]⟩

/-- `suppN K θ` is the right end `sup I` of the support `I` of `c_θ`. -/
theorem suppN_eq_sSup (θ : ℝ) : suppN K θ = sSup (chordSupp K θ) := by
  rw [chordSupp_eq_image]
  rfl

lemma isCompact_chordSupp (hKc : IsCompact K) (θ : ℝ) : IsCompact (chordSupp K θ) := by
  rw [chordSupp_eq_image]
  exact hKc.image (continuous_nCoord θ)

lemma le_suppN (hKc : IsCompact K) {θ s : ℝ} (hs : s ∈ chordSupp K θ) : s ≤ suppN K θ := by
  rw [suppN_eq_sSup]
  exact le_csSup (isCompact_chordSupp hKc θ).bddAbove hs

lemma suppN_mem (hKc : IsCompact K) {θ : ℝ} (hne : (chordSupp K θ).Nonempty) :
    suppN K θ ∈ chordSupp K θ := by
  rw [suppN_eq_sSup]
  exact (isCompact_chordSupp hKc θ).sSup_mem hne

/-- The chord vanishes at negative depth. -/
theorem cDepth_eq_zero_of_neg (hKc : IsCompact K) {θ x : ℝ} (hx : x < 0) : cDepth K θ x = 0 :=
  chord_eq_zero_of_not_mem fun hs => by linarith [le_suppN hKc hs]

theorem cDepth_nonneg (θ x : ℝ) : 0 ≤ cDepth K θ x := chord_nonneg K θ _

theorem cDepth_le_chordMax (hKc : IsCompact K) (θ x : ℝ) : cDepth K θ x ≤ chordMax K θ :=
  chord_le_chordMax hKc θ _

/-- The support `{x | suppN - x ∈ I}` of `cDepth K θ`. -/
def depthSupp (K : Set (ℝ × ℝ)) (θ : ℝ) : Set ℝ := {x | suppN K θ - x ∈ chordSupp K θ}

theorem cDepth_eq_zero_of_not_mem {θ x : ℝ} (hx : x ∉ depthSupp K θ) : cDepth K θ x = 0 :=
  chord_eq_zero_of_not_mem hx

/-- `cDepth K θ` is concave on its support. -/
theorem concaveOn_cDepth (hK : Convex ℝ K) (hKc : IsCompact K) (θ : ℝ) :
    ConcaveOn ℝ (depthSupp K θ) (cDepth K θ) := by
  have hc := concaveOn_chord hK hKc θ
  have e : ∀ x y a b : ℝ, a + b = 1 →
      suppN K θ - (a • x + b • y) = a • (suppN K θ - x) + b • (suppN K θ - y) := by
    intro x y a b hab
    simp only [smul_eq_mul]
    linear_combination (-suppN K θ) * hab
  refine ⟨fun x hx y hy a b ha hb hab => ?_, fun x hx y hy a b ha hb hab => ?_⟩
  · show suppN K θ - (a • x + b • y) ∈ chordSupp K θ
    rw [e x y a b hab]
    exact hc.1 (show suppN K θ - x ∈ chordSupp K θ from hx)
      (show suppN K θ - y ∈ chordSupp K θ from hy) ha hb hab
  · show a • cDepth K θ x + b • cDepth K θ y ≤ chord K θ (suppN K θ - (a • x + b • y))
    rw [e x y a b hab]
    exact hc.2 (show suppN K θ - x ∈ chordSupp K θ from hx)
      (show suppN K θ - y ∈ chordSupp K θ from hy) ha hb hab

/-- `{c_θ ≥ t} = [a,b]` in the depth coordinate: `{cDepth ≥ t} = [suppN - b, suppN - a]`. -/
lemma depth_superlevel {θ t a b : ℝ} (hab : {s | t ≤ chord K θ s} = Icc a b) :
    {x | t ≤ cDepth K θ x} = Icc (suppN K θ - b) (suppN K θ - a) := by
  ext x
  have hx := Set.ext_iff.mp hab (suppN K θ - x)
  simp only [mem_ofPred_eq, mem_Icc] at hx ⊢
  rw [cDepth, hx]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- `a(t) = suppN - b`, where `b` is the right end of `{c_θ ≥ t} = [a', b]`. -/
theorem endA_eq {θ t a b : ℝ} (hle : a ≤ b) (hab : {s | t ≤ chord K θ s} = Icc a b) :
    endA K θ t = suppN K θ - b := by
  rw [endA, depth_superlevel hab, csInf_Icc (by linarith)]

/-- `c(a(t)) ≥ t` for `0 < t ≤ μ`. -/
theorem le_cDepth_endA (hK : Convex ℝ K) (hKc : IsCompact K) {θ t : ℝ} (ht : 0 < t)
    (htM : t ≤ chordMax K θ) : t ≤ cDepth K θ (endA K θ t) := by
  obtain ⟨a, b, hle, hab⟩ := superlevel_eq_Icc hK hKc θ ht htM
  rw [endA_eq hle hab, cDepth, sub_sub_cancel]
  have : b ∈ {s | t ≤ chord K θ s} := by
    rw [hab]
    exact right_mem_Icc.mpr hle
  exact this

/-- `c(x) < t` for `x < a(t)`, `t > 0`. -/
theorem cDepth_lt_of_lt_endA (hKc : IsCompact K) {θ t x : ℝ} (ht : 0 < t)
    (hx : x < endA K θ t) : cDepth K θ x < t := by
  by_contra hc'
  have hc : t ≤ cDepth K θ x := not_lt.mp hc'
  have hbdd : BddBelow {x | t ≤ cDepth K θ x} := ⟨0, fun y hy => by
    by_contra hy'
    have h0 : cDepth K θ y = 0 := cDepth_eq_zero_of_neg hKc (not_le.mp hy')
    have hy2 : t ≤ cDepth K θ y := hy
    linarith⟩
  exact absurd (csInf_le hbdd hc) (not_le.mpr hx)

theorem endA_nonneg (hK : Convex ℝ K) (hKc : IsCompact K) {θ t : ℝ} (ht : 0 < t)
    (htM : t ≤ chordMax K θ) : 0 ≤ endA K θ t := by
  by_contra h'
  have h : endA K θ t < 0 := not_le.mp h'
  have := le_cDepth_endA hK hKc ht htM
  rw [cDepth_eq_zero_of_neg hKc h] at this
  linarith

/-! ### The two ends: `Φ_θ = Λ_θ + Λ_{θ-π}` -/

/-- `μ_{θ-π} = μ_θ`. -/
theorem chordMax_sub_pi (θ : ℝ) : chordMax K (θ - π) = chordMax K θ := by
  have : chord K (θ - π) = chord K θ ∘ Neg.neg := funext fun s => chord_sub_pi K θ s
  rw [chordMax, chordMax, this, neg_surjective.range_comp]

lemma superlevel_sub_pi {θ t a b : ℝ} (hab : {s | t ≤ chord K θ s} = Icc a b) :
    {s | t ≤ chord K (θ - π) s} = Icc (-b) (-a) := by
  ext s
  have hs := Set.ext_iff.mp hab (-s)
  simp only [mem_ofPred_eq, mem_Icc, chord_sub_pi] at hs ⊢
  rw [hs]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The end term of the right end `b` of `{c_θ ≥ t}`: `Λ_θ(h,t) = ∫_0^h (c(b-u) - c(b+u)) du`. -/
theorem LamK_eq_right (hK : Convex ℝ K) (hKc : IsCompact K) {θ h t a b : ℝ} (ht : 0 < t)
    (htM : t ≤ chordMax K θ) (hab : {s | t ≤ chord K θ s} = Icc a b) :
    LamK K θ h t = ∫ u in (0 : ℝ)..h, (chord K θ (b - u) - chord K θ (b + u)) := by
  rw [LamK, if_pos ⟨ht, htM⟩, nextOrderEnd, endA_eq (superlevel_le hK hKc htM hab) hab]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [cDepth]
  congr 2 <;> ring

/-- The end term of the left end `a` of `{c_θ ≥ t}` is `Λ_{θ-π}`:
`Λ_{θ-π}(h,t) = ∫_0^h (c(a+u) - c(a-u)) du`. -/
theorem LamK_sub_pi_eq_left (hK : Convex ℝ K) (hKc : IsCompact K) {θ h t a b : ℝ}
    (ht : 0 < t) (htM : t ≤ chordMax K θ) (hab : {s | t ≤ chord K θ s} = Icc a b) :
    LamK K (θ - π) h t = ∫ u in (0 : ℝ)..h, (chord K θ (a + u) - chord K θ (a - u)) := by
  have hle := superlevel_le hK hKc htM hab
  have htM' : t ≤ chordMax K (θ - π) := by
    rw [chordMax_sub_pi]
    exact htM
  rw [LamK, if_pos ⟨ht, htM'⟩, nextOrderEnd,
    endA_eq (neg_le_neg hle) (superlevel_sub_pi hab)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [cDepth, chord_sub_pi]
  congr 2 <;> ring

/-- `Λ_θ(h,t) = 0` for `t > μ_θ`. -/
lemma LamK_eq_zero_of_lt {θ h t : ℝ} (ht : chordMax K θ < t) : LamK K θ h t = 0 := by
  rw [LamK, if_neg fun hc => absurd hc.2 (not_le.mpr ht)]

/-- Ends of chords: `Φ_θ(h,t) = Λ_θ(h,t) + Λ_{θ-π}(h,t)` for `t > 0` (for `t > μ_θ` both
sides vanish). -/
theorem PhiK_eq_LamK (hK : Convex ℝ K) (hKc : IsCompact K) {θ h t : ℝ} (ht : 0 < t) :
    PhiK K θ h t = LamK K θ h t + LamK K (θ - π) h t := by
  rcases le_or_gt t (chordMax K θ) with htM | htM
  · obtain ⟨a, b, -, hab⟩ := superlevel_eq_Icc hK hKc θ ht htM
    have hc := integrable_chord hKc θ
    have h1 : IntervalIntegrable (fun u => chord K θ (b - u) - chord K θ (b + u)) volume 0 h :=
      ((hc.comp_sub_left b).sub (hc.comp_add_left b)).intervalIntegrable
    have h2 : IntervalIntegrable (fun u => chord K θ (a + u) - chord K θ (a - u)) volume 0 h :=
      ((hc.comp_add_left a).sub (hc.comp_sub_left a)).intervalIntegrable
    rw [PhiK_eq_ends hK hKc ht htM hab, LamK_eq_right hK hKc ht htM hab,
      LamK_sub_pi_eq_left hK hKc ht htM hab, ← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring
  · rw [PhiK_eq_zero hKc htM, LamK_eq_zero_of_lt htM,
      LamK_eq_zero_of_lt (by rw [chordMax_sub_pi]; exact htM), add_zero]

/-- The lemma on `Φ_θ ≥ 0` in terms of the two ends: `Λ_θ + Λ_{θ-π} ≥ 0` for `h ≥ 0`. -/
theorem LamK_add_nonneg (hK : Convex ℝ K) (hKc : IsCompact K) (θ : ℝ) {h t : ℝ} (hh : 0 ≤ h) :
    0 ≤ LamK K θ h t + LamK K (θ - π) h t := by
  rcases lt_or_ge 0 t with ht | ht
  · rw [← PhiK_eq_LamK hK hKc ht]
    exact PhiK_nonneg hK hKc θ hh ht
  · have hn : ∀ θ', ¬(0 < t ∧ t ≤ chordMax K θ') := fun _ hc => absurd hc.1 (not_lt.mpr ht)
    rw [LamK, LamK, if_neg (hn θ), if_neg (hn (θ - π)), add_zero]

/-! ### The bounds (i)–(iii) of Section "Ends of chords" -/

lemma integrable_cDepth (hKc : IsCompact K) (θ : ℝ) : Integrable (cDepth K θ) :=
  (integrable_chord hKc θ).comp_sub_left (suppN K θ)

/-- The cap area between the depths `u ≤ v` lies in `[0,1]`. -/
lemma intervalIntegral_cDepth_mem (hKc : IsCompact K) (hK1 : volume K = 1) (θ : ℝ) {u v : ℝ}
    (huv : u ≤ v) : 0 ≤ ∫ x in u..v, cDepth K θ x ∧ ∫ x in u..v, cDepth K θ x ≤ 1 := by
  refine ⟨intervalIntegral.integral_nonneg huv fun x _ => cDepth_nonneg θ x, ?_⟩
  rw [intervalIntegral.integral_of_le huv]
  calc ∫ x in Ioc u v, cDepth K θ x ≤ ∫ x, cDepth K θ x :=
        setIntegral_le_integral (integrable_cDepth hKc θ) (ae_of_all _ (cDepth_nonneg θ))
    _ = 1 := by
        show ∫ x, chord K θ (suppN K θ - x) = 1
        rw [integral_sub_left_eq_self (chord K θ) volume (suppN K θ), integral_chord hKc hK1]

/-- `Λ(a,h) = ∫_a^{a+h} c - ∫_{a-h}^a c`. -/
lemma nextOrderEnd_eq_sub {c : ℝ → ℝ} (hi : Integrable c) (a h : ℝ) :
    nextOrderEnd c a h = (∫ x in a..a + h, c x) - ∫ x in a - h..a, c x := by
  rw [nextOrderEnd, intervalIntegral.integral_sub (hi.comp_add_left a).intervalIntegrable
    (hi.comp_sub_left a).intervalIntegrable, intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_comp_sub_left, add_zero, sub_zero]

/-- Ends bound (i), first part: `|Λ_θ(h,t)| ≤ 1` (difference of two cap areas in `[0,1]`). -/
theorem abs_LamK_le_one (hKc : IsCompact K) (hK1 : volume K = 1) (θ : ℝ) {h t : ℝ}
    (hh : 0 ≤ h) : |LamK K θ h t| ≤ 1 := by
  rw [LamK]
  split_ifs
  · rw [nextOrderEnd_eq_sub (integrable_cDepth hKc θ)]
    have h1 := intervalIntegral_cDepth_mem hKc hK1 θ
      (show endA K θ t ≤ endA K θ t + h by linarith)
    have h2 := intervalIntegral_cDepth_mem hKc hK1 θ
      (show endA K θ t - h ≤ endA K θ t by linarith)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [abs_zero]
    exact zero_le_one

/-- Ends bound (i), second part: `|Λ_θ(h,t)| ≤ 2hμ_θ`. -/
theorem abs_LamK_le_mu (hKc : IsCompact K) (θ : ℝ) {h t : ℝ} (hh : 0 ≤ h) :
    |LamK K θ h t| ≤ 2 * h * chordMax K θ := by
  rw [LamK]
  split_ifs
  · exact ends_i_mu (cDepth_nonneg (K := K) θ) (cDepth_le_chordMax hKc θ) _ hh
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hh) (chordMax_nonneg hKc θ)

/-- Ends bound (ii): `|Λ_θ(h,t)| ≤ λh²` if `c` is `λ`-Lipschitz on `[a-h, a+h]`, `a = a(t)`. -/
theorem abs_LamK_le_lipschitz {θ h t : ℝ} {L : NNReal} (hh : 0 ≤ h)
    (hL : LipschitzOnWith L (cDepth K θ) (Icc (endA K θ t - h) (endA K θ t + h))) :
    |LamK K θ h t| ≤ h ^ 2 * L := by
  rw [LamK]
  split_ifs
  · exact ends_ii hh hL
  · rw [abs_zero]
    positivity

/-- Ends bound (iii), first part: if `c` is nondecreasing on `(-∞, a+h]`, `a = a(t)`, then
`0 ≤ Λ_θ(h,t) ≤ h c(a+h)`. -/
theorem LamK_iii_le {θ h t : ℝ} (ht : 0 < t) (htM : t ≤ chordMax K θ) (hh : 0 ≤ h)
    (hmono : MonotoneOn (cDepth K θ) (Iic (endA K θ t + h))) :
    0 ≤ LamK K θ h t ∧ LamK K θ h t ≤ h * cDepth K θ (endA K θ t + h) := by
  rw [LamK, if_pos ⟨ht, htM⟩]
  exact ends_iii_le (cDepth_nonneg θ) hmono hh

/-- Lowering a concave function on `[0,r]` to `0` at the left end point keeps it concave. -/
lemma concaveOn_Icc_ite_zero {c : ℝ → ℝ} {r : ℝ} (hc : ConcaveOn ℝ (Icc 0 r) c)
    (h0 : 0 ≤ c 0) : ConcaveOn ℝ (Icc 0 r) fun x => if x = 0 then 0 else c x := by
  have hle : ∀ z, (if z = 0 then 0 else c z) ≤ c z := fun z => by
    split_ifs with hz
    · rw [hz]
      exact h0
    · exact le_rfl
  refine ⟨hc.1, fun x hx y hy a b ha hb hab => ?_⟩
  dsimp only
  by_cases hz : a • x + b • y = 0
  · rw [if_pos hz]
    simp only [smul_eq_mul] at hz ⊢
    have hax : a * x = 0 := by linarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
    have hby : b * y = 0 := by linarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
    have e1 : a * (if x = 0 then 0 else c x) = 0 := by
      rcases mul_eq_zero.mp hax with h | h
      · rw [h, zero_mul]
      · rw [if_pos h, mul_zero]
    have e2 : b * (if y = 0 then 0 else c y) = 0 := by
      rcases mul_eq_zero.mp hby with h | h
      · rw [h, zero_mul]
      · rw [if_pos h, mul_zero]
    linarith
  · rw [if_neg hz]
    exact (add_le_add (smul_le_smul_of_nonneg_left (hle x) ha)
      (smul_le_smul_of_nonneg_left (hle y) hb)).trans (hc.2 hx hy ha hb hab)

/-- Ends bound (iii), second part: if moreover `a = a(t) > 0` and `h ≤ a/2`, then
`Λ_θ(h,t) ≤ 2h²t/a`. No regularity is needed: if `c(0) > 0`, `ends_iii_concave` is applied to
`c` lowered to `0` at `0`, which has the same `Λ`. -/
theorem LamK_iii_concave (hK : Convex ℝ K) (hKc : IsCompact K) {θ h t : ℝ} (ht : 0 < t)
    (htM : t ≤ chordMax K θ) (hmono : MonotoneOn (cDepth K θ) (Iic (endA K θ t + h)))
    (ha : 0 < endA K θ t) (hh : 0 ≤ h) (hha : h ≤ endA K θ t / 2) :
    LamK K θ h t ≤ 2 * h ^ 2 * t / endA K θ t := by
  -- concavity of `c` on `[0, a+h]`
  have hca := le_cDepth_endA hK hKc ht htM
  have hmem : ∀ x, 0 < cDepth K θ x → x ∈ depthSupp K θ := fun x hx => by
    by_contra hn
    rw [cDepth_eq_zero_of_not_mem hn] at hx
    exact lt_irrefl 0 hx
  have hah : endA K θ t + h ∈ depthSupp K θ := hmem _ (by
    linarith [hmono (show endA K θ t ∈ Iic (endA K θ t + h) from by
      simp only [mem_Iic]; linarith) (mem_Iic.mpr le_rfl)
      (by linarith)])
  have h0 : (0 : ℝ) ∈ depthSupp K θ := by
    show suppN K θ - 0 ∈ chordSupp K θ
    rw [sub_zero]
    exact suppN_mem hKc ⟨_, show suppN K θ - endA K θ t ∈ chordSupp K θ from
      hmem _ (by linarith)⟩
  have hsub : Icc 0 (endA K θ t + h) ⊆ depthSupp K θ :=
    (convex_iff_ordConnected.mp (concaveOn_cDepth hK hKc θ).1).out h0 hah
  have hcon := (concaveOn_cDepth hK hKc θ).subset hsub (convex_Icc 0 _)
  -- the lowered function `g`
  have hle : ∀ x, (if x = 0 then 0 else cDepth K θ x) ≤ cDepth K θ x := fun x => by
    split_ifs
    · exact cDepth_nonneg θ x
    · exact le_rfl
  have hgnn : ∀ x, 0 ≤ if x = 0 then 0 else cDepth K θ x := fun x => by
    split_ifs
    · exact le_rfl
    · exact cDepth_nonneg θ x
  have hgmono : MonotoneOn (fun x => if x = 0 then 0 else cDepth K θ x)
      (Iic (endA K θ t + h)) := by
    intro x hx y hy hxy
    dsimp only
    by_cases hy0 : y = 0
    · have hx0 : (if x = 0 then (0 : ℝ) else cDepth K θ x) = 0 := by
        split_ifs with hx0
        · rfl
        · exact cDepth_eq_zero_of_neg hKc (lt_of_le_of_ne (hxy.trans_eq hy0) hx0)
      rw [hx0, if_pos hy0]
    · rw [if_neg hy0]
      split_ifs with hx0
      · exact cDepth_nonneg θ y
      · exact hmono hx hy hxy
  have key := ends_iii_concave (c := fun x => if x = 0 then 0 else cDepth K θ x) hgnn hgmono
    (concaveOn_Icc_ite_zero hcon (cDepth_nonneg θ 0)) (by simp) ha hh hha
    fun x hx => (hle x).trans (cDepth_lt_of_lt_endA hKc ht hx).le
  have heq : nextOrderEnd (fun x => if x = 0 then 0 else cDepth K θ x) (endA K θ t) h =
      nextOrderEnd (cDepth K θ) (endA K θ t) h := by
    unfold nextOrderEnd
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(countable_singleton (endA K θ t)).ae_notMem volume,
      (countable_singleton (-endA K θ t)).ae_notMem volume] with u hu1 hu2 _
    have h1 : endA K θ t + u ≠ 0 := fun h => hu2 (mem_singleton_iff.mpr (by linarith))
    have h2 : endA K θ t - u ≠ 0 := fun h => hu1 (mem_singleton_iff.mpr (by linarith))
    simp only [if_neg h1, if_neg h2]
  rw [LamK, if_pos ⟨ht, htM⟩, ← heq]
  exact key

/-! ### Measurability of `Λ` -/

/-- Measurability of a parametric interval integral `x ↦ ∫_0^{g(x)} F(x,u) du`. -/
lemma measurable_intervalIntegral_zero {α : Type*} [MeasurableSpace α] {F : α × ℝ → ℝ}
    (hF : Measurable F) {g : α → ℝ} (hg : Measurable g) :
    Measurable fun x => ∫ u in (0 : ℝ)..g x, F (x, u) := by
  have key : ∀ lo hi : α → ℝ, Measurable lo → Measurable hi →
      Measurable fun x => ∫ u in Ioc (lo x) (hi x), F (x, u) := by
    intro lo hi hlo hhi
    have e : ∀ x, ∫ u in Ioc (lo x) (hi x), F (x, u) =
        ∫ u, if lo x < u ∧ u ≤ hi x then F (x, u) else 0 := fun x => by
      rw [← integral_indicator measurableSet_Ioc]
      congr 1
      funext u
      simp [indicator_apply]
    simp_rw [e]
    refine (StronglyMeasurable.integral_prod_right' (f := fun p : α × ℝ =>
      if lo p.1 < p.2 ∧ p.2 ≤ hi p.1 then F p else 0) (Measurable.stronglyMeasurable ?_)).measurable
    exact Measurable.ite ((measurableSet_lt (hlo.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hhi.comp measurable_fst))) hF measurable_const
  simp only [intervalIntegral]
  exact (key _ _ measurable_const hg).sub (key _ _ hg measurable_const)

/-- `(θ, y, h) ↦ ∫_0^h (c_θ(y-u) - c_θ(y+u)) du` is measurable. -/
lemma measurable_endInt (hKc : IsCompact K) : Measurable fun q : ℝ × ℝ × ℝ =>
    ∫ u in (0 : ℝ)..q.2.2, (chord K q.1 (q.2.1 - u) - chord K q.1 (q.2.1 + u)) :=
  measurable_intervalIntegral_zero (F := fun p : (ℝ × ℝ × ℝ) × ℝ =>
      chord K p.1.1 (p.1.2.1 - p.2) - chord K p.1.1 (p.1.2.1 + p.2))
    ((measurable_chord_comp hKc (by fun_prop) (by fun_prop)).sub
      (measurable_chord_comp hKc (by fun_prop) (by fun_prop))) (by fun_prop)

/-- The right end `b` of `{c_θ ≥ t}`. -/
noncomputable def rEnd (K : Set (ℝ × ℝ)) (θ t : ℝ) : ℝ := sSup {s | t ≤ chord K θ s}

lemma rEnd_eq {θ t a b : ℝ} (hle : a ≤ b) (hab : {s | t ≤ chord K θ s} = Icc a b) :
    rEnd K θ t = b := by
  rw [rEnd, hab, csSup_Icc hle]

/-- `rEnd K θ t` for `0 < t ≤ μ_θ`, else `0`. -/
noncomputable def rEndM (K : Set (ℝ × ℝ)) (θ t : ℝ) : ℝ :=
  if 0 < t ∧ t ≤ chordMax K θ then rEnd K θ t else 0

/-- `{(θ,t) | 0 < t ≤ μ_θ}`. -/
def posLevel (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 ≤ chordMax K q.1}

/-- The `(θ,t)` such that `K` contains a segment `[p, p + t e_θ]` with `⟨p, ν_θ⟩ ≥ r`. -/
def pairSet (K : Set (ℝ × ℝ)) (r : ℝ) : Set (ℝ × ℝ) :=
  {q | ∃ p ∈ K, p + q.2 • eDir q.1 ∈ K ∧ r ≤ nCoord q.1 p}

/-- `pairSet K r` is closed: the projection of a closed set along the compact factor `K`. -/
lemma isClosed_pairSet (hKc : IsCompact K) (r : ℝ) : IsClosed (pairSet K r) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hC : IsClosed ((fun x : (ℝ × ℝ) × K => (x.2 : ℝ × ℝ) + x.1.2 • eDir x.1.1) ⁻¹' K ∩
      {x | r ≤ nCoord x.1.1 x.2}) := by
    refine (hKc.isClosed.preimage ?_).inter (isClosed_le continuous_const ?_)
    · show Continuous fun x : (ℝ × ℝ) × K =>
        (x.2 : ℝ × ℝ) + x.1.2 • (Real.cos x.1.1, Real.sin x.1.1)
      fun_prop
    · show Continuous fun x : (ℝ × ℝ) × K =>
        (x.2 : ℝ × ℝ).1 * (-Real.sin x.1.1) + (x.2 : ℝ × ℝ).2 * Real.cos x.1.1
      fun_prop
  have : pairSet K r = Prod.fst ''
      ((fun x : (ℝ × ℝ) × K => (x.2 : ℝ × ℝ) + x.1.2 • eDir x.1.1) ⁻¹' K ∩
        {x | r ≤ nCoord x.1.1 x.2}) := by
    ext q
    constructor
    · rintro ⟨p, hp, h1, h2⟩
      exact ⟨(q, ⟨p, hp⟩), ⟨h1, h2⟩, rfl⟩
    · rintro ⟨⟨q', p, hp⟩, ⟨h1, h2⟩, rfl⟩
      exact ⟨p, hp, h1, h2⟩
  rw [this]
  exact isClosedMap_fst_of_compactSpace _ hC

lemma mem_pairSet_iff (hK : Convex ℝ K) (hKc : IsCompact K) {r : ℝ} {q : ℝ × ℝ}
    (hq : 0 < q.2) : q ∈ pairSet K r ↔ q.2 ≤ chordMax K q.1 ∧ r ≤ rEnd K q.1 q.2 := by
  constructor
  · rintro ⟨p, hp, hpt, hr⟩
    have hle : q.2 ≤ chord K q.1 (nCoord q.1 p) := by
      rw [le_chord_iff hK hKc hq]
      refine ⟨eCoord q.1 p, ?_, ?_⟩
      · rwa [rot_coords]
      · rwa [← rot_add_eDir, rot_coords]
    have htM := hle.trans (chord_le_chordMax hKc _ _)
    obtain ⟨a, b, hab_le, hab⟩ := superlevel_eq_Icc hK hKc q.1 hq htM
    refine ⟨htM, ?_⟩
    rw [rEnd_eq hab_le hab]
    have : nCoord q.1 p ∈ Icc a b := by
      rw [← hab]
      exact hle
    linarith [this.2]
  · rintro ⟨htM, hr⟩
    obtain ⟨a, b, hab_le, hab⟩ := superlevel_eq_Icc hK hKc q.1 hq htM
    rw [rEnd_eq hab_le hab] at hr
    have hb : b ∈ {s | q.2 ≤ chord K q.1 s} := by
      rw [hab]
      exact right_mem_Icc.mpr hab_le
    obtain ⟨x, hx, hxt⟩ := (le_chord_iff hK hKc hq).mp hb
    refine ⟨rot q.1 (x, b), hx, ?_, ?_⟩
    · rwa [rot_add_eDir]
    · rw [nCoord_rot]
      exact hr

lemma posLevel_eq (hK : Convex ℝ K) (hKc : IsCompact K) :
    posLevel K = {q | 0 < q.2} ∩ ⋃ n : ℕ, pairSet K (-n) := by
  ext q
  simp only [posLevel, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨hq, htM⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (-rEnd K q.1 q.2)
    exact ⟨hq, n, (mem_pairSet_iff hK hKc hq).mpr ⟨htM, by linarith⟩⟩
  · rintro ⟨hq, n, hn⟩
    exact ⟨hq, ((mem_pairSet_iff hK hKc hq).mp hn).1⟩

lemma measurableSet_posLevel (hK : Convex ℝ K) (hKc : IsCompact K) :
    MeasurableSet (posLevel K) := by
  rw [posLevel_eq hK hKc]
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (MeasurableSet.iUnion fun n => (isClosed_pairSet hKc _).measurableSet)

lemma measurable_rEndM (hK : Convex ℝ K) (hKc : IsCompact K) :
    Measurable fun q : ℝ × ℝ => rEndM K q.1 q.2 := by
  refine measurable_of_Ici fun r => ?_
  have : (fun q : ℝ × ℝ => rEndM K q.1 q.2) ⁻¹' Ici r =
      (posLevel K ∩ pairSet K r) ∪ ((posLevel K)ᶜ ∩ {_q | r ≤ 0}) := by
    ext q
    simp only [mem_preimage, mem_Ici, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq,
      rEndM]
    by_cases hq : 0 < q.2 ∧ q.2 ≤ chordMax K q.1
    · have hq' : q ∈ posLevel K := hq
      rw [if_pos hq, mem_pairSet_iff hK hKc hq.1]
      tauto
    · have hq' : q ∉ posLevel K := hq
      rw [if_neg hq]
      tauto
  rw [this]
  exact ((measurableSet_posLevel hK hKc).inter (isClosed_pairSet hKc r).measurableSet).union
    ((measurableSet_posLevel hK hKc).compl.inter (MeasurableSet.const _))

lemma LamK_eq_rEndM (hK : Convex ℝ K) (hKc : IsCompact K) (θ h t : ℝ) :
    LamK K θ h t = if 0 < t ∧ t ≤ chordMax K θ then
      ∫ u in (0 : ℝ)..h, (chord K θ (rEndM K θ t - u) - chord K θ (rEndM K θ t + u)) else 0 := by
  by_cases hc : 0 < t ∧ t ≤ chordMax K θ
  · obtain ⟨a, b, hle, hab⟩ := superlevel_eq_Icc hK hKc θ hc.1 hc.2
    rw [if_pos hc, LamK_eq_right hK hKc hc.1 hc.2 hab, rEndM, if_pos hc, rEnd_eq hle hab]
  · rw [LamK, if_neg hc, if_neg hc]

/-- `(θ, h, t) ↦ Λ_θ(h,t)` is measurable. -/
theorem measurable_LamK (hK : Convex ℝ K) (hKc : IsCompact K) :
    Measurable fun q : ℝ × ℝ × ℝ => LamK K q.1 q.2.1 q.2.2 := by
  simp_rw [LamK_eq_rEndM hK hKc]
  have hR : Measurable fun q : ℝ × ℝ × ℝ => rEndM K q.1 q.2.2 :=
    (measurable_rEndM hK hKc).comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.2)) (by fun_prop)
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_posLevel hK hKc).preimage
      (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.2)) (by fun_prop)
  · exact (measurable_endInt hKc).comp
      (f := fun q : ℝ × ℝ × ℝ => (q.1, rEndM K q.1 q.2.2, q.2.1))
      (measurable_fst.prodMk (hR.prodMk measurable_snd.fst))

/-- `(z, θ, h) ↦ Λ_θ(h, 2z/h)/h³` is measurable. -/
lemma measurable_LamK_div (hK : Convex ℝ K) (hKc : IsCompact K) :
    Measurable fun q : ℝ × ℝ × ℝ => LamK K q.2.1 q.2.2 (2 * q.1 / q.2.2) / q.2.2 ^ 3 :=
  ((measurable_LamK hK hKc).comp (f := fun q : ℝ × ℝ × ℝ => (q.2.1, q.2.2, 2 * q.1 / q.2.2))
    (by fun_prop)).div (by fun_prop)

/-- `(θ, z) ↦ ψ_θ(z)` is measurable. -/
theorem measurable_psiEnd (hK : Convex ℝ K) (hKc : IsCompact K) :
    Measurable fun q : ℝ × ℝ => psiEnd K q.1 q.2 :=
  (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))
    (f := fun p : (ℝ × ℝ) × ℝ => LamK K p.1.1 p.2 (2 * p.1.2 / p.2) / p.2 ^ 3)
    ((measurable_LamK_div hK hKc).comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.1.1, p.2))
      (by fun_prop)).stronglyMeasurable).measurable

/-! ### `Ψ_K` as an integral over the ends -/

/-- The majorant `1[h ≥ 2z/M] 2M h⁻²` of `|Λ_θ(h, 2z/h)|/h³` (from `|Λ| ≤ 2hμ`). -/
noncomputable def sqBound (M z h : ℝ) : ℝ :=
  (Ici (2 * z / M)).indicator (fun h => 2 * M * h ^ (-2 : ℝ)) h

lemma integrable_sqBound {M z : ℝ} (hM : 0 < M) (hz : 0 < z) : Integrable (sqBound M z) :=
  (integrable_indicator_iff measurableSet_Ici).mpr ((integrableOn_Ici_iff_integrableOn_Ioi enorm_ne_top).mpr
    ((integrableOn_Ioi_rpow_of_lt (by norm_num) (by positivity)).const_mul (2 * M)))

lemma integral_sqBound {M z : ℝ} (hM : 0 < M) (hz : 0 < z) :
    ∫ h in Ioi 0, sqBound M z h = M ^ 2 / z := by
  have hc : (0 : ℝ) < 2 * z / M := by positivity
  simp only [sqBound]
  rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ioi.mpr hc),
    integral_Ici_eq_integral_Ioi, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hc,
    show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one, neg_div_neg_eq, div_one, inv_div,
    ← mul_div_assoc, div_eq_div_iff (by positivity) hz.ne']
  ring

/-- `|Λ_θ(h, 2z/h)/h³| ≤ 1[h ≥ 2z/M] 2Mh⁻²` for `h > 0`, `μ_θ ≤ M`. -/
lemma abs_LamK_div_le (hKc : IsCompact K) {M z θ h : ℝ} (hM : 0 < M)
    (hMθ : chordMax K θ ≤ M) (hz : 0 < z) (hh : 0 < h) :
    |LamK K θ h (2 * z / h) / h ^ 3| ≤ sqBound M z h := by
  have hc : (0 : ℝ) < 2 * z / M := by positivity
  rcases lt_or_ge h (2 * z / M) with hlt | hge
  · rw [LamK_eq_zero_of_lt (lt_of_le_of_lt hMθ ?_), zero_div, abs_zero]
    · exact indicator_nonneg (fun _ hx => mul_nonneg (by positivity)
        (rpow_nonneg (hc.le.trans hx) _)) h
    · rw [lt_div_iff₀ hh]
      rw [lt_div_iff₀ hM] at hlt
      linarith
  · rw [sqBound, indicator_of_mem (show h ∈ Ici (2 * z / M) from hge), abs_div,
      abs_of_pos (pow_pos hh 3), rpow_neg hh.le, div_le_iff₀ (pow_pos hh 3)]
    norm_cast
    have hb := (abs_LamK_le_mu hKc θ hh.le (t := 2 * z / h)).trans
      (mul_le_mul_of_nonneg_left hMθ (by positivity))
    calc |LamK K θ h (2 * z / h)| ≤ 2 * h * M := hb
      _ = 2 * M * (h ^ 2)⁻¹ * h ^ 3 := by
        rw [show h ^ 3 = h ^ 2 * h by ring, mul_assoc (2 * M),
          inv_mul_cancel_left₀ (by positivity : h ^ 2 ≠ 0)]
        ring

/-- For `z > 0`, `h ↦ Λ_θ(h, 2z/h)/h³` is integrable on `(0,∞)`. -/
theorem integrableOn_LamK_div (hK : Convex ℝ K) (hKc : IsCompact K) (θ : ℝ) {z : ℝ}
    (hz : 0 < z) : IntegrableOn (fun h => LamK K θ h (2 * z / h) / h ^ 3) (Ioi 0) := by
  obtain ⟨M, hM, hMθ⟩ := exists_chordMax_le hKc
  refine Integrable.mono' (integrable_sqBound hM hz).integrableOn
    ((measurable_LamK_div hK hKc).comp (f := fun h : ℝ => (z, θ, h))
      (by fun_prop)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun h hh => ?_))
  rw [Real.norm_eq_abs]
  exact abs_LamK_div_le hKc hM (hMθ θ) hz hh

/-- `|ψ_θ(z)| ≤ μ_θ²/z` (from (i), `|Λ| ≤ 2hμ`). -/
theorem abs_psiEnd_le (hKc : IsCompact K) (θ : ℝ) {z : ℝ} (hz : 0 < z) :
    |psiEnd K θ z| ≤ chordMax K θ ^ 2 / z := by
  rcases (chordMax_nonneg hKc θ).eq_or_lt with h0 | hpos
  · have : psiEnd K θ z = 0 := by
      rw [psiEnd]
      refine setIntegral_eq_zero_of_forall_eq_zero fun h hh => ?_
      have hh' : 0 < h := hh
      rw [LamK_eq_zero_of_lt (by rw [← h0]; positivity), zero_div]
    rw [this, abs_zero, ← h0]
    simp
  · rw [psiEnd, ← Real.norm_eq_abs, ← integral_sqBound hpos hz]
    exact norm_integral_le_of_norm_le (integrable_sqBound hpos hz).integrableOn
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun h hh => by
        rw [Real.norm_eq_abs]
        exact abs_LamK_div_le hKc hpos le_rfl hz hh))

theorem psiEnd_le (hKc : IsCompact K) (θ : ℝ) {z : ℝ} (hz : 0 < z) :
    psiEnd K θ z ≤ chordMax K θ ^ 2 / z :=
  (le_abs_self _).trans (abs_psiEnd_le hKc θ hz)

/-- For `z > 0`, `θ ↦ ψ_θ(z)` is integrable on every set of finite measure. -/
theorem integrableOn_psiEnd (hK : Convex ℝ K) (hKc : IsCompact K) {z : ℝ} (hz : 0 < z)
    {s : Set ℝ} (hs : volume s ≠ ∞) : IntegrableOn (fun θ => psiEnd K θ z) s := by
  obtain ⟨M, hM, hMθ⟩ := exists_chordMax_le hKc
  refine Measure.integrableOn_of_bounded (M := M ^ 2 / z) hs
    ((measurable_psiEnd hK hKc).comp (f := fun θ : ℝ => (θ, z))
      (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_psiEnd_le hKc θ hz).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (chordMax_nonneg hKc θ) (hMθ θ) 2) hz.le)

/-- For each `θ`: `∫_0^∞ Φ_θ(h, 2z/h) h⁻³ dh = ψ_θ(z) + ψ_{θ-π}(z)`. -/
theorem integral_PhiK_div_eq (hK : Convex ℝ K) (hKc : IsCompact K) (θ : ℝ) {z : ℝ}
    (hz : 0 < z) :
    ∫ h in Ioi 0, PhiK K θ h (2 * z / h) / h ^ 3 = psiEnd K θ z + psiEnd K (θ - π) z := by
  rw [psiEnd, psiEnd, ← integral_add (integrableOn_LamK_div hK hKc θ hz)
    (integrableOn_LamK_div hK hKc (θ - π) hz)]
  refine setIntegral_congr_fun measurableSet_Ioi fun h hh => ?_
  have hh' : 0 < h := hh
  show PhiK K θ h (2 * z / h) / h ^ 3 =
    LamK K θ h (2 * z / h) / h ^ 3 + LamK K (θ - π) h (2 * z / h) / h ^ 3
  rw [PhiK_eq_LamK hK hKc (by positivity), add_div]

/-- `ψ_θ(z) + ψ_{θ-π}(z) ≥ 0`. -/
theorem psiEnd_add_nonneg (hK : Convex ℝ K) (hKc : IsCompact K) (θ : ℝ) {z : ℝ}
    (hz : 0 < z) : 0 ≤ psiEnd K θ z + psiEnd K (θ - π) z := by
  rw [← integral_PhiK_div_eq hK hKc θ hz]
  exact setIntegral_nonneg measurableSet_Ioi fun _ hh => PhiK_div_nonneg hK hKc θ hz hh

/-- `Ψ_K(z) = ∫_{(-π,π)} ψ_θ(z) dθ` (the paper's `∫_0^{2π} ψ_φ(z) dφ`). -/
theorem PsiK_eq_psiEnd (hK : Convex ℝ K) (hKc : IsCompact K) {z : ℝ} (hz : 0 < z) :
    PsiK K z = ∫ θ in Ioo (-π) π, psiEnd K θ z := by
  have hI : ∀ a b, IntervalIntegrable (fun θ => psiEnd K θ z) volume a b := fun a b =>
    (integrableOn_psiEnd hK hKc hz isCompact_uIcc.measure_lt_top.ne).intervalIntegrable
  have hIoo : ∀ {a b : ℝ} (f : ℝ → ℝ), a ≤ b → ∫ θ in Ioo a b, f θ = ∫ θ in a..b, f θ :=
    fun f hab => by rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have hPs : PsiK K z = ∫ θ in Ioo 0 π, (psiEnd K θ z + psiEnd K (θ - π) z) :=
    setIntegral_congr_fun measurableSet_Ioo fun θ _ => integral_PhiK_div_eq hK hKc θ hz
  have hI' : IntervalIntegrable (fun θ => psiEnd K (θ - π) z) volume 0 π := by
    simpa using (hI (-π) 0).comp_sub_right π
  have hsh : ∫ θ in (0 : ℝ)..π, psiEnd K (θ - π) z = ∫ θ in -π..0, psiEnd K θ z := by
    simpa using intervalIntegral.integral_comp_sub_right (a := 0) (b := π)
      (fun θ => psiEnd K θ z) π
  rw [hPs, hIoo _ pi_pos.le, hIoo _ (by linarith [pi_pos] : -π ≤ π),
    intervalIntegral.integral_add (hI 0 π) hI', hsh,
    ← intervalIntegral.integral_add_adjacent_intervals (hI (-π) 0) (hI 0 π)]
  ring

end KHoles
