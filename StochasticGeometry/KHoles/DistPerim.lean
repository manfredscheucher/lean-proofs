/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.CancelDefs
import KHoles.ChordBasic
import KHoles.DistLaw
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Cancellation of the perimeter terms: the refined distance law

Proof of the expansion of `D_l(n)` in the remark on the cancellation of the perimeter terms of the
follow-up paper on holes in random point sets (in preparation), first step: for a convex body `K`
of unit area,
`Pr[|p₁ - p₂| ≤ s] = π s² - (1/3) (∫_0^{2π} |I_θ| dθ) s³ + O(min(s⁴, s³))`
(`pairLaw_sqDist_le_perim`; with Cauchy's formula `∫_0^{2π} |I_θ| = 2 per(K)` this is
`π s² - (2/3) per(K) s³ + R(s)`). More precisely `0 ≤ R(s) ≤ C s⁴` and `R(s) ≤ (1/3)(∫|I_θ|) s³`.

* `pairLaw_sqDist_le_eq_lintegral`: `Pr[|p₁ - p₂| ≤ s] = ∫_{|v| ≤ s} vol{p ∈ K | p + v ∈ K} dv`
  (the covariogram is the density of `p₂ - p₁`), and `pairLaw_add_lintegral_shift`: the same with
  `1 - g(v) = vol{p ∈ K | p + v ∉ K}`, integrated against `π s²`.
* `volume_shift_eDir`: `vol{p ∈ K | p + r e_θ ∉ K} = ∫ min(c_θ(u), r) du` (Fubini along the
  chords, each chord being an interval).
* `exists_volume_chord_pos_lt`: `|{0 < c_θ < r}| ≤ C r` uniformly in `θ` (concavity of `c_θ`
  on its support, `max c_θ ≥ 1/(2R)`), whence
  `r |I_θ| - C r² ≤ ∫ min(c_θ, r) ≤ r |I_θ|` (`lintegral_min_chord_le`, `le_lintegral_min_chord`).
* `lintegral_shift_disk_polar`, `lintegral_shift_disk_bounds`: integration in polar coordinates.
* `measurable_Ilen`, `Ilen_le`, `intervalIntegrable_Ilen`, `periodic_Ilen`.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace KHoles

variable {K : Set (ℝ × ℝ)}

/-! ### The length `|I_θ|` of the support of the chord function -/

lemma chord_add_two_pi (K : Set (ℝ × ℝ)) (θ s : ℝ) : chord K (θ + 2 * π) s = chord K θ s := by
  simp only [chord, rot, eDir, nDir, cos_add_two_pi, sin_add_two_pi]

/-- `θ ↦ |I_θ|` is `2π`-periodic. -/
theorem periodic_Ilen (K : Set (ℝ × ℝ)) : Function.Periodic (Ilen K) (2 * π) := fun θ => by
  simp only [Ilen, chord_add_two_pi]

theorem measurable_Ilen (hKm : MeasurableSet K) : Measurable (Ilen K) :=
  (measurable_measure_prodMk_left
    (measurableSet_lt measurable_const (measurable_chord hKm))).ennreal_toReal

lemma measurableSet_chord_pos (hKm : MeasurableSet K) (θ : ℝ) :
    MeasurableSet {u | 0 < chord K θ u} :=
  measurableSet_lt measurable_const (measurable_chord_right hKm θ)

/-- The support of `c_θ` lies in `[-R, R]`. -/
lemma chord_pos_subset (hKc : IsCompact K) :
    ∃ R, 0 ≤ R ∧ ∀ θ, {u | 0 < chord K θ u} ⊆ Icc (-R) R := by
  obtain ⟨R, hR0, hR⟩ := exists_chord_bound hKc
  refine ⟨R, hR0, fun θ u hu => abs_le.mp ?_⟩
  by_contra h
  have hu : 0 < chord K θ u := hu
  rw [(hR θ u).2 (not_le.mp h)] at hu
  exact lt_irrefl _ hu

/-- `|I_θ|` is bounded uniformly in `θ`. -/
theorem Ilen_le (hKc : IsCompact K) : ∃ L, ∀ θ, 0 ≤ Ilen K θ ∧ Ilen K θ ≤ L := by
  obtain ⟨R, hR0, hR⟩ := chord_pos_subset hKc
  refine ⟨2 * R, fun θ => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((measure_mono (hR θ)).trans ?_)⟩⟩
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma volume_chord_pos (hKc : IsCompact K) (θ : ℝ) :
    volume {u | 0 < chord K θ u} = ENNReal.ofReal (Ilen K θ) := by
  obtain ⟨R, -, hR⟩ := chord_pos_subset hKc
  exact (ENNReal.ofReal_toReal
    ((measure_mono (hR θ)).trans_lt measure_Icc_lt_top).ne).symm

theorem integrableOn_Ilen (hKc : IsCompact K) {S : Set ℝ} (hS : volume S ≠ ∞) :
    IntegrableOn (Ilen K) S := by
  obtain ⟨L, hL⟩ := Ilen_le hKc
  refine Integrable.mono' (integrableOn_const hS) (measurable_Ilen
    hKc.isClosed.measurableSet).aestronglyMeasurable (Filter.Eventually.of_forall fun θ => ?_)
  rw [Real.norm_of_nonneg (hL θ).1]
  exact (hL θ).2

theorem intervalIntegrable_Ilen (hKc : IsCompact K) :
    IntervalIntegrable (Ilen K) volume 0 (2 * π) :=
  ⟨integrableOn_Ilen hKc measure_Ioc_lt_top.ne, integrableOn_Ilen hKc measure_Ioc_lt_top.ne⟩

/-- `∫_{(-π,π)} |I_θ| dθ = ∫_0^{2π} |I_θ| dθ` (as a lower integral). -/
lemma lintegral_Ilen (hKc : IsCompact K) :
    ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (Ilen K θ) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..2 * π, Ilen K θ) := by
  obtain ⟨L, hL⟩ := Ilen_le hKc
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ilen hKc measure_Ioo_lt_top.ne)
    (Filter.Eventually.of_forall fun θ => (hL θ).1), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  have h := (periodic_Ilen K).intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h
  rw [h]

/-! ### The covariogram as density of `p₂ - p₁` -/

/-- `Pr[|p₁ - p₂| ≤ s] = ∫_{|v| ≤ s} vol{p ∈ K | p + v ∈ K} dv`. -/
theorem pairLaw_sqDist_le_eq_lintegral (hKm : MeasurableSet K) (s : ℝ) :
    pairLaw K {p | sqDist 1 p.1 p.2 ≤ s ^ 2} =
      ∫⁻ v in {v | sqDist 1 0 v ≤ s ^ 2}, volume {p | p ∈ K ∧ p + v ∈ K} := by
  set D : Set (ℝ × ℝ) := {v | sqDist 1 0 v ≤ s ^ 2}
  have hDm : MeasurableSet D := measurableSet_le (by unfold sqDist; fun_prop) measurable_const
  set B : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | q.1 ∈ K ∧ q.1 + q.2 ∈ K ∧ q.2 ∈ D}
  have hBm : MeasurableSet B := (hKm.preimage measurable_fst).inter
    ((hKm.preimage (measurable_fst.add measurable_snd)).inter (hDm.preimage measurable_snd))
  have hEm : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | sqDist 1 p.1 p.2 ≤ s ^ 2} :=
    measurableSet_le (by unfold sqDist; fun_prop) measurable_const
  have hpre : {p : (ℝ × ℝ) × (ℝ × ℝ) | sqDist 1 p.1 p.2 ≤ s ^ 2} ∩ K ×ˢ K =
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1, z.2 - z.1)) ⁻¹' B := by
    ext ⟨p₁, p₂⟩
    have h : sqDist 1 0 (p₂ - p₁) = sqDist 1 p₁ p₂ := by
      simp only [sqDist, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
      ring
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_preimage, B, D, add_sub_cancel, h]
    tauto
  rw [pairLaw_def, Measure.prod_restrict, Measure.restrict_apply hEm, hpre,
    (measurePreserving_prod_sub _ _).measure_preimage hBm.nullMeasurableSet,
    Measure.prod_apply_symm hBm, ← lintegral_indicator hDm]
  refine lintegral_congr fun v => ?_
  by_cases hv : v ∈ D
  · rw [indicator_of_mem hv]
    congr 1
    ext p
    simp [B, hv]
  · rw [indicator_of_notMem hv]
    convert measure_empty (μ := (volume : Measure (ℝ × ℝ)))
    ext p
    simp [B, hv]

/-- `Pr[|p₁ - p₂| ≤ s] + ∫_{|v| ≤ s} vol{p ∈ K | p + v ∉ K} dv = π s²` for `|K| = 1`. -/
theorem pairLaw_add_lintegral_shift (hKm : MeasurableSet K) (hK1 : volume K = 1) (s : ℝ) :
    pairLaw K {p | sqDist 1 p.1 p.2 ≤ s ^ 2} +
        ∫⁻ v in {v | sqDist 1 0 v ≤ s ^ 2}, volume {p | p ∈ K ∧ p + v ∉ K} =
      ENNReal.ofReal (π * s ^ 2) := by
  have hB : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1 ∈ K ∧ q.1 + q.2 ∈ K} :=
    (hKm.preimage measurable_fst).inter (hKm.preimage (measurable_fst.add measurable_snd))
  have hmeas : Measurable fun v : ℝ × ℝ => volume {p | p ∈ K ∧ p + v ∈ K} :=
    measurable_measure_prodMk_right hB
  rw [pairLaw_sqDist_le_eq_lintegral hKm, ← lintegral_add_left hmeas, ← volume_sqDist_le 0 s,
    ← setLIntegral_one]
  refine lintegral_congr fun v => ?_
  exact (measure_inter_add_sdiff K (hKm.preimage (measurable_add_const v))).trans hK1

/-! ### The covariogram along a direction -/

/-- 1D: `|{t ∈ [a,b] | t + r ∉ [a,b]}| = min(b - a, r)` for `r ≥ 0`. -/
lemma volume_Icc_shift_out {a b r : ℝ} (hr : 0 ≤ r) :
    volume {t | t ∈ Icc a b ∧ t + r ∉ Icc a b} = ENNReal.ofReal (min (b - a) r) := by
  have h : {t | t ∈ Icc a b ∧ t + r ∉ Icc a b} = Icc a b ∩ Ioi (b - r) := by
    ext t
    simp only [mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_Ioi, not_and_or, not_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3 | h3⟩ <;> exact ⟨⟨h1, h2⟩, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2⟩, Or.inr (by linarith)⟩
  rw [h]
  rcases le_or_gt a (b - r) with hab | hab
  · rw [show Icc a b ∩ Ioi (b - r) = Ioc (b - r) b from
      Set.ext fun t => ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h3, h2⟩ => ⟨⟨by linarith, h2⟩, h3⟩⟩,
      Real.volume_Ioc, min_eq_right (by linarith), sub_sub_cancel]
  · rw [show Icc a b ∩ Ioi (b - r) = Icc a b from
      inter_eq_left.mpr fun t ht => lt_of_lt_of_le hab ht.1,
      Real.volume_Icc, min_eq_left (by linarith)]

/-- `vol{p ∈ K | p + r e_θ ∉ K} = ∫ min(c_θ(u), r) du` for `r ≥ 0`. -/
theorem volume_shift_eDir (hK : Convex ℝ K) (hKc : IsCompact K) (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume {p | p ∈ K ∧ p + r • eDir θ ∉ K} =
      ∫⁻ u, ENNReal.ofReal (min (chord K θ u) r) := by
  have hKm := hKc.isClosed.measurableSet
  have hSm : MeasurableSet {p | p ∈ K ∧ p + r • eDir θ ∉ K} :=
    hKm.inter (hKm.preimage (measurable_add_const _)).compl
  rw [← (measurePreserving_rot θ).measure_preimage hSm.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm (hSm.preimage (continuous_rot θ).measurable)]
  refine lintegral_congr fun u => ?_
  have hsl : (fun t => (t, u)) ⁻¹' (rot θ ⁻¹' {p | p ∈ K ∧ p + r • eDir θ ∉ K}) =
      {t | t ∈ chordSet K θ u ∧ t + r ∉ chordSet K θ u} := by
    ext t
    show (rot θ (t, u) ∈ K ∧ rot θ (t, u) + r • eDir θ ∉ K) ↔ _
    rw [rot_add_eDir]
    rfl
  rw [hsl]
  rcases chordSet_cases hK hKc θ u with ⟨h, hc⟩ | ⟨a, b, -, h, hc⟩
  · simp [h, hc, min_eq_left hr]
  · rw [h, hc]
    exact volume_Icc_shift_out hr

/-! ### Short chords: `|{0 < c_θ < r}| ≤ C r` -/

/-- Concavity of `c_θ` along a segment towards a maximum point `x₀`:
`w c_θ(x₀) ≤ c_θ(p + w (x₀ - p))` for `0 ≤ w ≤ 1`. -/
lemma chord_ge_of_segment (hK : Convex ℝ K) (hKc : IsCompact K) {θ p x₀ w : ℝ}
    (hp : 0 < chord K θ p) (hx₀ : 0 < chord K θ x₀) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    w * chord K θ x₀ ≤ chord K θ (p + w * (x₀ - p)) := by
  have hmem : ∀ {x}, 0 < chord K θ x → x ∈ chordSupp K θ := fun {x} hx => by
    by_contra h
    rw [chord_eq_zero_of_not_mem h] at hx
    exact lt_irrefl _ hx
  have h := (concaveOn_chord hK hKc θ).2 (hmem hp) (hmem hx₀) (sub_nonneg.mpr hw1) hw0
    (by ring)
  simp only [smul_eq_mul] at h
  rw [show (1 - w) * p + w * x₀ = p + w * (x₀ - p) by ring] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hw1) hp.le]

/-- A set of reals in which `y - x ≤ d` whenever `x ≤ y` has measure `≤ d`. -/
lemma volume_le_of_sub_le {S : Set ℝ} {d : ℝ} (h : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → y - x ≤ d) :
    volume S ≤ ENNReal.ofReal d :=
  (Real.volume_le_diam S).trans <| Metric.ediam_le fun x hx y hy => by
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total x y with hxy | hxy
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact h x hx y hy hxy
    · rw [abs_of_nonneg (by linarith)]
      exact h y hy x hx hxy

/-- The set of short chords is small, uniformly in `θ`: `|{0 < c_θ < r}| ≤ C r`. -/
theorem exists_volume_chord_pos_lt (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) :
    ∃ C, 0 ≤ C ∧ ∀ θ r, 0 ≤ r →
      volume {u | 0 < chord K θ u ∧ chord K θ u < r} ≤ ENNReal.ofReal (C * r) := by
  obtain ⟨R, hR0, hR⟩ := chord_pos_subset hKc
  refine ⟨8 * R ^ 2, by positivity, fun θ r hr => ?_⟩
  obtain ⟨x₀, hx₀⟩ := exists_chord_max hK hKc θ
  set c := chord K θ
  set μ := c x₀
  -- `∫ c_θ = 1` and `c_θ ≤ μ 1_{[-R,R]}` give `1 ≤ 2 R μ`
  have hμR : 1 ≤ μ * (2 * R) := by
    have hle : ∫⁻ u, ENNReal.ofReal (c u) ≤
        ∫⁻ u, (Icc (-R) R).indicator (fun _ => ENNReal.ofReal μ) u := lintegral_mono fun u => by
      by_cases hu : 0 < c u
      · rw [indicator_of_mem (hR θ hu)]
        exact ENNReal.ofReal_le_ofReal (hx₀ u)
      · rw [ENNReal.ofReal_of_nonpos (not_lt.mp hu)]
        exact zero_le
    rw [lintegral_chord hKc hK1, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul ((chord_nonneg K θ 0).trans (hx₀ 0)), ENNReal.one_le_ofReal] at hle
    linarith
  have hμ : 0 < μ := by
    by_contra h
    nlinarith [not_lt.mp h]
  have hbd : ∀ u, 0 < c u → |u| ≤ R := fun u hu => abs_le.mpr (hR θ hu)
  set A := {u | 0 < c u ∧ c u < r}
  set d := 2 * R * r / μ
  -- the short chords left of `x₀`
  have hleft : ∀ x ∈ A ∩ Iic x₀, ∀ y ∈ A ∩ Iic x₀, x ≤ y → y - x ≤ d := by
    rintro x ⟨⟨hx0, -⟩, hxx⟩ y ⟨⟨-, hyr⟩, hyx⟩ hxy
    have hxx : x ≤ x₀ := hxx
    have hyx : y ≤ x₀ := hyx
    rcases eq_or_lt_of_le hxx with heq | hlt
    · have : y - x = 0 := by linarith
      rw [this]
      positivity
    set w := (y - x) / (x₀ - x) with hw
    have hwx : w * (x₀ - x) = y - x := div_mul_cancel₀ _ (by linarith)
    have hc := chord_ge_of_segment hK hKc (w := w) hx0 hμ
      (by rw [hw]; exact div_nonneg (by linarith) (by linarith))
      (by rw [hw]; exact div_le_one_of_le₀ (by linarith) (by linarith))
    rw [hwx, add_sub_cancel] at hc
    have h1 := abs_le.mp (hbd x hx0)
    have h2 := abs_le.mp (hbd x₀ hμ)
    rw [le_div_iff₀ hμ]
    calc (y - x) * μ = w * μ * (x₀ - x) := by rw [← hwx]; ring
      _ ≤ r * (x₀ - x) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ r * (2 * R) := mul_le_mul_of_nonneg_left (by linarith) hr
      _ = 2 * R * r := by ring
  -- the short chords right of `x₀`
  have hright : ∀ x ∈ A ∩ Ici x₀, ∀ y ∈ A ∩ Ici x₀, x ≤ y → y - x ≤ d := by
    rintro x ⟨⟨-, hxr⟩, hxx⟩ y ⟨⟨hy0, -⟩, hyx⟩ hxy
    have hxx : x₀ ≤ x := hxx
    have hyx : x₀ ≤ y := hyx
    rcases eq_or_lt_of_le hyx with heq | hlt
    · have : y - x = 0 := by linarith
      rw [this]
      positivity
    set w := (y - x) / (y - x₀) with hw
    have hwx : w * (y - x₀) = y - x := div_mul_cancel₀ _ (by linarith)
    have hc := chord_ge_of_segment hK hKc (w := w) hy0 hμ
      (by rw [hw]; exact div_nonneg (by linarith) (by linarith))
      (by rw [hw]; exact div_le_one_of_le₀ (by linarith) (by linarith))
    rw [show y + w * (x₀ - y) = x by linarith] at hc
    have h1 := abs_le.mp (hbd y hy0)
    have h2 := abs_le.mp (hbd x₀ hμ)
    rw [le_div_iff₀ hμ]
    calc (y - x) * μ = w * μ * (y - x₀) := by rw [← hwx]; ring
      _ ≤ r * (y - x₀) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ r * (2 * R) := mul_le_mul_of_nonneg_left (by linarith) hr
      _ = 2 * R * r := by ring
  have hsplit : A ⊆ (A ∩ Iic x₀) ∪ (A ∩ Ici x₀) := fun u hu =>
    (le_total u x₀).imp (fun h => ⟨hu, h⟩) (fun h => ⟨hu, h⟩)
  have hd2 : d + d ≤ 8 * R ^ 2 * r := by
    rw [show d + d = 4 * R * r / μ by ring, div_le_iff₀ hμ]
    nlinarith [mul_nonneg hR0 hr]
  calc volume A ≤ volume (A ∩ Iic x₀) + volume (A ∩ Ici x₀) :=
        (measure_mono hsplit).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal d + ENNReal.ofReal d :=
        add_le_add (volume_le_of_sub_le hleft) (volume_le_of_sub_le hright)
    _ ≤ ENNReal.ofReal (8 * R ^ 2 * r) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal hd2

/-! ### `r |I_θ| - C r² ≤ ∫ min(c_θ, r) ≤ r |I_θ|` -/

theorem lintegral_min_chord_le (hKc : IsCompact K) (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ u, ENNReal.ofReal (min (chord K θ u) r) ≤ ENNReal.ofReal (r * Ilen K θ) := by
  have hm := measurableSet_chord_pos hKc.isClosed.measurableSet θ
  calc ∫⁻ u, ENNReal.ofReal (min (chord K θ u) r)
      ≤ ∫⁻ u, {u | 0 < chord K θ u}.indicator (fun _ => ENNReal.ofReal r) u :=
        lintegral_mono fun u => by
          by_cases hu : 0 < chord K θ u
          · rw [indicator_of_mem (show u ∈ {u | 0 < chord K θ u} from hu)]
            exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
          · rw [indicator_of_notMem (show u ∉ {u | 0 < chord K θ u} from hu), le_antisymm (not_lt.mp hu) (chord_nonneg K θ u),
              min_eq_left hr, ENNReal.ofReal_zero]
    _ = ENNReal.ofReal (r * Ilen K θ) := by
        rw [lintegral_indicator_const hm, volume_chord_pos hKc, ENNReal.ofReal_mul hr]

theorem le_lintegral_min_chord (hKc : IsCompact K) (θ : ℝ) {r C : ℝ} (hr : 0 ≤ r)
    (hC : volume {u | 0 < chord K θ u ∧ chord K θ u < r} ≤ ENNReal.ofReal (C * r)) :
    ENNReal.ofReal (r * Ilen K θ) ≤
      (∫⁻ u, ENNReal.ofReal (min (chord K θ u) r)) + ENNReal.ofReal (C * r ^ 2) := by
  have hKm := hKc.isClosed.measurableSet
  set A := {u | 0 < chord K θ u ∧ chord K θ u < r}
  have hAm : MeasurableSet A := (measurableSet_chord_pos hKm θ).inter
    (measurableSet_lt (measurable_chord_right hKm θ) measurable_const)
  rw [ENNReal.ofReal_mul hr, ← volume_chord_pos hKc,
    ← lintegral_indicator_const (measurableSet_chord_pos hKm θ)]
  calc ∫⁻ u, {u | 0 < chord K θ u}.indicator (fun _ => ENNReal.ofReal r) u
      ≤ ∫⁻ u, (ENNReal.ofReal (min (chord K θ u) r) +
          A.indicator (fun _ => ENNReal.ofReal r) u) := lintegral_mono fun u => by
        by_cases h1 : 0 < chord K θ u
        · rw [indicator_of_mem (show u ∈ {u | 0 < chord K θ u} from h1)]
          by_cases h2 : chord K θ u < r
          · rw [indicator_of_mem (show u ∈ A from ⟨h1, h2⟩)]
            exact le_add_self
          · rw [min_eq_right (not_lt.mp h2)]
            exact le_self_add
        · rw [indicator_of_notMem (show u ∉ {u | 0 < chord K θ u} from h1)]
          exact zero_le
    _ = (∫⁻ u, ENNReal.ofReal (min (chord K θ u) r)) +
          ∫⁻ u, A.indicator (fun _ => ENNReal.ofReal r) u :=
        lintegral_add_right _ (measurable_const.indicator hAm)
    _ ≤ _ := by
        gcongr
        rw [lintegral_indicator_const hAm, mul_comm]
        calc volume A * ENNReal.ofReal r ≤ ENNReal.ofReal (C * r) * ENNReal.ofReal r := by
              gcongr
          _ ≤ ENNReal.ofReal (C * r ^ 2) := by
              rw [← ENNReal.ofReal_mul' hr]
              exact le_of_eq (by ring_nf)

/-! ### Integration over the disk in polar coordinates -/

/-- In polar coordinates, `∫_{|v| ≤ s} vol{p ∈ K | p + v ∉ K} dv =
∫_{(r,θ), 0 < r ≤ s, |θ| < π} r ∫ min(c_θ(u), r) du`. -/
theorem lintegral_shift_disk_polar (hK : Convex ℝ K) (hKc : IsCompact K) {s : ℝ} (hs : 0 < s) :
    ∫⁻ v in {v | sqDist 1 0 v ≤ s ^ 2}, volume {p | p ∈ K ∧ p + v ∉ K} =
      ∫⁻ q in polarCoord.target, (Iic s).indicator
        (fun r => ENNReal.ofReal r * ∫⁻ u, ENNReal.ofReal (min (chord K q.2 u) r)) q.1 := by
  have hDm : MeasurableSet {v : ℝ × ℝ | sqDist 1 0 v ≤ s ^ 2} :=
    measurableSet_le (by unfold sqDist; fun_prop) measurable_const
  rw [← lintegral_indicator hDm, ← lintegral_comp_polarCoord_symm]
  refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq => ?_
  have hq1 : 0 < q.1 := hq.1
  have hsym : polarCoord.symm q = q.1 • eDir q.2 := by
    simp [eDir, polarCoord_symm_apply]
  have hmem : polarCoord.symm q ∈ {v : ℝ × ℝ | sqDist 1 0 v ≤ s ^ 2} ↔ q.1 ∈ Iic s := by
    rw [hsym, mem_ofPred_eq, mem_Iic]
    have h : sqDist 1 0 (q.1 • eDir q.2) = q.1 ^ 2 := by
      simp only [sqDist, eDir, Prod.smul_mk, smul_eq_mul, Prod.fst_zero, Prod.snd_zero]
      linear_combination q.1 ^ 2 * sin_sq_add_cos_sq q.2
    rw [h, sq_le_sq₀ hq1.le hs.le]
  by_cases hqs : q.1 ∈ Iic s
  · rw [indicator_of_mem (hmem.mpr hqs), indicator_of_mem hqs, smul_eq_mul, hsym,
      volume_shift_eDir hK hKc _ hq1.le]
  · rw [indicator_of_notMem (fun h => hqs (hmem.mp h)), indicator_of_notMem hqs, smul_zero]

/-- `∫_{r ∈ (0, s]} a r^k dr = a s^{k+1}/(k+1)` as a lower integral. -/
lemma lintegral_Ioi_indicator_pow (a : ℝ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) :
    ∫⁻ r in Ioi 0, (Iic s).indicator (fun r => ENNReal.ofReal (a * r ^ k)) r =
      ENNReal.ofReal (a * (s ^ (k + 1) / (k + 1))) := by
  rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hs, intervalIntegral.integral_const_mul, integral_pow]
    simp
  · exact ((continuous_const.mul (continuous_pow k)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun r hr =>
      mul_nonneg ha (pow_nonneg hr.1.le k))

/-- Splitting a lower integral over `polarCoord.target` into a product. -/
lemma lintegral_polarCoord_target_mul {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ q in polarCoord.target, f q.1 * g q.2 =
      (∫⁻ r in Ioi 0, f r) * ∫⁻ θ in Ioo (-π) π, g θ := by
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact lintegral_prod_mul hf.aemeasurable hg.aemeasurable

/-- The two-sided estimate `(s³/3) ∫|I_θ| - (π C/2) s⁴ ≤ ∫_{|v| ≤ s} vol{p ∈ K | p + v ∉ K} dv
≤ (s³/3) ∫|I_θ|`. -/
theorem lintegral_shift_disk_bounds (hK : Convex ℝ K) (hKc : IsCompact K) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ θ r, 0 ≤ r →
      volume {u | 0 < chord K θ u ∧ chord K θ u < r} ≤ ENNReal.ofReal (C * r))
    {s : ℝ} (hs : 0 < s) :
    (∫⁻ v in {v | sqDist 1 0 v ≤ s ^ 2}, volume {p | p ∈ K ∧ p + v ∉ K}) ≤
        ENNReal.ofReal ((∫ θ in (0 : ℝ)..2 * π, Ilen K θ) / 3 * s ^ 3) ∧
      ENNReal.ofReal ((∫ θ in (0 : ℝ)..2 * π, Ilen K θ) / 3 * s ^ 3) ≤
        (∫⁻ v in {v | sqDist 1 0 v ≤ s ^ 2}, volume {p | p ∈ K ∧ p + v ∉ K}) +
          ENNReal.ofReal (π * C / 2 * s ^ 4) := by
  have hKm := hKc.isClosed.measurableSet
  have htm := polarCoord.open_target.measurableSet
  set T := ∫ θ in (0 : ℝ)..2 * π, Ilen K θ
  set U : ℝ × ℝ → ℝ≥0∞ := fun q =>
    (Iic s).indicator (fun r => ENNReal.ofReal (1 * r ^ 2)) q.1 * ENNReal.ofReal (Ilen K q.2)
  set E : ℝ × ℝ → ℝ≥0∞ := fun q =>
    (Iic s).indicator (fun r => ENNReal.ofReal (C * r ^ 3)) q.1 * 1
  have hpow : ∀ (a : ℝ) (k : ℕ), Measurable
      ((Iic s).indicator (fun r : ℝ => ENNReal.ofReal (a * r ^ k))) := fun a k =>
    (by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal (a * r ^ k)).indicator
      measurableSet_Iic
  have hUint : ∫⁻ q in polarCoord.target, U q = ENNReal.ofReal (T / 3 * s ^ 3) := by
    rw [lintegral_polarCoord_target_mul (hpow 1 2) (measurable_Ilen hKm).ennreal_ofReal,
      lintegral_Ioi_indicator_pow 1 2 hs.le zero_le_one, lintegral_Ilen hKc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    norm_num
    ring
  have hEint : ∫⁻ q in polarCoord.target, E q = ENNReal.ofReal (π * C / 2 * s ^ 4) := by
    rw [lintegral_polarCoord_target_mul (hpow C 3) measurable_const,
      lintegral_Ioi_indicator_pow C 3 hs.le hC0, setLIntegral_const, one_mul, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    norm_num
    ring
  rw [lintegral_shift_disk_polar hK hKc hs, ← hUint]
  constructor
  · refine setLIntegral_mono (((hpow 1 2).comp measurable_fst).mul
      ((measurable_Ilen hKm).ennreal_ofReal.comp measurable_snd)) fun q hq => ?_
    have hq1 : 0 < q.1 := hq.1
    by_cases hqs : q.1 ∈ Iic s
    · simp only [U, indicator_of_mem hqs, one_mul]
      calc ENNReal.ofReal q.1 * ∫⁻ u, ENNReal.ofReal (min (chord K q.2 u) q.1)
          ≤ ENNReal.ofReal q.1 * ENNReal.ofReal (q.1 * Ilen K q.2) := by
            gcongr
            exact lintegral_min_chord_le hKc q.2 hq1.le
        _ = ENNReal.ofReal (q.1 ^ 2) * ENNReal.ofReal (Ilen K q.2) := by
            rw [← ENNReal.ofReal_mul hq1.le, ← ENNReal.ofReal_mul (by positivity)]
            ring_nf
    · simp [U, indicator_of_notMem hqs]
  · have hEm : Measurable E := ((hpow C 3).comp measurable_fst).mul measurable_const
    rw [← hEint, ← lintegral_add_right _ hEm]
    refine setLIntegral_mono' htm fun q hq => ?_
    have hq1 : 0 < q.1 := hq.1
    by_cases hqs : q.1 ∈ Iic s
    · simp only [U, E, indicator_of_mem hqs, one_mul, mul_one]
      calc ENNReal.ofReal (q.1 ^ 2) * ENNReal.ofReal (Ilen K q.2)
          = ENNReal.ofReal q.1 * ENNReal.ofReal (q.1 * Ilen K q.2) := by
            rw [← ENNReal.ofReal_mul hq1.le, ← ENNReal.ofReal_mul (by positivity)]
            ring_nf
        _ ≤ ENNReal.ofReal q.1 * ((∫⁻ u, ENNReal.ofReal (min (chord K q.2 u) q.1)) +
              ENNReal.ofReal (C * q.1 ^ 2)) := by
            gcongr
            exact le_lintegral_min_chord hKc q.2 hq1.le (hC q.2 q.1 hq1.le)
        _ = ENNReal.ofReal q.1 * (∫⁻ u, ENNReal.ofReal (min (chord K q.2 u) q.1)) +
              ENNReal.ofReal (C * q.1 ^ 3) := by
            rw [mul_add, ← ENNReal.ofReal_mul hq1.le]
            ring_nf
    · simp [U, E, indicator_of_notMem hqs]

/-! ### The refined distance law -/

/-- Cancellation remark, refined distance law: for a convex body `K` of unit area,
`Pr[|p₁ - p₂| ≤ s] = π s² - (1/3)(∫_0^{2π} |I_θ| dθ) s³ + R(s)` with `|R(s)| ≤ C min(s⁴, s³)`. -/
theorem pairLaw_sqDist_le_perim (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) :
    ∃ C, ∀ s : ℝ, 0 < s →
      |(pairLaw K {p | sqDist 1 p.1 p.2 ≤ s ^ 2}).toReal -
        (π * s ^ 2 - (∫ θ in (0 : ℝ)..2 * π, Ilen K θ) / 3 * s ^ 3)| ≤
        C * min (s ^ 4) (s ^ 3) := by
  have hKm := hKc.isClosed.measurableSet
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_volume_chord_pos_lt hK hKc hK1
  obtain ⟨L, hL⟩ := Ilen_le hKc
  set T := ∫ θ in (0 : ℝ)..2 * π, Ilen K θ
  have hT : 0 ≤ T := intervalIntegral.integral_nonneg (by positivity) fun θ _ => (hL θ).1
  refine ⟨max (π * C₀ / 2) (T / 3), fun s hs => ?_⟩
  have hsum := pairLaw_add_lintegral_shift hKm hK1 s
  obtain ⟨hJu, hJl⟩ := lintegral_shift_disk_bounds hK hKc hC₀0 hC₀ hs
  set P := pairLaw K {p | sqDist 1 p.1 p.2 ≤ s ^ 2}
  set J := ∫⁻ v in {v | sqDist 1 0 v ≤ s ^ 2}, volume {p | p ∈ K ∧ p + v ∉ K}
  have hfin : P + J ≠ ∞ := hsum ▸ ENNReal.ofReal_ne_top
  have hP := ENNReal.add_ne_top.mp hfin
  have hsumR : P.toReal + J.toReal = π * s ^ 2 := by
    rw [← ENNReal.toReal_add hP.1 hP.2, hsum, ENNReal.toReal_ofReal (by positivity)]
  have hJu' : J.toReal ≤ T / 3 * s ^ 3 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hJu
  have hJl' : T / 3 * s ^ 3 ≤ J.toReal + π * C₀ / 2 * s ^ 4 := by
    rw [← ENNReal.ofReal_toReal hP.2, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
      (by positivity)] at hJl
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hJl
  have hJ0 : 0 ≤ J.toReal := ENNReal.toReal_nonneg
  rw [show P.toReal - (π * s ^ 2 - T / 3 * s ^ 3) = T / 3 * s ^ 3 - J.toReal by linarith,
    abs_of_nonneg (by linarith)]
  rcases le_total (s ^ 4) (s ^ 3) with h | h
  · rw [min_eq_left h]
    calc T / 3 * s ^ 3 - J.toReal ≤ π * C₀ / 2 * s ^ 4 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [min_eq_right h]
    calc T / 3 * s ^ 3 - J.toReal ≤ T / 3 * s ^ 3 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end KHoles
