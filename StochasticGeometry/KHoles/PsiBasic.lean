/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ChordBasic

/-!
# The functions `Φ_θ` and `Ψ_K`: basic properties

Section "The chord-function formula" of the follow-up paper on holes in random point sets (in
preparation). Throughout `K` is a convex body (convex, compact, and of area one where needed),
`c = c_θ = chord K θ`, `Φ_θ = PhiK K θ`, `Ψ_K = PsiK K`.

* The lemma on `Φ_θ`: for `0 < t ≤ max c_θ` and `{c_θ ≥ t} = [a,b]`,
  `Φ_θ(h,t) = ∫_0^h (c(a+u) - c(a-u) + c(b-u) - c(b+u)) du` (`PhiK_eq_ends`, from
  `lemmaF_identity`), and `Φ_θ(h,t) ≥ 0` for `h ≥ 0`, `t > 0` (`PhiK_nonneg`).
* `Φ_θ(h,t) ≤ 2` (`PhiK_le_two`: `∫_{c ≥ t} δ²_h c ≤ ∫ 2c = 2`), `Φ_θ(h,t) = 0` for
  `t > max c_θ` (`PhiK_eq_zero`), `Φ_{θ-π} = Φ_θ` (`PhiK_sub_pi`).
* Measurability: `(θ,h,t) ↦ Φ_θ(h,t)` (`measurable_PhiK`), `z ↦ Ψ_K(z)` (`measurable_PsiK`).
* Integrability (`z > 0`): `h ↦ Φ_θ(h,2z/h)/h³` on `(0,∞)`, dominated by `cubeBound (z/M)`
  (`1[h > z/M] 2h⁻³`, `M` a bound of all chords) uniformly in `θ` (`abs_PhiK_div_le`,
  `integrableOn_PhiK_div`); the inner integral is bounded uniformly in `θ`
  (`norm_PsiK_inner_le`) and integrable on `(0,π)` (`integrableOn_PsiK_inner`).
* `Ψ_K(z) ≥ 0` (`PsiK_nonneg`, the last claim of the lemma on `Φ_θ`) and the Tonelli form
  `ofReal Ψ_K(z) = ∫⁻_{(0,π)} ∫⁻_{(0,∞)} ofReal (Φ_θ(h,2z/h)/h³)` (`ofReal_PsiK`).
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace KHoles

variable {K : Set (ℝ × ℝ)}

/-! ### The lemma on `Φ_θ` -/

/-- Composition of the jointly measurable chord function with measurable maps. -/
lemma measurable_chord_comp {α : Type*} [MeasurableSpace α] (hKc : IsCompact K) {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => chord K (f x) (g x) := by
  have h := (measurable_chord (K := K) hKc.isClosed.measurableSet).comp (hf.prodMk hg)
  exact h

/-- For `t ≤ max c_θ` the interval `{c_θ ≥ t} = [a,b]` is nonempty. -/
lemma superlevel_le (hK : Convex ℝ K) (hKc : IsCompact K) {θ t a b : ℝ}
    (htM : t ≤ chordMax K θ) (hab : {s | t ≤ chord K θ s} = Icc a b) : a ≤ b := by
  obtain ⟨x₀, hx₀⟩ := chordMax_eq hK hKc θ
  have : x₀ ∈ Icc a b := by
    rw [← hab]
    exact htM.trans hx₀.le
  exact this.1.trans this.2

/-- The lemma on `Φ_θ`, the identity: `Φ_θ(h,t) = ∫_0^h (c(a+u) - c(a-u) + c(b-u) - c(b+u)) du`. -/
theorem PhiK_eq_ends (hK : Convex ℝ K) (hKc : IsCompact K) {θ h t a b : ℝ} (ht : 0 < t)
    (htM : t ≤ chordMax K θ) (hab : {s | t ≤ chord K θ s} = Icc a b) :
    PhiK K θ h t = ∫ u in (0 : ℝ)..h,
      (chord K θ (a + u) - chord K θ (a - u) + chord K θ (b - u) - chord K θ (b + u)) := by
  have hle := superlevel_le hK hKc htM hab
  rw [PhiK, hab, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  exact lemmaF_identity (concaveOn_chord hK hKc θ) (fun x hx => chord_eq_zero_of_not_mem hx)
    (chord_nonneg K θ) (exists_chord_max hK hKc θ) ht hle hab h

/-- `Φ_θ(h,t) = 0` for `t > max c_θ` (the domain of integration is empty). -/
theorem PhiK_eq_zero (hKc : IsCompact K) {θ h t : ℝ} (ht : chordMax K θ < t) :
    PhiK K θ h t = 0 := by
  have : {s | t ≤ chord K θ s} = ∅ := eq_empty_iff_forall_notMem.mpr fun s hs =>
    absurd (le_trans hs (chord_le_chordMax hKc θ s)) (not_le.mpr ht)
  rw [PhiK, this, Measure.restrict_empty, integral_zero_measure]

/-- The lemma on `Φ_θ`, nonnegativity: `Φ_θ(h,t) ≥ 0` for `h ≥ 0` and `t > 0`. -/
theorem PhiK_nonneg (hK : Convex ℝ K) (hKc : IsCompact K) (θ : ℝ) {h t : ℝ} (hh : 0 ≤ h)
    (ht : 0 < t) : 0 ≤ PhiK K θ h t := by
  rcases le_or_gt t (chordMax K θ) with htM | htM
  · obtain ⟨a, b, hle, hab⟩ := superlevel_eq_Icc hK hKc θ ht htM
    rw [PhiK_eq_ends hK hKc ht htM hab]
    exact lemmaF_nonneg (concaveOn_chord hK hKc θ) (fun x hx => chord_eq_zero_of_not_mem hx)
      (chord_nonneg K θ) (exists_chord_max hK hKc θ) ht hle hab hh
  · rw [PhiK_eq_zero hKc htM]

/-! ### The bound `Φ_θ ≤ 2` and symmetry -/

/-- `∫ c_θ = 1`. -/
theorem integral_chord (hKc : IsCompact K) (hK1 : volume K = 1) (θ : ℝ) :
    ∫ s, chord K θ s = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (chord_nonneg K θ))
    (integrable_chord hKc θ).aestronglyMeasurable, lintegral_chord hKc hK1, ENNReal.toReal_one]

lemma integrable_d2 (hKc : IsCompact K) (θ h : ℝ) : Integrable (d2 (chord K θ) h) :=
  have hc := integrable_chord hKc θ
  ((hc.const_mul 2).sub (hc.comp_add_right h)).sub (hc.comp_sub_right h)

/-- `Φ_θ(h,t) ≤ ∫_{c ≥ t} 2c ≤ 2 ∫ c = 2`. -/
theorem PhiK_le_two (hKc : IsCompact K) (hK1 : volume K = 1) (θ h t : ℝ) :
    PhiK K θ h t ≤ 2 := by
  have hc := integrable_chord hKc θ
  rw [PhiK]
  calc ∫ s in {s | t ≤ chord K θ s}, d2 (chord K θ) h s
      ≤ ∫ s in {s | t ≤ chord K θ s}, 2 * chord K θ s :=
        integral_mono (integrable_d2 hKc θ h).integrableOn (hc.const_mul 2).integrableOn
          fun s => by
            simp only [d2]
            linarith [chord_nonneg K θ (s + h), chord_nonneg K θ (s - h)]
    _ ≤ ∫ s, 2 * chord K θ s :=
        setIntegral_le_integral (hc.const_mul 2)
          (ae_of_all _ fun s => mul_nonneg zero_le_two (chord_nonneg K θ s))
    _ = 2 := by rw [integral_const_mul, integral_chord hKc hK1, mul_one]

/-- `Φ_θ(h,t) = ∫ 1[c_θ(s) ≥ t] δ²_h c_θ(s) ds`. -/
lemma PhiK_eq_integral_ite (hKc : IsCompact K) (θ h t : ℝ) :
    PhiK K θ h t = ∫ s, if t ≤ chord K θ s then d2 (chord K θ) h s else 0 := by
  rw [PhiK, ← integral_indicator (measurableSet_le measurable_const
    (measurable_chord_right hKc.isClosed.measurableSet θ))]
  congr 1

/-- `Φ_{θ-π} = Φ_θ`, from `c_{θ-π}(s) = c_θ(-s)`. -/
theorem PhiK_sub_pi (hKc : IsCompact K) (θ h t : ℝ) : PhiK K (θ - π) h t = PhiK K θ h t := by
  rw [PhiK_eq_integral_ite hKc, PhiK_eq_integral_ite hKc,
    ← integral_neg_eq_self (fun s => if t ≤ chord K θ s then d2 (chord K θ) h s else 0)]
  congr 1
  funext s
  simp only [d2, chord_sub_pi]
  split_ifs <;> ring_nf

/-! ### Measurability -/

/-- `(θ, h, t) ↦ Φ_θ(h,t)` is measurable. -/
theorem measurable_PhiK (hKc : IsCompact K) :
    Measurable fun q : ℝ × ℝ × ℝ => PhiK K q.1 q.2.1 q.2.2 := by
  simp_rw [PhiK_eq_integral_ite hKc]
  refine (StronglyMeasurable.integral_prod_right' (f := fun p : (ℝ × ℝ × ℝ) × ℝ =>
    if p.1.2.2 ≤ chord K p.1.1 p.2 then d2 (chord K p.1.1) p.1.2.1 p.2 else 0)
      (Measurable.stronglyMeasurable ?_)).measurable
  refine Measurable.ite (measurableSet_le (by fun_prop) (measurable_chord_comp hKc
    (by fun_prop) (by fun_prop))) ?_ measurable_const
  simp only [d2]
  exact (((measurable_chord_comp hKc (by fun_prop) (by fun_prop)).const_mul 2).sub
    (measurable_chord_comp hKc (by fun_prop) (by fun_prop))).sub
    (measurable_chord_comp hKc (by fun_prop) (by fun_prop))

/-- `(z, θ, h) ↦ Φ_θ(h, 2z/h)/h³` is measurable. -/
lemma measurable_PhiK_div (hKc : IsCompact K) :
    Measurable fun q : ℝ × ℝ × ℝ => PhiK K q.2.1 q.2.2 (2 * q.1 / q.2.2) / q.2.2 ^ 3 :=
  ((measurable_PhiK hKc).comp (f := fun q : ℝ × ℝ × ℝ => (q.2.1, q.2.2, 2 * q.1 / q.2.2))
    (by fun_prop)).div (by fun_prop)

/-- `(z, θ) ↦ ∫_0^∞ Φ_θ(h, 2z/h)/h³ dh` is measurable. -/
lemma measurable_PsiK_inner (hKc : IsCompact K) :
    Measurable fun q : ℝ × ℝ => ∫ h in Ioi 0, PhiK K q.2 h (2 * q.1 / h) / h ^ 3 :=
  (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))
    (f := fun p : (ℝ × ℝ) × ℝ => PhiK K p.1.2 p.2 (2 * p.1.1 / p.2) / p.2 ^ 3)
    ((measurable_PhiK_div hKc).comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2))
      (by fun_prop)).stronglyMeasurable).measurable

/-- `z ↦ Ψ_K(z)` is measurable. -/
theorem measurable_PsiK (hKc : IsCompact K) : Measurable (PsiK K) :=
  (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo 0 π))
    (f := fun q : ℝ × ℝ => ∫ h in Ioi 0, PhiK K q.2 h (2 * q.1 / h) / h ^ 3)
    (measurable_PsiK_inner hKc).stronglyMeasurable).measurable

/-! ### Integrability -/

/-- A common bound `M > 0` for all chord lengths. -/
lemma exists_chordMax_le (hKc : IsCompact K) : ∃ M, 0 < M ∧ ∀ θ, chordMax K θ ≤ M := by
  obtain ⟨R, hR0, hR⟩ := exists_chord_bound hKc
  refine ⟨2 * R + 1, by linarith, fun θ => csSup_le (range_nonempty _) ?_⟩
  rintro _ ⟨s, rfl⟩
  linarith [(hR θ s).1]

/-- The integrable majorant `1[h > c] 2h⁻³`. -/
noncomputable def cubeBound (c h : ℝ) : ℝ := (Ioi c).indicator (fun h => 2 * h ^ (-3 : ℝ)) h

lemma integrable_cubeBound {c : ℝ} (hc : 0 < c) : Integrable (cubeBound c) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_Ioi_rpow_of_lt (by norm_num) hc).const_mul 2)

lemma cubeBound_nonneg {c : ℝ} (hc : 0 ≤ c) (h : ℝ) : 0 ≤ cubeBound c h :=
  indicator_nonneg (fun _ hh => mul_nonneg zero_le_two
    (rpow_nonneg (hc.trans (le_of_lt hh)) _)) h

/-- `Φ_θ(h, 2z/h) = 0` for `0 < h ≤ z/M` (then `2z/h ≥ 2M > max c_θ`). -/
lemma PhiK_div_eq_zero (hKc : IsCompact K) {M z θ h : ℝ} (hM : 0 < M)
    (hMθ : chordMax K θ ≤ M) (hh : 0 < h) (hle : h ≤ z / M) : PhiK K θ h (2 * z / h) = 0 := by
  refine PhiK_eq_zero hKc (lt_of_le_of_lt hMθ ?_)
  rw [lt_div_iff₀ hh]
  rw [le_div_iff₀ hM] at hle
  nlinarith

lemma PhiK_div_nonneg (hK : Convex ℝ K) (hKc : IsCompact K) (θ : ℝ) {z h : ℝ} (hz : 0 < z)
    (hh : 0 < h) : 0 ≤ PhiK K θ h (2 * z / h) / h ^ 3 :=
  div_nonneg (PhiK_nonneg hK hKc θ hh.le (by positivity)) (by positivity)

/-- The uniform domination `|Φ_θ(h, 2z/h)/h³| ≤ 1[h > z/M] 2h⁻³` for `h > 0`. -/
theorem abs_PhiK_div_le (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1)
    {M z : ℝ} (hM : 0 < M) (hMθ : ∀ θ, chordMax K θ ≤ M) (hz : 0 < z) (θ : ℝ) {h : ℝ}
    (hh : 0 < h) : |PhiK K θ h (2 * z / h) / h ^ 3| ≤ cubeBound (z / M) h := by
  rcases le_or_gt h (z / M) with hle | hlt
  · rw [PhiK_div_eq_zero hKc hM (hMθ θ) hh hle, zero_div, abs_zero]
    exact cubeBound_nonneg (by positivity) h
  · rw [cubeBound, indicator_of_mem (show h ∈ Ioi (z / M) from hlt),
      abs_of_nonneg (PhiK_div_nonneg hK hKc θ hz hh), rpow_neg hh.le, div_eq_mul_inv]
    norm_cast
    exact mul_le_mul_of_nonneg_right (PhiK_le_two hKc hK1 θ _ _) (by positivity)

/-- For `z > 0`, `h ↦ Φ_θ(h, 2z/h)/h³` is integrable on `(0, ∞)`. -/
theorem integrableOn_PhiK_div (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1)
    (θ : ℝ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun h => PhiK K θ h (2 * z / h) / h ^ 3) (Ioi 0) := by
  obtain ⟨M, hM, hMθ⟩ := exists_chordMax_le hKc
  refine Integrable.mono' (integrable_cubeBound (by positivity : 0 < z / M)).integrableOn
    ((measurable_PhiK_div hKc).comp (f := fun h : ℝ => (z, θ, h))
      (by fun_prop)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun h hh => ?_)
  rw [Real.norm_eq_abs]
  exact abs_PhiK_div_le hK hKc hK1 hM hMθ hz θ hh

/-- The bound `|∫_0^∞ Φ_θ(h, 2z/h)/h³ dh| ≤ ∫ cubeBound (z/M)`, uniform in `θ`. -/
theorem norm_PsiK_inner_le (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1)
    {M z : ℝ} (hM : 0 < M) (hMθ : ∀ θ, chordMax K θ ≤ M) (hz : 0 < z) (θ : ℝ) :
    ‖∫ h in Ioi 0, PhiK K θ h (2 * z / h) / h ^ 3‖ ≤ ∫ h, cubeBound (z / M) h :=
  (norm_integral_le_of_norm_le (integrable_cubeBound (by positivity)).integrableOn
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun h hh => by
      rw [Real.norm_eq_abs]
      exact abs_PhiK_div_le hK hKc hK1 hM hMθ hz θ hh))).trans
    (setIntegral_le_integral (integrable_cubeBound (by positivity))
      (ae_of_all _ (cubeBound_nonneg (by positivity))))

/-- For `z > 0`, `θ ↦ ∫_0^∞ Φ_θ(h, 2z/h)/h³ dh` is integrable on `(0, π)`. -/
theorem integrableOn_PsiK_inner (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1)
    {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun θ => ∫ h in Ioi 0, PhiK K θ h (2 * z / h) / h ^ 3) (Ioo 0 π) := by
  obtain ⟨M, hM, hMθ⟩ := exists_chordMax_le hKc
  exact Measure.integrableOn_of_bounded measure_Ioo_lt_top.ne
    ((measurable_PsiK_inner hKc).comp (f := fun θ : ℝ => (z, θ))
      (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ (norm_PsiK_inner_le hK hKc hK1 hM hMθ hz))

/-- `Ψ_K(z) ≥ 0` (the lemma on `Φ_θ`). -/
theorem PsiK_nonneg (hK : Convex ℝ K) (hKc : IsCompact K) {z : ℝ} (hz : 0 < z) :
    0 ≤ PsiK K z :=
  setIntegral_nonneg measurableSet_Ioo fun θ _ =>
    setIntegral_nonneg measurableSet_Ioi fun _ hh => PhiK_div_nonneg hK hKc θ hz hh

/-- Tonelli form of `Ψ_K`: `ofReal Ψ_K(z) = ∫⁻_{(0,π)} ∫⁻_{(0,∞)} ofReal (Φ_θ(h,2z/h)/h³)`. -/
theorem ofReal_PsiK (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) {z : ℝ}
    (hz : 0 < z) :
    ENNReal.ofReal (PsiK K z) = ∫⁻ θ in Ioo 0 π, ∫⁻ h in Ioi 0,
      ENNReal.ofReal (PhiK K θ h (2 * z / h) / h ^ 3) := by
  rw [PsiK, ofReal_integral_eq_lintegral_ofReal (integrableOn_PsiK_inner hK hKc hK1 hz)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun θ _ =>
      setIntegral_nonneg measurableSet_Ioi fun _ hh => PhiK_div_nonneg hK hKc θ hz hh))]
  refine lintegral_congr fun θ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_PhiK_div hK hKc hK1 θ hz)
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun _ hh => PhiK_div_nonneg hK hKc θ hz hh))]

end KHoles
