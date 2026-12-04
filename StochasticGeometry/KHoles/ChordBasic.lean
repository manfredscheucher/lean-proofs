/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ChordDefs

/-!
# Chord functions: basic properties

The chord function `c_θ` of the follow-up paper on holes in random point sets (in preparation),
used in the Crofton-type lemma and in Section "The lens term". Throughout `K` is a convex body:
convex, compact (hence measurable).

* Rotated coordinates: `eCoord θ p = ⟨p, e_θ⟩`, `nCoord θ p = ⟨p, ν_θ⟩`; `rot θ` is linear of
  determinant one, hence preserves Lebesgue measure (`measurePreserving_rot`); `eCoord_rot`,
  `nCoord_rot`, `rot_coords`.
* `chordSet K θ s = {t | rot θ (t,s) ∈ K}`, so `chord K θ s` is its length. It is convex
  (`ordConnected_chordSet`) and compact, hence empty or an interval `[a,b]` with
  `chord K θ s = b - a` (`chordSet_cases`); `measurable_chord` (joint in `(θ,s)`).
* Bounds: `chord_nonneg`, `exists_chord_bound` (`c ≤ R`, `c(s) = 0` for `|s| > R`).
* Fubini in rotated coordinates: `setLIntegral_nCoord` (`∫_K F(⟨p,ν_θ⟩) = ∫ c_θ(s) F(s) ds`),
  `lintegral_chord` (`∫ c_θ = 1`), `integrable_chord`, `ae_nCoord_ne` (lines are null).
* Symmetry: `chord_sub_pi` (`c_{θ-π}(s) = c_θ(-s)`).
* The hypotheses of `lemmaF_identity`: `concaveOn_chord` on the convex set `chordSupp K θ`,
  `chord_eq_zero_of_not_mem`, `upperSemicontinuous_chord`, `exists_chord_max`,
  `chord_le_chordMax`, `chordMax_eq`, and `superlevel_eq_Icc` (`{c_θ ≥ t} = [a,b]` for
  `0 < t ≤ max c_θ`).
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace KHoles

variable {K : Set (ℝ × ℝ)}

/-! ### Rotated coordinates -/

/-- The coordinate `⟨p, e_θ⟩`. -/
noncomputable def eCoord (θ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 * cos θ + p.2 * sin θ

/-- The coordinate `⟨p, ν_θ⟩` (the expression used in `suppN`). -/
noncomputable def nCoord (θ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 * (-sin θ) + p.2 * cos θ

lemma rot_apply (θ : ℝ) (q : ℝ × ℝ) :
    rot θ q = (q.1 * cos θ - q.2 * sin θ, q.1 * sin θ + q.2 * cos θ) := by
  simp only [rot, eDir, nDir, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  ring_nf

@[simp] lemma eCoord_rot (θ : ℝ) (q : ℝ × ℝ) : eCoord θ (rot θ q) = q.1 := by
  rw [rot_apply, eCoord]
  linear_combination q.1 * sin_sq_add_cos_sq θ

@[simp] lemma nCoord_rot (θ : ℝ) (q : ℝ × ℝ) : nCoord θ (rot θ q) = q.2 := by
  rw [rot_apply, nCoord]
  linear_combination q.2 * sin_sq_add_cos_sq θ

lemma rot_coords (θ : ℝ) (p : ℝ × ℝ) : rot θ (eCoord θ p, nCoord θ p) = p := by
  rw [rot_apply, eCoord, nCoord]
  ext
  · linear_combination p.1 * sin_sq_add_cos_sq θ
  · linear_combination p.2 * sin_sq_add_cos_sq θ

/-- `rot θ` respects affine combinations of the coordinates. -/
lemma rot_comb (θ a b t₁ s₁ t₂ s₂ : ℝ) :
    rot θ (a * t₁ + b * t₂, a * s₁ + b * s₂) = a • rot θ (t₁, s₁) + b • rot θ (t₂, s₂) := by
  simp only [rot_apply, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  ext <;> ring

/-- Moving by `r e_θ`: `rot θ (t,s) + r e_θ = rot θ (t+r, s)`. -/
lemma rot_add_eDir (θ t s r : ℝ) : rot θ (t, s) + r • eDir θ = rot θ (t + r, s) := by
  simp only [rot_apply, eDir, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  ext <;> ring

/-- `rot (θ - π) (t,s) = rot θ (-t,-s)`. -/
lemma rot_sub_pi (θ t s : ℝ) : rot (θ - π) (t, s) = rot θ (-t, -s) := by
  simp only [rot_apply, cos_sub_pi, sin_sub_pi]
  ext <;> ring

lemma continuous_rot_uncurry : Continuous fun x : ℝ × (ℝ × ℝ) => rot x.1 x.2 := by
  unfold rot eDir nDir
  fun_prop

lemma continuous_rot (θ : ℝ) : Continuous (rot θ) :=
  continuous_rot_uncurry.comp (continuous_const.prodMk continuous_id)

lemma continuous_eCoord (θ : ℝ) : Continuous (eCoord θ) := by
  unfold eCoord
  fun_prop

lemma continuous_nCoord (θ : ℝ) : Continuous (nCoord θ) := by
  unfold nCoord
  fun_prop

/-- `rot θ` as a linear map. -/
noncomputable def rotLin (θ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight (eDir θ) + (LinearMap.snd ℝ ℝ ℝ).smulRight (nDir θ)

lemma rotLin_apply (θ : ℝ) (q : ℝ × ℝ) : rotLin θ q = rot θ q := rfl

lemma det_rotLin (θ : ℝ) : LinearMap.det (rotLin θ) = 1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, rotLin_apply, rot_apply]
  linear_combination sin_sq_add_cos_sq θ

/-- The rotation `rot θ` preserves Lebesgue measure (determinant one). -/
theorem measurePreserving_rot (θ : ℝ) : MeasurePreserving (rot θ) volume volume := by
  refine ⟨(continuous_rot θ).measurable, ?_⟩
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ × ℝ))
    (f := rotLin θ) (by rw [det_rotLin]; exact one_ne_zero)
  rw [det_rotLin, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h
  exact h

/-- Lines `{⟨p, ν_θ⟩ = c}` are null. -/
theorem ae_nCoord_ne (θ c : ℝ) : ∀ᵐ p : ℝ × ℝ, nCoord θ p ≠ c := by
  have hm : MeasurableSet {p : ℝ × ℝ | nCoord θ p = c} :=
    measurableSet_eq_fun (continuous_nCoord θ).measurable measurable_const
  have hpre : rot θ ⁻¹' {p | nCoord θ p = c} = univ ×ˢ {c} := by
    ext q
    simp
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [← (measurePreserving_rot θ).measure_preimage hm.nullMeasurableSet, hpre,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-! ### The chord sets -/

/-- The chord of `K` at offset `s` in direction `e_θ`, in the coordinate `t`. -/
def chordSet (K : Set (ℝ × ℝ)) (θ s : ℝ) : Set ℝ := {t | rot θ (t, s) ∈ K}

lemma chord_def (K : Set (ℝ × ℝ)) (θ s : ℝ) : chord K θ s = (volume (chordSet K θ s)).toReal :=
  rfl

lemma chord_nonneg (K : Set (ℝ × ℝ)) (θ s : ℝ) : 0 ≤ chord K θ s := ENNReal.toReal_nonneg

lemma measurableSet_chordSet (hKm : MeasurableSet K) (θ s : ℝ) :
    MeasurableSet (chordSet K θ s) :=
  hKm.preimage ((continuous_rot θ).comp (continuous_id.prodMk continuous_const)).measurable

/-- `(θ, s) ↦ |chordSet K θ s|` is measurable. -/
theorem measurable_volume_chordSet (hKm : MeasurableSet K) :
    Measurable fun q : ℝ × ℝ => volume (chordSet K q.1 q.2) := by
  have hc : Continuous fun x : (ℝ × ℝ) × ℝ => rot x.1.1 (x.2, x.1.2) :=
    continuous_rot_uncurry.comp
      (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))
  exact measurable_measure_prodMk_left (hKm.preimage hc.measurable)

/-- The chord function is jointly measurable in `(θ, s)`. -/
theorem measurable_chord (hKm : MeasurableSet K) :
    Measurable fun q : ℝ × ℝ => chord K q.1 q.2 :=
  (measurable_volume_chordSet hKm).ennreal_toReal

lemma measurable_chord_right (hKm : MeasurableSet K) (θ : ℝ) : Measurable (chord K θ) :=
  (measurable_chord hKm).comp (f := fun s : ℝ => (θ, s)) (by fun_prop)

/-- For convex `K` every chord set is convex. -/
theorem ordConnected_chordSet (hK : Convex ℝ K) (θ s : ℝ) : (chordSet K θ s).OrdConnected := by
  refine convex_iff_ordConnected.mp fun t₁ h₁ t₂ h₂ a b ha hb hab => ?_
  show rot θ (a • t₁ + b • t₂, s) ∈ K
  have : (a • t₁ + b • t₂, s) = (a * t₁ + b * t₂, a * s + b * s) := by
    rw [← add_mul, hab, one_mul]; rfl
  rw [this, rot_comb]
  exact hK h₁ h₂ ha hb hab

lemma chordSet_eq_image (θ s : ℝ) :
    chordSet K θ s = eCoord θ '' (K ∩ {p | nCoord θ p = s}) := by
  ext t
  constructor
  · intro ht
    exact ⟨rot θ (t, s), ⟨ht, nCoord_rot θ _⟩, eCoord_rot θ _⟩
  · rintro ⟨p, ⟨hp, hs⟩, rfl⟩
    show rot θ (eCoord θ p, s) ∈ K
    rw [← hs, rot_coords]
    exact hp

/-- For compact `K` every chord set is compact. -/
theorem isCompact_chordSet (hKc : IsCompact K) (θ s : ℝ) : IsCompact (chordSet K θ s) := by
  rw [chordSet_eq_image]
  exact (hKc.inter_right (isClosed_eq (continuous_nCoord θ) continuous_const)).image
    (continuous_eCoord θ)

lemma ofReal_chord (hKc : IsCompact K) (θ s : ℝ) :
    ENNReal.ofReal (chord K θ s) = volume (chordSet K θ s) :=
  ENNReal.ofReal_toReal (isCompact_chordSet hKc θ s).measure_lt_top.ne

/-- A nonempty compact order-connected subset of `ℝ` is `[inf, sup]`. -/
lemma eq_Icc_of_isCompact_ordConnected {S : Set ℝ} (hc : IsCompact S) (ho : S.OrdConnected)
    (hne : S.Nonempty) : S = Icc (sInf S) (sSup S) :=
  Subset.antisymm (fun _ hx => ⟨csInf_le hc.bddBelow hx, le_csSup hc.bddAbove hx⟩)
    (ho.out (hc.sInf_mem hne) (hc.sSup_mem hne))

/-- For a convex body, a chord set is empty or an interval `[a,b]`, and `c = b - a`. -/
theorem chordSet_cases (hK : Convex ℝ K) (hKc : IsCompact K) (θ s : ℝ) :
    (chordSet K θ s = ∅ ∧ chord K θ s = 0) ∨
      ∃ a b, a ≤ b ∧ chordSet K θ s = Icc a b ∧ chord K θ s = b - a := by
  rcases (chordSet K θ s).eq_empty_or_nonempty with h | h
  · left
    exact ⟨h, by rw [chord_def, h, measure_empty, ENNReal.toReal_zero]⟩
  · right
    have hc := isCompact_chordSet hKc θ s
    have hab : sInf (chordSet K θ s) ≤ sSup (chordSet K θ s) :=
      csInf_le_csSup h hc.bddBelow hc.bddAbove
    have hI := eq_Icc_of_isCompact_ordConnected hc (ordConnected_chordSet hK θ s) h
    refine ⟨_, _, hab, hI, ?_⟩
    conv_lhs => rw [chord_def, hI, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-! ### Bounds -/

private lemma abs_mul_le_of_abs_le_one (x y : ℝ) (hy : |y| ≤ 1) : |x * y| ≤ |x| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg x) hy

lemma abs_eCoord_le (θ : ℝ) (p : ℝ × ℝ) : |eCoord θ p| ≤ |p.1| + |p.2| :=
  (abs_add_le _ _).trans (add_le_add (abs_mul_le_of_abs_le_one _ _ (abs_cos_le_one θ))
    (abs_mul_le_of_abs_le_one _ _ (abs_sin_le_one θ)))

lemma abs_nCoord_le (θ : ℝ) (p : ℝ × ℝ) : |nCoord θ p| ≤ |p.1| + |p.2| :=
  (abs_add_le _ _).trans (add_le_add
    (abs_mul_le_of_abs_le_one _ _ (by rw [abs_neg]; exact abs_sin_le_one θ))
    (abs_mul_le_of_abs_le_one _ _ (abs_cos_le_one θ)))

/-- A compact `K` lies in `{|⟨p,e_θ⟩| ≤ R, |⟨p,ν_θ⟩| ≤ R}` for all `θ`. -/
lemma exists_coord_bound (hKc : IsCompact K) :
    ∃ R, 0 ≤ R ∧ ∀ θ, ∀ p ∈ K, |eCoord θ p| ≤ R ∧ |nCoord θ p| ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_closedBall 0
  have hb : ∀ p ∈ K, |p.1| + |p.2| ≤ 2 * max R₀ 0 := fun p hp => by
    have h := mem_closedBall_zero_iff.mp (hR₀ hp)
    have h1 : |p.1| ≤ R₀ := (Real.norm_eq_abs p.1 ▸ norm_fst_le p).trans h
    have h2 : |p.2| ≤ R₀ := (Real.norm_eq_abs p.2 ▸ norm_snd_le p).trans h
    linarith [le_max_left R₀ 0]
  exact ⟨2 * max R₀ 0, by positivity, fun θ p hp =>
    ⟨(abs_eCoord_le θ p).trans (hb p hp), (abs_nCoord_le θ p).trans (hb p hp)⟩⟩

/-- Chords of a compact set are bounded by `R` and vanish for `|s| > R`. -/
theorem exists_chord_bound (hKc : IsCompact K) :
    ∃ R, 0 ≤ R ∧ ∀ θ s, chord K θ s ≤ 2 * R ∧ (R < |s| → chord K θ s = 0) := by
  obtain ⟨R, hR, hb⟩ := exists_coord_bound hKc
  refine ⟨R, hR, fun θ s => ⟨?_, fun hs => ?_⟩⟩
  · have hsub : chordSet K θ s ⊆ Icc (-R) R := fun t ht => by
      have := (hb θ _ ht).1
      rw [eCoord_rot] at this
      exact abs_le.mp this
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans ?_)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have : chordSet K θ s = ∅ := eq_empty_of_forall_notMem fun t ht => by
      have := (hb θ _ ht).2
      rw [nCoord_rot] at this
      linarith
    rw [chord_def, this, measure_empty, ENNReal.toReal_zero]

theorem exists_chord_le (hKc : IsCompact K) : ∃ R, ∀ θ s, chord K θ s ≤ R := by
  obtain ⟨R, -, h⟩ := exists_chord_bound hKc
  exact ⟨2 * R, fun θ s => (h θ s).1⟩

theorem exists_chord_eq_zero (hKc : IsCompact K) : ∃ R, ∀ θ s, R < |s| → chord K θ s = 0 := by
  obtain ⟨R, -, h⟩ := exists_chord_bound hKc
  exact ⟨R, fun θ s => (h θ s).2⟩

/-! ### Fubini in rotated coordinates -/

/-- `∫_K F(⟨p, ν_θ⟩) dp = ∫ |chordSet K θ s| F(s) ds`. -/
theorem setLIntegral_nCoord_eq (hKm : MeasurableSet K) (θ : ℝ) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ p in K, F (nCoord θ p) = ∫⁻ s, volume (chordSet K θ s) * F s := by
  have hm : Measurable (K.indicator fun p => F (nCoord θ p)) :=
    (hF.comp (continuous_nCoord θ).measurable).indicator hKm
  rw [← lintegral_indicator hKm, ← (measurePreserving_rot θ).lintegral_comp hm,
    Measure.volume_eq_prod,
    lintegral_prod_symm (fun z : ℝ × ℝ => K.indicator (fun p => F (nCoord θ p)) (rot θ z))
      (hm.comp (continuous_rot θ).measurable).aemeasurable]
  refine lintegral_congr fun s => ?_
  have h : ∀ t, K.indicator (fun p => F (nCoord θ p)) (rot θ (t, s)) =
      (chordSet K θ s).indicator (fun _ => F s) t := fun t => by
    by_cases ht : t ∈ chordSet K θ s
    · rw [indicator_of_mem ht, indicator_of_mem (show rot θ (t, s) ∈ K from ht), nCoord_rot]
    · rw [indicator_of_notMem ht, indicator_of_notMem (show rot θ (t, s) ∉ K from ht)]
  simp_rw [h]
  rw [lintegral_indicator_const (measurableSet_chordSet hKm θ s), mul_comm]

/-- Fubini in rotated coordinates: `∫_K F(⟨p, ν_θ⟩) dp = ∫ c_θ(s) F(s) ds`. -/
theorem setLIntegral_nCoord (hKc : IsCompact K) (θ : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p in K, F (nCoord θ p) = ∫⁻ s, ENNReal.ofReal (chord K θ s) * F s := by
  simp_rw [ofReal_chord hKc]
  exact setLIntegral_nCoord_eq hKc.isClosed.measurableSet θ hF

theorem lintegral_chord_eq_volume (hKc : IsCompact K) (θ : ℝ) :
    ∫⁻ s, ENNReal.ofReal (chord K θ s) = volume K := by
  have h := setLIntegral_nCoord hKc θ (F := fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  exact h.symm

/-- `∫ c_θ(s) ds = |K| = 1`. -/
theorem lintegral_chord (hKc : IsCompact K) (hK1 : volume K = 1) (θ : ℝ) :
    ∫⁻ s, ENNReal.ofReal (chord K θ s) = 1 := by
  rw [lintegral_chord_eq_volume hKc, hK1]

theorem integrable_chord (hKc : IsCompact K) (θ : ℝ) : Integrable (chord K θ) := by
  refine ⟨(measurable_chord_right hKc.isClosed.measurableSet θ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (chord_nonneg K θ)),
    lintegral_chord_eq_volume hKc]
  exact hKc.measure_lt_top

theorem intervalIntegrable_chord (hKc : IsCompact K) (θ a b : ℝ) :
    IntervalIntegrable (chord K θ) volume a b :=
  (integrable_chord hKc θ).intervalIntegrable

/-! ### Symmetry -/

/-- `c_{θ-π}(s) = c_θ(-s)` (any `K`). -/
theorem chord_sub_pi (K : Set (ℝ × ℝ)) (θ s : ℝ) : chord K (θ - π) s = chord K θ (-s) := by
  have h : chordSet K (θ - π) s = -chordSet K θ (-s) := by
    ext t
    simp only [chordSet, mem_ofPred_eq, Set.mem_neg, rot_sub_pi]
  rw [chord_def, chord_def, h, Measure.measure_neg]

/-! ### Concavity and level sets (hypotheses of `lemmaF_identity`) -/

/-- The support `I = {s | the line ⟨p,ν_θ⟩ = s meets K}` of the chord function. -/
def chordSupp (K : Set (ℝ × ℝ)) (θ : ℝ) : Set ℝ := {s | ∃ t, rot θ (t, s) ∈ K}

theorem convex_chordSupp (hK : Convex ℝ K) (θ : ℝ) : Convex ℝ (chordSupp K θ) := by
  rintro s₁ ⟨t₁, h₁⟩ s₂ ⟨t₂, h₂⟩ a b ha hb hab
  refine ⟨a * t₁ + b * t₂, ?_⟩
  rw [smul_eq_mul, smul_eq_mul, rot_comb]
  exact hK h₁ h₂ ha hb hab

theorem chord_eq_zero_of_not_mem {θ s : ℝ} (hs : s ∉ chordSupp K θ) : chord K θ s = 0 := by
  have : chordSet K θ s = ∅ := eq_empty_of_forall_notMem fun t ht => hs ⟨t, ht⟩
  rw [chord_def, this, measure_empty, ENNReal.toReal_zero]

/-- The chord function of a convex body is concave on its support (Brunn's principle in the
plane). -/
theorem concaveOn_chord (hK : Convex ℝ K) (hKc : IsCompact K) (θ : ℝ) :
    ConcaveOn ℝ (chordSupp K θ) (chord K θ) := by
  refine ⟨convex_chordSupp hK θ, fun x hx y hy a b ha hb hab => ?_⟩
  have hcase : ∀ s ∈ chordSupp K θ,
      ∃ l u, l ≤ u ∧ chordSet K θ s = Icc l u ∧ chord K θ s = u - l := fun s ⟨t, ht⟩ => by
    rcases chordSet_cases hK hKc θ s with h | h
    · exact absurd (h.1 ▸ (show t ∈ chordSet K θ s from ht)) (notMem_empty t)
    · exact h
  obtain ⟨lx, ux, hlux, hIx, hcx⟩ := hcase x hx
  obtain ⟨ly, uy, hluy, hIy, hcy⟩ := hcase y hy
  have hmem : ∀ tx ∈ chordSet K θ x, ∀ ty ∈ chordSet K θ y,
      a * tx + b * ty ∈ chordSet K θ (a • x + b • y) := fun tx htx ty hty => by
    show rot θ (a * tx + b * ty, a • x + b • y) ∈ K
    rw [smul_eq_mul, smul_eq_mul, rot_comb]
    exact hK htx hty ha hb hab
  have hsub : Icc (a * lx + b * ly) (a * ux + b * uy) ⊆ chordSet K θ (a • x + b • y) :=
    (ordConnected_chordSet hK θ _).out
      (hmem _ (hIx ▸ left_mem_Icc.mpr hlux) _ (hIy ▸ left_mem_Icc.mpr hluy))
      (hmem _ (hIx ▸ right_mem_Icc.mpr hlux) _ (hIy ▸ right_mem_Icc.mpr hluy))
  have hle := measure_mono (μ := volume) hsub
  rw [Real.volume_Icc, ← ofReal_chord hKc,
    ENNReal.ofReal_le_ofReal_iff (chord_nonneg K θ _)] at hle
  rw [smul_eq_mul, smul_eq_mul, hcx, hcy]
  linarith

/-- For `t > 0`: `t ≤ c_θ(s)` iff the chord at `s` contains two points at distance `t`. -/
lemma le_chord_iff (hK : Convex ℝ K) (hKc : IsCompact K) {θ t s : ℝ} (ht : 0 < t) :
    t ≤ chord K θ s ↔ ∃ x, rot θ (x, s) ∈ K ∧ rot θ (x + t, s) ∈ K := by
  constructor
  · intro h
    rcases chordSet_cases hK hKc θ s with h' | ⟨a, b, hab, hI, hc⟩
    · linarith [h'.2]
    · have ha : a ∈ chordSet K θ s := hI ▸ left_mem_Icc.mpr hab
      have hat : a + t ∈ chordSet K θ s := hI ▸ ⟨by linarith, by linarith⟩
      exact ⟨a, ha, hat⟩
  · rintro ⟨x, hx, hxt⟩
    have hsub : Icc x (x + t) ⊆ chordSet K θ s := (ordConnected_chordSet hK θ s).out hx hxt
    have hle := measure_mono (μ := volume) hsub
    rw [Real.volume_Icc, ← ofReal_chord hKc,
      ENNReal.ofReal_le_ofReal_iff (chord_nonneg K θ _)] at hle
    linarith

/-- For `t > 0` the superlevel set `{c_θ ≥ t}` is compact. -/
theorem isCompact_superlevel (hK : Convex ℝ K) (hKc : IsCompact K) (θ : ℝ) {t : ℝ}
    (ht : 0 < t) : IsCompact {s | t ≤ chord K θ s} := by
  set P : Set (ℝ × ℝ) := {q | rot θ q ∈ K ∧ rot θ (q.1 + t, q.2) ∈ K}
  have hpre : rot θ ⁻¹' K = (fun p => (eCoord θ p, nCoord θ p)) '' K := by
    ext q
    constructor
    · intro hq
      exact ⟨rot θ q, hq, by simp⟩
    · rintro ⟨p, hp, rfl⟩
      show rot θ (eCoord θ p, nCoord θ p) ∈ K
      rwa [rot_coords]
  have hP : IsCompact P := by
    refine IsCompact.of_isClosed_subset (s := rot θ ⁻¹' K) ?_ ?_ fun q hq => hq.1
    · rw [hpre]
      exact hKc.image ((continuous_eCoord θ).prodMk (continuous_nCoord θ))
    · exact (hKc.isClosed.preimage (continuous_rot θ)).inter (hKc.isClosed.preimage
        ((continuous_rot θ).comp ((continuous_fst.add continuous_const).prodMk continuous_snd)))
  have heq : {s | t ≤ chord K θ s} = Prod.snd '' P := by
    ext s
    rw [mem_ofPred_eq, le_chord_iff hK hKc ht]
    constructor
    · rintro ⟨x, hx, hxt⟩
      exact ⟨(x, s), ⟨hx, hxt⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hqt⟩, rfl⟩
      exact ⟨q.1, hq, hqt⟩
  rw [heq]
  exact hP.image continuous_snd

/-- The chord function of a convex body is upper semicontinuous. -/
theorem upperSemicontinuous_chord (hK : Convex ℝ K) (hKc : IsCompact K) (θ : ℝ) :
    UpperSemicontinuous (chord K θ) := by
  refine upperSemicontinuous_iff_isClosed_preimage.mpr fun y => ?_
  rcases le_or_gt y 0 with hy | hy
  · have : chord K θ ⁻¹' Ici y = univ :=
      eq_univ_of_forall fun s => le_trans hy (chord_nonneg K θ s)
    rw [this]
    exact isClosed_univ
  · exact (isCompact_superlevel hK hKc θ hy).isClosed

/-- The chord function attains its maximum. -/
theorem exists_chord_max (hK : Convex ℝ K) (hKc : IsCompact K) (θ : ℝ) :
    ∃ x₀, ∀ x, chord K θ x ≤ chord K θ x₀ := by
  by_cases h : ∃ s, 0 < chord K θ s
  · obtain ⟨s₀, hs₀⟩ := h
    obtain ⟨x₀, hx₀, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
      (s := {s | chord K θ s₀ ≤ chord K θ s}) ⟨s₀, show chord K θ s₀ ≤ chord K θ s₀ from le_rfl⟩
      (isCompact_superlevel hK hKc θ hs₀)
      ((upperSemicontinuous_chord hK hKc θ).upperSemicontinuousOn _)
    refine ⟨x₀, fun x => ?_⟩
    rcases le_total (chord K θ s₀) (chord K θ x) with hx | hx
    · exact hmax hx
    · exact hx.trans hx₀
  · simp only [not_exists, not_lt] at h
    exact ⟨0, fun x => (h x).trans (chord_nonneg K θ 0)⟩

theorem bddAbove_range_chord (hKc : IsCompact K) (θ : ℝ) : BddAbove (range (chord K θ)) := by
  obtain ⟨R, hR⟩ := exists_chord_le hKc
  exact ⟨R, forall_mem_range.mpr (hR θ)⟩

theorem chord_le_chordMax (hKc : IsCompact K) (θ s : ℝ) : chord K θ s ≤ chordMax K θ :=
  le_csSup (bddAbove_range_chord hKc θ) (mem_range_self s)

/-- `chordMax` is attained. -/
theorem chordMax_eq (hK : Convex ℝ K) (hKc : IsCompact K) (θ : ℝ) :
    ∃ x₀, chordMax K θ = chord K θ x₀ := by
  obtain ⟨x₀, hx₀⟩ := exists_chord_max hK hKc θ
  exact ⟨x₀, IsGreatest.csSup_eq ⟨mem_range_self x₀, forall_mem_range.mpr hx₀⟩⟩

theorem chordMax_nonneg (hKc : IsCompact K) (θ : ℝ) : 0 ≤ chordMax K θ :=
  (chord_nonneg K θ 0).trans (chord_le_chordMax hKc θ 0)

/-- For `0 < t ≤ max c_θ` the superlevel set `{c_θ ≥ t}` is an interval `[a,b]`. -/
theorem superlevel_eq_Icc (hK : Convex ℝ K) (hKc : IsCompact K) (θ : ℝ) {t : ℝ} (ht : 0 < t)
    (htM : t ≤ chordMax K θ) : ∃ a b, a ≤ b ∧ {s | t ≤ chord K θ s} = Icc a b := by
  set S := {s | t ≤ chord K θ s}
  have hc := isCompact_superlevel hK hKc θ ht
  obtain ⟨x₀, hx₀⟩ := chordMax_eq hK hKc θ
  have hne : S.Nonempty := ⟨x₀, show t ≤ chord K θ x₀ from hx₀ ▸ htM⟩
  have hI : ∀ s ∈ S, s ∈ chordSupp K θ := fun s hs => by
    by_contra h
    have : t ≤ chord K θ s := hs
    rw [chord_eq_zero_of_not_mem h] at this
    linarith
  have ho : S.OrdConnected := ⟨fun x hx y hy z hz =>
    le_trans (le_min hx hy)
      ((concaveOn_chord hK hKc θ).min_le_of_mem_Icc (hI x hx) (hI y hy) hz)⟩
  exact ⟨_, _, csInf_le_csSup hne hc.bddBelow hc.bddAbove,
    eq_Icc_of_isCompact_ordConnected hc ho hne⟩

end KHoles
