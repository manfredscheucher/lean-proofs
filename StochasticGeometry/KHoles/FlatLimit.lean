/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.FlatLimitInner

/-!
# The flat limit

The flat-limit lemma (pointwise limit `f_n → 2F`) of the follow-up paper on holes in random
point sets (in preparation), in the physical frame of a pair
(base points `(0,0)`, `(ℓ,0)`). With `E₀ = {s ∈ [0,1] : (ℓ s, 0) ∈ K₀}` and `N = n - 2`:

* `le_liminf_gP`: `2 F(E₀) ≤ liminf N · gP K₀ ℓ (n-3)` if the axis meets `frontier K₀` in a
  null set (Fatou);
* `tendsto_gP`: `N · gP K₀ ℓ (n-3) → 2 F(E₀)` if moreover `(0,0)` is an interior point of `K₀`
  (dominated convergence with the bound `a(x,h) ≥ c h` of `exists_aP_ge`).

Proof: the lens is split into the upper half `h > 0` and the lower half `h < 0` (the axis is a
null set); the lower half is the upper half of the reflected set `flipY ⁻¹' K₀`
(`aP_reflect_y`). In the upper half, the substitution `h = Y / N` turns `N ∫ (1 - a)^(n-3)` into
`∫ flatG`, whose pointwise limit `flatLim` integrates to `∫_{ℓE₀} dx / A_x = F(E₀)`
(`lintegral_Ioi_exp_neg`, `Ffun_eq_phys`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KHoles

variable {K₀ : Set (ℝ × ℝ)} {ℓ : ℝ}

/-! ### The reflection `(x, y) ↦ (x, -y)` -/

/-- The reflection in the base line, as a homeomorphism. -/
def flipY : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun q := (q.1, -q.2)
  invFun q := (q.1, -q.2)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] lemma flipY_apply (q : ℝ × ℝ) : flipY q = (q.1, -q.2) := rfl

lemma flipY_mp : MeasurePreserving flipY volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

lemma axis_flipY {A : Set (ℝ × ℝ)} (x : ℝ) : (x, (0 : ℝ)) ∈ flipY ⁻¹' A ↔ (x, (0 : ℝ)) ∈ A := by
  simp only [mem_preimage, flipY_apply, neg_zero]

lemma aP_flipY (K₀ : Set (ℝ × ℝ)) (ℓ : ℝ) (q : ℝ × ℝ) :
    aP K₀ ℓ (flipY q) = aP (flipY ⁻¹' K₀) ℓ q :=
  aP_reflect_y K₀ ℓ q.1 q.2

lemma segment_flipY (K₀ : Set (ℝ × ℝ)) (ℓ : ℝ) :
    {s : ℝ | s ∈ Icc 0 1 ∧ (ℓ * s, (0 : ℝ)) ∈ flipY ⁻¹' K₀} =
      {s : ℝ | s ∈ Icc 0 1 ∧ (ℓ * s, (0 : ℝ)) ∈ K₀} := by
  simp only [axis_flipY]

lemma axisFrontier_flipY
    (hfr : volume {x : ℝ | x ∈ Icc 0 ℓ ∧ (x, (0 : ℝ)) ∈ frontier K₀} = 0) :
    volume {x : ℝ | x ∈ Icc 0 ℓ ∧ (x, (0 : ℝ)) ∈ frontier (flipY ⁻¹' K₀)} = 0 := by
  rw [← flipY.preimage_frontier]
  simp only [axis_flipY]
  exact hfr

lemma zero_mem_interior_flipY (h0 : ((0 : ℝ), (0 : ℝ)) ∈ interior K₀) :
    ((0 : ℝ), (0 : ℝ)) ∈ interior (flipY ⁻¹' K₀) := by
  rw [← flipY.preimage_interior]
  exact (axis_flipY 0).2 h0

/-! ### Upper and lower half of the lens -/

/-- `gP` is the sum of the upper halves for `K₀` and for its reflection (the axis is null). -/
theorem gP_eq_add (K₀ : Set (ℝ × ℝ)) (ℓ : ℝ) (N : ℕ) :
    gP K₀ ℓ N = (∫⁻ q in lensP ℓ ∩ K₀ ∩ {q : ℝ × ℝ | 0 < q.2}, (1 - aP K₀ ℓ q) ^ N) +
      ∫⁻ q in lensP ℓ ∩ flipY ⁻¹' K₀ ∩ {q : ℝ × ℝ | 0 < q.2},
        (1 - aP (flipY ⁻¹' K₀) ℓ q) ^ N := by
  have hT : MeasurableSet {q : ℝ × ℝ | 0 < q.2} := measurableSet_lt measurable_const measurable_snd
  have hT' : MeasurableSet {q : ℝ × ℝ | q.2 < 0} := measurableSet_lt measurable_snd measurable_const
  have hnull :
      volume (((lensP ℓ ∩ K₀) \ {q : ℝ × ℝ | 0 < q.2}) \ {q : ℝ × ℝ | q.2 < 0}) = 0 := by
    refine measure_mono_null (t := (univ : Set ℝ) ×ˢ ({0} : Set ℝ)) (fun q hq => ?_) ?_
    · have h1 : ¬ 0 < q.2 := hq.1.2
      have h2 : ¬ q.2 < 0 := hq.2
      exact ⟨mem_univ _, mem_singleton_iff.2 (le_antisymm (not_lt.1 h1) (not_lt.1 h2))⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hlow : ((lensP ℓ ∩ K₀) \ {q : ℝ × ℝ | 0 < q.2}) ∩ {q : ℝ × ℝ | q.2 < 0} =
      lensP ℓ ∩ K₀ ∩ {q : ℝ × ℝ | q.2 < 0} := by
    ext q
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => lt_asymm (show q.2 < 0 from h.2) h'⟩, h.2⟩⟩
  have hpre : flipY ⁻¹' (lensP ℓ ∩ K₀ ∩ {q : ℝ × ℝ | q.2 < 0}) =
      lensP ℓ ∩ flipY ⁻¹' K₀ ∩ {q : ℝ × ℝ | 0 < q.2} := by
    rw [preimage_inter, preimage_inter, show flipY ⁻¹' lensP ℓ = lensP ℓ from lensP_reflect_y ℓ]
    congr 1
    ext q
    simp only [mem_preimage, mem_ofPred_eq, flipY_apply, neg_lt_zero]
  have hrefl : ∫⁻ q in lensP ℓ ∩ K₀ ∩ {q : ℝ × ℝ | q.2 < 0}, (1 - aP K₀ ℓ q) ^ N =
      ∫⁻ q in lensP ℓ ∩ flipY ⁻¹' K₀ ∩ {q : ℝ × ℝ | 0 < q.2},
        (1 - aP (flipY ⁻¹' K₀) ℓ q) ^ N := by
    rw [← flipY_mp.setLIntegral_comp_preimage_emb flipY.measurableEmbedding, hpre]
    refine lintegral_congr fun q => ?_
    simp only [aP_flipY]
  calc gP K₀ ℓ N
      = (∫⁻ q in lensP ℓ ∩ K₀ ∩ {q : ℝ × ℝ | 0 < q.2}, (1 - aP K₀ ℓ q) ^ N) +
          ∫⁻ q in (lensP ℓ ∩ K₀) \ {q : ℝ × ℝ | 0 < q.2}, (1 - aP K₀ ℓ q) ^ N :=
        (lintegral_inter_add_sdiff _ _ hT).symm
    _ = _ := by
        rw [← lintegral_inter_add_sdiff _ ((lensP ℓ ∩ K₀) \ {q : ℝ × ℝ | 0 < q.2}) hT',
          setLIntegral_measure_zero _ _ hnull, add_zero, hlow, hrefl]

/-! ### The substitution `h = Y / N` -/

/-- `∫ g(x, Y/N) d(x,Y) = N ∫ g`. -/
lemma lintegral_comp_div_snd {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) {N : ℝ} (hN : 0 < N) :
    ∫⁻ p : ℝ × ℝ, g (p.1, p.2 / N) = ENNReal.ofReal N * ∫⁻ q, g q := by
  have hinner : ∀ x : ℝ, ∫⁻ Y, g (x, Y / N) = ENNReal.ofReal N * ∫⁻ h, g (x, h) := fun x => by
    simpa using lintegral_preimage_div hN univ (fun h => g (x, h))
  have hm : Measurable fun p : ℝ × ℝ => g (p.1, p.2 / N) :=
    hg.comp (measurable_fst.prodMk (measurable_snd.div_const N))
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable, lintegral_prod _ hg.aemeasurable]
  simp_rw [hinner]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem lintegral_flatG (hK₀ : MeasurableSet K₀) {n : ℕ} (hn : 3 ≤ n) :
    ∫⁻ p, flatG K₀ ℓ n p = ((n - 2 : ℕ) : ℝ≥0∞) *
      ∫⁻ q in lensP ℓ ∩ K₀ ∩ {q : ℝ × ℝ | 0 < q.2}, (1 - aP K₀ ℓ q) ^ (n - 3) := by
  have hN : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
    have : 0 < n - 2 := by omega
    exact_mod_cast this
  have hg : Measurable ((lensP ℓ ∩ K₀ ∩ {q : ℝ × ℝ | 0 < q.2}).indicator
      (fun q => (1 - aP K₀ ℓ q) ^ (n - 3))) :=
    ((measurable_const.sub (measurable_aP hK₀ ℓ)).pow_const _).indicator
      (measurableSet_upper hK₀ ℓ)
  calc ∫⁻ p, flatG K₀ ℓ n p
      = ENNReal.ofReal ((n - 2 : ℕ) : ℝ) * ∫⁻ q, (lensP ℓ ∩ K₀ ∩ {q : ℝ × ℝ | 0 < q.2}).indicator
          (fun q => (1 - aP K₀ ℓ q) ^ (n - 3)) q := lintegral_comp_div_snd hg hN
    _ = _ := by rw [ENNReal.ofReal_natCast, lintegral_indicator (measurableSet_upper hK₀ ℓ)]

/-- `N · gP` as the sum of the substituted integrals of both halves. -/
theorem natSub_mul_gP_eq (hK₀ : MeasurableSet K₀) {n : ℕ} (hn : 3 ≤ n) :
    ((n - 2 : ℕ) : ℝ≥0∞) * gP K₀ ℓ (n - 3) =
      (∫⁻ p, flatG K₀ ℓ n p) + ∫⁻ p, flatG (flipY ⁻¹' K₀) ℓ n p := by
  rw [lintegral_flatG hK₀ hn, lintegral_flatG (flipY.continuous.measurable hK₀) hn,
    gP_eq_add K₀, mul_add]

/-! ### The pointwise limit and its integral -/

/-- The support of the pointwise limit: `0 < x < ℓ`, `Y > 0`, `(x,0) ∈ K₀`. -/
def flatSet (K₀ : Set (ℝ × ℝ)) (ℓ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 ℓ ∧ 0 < p.2 ∧ (p.1, (0 : ℝ)) ∈ K₀}

/-- The pointwise limit of `flatG`: `1[flatSet] e^{-Y A_x}`. -/
noncomputable def flatLim (K₀ : Set (ℝ × ℝ)) (ℓ : ℝ) : ℝ × ℝ → ℝ≥0∞ :=
  (flatSet K₀ ℓ).indicator fun p => ENNReal.ofReal (Real.exp (-((Aseg K₀ ℓ p.1).toReal * p.2)))

lemma measurable_Aseg (K₀ : Set (ℝ × ℝ)) (ℓ : ℝ) : Measurable (Aseg K₀ ℓ) := by
  have h : Measurable fun p : ℝ × ℝ => tentP ℓ p.1 p.2 := by
    unfold tentP
    exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (measurable_snd.div measurable_fst)
      ((measurable_const.sub measurable_snd).div (measurable_const.sub measurable_fst))
  exact h.ennreal_ofReal.lintegral_prod_right'

lemma measurableSet_flatSet (hK₀ : MeasurableSet K₀) (ℓ : ℝ) : MeasurableSet (flatSet K₀ ℓ) :=
  (measurableSet_Ioo.preimage measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_axis hK₀).preimage measurable_fst))

lemma measurable_flatLim (hK₀ : MeasurableSet K₀) (ℓ : ℝ) : Measurable (flatLim K₀ ℓ) :=
  (Real.measurable_exp.comp ((((measurable_Aseg K₀ ℓ).comp measurable_fst).ennreal_toReal.mul
    measurable_snd).neg)).ennreal_ofReal.indicator (measurableSet_flatSet hK₀ ℓ)

/-- A property of almost every `x` holds for almost every `(x, Y)`. -/
lemma ae_fst {P : ℝ → Prop} (h : ∀ᵐ x : ℝ, P x) : ∀ᵐ p : ℝ × ℝ, P p.1 := by
  rw [ae_iff] at h ⊢
  refine measure_mono_null (t := {x | ¬P x} ×ˢ (univ : Set ℝ))
    (fun p hp => mem_prod.2 ⟨hp, mem_univ _⟩) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, h, zero_mul]

theorem ae_tendsto_flatG (hK₀ : MeasurableSet K₀) (hℓ : 0 < ℓ)
    (hfr : volume {x : ℝ | x ∈ Icc 0 ℓ ∧ (x, (0 : ℝ)) ∈ frontier K₀} = 0) :
    ∀ᵐ p : ℝ × ℝ, Tendsto (fun n => flatG K₀ ℓ n p) atTop (𝓝 (flatLim K₀ ℓ p)) := by
  have hae : ∀ᵐ x : ℝ, x ∈ Icc 0 ℓ → (x, (0 : ℝ)) ∉ frontier K₀ := by
    rw [ae_iff]
    refine measure_mono_null (fun s hs => ?_) hfr
    obtain ⟨h1, h2⟩ := Classical.not_imp.1 hs
    exact ⟨h1, not_not.1 h2⟩
  filter_upwards [ae_fst hae] with p hp
  obtain ⟨x, Y⟩ := p
  by_cases hxI : x ∈ Ioo 0 ℓ
  · convert tendsto_flatG hxI.1 hxI.2 (hp (Ioo_subset_Icc_self hxI))
      (Aseg_ne_top hxI.1 hxI.2) (tendsto_aP_div hK₀ hxI.1 hxI.2 hfr) Y using 2
    by_cases hc : 0 < Y ∧ (x, (0 : ℝ)) ∈ K₀
    · rw [if_pos hc]
      exact indicator_of_mem (show (x, Y) ∈ flatSet K₀ ℓ from ⟨hxI, hc.1, hc.2⟩) _
    · rw [if_neg hc]
      exact indicator_of_notMem (fun h => hc ⟨h.2.1, h.2.2⟩) _
  · rw [flatLim, indicator_of_notMem (fun h => hxI h.1)]
    simp only [flatG_eq_zero hℓ hxI]
    exact tendsto_const_nhds

/-- `∫ flatLim = ∫_{ℓE₀} dx / A_x = F(E₀)`. -/
theorem lintegral_flatLim (hK₀ : MeasurableSet K₀) (hℓ : 0 < ℓ) :
    ∫⁻ p, flatLim K₀ ℓ p = Ffun {s : ℝ | s ∈ Icc 0 1 ∧ (ℓ * s, (0 : ℝ)) ∈ K₀} := by
  have hin : ∀ x : ℝ, ∫⁻ Y, flatLim K₀ ℓ (x, Y) =
      (Ioo 0 ℓ ∩ {x : ℝ | (x, (0 : ℝ)) ∈ K₀}).indicator (fun x => (Aseg K₀ ℓ x)⁻¹) x := by
    intro x
    by_cases hx : x ∈ Ioo 0 ℓ ∩ {x : ℝ | (x, (0 : ℝ)) ∈ K₀}
    · rw [indicator_of_mem hx]
      have hfun : (fun Y => flatLim K₀ ℓ (x, Y)) = (Ioi 0).indicator
          (fun Y => ENNReal.ofReal (Real.exp (-((Aseg K₀ ℓ x).toReal * Y)))) := by
        ext Y
        by_cases hY : 0 < Y
        · rw [flatLim, indicator_of_mem (show (x, Y) ∈ flatSet K₀ ℓ from ⟨hx.1, hY, hx.2⟩),
            indicator_of_mem (show Y ∈ Ioi 0 from hY)]
        · rw [flatLim, indicator_of_notMem (fun h => hY h.2.1),
            indicator_of_notMem (show Y ∉ Ioi (0 : ℝ) from hY)]
      rw [hfun, lintegral_indicator measurableSet_Ioi,
        lintegral_Ioi_exp_neg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (Aseg_ne_top hx.1.1 hx.1.2)]
    · rw [indicator_of_notMem hx]
      have hfun : (fun Y => flatLim K₀ ℓ (x, Y)) = fun _ => 0 := by
        ext Y
        exact indicator_of_notMem (fun h => hx ⟨h.1, h.2.2⟩) _
      rw [hfun, lintegral_const, zero_mul]
  have hset : {x : ℝ | x / ℓ ∈ {s : ℝ | s ∈ Icc 0 1 ∧ (ℓ * s, (0 : ℝ)) ∈ K₀}} = segK K₀ ℓ := by
    ext x
    have e : ℓ * (x / ℓ) = x := by field_simp
    simp only [segK, mem_ofPred_eq, mem_Icc, le_div_iff₀ hℓ, div_le_iff₀ hℓ, zero_mul, one_mul, e]
  have hS : (Ioo 0 ℓ ∩ {x : ℝ | (x, (0 : ℝ)) ∈ K₀} : Set ℝ) =ᵐ[volume] segK K₀ ℓ :=
    ae_eq_set_inter (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := ℓ)) (ae_eq_refl _)
  rw [Ffun_eq_phys hℓ, hset, Measure.volume_eq_prod,
    lintegral_prod _ (measurable_flatLim hK₀ ℓ).aemeasurable]
  simp_rw [hin]
  rw [lintegral_indicator (measurableSet_Ioo.inter (measurableSet_axis hK₀))]
  exact setLIntegral_congr hS

/-! ### The flat limit -/

/-- Fatou: `liminf (n-2) gP K₀ ℓ (n-3) ≥ 2 F(E₀)` (flat-limit lemma, lower bound). -/
theorem le_liminf_gP (hK₀ : MeasurableSet K₀) (hℓ : 0 < ℓ)
    (hfr : volume {x : ℝ | x ∈ Icc 0 ℓ ∧ (x, (0 : ℝ)) ∈ frontier K₀} = 0) :
    2 * Ffun {s : ℝ | s ∈ Icc 0 1 ∧ (ℓ * s, (0 : ℝ)) ∈ K₀} ≤
      liminf (fun n : ℕ => ((n - 2 : ℕ) : ℝ≥0∞) * gP K₀ ℓ (n - 3)) atTop := by
  have hK₀' : MeasurableSet (flipY ⁻¹' K₀) := flipY.continuous.measurable hK₀
  have hlim : ∀ᵐ p : ℝ × ℝ, Tendsto (fun n => flatG K₀ ℓ n p + flatG (flipY ⁻¹' K₀) ℓ n p)
      atTop (𝓝 (flatLim K₀ ℓ p + flatLim (flipY ⁻¹' K₀) ℓ p)) := by
    filter_upwards [ae_tendsto_flatG hK₀ hℓ hfr,
      ae_tendsto_flatG hK₀' hℓ (axisFrontier_flipY hfr)] with p h1 h2 using h1.add h2
  calc 2 * Ffun {s : ℝ | s ∈ Icc 0 1 ∧ (ℓ * s, (0 : ℝ)) ∈ K₀}
      = ∫⁻ p, (flatLim K₀ ℓ p + flatLim (flipY ⁻¹' K₀) ℓ p) := by
        rw [lintegral_add_left (measurable_flatLim hK₀ ℓ), lintegral_flatLim hK₀ hℓ,
          lintegral_flatLim hK₀' hℓ, segment_flipY, two_mul]
    _ = ∫⁻ p, liminf (fun n => flatG K₀ ℓ n p + flatG (flipY ⁻¹' K₀) ℓ n p) atTop :=
        lintegral_congr_ae (hlim.mono fun p hp => hp.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ p, (flatG K₀ ℓ n p + flatG (flipY ⁻¹' K₀) ℓ n p)) atTop :=
        lintegral_liminf_le' fun n =>
          ((measurable_flatG hK₀ ℓ n).add (measurable_flatG hK₀' ℓ n)).aemeasurable
    _ = liminf (fun n : ℕ => ((n - 2 : ℕ) : ℝ≥0∞) * gP K₀ ℓ (n - 3)) atTop := by
        refine liminf_congr ?_
        filter_upwards [eventually_ge_atTop 3] with n hn
        rw [natSub_mul_gP_eq hK₀ hn, lintegral_add_left (measurable_flatG hK₀ ℓ n)]

/-- Dominated convergence for one half: `∫ flatG → F(E₀)` if `(0,0) ∈ interior K₀`. -/
theorem tendsto_lintegral_flatG (hK₀ : MeasurableSet K₀) (hℓ : 0 < ℓ)
    (hfr : volume {x : ℝ | x ∈ Icc 0 ℓ ∧ (x, (0 : ℝ)) ∈ frontier K₀} = 0)
    (h0 : ((0 : ℝ), (0 : ℝ)) ∈ interior K₀) :
    Tendsto (fun n => ∫⁻ p, flatG K₀ ℓ n p) atTop
      (𝓝 (Ffun {s : ℝ | s ∈ Icc 0 1 ∧ (ℓ * s, (0 : ℝ)) ∈ K₀})) := by
  obtain ⟨c, hc, hge⟩ := exists_aP_ge hℓ h0
  rw [← lintegral_flatLim hK₀ hℓ]
  refine tendsto_lintegral_filter_of_dominated_convergence
    ((Ioo 0 ℓ ×ˢ Ioi 0).indicator fun p => ENNReal.ofReal (Real.exp (-(c / 2 * p.2))))
    (Eventually.of_forall (measurable_flatG hK₀ ℓ)) ?_ ?_ (ae_tendsto_flatG hK₀ hℓ hfr)
  · filter_upwards [eventually_ge_atTop 4] with n hn
    refine Eventually.of_forall fun p => ?_
    by_cases hx : p.1 ∈ Ioo 0 ℓ
    · refine (flatG_le hℓ hc hge hn p).trans ?_
      by_cases hY : p.2 ∈ Ioi 0
      · rw [indicator_of_mem hY, indicator_of_mem (mem_prod.2 ⟨hx, hY⟩)]
      · rw [indicator_of_notMem hY]
        exact zero_le
    · obtain ⟨x, Y⟩ := p
      rw [flatG_eq_zero hℓ hx]
      exact zero_le
  · have hprod := lintegral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) ℓ))
      (ν := volume.restrict (Ioi (0 : ℝ))) (f := fun _ => (1 : ℝ≥0∞))
      (g := fun Y => ENNReal.ofReal (Real.exp (-(c / 2 * Y)))) aemeasurable_const
      (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).ennreal_ofReal.aemeasurable
    simp only [one_mul] at hprod
    rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioi), Measure.volume_eq_prod,
      ← Measure.prod_restrict, hprod, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo,
      lintegral_Ioi_exp_neg (by positivity)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne')

/-- Dominated convergence: `(n-2) gP K₀ ℓ (n-3) → 2 F(E₀)` (flat-limit lemma). The
hypothesis `(ℓ,0) ∈ interior K₀` is not needed (`(0,0)` suffices). -/
theorem tendsto_gP (hK₀ : MeasurableSet K₀) (hℓ : 0 < ℓ)
    (hfr : volume {x : ℝ | x ∈ Icc 0 ℓ ∧ (x, (0 : ℝ)) ∈ frontier K₀} = 0)
    (h0 : ((0 : ℝ), (0 : ℝ)) ∈ interior K₀) (_hℓ0 : (ℓ, (0 : ℝ)) ∈ interior K₀) :
    Tendsto (fun n : ℕ => ((n - 2 : ℕ) : ℝ≥0∞) * gP K₀ ℓ (n - 3)) atTop
      (𝓝 (2 * Ffun {s : ℝ | s ∈ Icc 0 1 ∧ (ℓ * s, (0 : ℝ)) ∈ K₀})) := by
  have h1 := tendsto_lintegral_flatG hK₀ hℓ hfr h0
  have h2 := tendsto_lintegral_flatG (flipY.continuous.measurable hK₀) hℓ
    (axisFrontier_flipY hfr) (zero_mem_interior_flipY h0)
  rw [segment_flipY] at h2
  rw [two_mul]
  refine (h1.add h2).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [natSub_mul_gP_eq hK₀ hn]

end KHoles
