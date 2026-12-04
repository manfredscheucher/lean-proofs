/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.TriSlice
import KHoles.TriangleArea
import KHoles.Inradius

/-!
# Lower bounds for `aP`

In the frame of a pair (base points `(0,0)` and `(ℓ,0)`, apex `(x,h)` with `h > 0`):

* `aP_ge_of_free`: if the vertical segments `{s} × [0, h]`, `s ∈ [0, ℓ] \ S`, miss `U₀` and the
  triangle lies in `C₀`, then `a ≥ h ∫_{[0,ℓ] \ S} τ_x`; `aP_ge_of_free_vol` is the corollary
  `a ≥ h (ℓ/2 - w)` when `S ∩ [0, ℓ]` has measure at most `w`.
* `aP_ge_sector`: `a ≥ min(d, h)² / 4` for an apex in the lens, `d = inrad K₀ (x,h)`
  (a sub-triangle with apex `(x,h)` inside the disk of radius `ρ < min(d, h)`).
* `not_mem_of_le_inrad`: a point within Euclidean distance `h ≤ inrad K₀ q` of `q` is not in
  an open set disjoint from `K₀`.
* Helper: `convex_eucCBall`.

(`KHoles.FrameGeom` and `KHoles.BoundaryStrip` are not imported; the three small facts needed
from them are restated privately below.)
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KHoles

/-! ### Private restatements -/

private lemma range_tri3' (p₁ p₂ p : ℝ × ℝ) : range (tri3 p₁ p₂ p) = {p₁, p₂, p} := by
  rw [tri3, range_cons2, range_const]

private lemma eucDist_sq' (a b : ℝ × ℝ) : eucDist a b ^ 2 = sqDist 1 a b :=
  Real.sq_sqrt (sqDist_nonneg zero_le_one a b)

private lemma inrad_le_of_notMem' {K : Set (ℝ × ℝ)} (q : ℝ × ℝ) {p : ℝ × ℝ} (hp : p ∉ K) :
    inrad K q ≤ ENNReal.ofReal (eucDist q p) :=
  iInf₂_le (f := fun x (_ : x ∈ Kᶜ) => ENNReal.ofReal (eucDist q x)) p hp

/-! ### The free-slice bound -/

section Free

variable {ℓ x h : ℝ}

/-- If the triangle lies in `C₀` and the vertical segments over `[0, ℓ] \ S` up to height `h`
miss `U₀`, then `a(x,h) ≥ h ∫_{[0,ℓ] \ S} τ_x`. -/
theorem aP_ge_of_free {C₀ U₀ : Set (ℝ × ℝ)} (hC₀ : MeasurableSet C₀) (hU₀ : MeasurableSet U₀)
    (hx : 0 < x) (hxℓ : x < ℓ) (hh : 0 < h) (hT : triP ℓ (x, h) ⊆ C₀) {S : Set ℝ}
    (hS : ∀ s ∈ Icc 0 ℓ, s ∉ S → ∀ t ∈ Icc 0 h, (s, t) ∉ U₀) :
    ENNReal.ofReal h * ∫⁻ s in Icc 0 ℓ \ S, ENNReal.ofReal (tentP ℓ x s) ≤
      aP (C₀ \ U₀) ℓ (x, h) := by
  have hK : MeasurableSet (C₀ \ U₀) := hC₀.diff hU₀
  rw [aP_eq_lintegral hx hxℓ hh hK,
    ← lintegral_const_mul _ (measurable_tentP ℓ x).ennreal_ofReal]
  have hE : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Icc 0 (h * tentP ℓ x q.1) ∧ q ∈ C₀ \ U₀} := by
    have hm : Measurable fun q : ℝ × ℝ => h * tentP ℓ x q.1 :=
      measurable_const.mul ((measurable_tentP ℓ x).comp measurable_fst)
    exact ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd hm)).inter hK
  refine (setLIntegral_mono (measurable_measure_prodMk_left hE) fun s hs => ?_).trans
    (lintegral_mono_set sdiff_subset)
  rw [← ENNReal.ofReal_mul hh.le]
  calc ENNReal.ofReal (h * tentP ℓ x s) = volume (Icc 0 (h * tentP ℓ x s)) := by
        rw [Real.volume_Icc, sub_zero]
    _ ≤ _ := measure_mono fun t ht => ?_
  have hmem : ((s, t) : ℝ × ℝ) ∈ triP ℓ (x, h) := by
    rw [triP_eq_slices hx hxℓ hh]
    exact ⟨hs.1.1, hs.1.2, ht.1, ht.2⟩
  have hth : t ≤ h := ht.2.trans (mul_le_of_le_one_right hh.le (tentP_le_one hx hxℓ s))
  exact ⟨ht, hT hmem, hS s hs.1 hs.2 t ⟨ht.1, hth⟩⟩

/-- Corollary of `aP_ge_of_free`: if `S ∩ [0, ℓ]` has measure at most `w ≥ 0`, then
`a(x,h) ≥ h (ℓ/2 - w)` (since `τ ≤ 1` and `∫_0^ℓ τ = ℓ/2`). -/
theorem aP_ge_of_free_vol {C₀ U₀ : Set (ℝ × ℝ)} (hC₀ : MeasurableSet C₀)
    (hU₀ : MeasurableSet U₀) (hx : 0 < x) (hxℓ : x < ℓ) (hh : 0 < h) (hT : triP ℓ (x, h) ⊆ C₀)
    {S : Set ℝ} (hS : ∀ s ∈ Icc 0 ℓ, s ∉ S → ∀ t ∈ Icc 0 h, (s, t) ∉ U₀) {w : ℝ} (hw : 0 ≤ w)
    (hSw : volume (Icc 0 ℓ ∩ S) ≤ ENNReal.ofReal w) :
    ENNReal.ofReal h * ENNReal.ofReal (ℓ / 2 - w) ≤ aP (C₀ \ U₀) ℓ (x, h) := by
  refine le_trans ?_ (aP_ge_of_free hC₀ hU₀ hx hxℓ hh hT hS)
  gcongr
  have h1 : ∫⁻ s in Icc 0 ℓ ∩ S, ENNReal.ofReal (tentP ℓ x s) ≤ ENNReal.ofReal w :=
    calc ∫⁻ s in Icc 0 ℓ ∩ S, ENNReal.ofReal (tentP ℓ x s) ≤ ∫⁻ _ in Icc 0 ℓ ∩ S, 1 :=
          setLIntegral_mono measurable_const fun s _ =>
            ENNReal.ofReal_le_one.2 (tentP_le_one hx hxℓ s)
      _ = volume (Icc 0 ℓ ∩ S) := setLIntegral_one _
      _ ≤ _ := hSw
  have h2 : ENNReal.ofReal (ℓ / 2) ≤
      (∫⁻ s in Icc 0 ℓ \ S, ENNReal.ofReal (tentP ℓ x s)) + ENNReal.ofReal w := by
    rw [← lintegral_tentP hx hxℓ]
    calc ∫⁻ s in Icc 0 ℓ, ENNReal.ofReal (tentP ℓ x s)
        ≤ ∫⁻ s in (Icc 0 ℓ \ S) ∪ (Icc 0 ℓ ∩ S), ENNReal.ofReal (tentP ℓ x s) :=
          lintegral_mono_set (by rw [sdiff_union_inter])
      _ ≤ _ := (lintegral_union_le _ _ _).trans (by gcongr)
  rw [ENNReal.ofReal_sub _ hw]
  exact tsub_le_iff_right.2 h2

end Free

/-! ### Closed disks and `inrad` -/

/-- The closed Euclidean disk is convex. -/
lemma convex_eucCBall (z : ℝ × ℝ) (R : ℝ) : Convex ℝ (eucCBall z R) := by
  intro a ha b hb s t hs ht hst
  simp only [eucCBall, mem_ofPred_eq] at ha hb ⊢
  have e : sqDist 1 (s • a + t • b) z =
      s * sqDist 1 a z + t * sqDist 1 b z - s * t * sqDist 1 a b := by
    obtain rfl : t = 1 - s := by linarith
    simp only [sqDist, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]
  nlinarith [mul_nonneg (mul_nonneg hs ht) (sqDist_nonneg zero_le_one a b),
    mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]

/-- Points of the closed disk of radius `ρ < inrad K₀ q` around `q` lie in `K₀`. -/
lemma mem_of_sqDist_le {K₀ : Set (ℝ × ℝ)} {q z : ℝ × ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hz : sqDist 1 z q ≤ ρ ^ 2) (hρd : ENNReal.ofReal ρ < inrad K₀ q) : z ∈ K₀ := by
  by_contra hn
  have hd : eucDist q z ≤ ρ := by
    rw [eucDist, sqDist_comm]
    exact Real.sqrt_le_iff.2 ⟨hρ, hz⟩
  exact ((inrad_le_of_notMem' q hn).trans (ENNReal.ofReal_le_ofReal hd)).not_gt hρd

/-- A point within Euclidean distance `h > 0` of `q`, with `h ≤ inrad K₀ q`, is not in an open
set disjoint from `K₀` (the open disk of radius `inrad K₀ q` lies in `K₀`). -/
theorem not_mem_of_le_inrad {K₀ U₀ : Set (ℝ × ℝ)} (hKU : Disjoint K₀ U₀) (hU : IsOpen U₀)
    {q b : ℝ × ℝ} {h : ℝ} (hh : 0 < h) (hb : eucDist q b ≤ h)
    (hd : ENNReal.ofReal h ≤ inrad K₀ q) : b ∉ U₀ := by
  intro hbU
  have hlim : Tendsto (fun t : ℝ => b + t • (q - b)) (𝓝[>] 0) (𝓝 b) := by
    have hc : Continuous fun t : ℝ => b + t • (q - b) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, htU, ht01⟩ :=
    ((hlim.eventually (hU.mem_nhds hbU)).and (Ioo_mem_nhdsGT one_pos)).exists
  have hsq : sqDist 1 q (b + t • (q - b)) = (1 - t) ^ 2 * sqDist 1 q b := by
    simp only [sqDist, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    ring
  have hqb : sqDist 1 q b ≤ h ^ 2 := by
    rw [← eucDist_sq']
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
  have hlt : eucDist q (b + t • (q - b)) < h := by
    rw [eucDist, Real.sqrt_lt' hh, hsq]
    have h1 : (1 - t) ^ 2 < 1 := by nlinarith [ht01.1, ht01.2]
    nlinarith [mul_le_mul_of_nonneg_left hqb (sq_nonneg (1 - t)), pow_pos hh 2]
  have hK : b + t • (q - b) ∈ K₀ := by
    by_contra hn
    exact ((hd.trans (inrad_le_of_notMem' q hn)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hh).2 hlt)).false
  exact Set.disjoint_left.1 hKU hK htU

/-! ### The sector bound -/

/-- The sub-triangle `p, p - ρ e₂, p + ρ (v - p)/|v - p|` (`p = (x,h)`, `v = (0,0)` or
`(ℓ,0)` with `h² ≤ 3 (v - x)²`) gives `a(x,h) ≥ ρ²/4` for `0 < ρ ≤ h`, `ρ < inrad K₀ p`. -/
lemma aP_ge_sq_of_vertex {K₀ : Set (ℝ × ℝ)} {ℓ x h ρ v : ℝ} (hx : 0 < x) (hxℓ : x < ℓ)
    (hh : 0 < h) (hv : v = 0 ∨ v = ℓ) (h3 : h ^ 2 ≤ 3 * (v - x) ^ 2) (hρ : 0 < ρ)
    (hρh : ρ ≤ h) (hρd : ENNReal.ofReal ρ < inrad K₀ (x, h)) :
    ENNReal.ofReal (ρ ^ 2 / 4) ≤ aP K₀ ℓ (x, h) := by
  set D := Real.sqrt ((v - x) ^ 2 + h ^ 2)
  have hD : 0 < D := Real.sqrt_pos.2 (by positivity)
  have hDsq : D ^ 2 = (v - x) ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hhD : h ≤ D := (Real.le_sqrt hh.le (by positivity)).2 (by nlinarith)
  set a : ℝ × ℝ := (x, h - ρ)
  set c : ℝ × ℝ := (x, h) + (ρ / D) • (((v, 0) : ℝ × ℝ) - (x, h))
  have hpT : ((x, h) : ℝ × ℝ) ∈ triP ℓ (x, h) := subset_convexHull ℝ _ (by simp)
  have hvT : ((v, 0) : ℝ × ℝ) ∈ triP ℓ (x, h) :=
    subset_convexHull ℝ _ (by rcases hv with rfl | rfl <;> simp)
  have haT : a ∈ triP ℓ (x, h) := by
    rw [triP_eq_slices hx hxℓ hh]
    refine ⟨hx.le, hxℓ.le, ?_, ?_⟩
    · show 0 ≤ h - ρ
      linarith
    · show h - ρ ≤ h * tentP ℓ x x
      rw [tentP_self hx, mul_one]
      linarith
  have hcT : c ∈ triP ℓ (x, h) :=
    (convex_convexHull ℝ _).add_smul_sub_mem hpT hvT
      ⟨by positivity, (div_le_one hD).2 (hρh.trans hhD)⟩
  set T := convexHull ℝ ({(x, h), a, c} : Set (ℝ × ℝ))
  have hTtri : T ⊆ triP ℓ (x, h) :=
    convexHull_min (insert_subset_iff.2 ⟨hpT, insert_subset_iff.2
      ⟨haT, singleton_subset_iff.2 hcT⟩⟩) (convex_convexHull ℝ _)
  have hca : sqDist 1 a (x, h) = ρ ^ 2 := by
    simp only [a, sqDist]
    ring
  have hcc : sqDist 1 c (x, h) = ρ ^ 2 := by
    have e : sqDist 1 c (x, h) = (ρ / D) ^ 2 * ((v - x) ^ 2 + h ^ 2) := by
      simp only [c, sqDist, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    rw [e, ← hDsq, ← mul_pow, div_mul_cancel₀ _ hD.ne']
  have hTK : T ⊆ K₀ := by
    refine fun z hz => mem_of_sqDist_le hρ.le ?_ hρd
    refine convexHull_min ?_ (convex_eucCBall (x, h) ρ) hz
    refine insert_subset_iff.2 ⟨?_, insert_subset_iff.2 ⟨hca.le, singleton_subset_iff.2 hcc.le⟩⟩
    show sqDist 1 (x, h) (x, h) ≤ ρ ^ 2
    rw [sqDist_self]
    positivity
  have harea : volume T = ENNReal.ofReal (|triDet (x, h) a c| / 2) := by
    have := hullArea_fin3 (tri3 (x, h) a c)
    rwa [hullArea, range_tri3'] at this
  have hdet : triDet (x, h) a c = ρ * (ρ / D) * (v - x) := by
    simp only [triDet, a, c, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  have h2 : D ≤ 2 * |v - x| := by
    nlinarith [sq_abs (v - x), abs_nonneg (v - x)]
  have h3' : 1 / 2 ≤ |v - x| / D := by
    rw [le_div_iff₀ hD]
    linarith
  calc ENNReal.ofReal (ρ ^ 2 / 4) ≤ volume T := by
        rw [harea, hdet, abs_mul, abs_of_pos (by positivity : 0 < ρ * (ρ / D))]
        apply ENNReal.ofReal_le_ofReal
        calc ρ ^ 2 / 4 = ρ ^ 2 * (1 / 2) / 2 := by ring
          _ ≤ ρ ^ 2 * (|v - x| / D) / 2 := by gcongr
          _ = ρ * (ρ / D) * |v - x| / 2 := by ring
    _ ≤ aP K₀ ℓ (x, h) := measure_mono (subset_inter hTtri hTK)

/-- Sector bound: for an apex in the lens, `a(x,h) ≥ min(d, h)² / 4`, `d = inrad K₀ (x,h)`. -/
theorem aP_ge_sector {K₀ : Set (ℝ × ℝ)} {ℓ x h : ℝ} (hℓ : 0 < ℓ) (hq : (x, h) ∈ lensP ℓ)
    (hh : 0 < h) : min (inrad K₀ (x, h)) (ENNReal.ofReal h) ^ 2 / 4 ≤ aP K₀ ℓ (x, h) := by
  obtain ⟨hx, hxℓ, -⟩ := lensP_bounds hℓ hq
  obtain ⟨v, hv, h3⟩ : ∃ v, (v = 0 ∨ v = ℓ) ∧ h ^ 2 ≤ 3 * (v - x) ^ 2 := by
    obtain ⟨h1, h2⟩ := hq
    simp only [sqDist, one_mul, sub_zero] at h1 h2
    by_cases hc : x ≤ ℓ / 2
    · exact ⟨ℓ, Or.inr rfl, by nlinarith⟩
    · exact ⟨0, Or.inl rfl, by nlinarith⟩
  set m := min (inrad K₀ (x, h)) (ENNReal.ofReal h)
  have hm_top : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  set m' := m.toReal
  have hm : m = ENNReal.ofReal m' := (ENNReal.ofReal_toReal hm_top).symm
  have key : ∀ ρ ∈ Ioo 0 m', ENNReal.ofReal (ρ ^ 2 / 4) ≤ aP K₀ ℓ (x, h) := by
    intro ρ hρ
    have hρm : ENNReal.ofReal ρ < m := by
      rw [hm]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ.1.le).2 hρ.2
    exact aP_ge_sq_of_vertex hx hxℓ hh hv h3 hρ.1
      ((ENNReal.ofReal_le_ofReal_iff hh.le).1 (hρm.le.trans (min_le_right _ _)))
      (hρm.trans_le (min_le_left _ _))
  have hm'0 : 0 ≤ m' := ENNReal.toReal_nonneg
  rcases hm'0.eq_or_lt with h0 | hpos
  · rw [hm, ← h0]
    simp
  · have hlim : Tendsto (fun ρ : ℝ => ENNReal.ofReal (ρ ^ 2 / 4)) (𝓝[<] m')
        (𝓝 (ENNReal.ofReal (m' ^ 2 / 4))) :=
      ((ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun ρ : ℝ => ρ ^ 2 / 4)).tendsto
        m').mono_left nhdsWithin_le_nhds
    have e : m ^ 2 / 4 = ENNReal.ofReal (m' ^ 2 / 4) := by
      rw [hm, ← ENNReal.ofReal_pow hm'0, ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    rw [e]
    exact le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hpos) key)

end KHoles
