/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ErrDefs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Semicontinuity.Basic

/-!
# The inradius function `d(q)` of a convex body

The area bound for `{q : d(q) < t}` and the layer-cake bound (as in the two crude bounds in the
proof of part (b) of the theorem on non-convex regions in the follow-up paper on holes in random
point sets (in preparation)), proved without nearest points. `inrad K q` is the Euclidean
distance from `q` to `Kᶜ`. For an open convex `K` of Euclidean diameter at most `Δ`:

* `inrad_lt_iff`, `measurable_inrad`, `inrad_pos`,
  `inrad_lt_top`: elementary properties;
* `exists_halfplane`: if `d(q) < r`, then `K` lies in an open half-plane whose boundary line has
  distance `< r` from `q` (Hahn–Banach separation of `K` from a point of `Kᶜ` near `q`);
* `volume_inrad_lt_le`: `|{q ∈ K | d(q) < r}| ≤ 4 √2 Δ r`;
* `lintegral_inrad_le`: `∫_K ψ(d(q)) dq ≤ 4 √2 Δ ∫_0^∞ ψ(r) dr` for antitone `ψ` (layer cake).

Proof of the volume bound: by `exists_halfplane` with unit normal `u`, one of the four axis
directions `e` has `⟨e, u⟩ ≥ 1/√2`, so `q + √2 r e ∉ K`. The set of `q ∈ K` with `q + t e ∉ K`
(`hShift`, `vShift`) has, on every axis-parallel line, a section of diameter `≤ |t|` (convexity),
and the lines meeting `K` form a set of diameter `≤ Δ`; Fubini gives volume `≤ |t| Δ`.

Helpers that may be useful elsewhere: `dist_le_eucDist` (sup distance `≤` Euclidean distance),
`inner_sub_le_eucDist` (Cauchy–Schwarz against a unit vector), `exists_unit_sep` (unit-normal
separation of an open convex set from a point), `volume_inrad_le_le` (non-strict version of the
volume bound, with `c : ℝ≥0∞`), `lintegral_eq_lintegral_meas_lt_ennreal` (layer cake for
`ℝ≥0∞`-valued functions).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KHoles

/-! ### Euclidean distance -/

lemma abs_fst_sub_le_eucDist (a b : ℝ × ℝ) : |a.1 - b.1| ≤ eucDist a b :=
  Real.abs_le_sqrt (by unfold sqDist; nlinarith [sq_nonneg (a.2 - b.2)])

lemma abs_snd_sub_le_eucDist (a b : ℝ × ℝ) : |a.2 - b.2| ≤ eucDist a b :=
  Real.abs_le_sqrt (by unfold sqDist; nlinarith [sq_nonneg (a.1 - b.1)])

/-- The sup distance is at most the Euclidean distance. -/
lemma dist_le_eucDist (a b : ℝ × ℝ) : dist a b ≤ eucDist a b := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (abs_fst_sub_le_eucDist a b) (abs_snd_sub_le_eucDist a b)

/-- Cauchy–Schwarz against a unit vector `u`. -/
lemma inner_sub_le_eucDist {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (q x : ℝ × ℝ) :
    u.1 * (x.1 - q.1) + u.2 * (x.2 - q.2) ≤ eucDist q x := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have h2 : (u.1 ^ 2 + u.2 ^ 2) * ((x.1 - q.1) ^ 2 + (x.2 - q.2) ^ 2) =
      (x.1 - q.1) ^ 2 + (x.2 - q.2) ^ 2 := by rw [hu, one_mul]
  unfold sqDist
  nlinarith [sq_nonneg (u.1 * (x.2 - q.2) - u.2 * (x.1 - q.1))]

lemma continuous_ofReal_eucDist (x : ℝ × ℝ) :
    Continuous fun q : ℝ × ℝ => ENNReal.ofReal (eucDist q x) :=
  ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp (by unfold sqDist; fun_prop))

/-! ### Elementary properties of `inrad` -/

theorem inrad_lt_iff {K : Set (ℝ × ℝ)} {q : ℝ × ℝ} {c : ℝ≥0∞} :
    inrad K q < c ↔ ∃ x ∉ K, ENNReal.ofReal (eucDist q x) < c := by
  simp only [inrad, iInf_lt_iff, mem_compl_iff, exists_prop]

theorem measurable_inrad (K : Set (ℝ × ℝ)) : Measurable (inrad K) := by
  have : UpperSemicontinuous (inrad K) := by
    show UpperSemicontinuous fun q => ⨅ x ∈ Kᶜ, ENNReal.ofReal (eucDist q x)
    exact upperSemicontinuous_iInf fun x => upperSemicontinuous_iInf fun _ =>
      (continuous_ofReal_eucDist x).upperSemicontinuous
  exact this.measurable

theorem inrad_pos {K : Set (ℝ × ℝ)} (hKo : IsOpen K) {q : ℝ × ℝ} (hq : q ∈ K) :
    0 < inrad K q := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hKo q hq
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hε) (le_iInf₂ fun x hx => ?_)
  refine ENNReal.ofReal_le_ofReal ((not_lt.mp fun h => hx (hball ?_)).trans (dist_le_eucDist q x))
  rwa [Metric.mem_ball, dist_comm]

theorem inrad_lt_top {K : Set (ℝ × ℝ)} {Δ : ℝ} (hΔ : DiamLE K Δ) (q : ℝ × ℝ) :
    inrad K q < ⊤ := by
  by_cases h : ∃ x, x ∉ K
  · obtain ⟨x, hx⟩ := h
    exact inrad_lt_iff.mpr ⟨x, hx, ENNReal.ofReal_lt_top⟩
  · push Not at h
    have := hΔ (0, 0) (h _) (|Δ| + 1, 0) (h _)
    unfold sqDist at this
    nlinarith [abs_nonneg Δ, sq_abs Δ]

/-! ### Separation by a half-plane -/

/-- An open convex set is separated from a point outside by a line with unit normal `u`. -/
lemma exists_unit_sep {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKo : IsOpen K) {x : ℝ × ℝ}
    (hx : x ∉ K) :
    ∃ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 ∧
      ∀ p ∈ K, u.1 * p.1 + u.2 * p.2 < u.1 * x.1 + u.2 * x.2 := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨(1, 0), by norm_num, fun p hp => hp.elim⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK hKo hx
  set α := f ((1 : ℝ), (0 : ℝ))
  set β := f ((0 : ℝ), (1 : ℝ))
  have hfv : ∀ v : ℝ × ℝ, f v = α * v.1 + β * v.2 := by
    intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm v.1, mul_comm v.2]
  set N := Real.sqrt (α ^ 2 + β ^ 2)
  have hN2 : N ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hN : 0 < N := Real.sqrt_pos.mpr <| by
    have := hf p₀ hp₀
    by_contra h0
    push Not at h0
    have ha : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have hb : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    simp [hfv, ha, hb] at this
  refine ⟨(α / N, β / N), ?_, fun p hp => ?_⟩
  · show (α / N) ^ 2 + (β / N) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, ← hN2]
    exact div_self (pow_ne_zero 2 hN.ne')
  · have h := hf p hp
    rw [hfv, hfv] at h
    have e : ∀ v : ℝ × ℝ, α / N * v.1 + β / N * v.2 = (α * v.1 + β * v.2) / N :=
      fun v => by ring
    show α / N * p.1 + β / N * p.2 < α / N * x.1 + β / N * x.2
    rw [e, e]
    exact (div_lt_div_iff_of_pos_right hN).mpr h

theorem exists_halfplane {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKo : IsOpen K) {q : ℝ × ℝ}
    {r : ℝ} (h : inrad K q < ENNReal.ofReal r) :
    ∃ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 ∧
      ∀ p ∈ K, u.1 * p.1 + u.2 * p.2 < u.1 * q.1 + u.2 * q.2 + r := by
  obtain ⟨x, hx, hxr⟩ := inrad_lt_iff.mp h
  have hdr : eucDist q x < r := (ENNReal.ofReal_lt_ofReal_iff'.mp hxr).1
  obtain ⟨u, hu, hsep⟩ := exists_unit_sep hK hKo hx
  refine ⟨u, hu, fun p hp => ?_⟩
  have h1 := hsep p hp
  have h2 := inner_sub_le_eucDist hu q x
  linarith

/-! ### Volume of the inner boundary layer -/

/-- Points of `K` whose horizontal translate by `t` is not in `K`. -/
def hShift (K : Set (ℝ × ℝ)) (t : ℝ) : Set (ℝ × ℝ) :=
  {q | q ∈ K ∧ (q.1 + t, q.2) ∉ K}

/-- Points of `K` whose vertical translate by `t` is not in `K`. -/
def vShift (K : Set (ℝ × ℝ)) (t : ℝ) : Set (ℝ × ℝ) :=
  {q | q ∈ K ∧ (q.1, q.2 + t) ∉ K}

lemma measurableSet_hShift {K : Set (ℝ × ℝ)} (hKo : IsOpen K) (t : ℝ) :
    MeasurableSet (hShift K t) :=
  hKo.measurableSet.inter (hKo.measurableSet.compl.preimage
    (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 + t, q.2)).measurable)

/-- In an order-connected `S ⊆ ℝ`, the points `a` with `a + t ∉ S` form a set of length
`≤ |t|`. -/
lemma volume_shift_le {S : Set ℝ} (hS : S.OrdConnected) (t : ℝ) :
    volume {a | a ∈ S ∧ a + t ∉ S} ≤ ENNReal.ofReal |t| := by
  refine (Real.volume_le_diam _).trans (Metric.ediam_le fun a ha b hb => ?_)
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm]
    exact this b hb a ha (not_le.mp hab).le
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  by_contra hlt
  push Not at hlt
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hlt
    exact ha.2 (hS.out ha.1 hb.1 ⟨by linarith, by linarith⟩)
  · rw [abs_of_neg ht] at hlt
    exact hb.2 (hS.out ha.1 hb.1 ⟨by linarith, by linarith⟩)

lemma volume_hShift_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKo : IsOpen K) {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ : DiamLE K Δ) (t : ℝ) :
    volume (hShift K t) ≤ ENNReal.ofReal (|t| * Δ) := by
  have hP : MeasurableSet (Prod.snd '' K) := (isOpenMap_snd K hKo).measurableSet
  have hPv : volume (Prod.snd '' K) ≤ ENNReal.ofReal Δ := by
    refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ((Real.abs_le_sqrt ?_).trans_eq (Real.sqrt_sq hΔ0))
    have := hΔ a ha b hb
    unfold sqDist at this
    nlinarith [sq_nonneg (a.1 - b.1)]
  have hsec : ∀ b : ℝ, volume ((fun a : ℝ => (a, b)) ⁻¹' hShift K t) ≤
      (Prod.snd '' K).indicator (fun _ => ENNReal.ofReal |t|) b := by
    intro b
    by_cases hb : b ∈ Prod.snd '' K
    · rw [indicator_of_mem hb]
      have hSc : Convex ℝ {a : ℝ | (a, b) ∈ K} := by
        intro x hx y hy c d hc hd hcd
        have := hK hx hy hc hd hcd
        have e : c • (x, b) + d • (y, b) = (c • x + d • y, b) := by
          refine Prod.ext (by simp) ?_
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          rw [← add_mul, hcd, one_mul]
        show (c • x + d • y, b) ∈ K
        rwa [← e]
      have hset : (fun a : ℝ => (a, b)) ⁻¹' hShift K t =
          {a | a ∈ {a : ℝ | (a, b) ∈ K} ∧ a + t ∉ {a : ℝ | (a, b) ∈ K}} := rfl
      rw [hset]
      exact volume_shift_le (convex_iff_ordConnected.mp hSc) t
    · rw [indicator_of_notMem hb]
      exact (measure_mono_null (t := ∅)
        (fun a ha => (hb ⟨(a, b), (show (a, b) ∈ K ∧ _ from ha).1, rfl⟩).elim)
        measure_empty).le
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (measurableSet_hShift hKo t)]
  calc ∫⁻ b, volume ((fun a : ℝ => (a, b)) ⁻¹' hShift K t)
      ≤ ∫⁻ b, (Prod.snd '' K).indicator (fun _ => ENNReal.ofReal |t|) b := lintegral_mono hsec
    _ = ENNReal.ofReal |t| * volume (Prod.snd '' K) := lintegral_indicator_const hP _
    _ ≤ ENNReal.ofReal |t| * ENNReal.ofReal Δ := by gcongr
    _ = ENNReal.ofReal (|t| * Δ) := (ENNReal.ofReal_mul (abs_nonneg t)).symm

lemma volume_vShift_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKo : IsOpen K) {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ : DiamLE K Δ) (t : ℝ) :
    volume (vShift K t) ≤ ENNReal.ofReal (|t| * Δ) := by
  set K' : Set (ℝ × ℝ) := Prod.swap ⁻¹' K
  have hK'c : Convex ℝ K' := by
    intro x hx y hy a b ha hb hab
    have := hK hx hy ha hb hab
    have e : Prod.swap (a • x + b • y) = a • Prod.swap x + b • Prod.swap y := by
      ext <;> simp
    show Prod.swap (a • x + b • y) ∈ K
    rwa [e]
  have hK'o : IsOpen K' := hKo.preimage continuous_swap
  have hK'Δ : DiamLE K' Δ := fun a ha b hb => by
    have := hΔ _ ha _ hb
    unfold sqDist at this ⊢
    simp only [Prod.fst_swap, Prod.snd_swap] at this
    linarith
  have heq : vShift K t = Prod.swap ⁻¹' hShift K' t := rfl
  rw [heq, ← Measure.map_apply measurable_swap (measurableSet_hShift hK'o t),
    Measure.volume_eq_prod, Measure.prod_swap, ← Measure.volume_eq_prod]
  exact volume_hShift_le hK'c hK'o hΔ0 hK'Δ t

lemma le_mul_sqrt_two_mul {a r : ℝ} (ha : 0 ≤ a) (h2 : 1 ≤ 2 * a ^ 2) (hr : 0 ≤ r) :
    r ≤ a * (Real.sqrt 2 * r) := by
  have hs : (a * Real.sqrt 2) ^ 2 = 2 * a ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have h1 : 1 ≤ a * Real.sqrt 2 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg ha (Real.sqrt_nonneg 2)]
  nlinarith [mul_le_mul_of_nonneg_right h1 hr]

lemma subset_shifts {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKo : IsOpen K) {r : ℝ}
    (hr : 0 ≤ r) :
    {q ∈ K | inrad K q < ENNReal.ofReal r} ⊆
      hShift K (Real.sqrt 2 * r) ∪ hShift K (-(Real.sqrt 2 * r)) ∪
        vShift K (Real.sqrt 2 * r) ∪ vShift K (-(Real.sqrt 2 * r)) := by
  rintro q ⟨hq, hlt⟩
  obtain ⟨u, hu, hsep⟩ := exists_halfplane hK hKo hlt
  rcases le_total (u.2 ^ 2) (u.1 ^ 2) with h | h <;>
    [rcases le_total 0 u.1 with hs | hs; rcases le_total 0 u.2 with hs | hs]
  · have hk := le_mul_sqrt_two_mul hs (by linarith) hr
    refine Or.inl (Or.inl (Or.inl ⟨hq, fun hm => ?_⟩))
    have := hsep _ hm; dsimp only at this; linarith
  · have hk := le_mul_sqrt_two_mul (neg_nonneg.mpr hs) (by rw [neg_sq]; linarith) hr
    refine Or.inl (Or.inl (Or.inr ⟨hq, fun hm => ?_⟩))
    have := hsep _ hm; dsimp only at this; linarith
  · have hk := le_mul_sqrt_two_mul hs (by linarith) hr
    refine Or.inl (Or.inr ⟨hq, fun hm => ?_⟩)
    have := hsep _ hm; dsimp only at this; linarith
  · have hk := le_mul_sqrt_two_mul (neg_nonneg.mpr hs) (by rw [neg_sq]; linarith) hr
    refine Or.inr ⟨hq, fun hm => ?_⟩
    have := hsep _ hm; dsimp only at this; linarith

theorem volume_inrad_lt_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKo : IsOpen K) {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ : DiamLE K Δ) {r : ℝ} (hr : 0 ≤ r) :
    volume {q ∈ K | inrad K q < ENNReal.ofReal r} ≤ ENNReal.ofReal (4 * Real.sqrt 2 * Δ * r) := by
  set s := Real.sqrt 2 * r with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 := volume_hShift_le hK hKo hΔ0 hΔ s
  have h2 := volume_hShift_le hK hKo hΔ0 hΔ (-s)
  have h3 := volume_vShift_le hK hKo hΔ0 hΔ s
  have h4 := volume_vShift_le hK hKo hΔ0 hΔ (-s)
  rw [abs_neg, abs_of_nonneg hs0] at h2 h4
  rw [abs_of_nonneg hs0] at h1 h3
  have hsΔ := mul_nonneg hs0 hΔ0
  calc volume {q ∈ K | inrad K q < ENNReal.ofReal r}
      ≤ volume (hShift K s ∪ hShift K (-s) ∪ vShift K s ∪ vShift K (-s)) :=
        measure_mono (subset_shifts hK hKo hr)
    _ ≤ volume (hShift K s) + volume (hShift K (-s)) + volume (vShift K s) +
          volume (vShift K (-s)) :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ ≤ ENNReal.ofReal (s * Δ) + ENNReal.ofReal (s * Δ) + ENNReal.ofReal (s * Δ) +
          ENNReal.ofReal (s * Δ) := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = ENNReal.ofReal (4 * Real.sqrt 2 * Δ * r) := by
        rw [← ENNReal.ofReal_add hsΔ hsΔ, ← ENNReal.ofReal_add (by positivity) hsΔ,
          ← ENNReal.ofReal_add (by positivity) hsΔ]
        congr 1
        rw [hs]
        ring

/-- Non-strict version of `volume_inrad_lt_le`, for `c : ℝ≥0∞`. -/
lemma volume_inrad_le_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKo : IsOpen K) {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ : DiamLE K Δ) (c : ℝ≥0∞) :
    volume {q ∈ K | inrad K q ≤ c} ≤ ENNReal.ofReal (4 * Real.sqrt 2 * Δ) * c := by
  by_cases hc : c = ⊤
  · rcases hΔ0.eq_or_lt with h0 | hpos
    · have hsub : K.Subsingleton := by
        intro a ha b hb
        have := hΔ a ha b hb
        rw [← h0] at this
        unfold sqDist at this
        have e1 : a.1 = b.1 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
        have e2 : a.2 = b.2 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
        exact Prod.ext e1 e2
      exact (measure_mono_null (sep_subset _ _) (hsub.measure_zero volume)).trans_le zero_le
    · rw [hc, ENNReal.mul_top (by simp; positivity)]
      exact le_top
  · have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (4 * Real.sqrt 2 * Δ * (c.toReal + ε)))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (4 * Real.sqrt 2 * Δ * (c.toReal + 0)))) :=
      ((ENNReal.continuous_ofReal.comp
        (by fun_prop : Continuous fun ε : ℝ => 4 * Real.sqrt 2 * Δ * (c.toReal + ε))).tendsto
          0).mono_left nhdsWithin_le_nhds
    calc volume {q ∈ K | inrad K q ≤ c}
        ≤ ENNReal.ofReal (4 * Real.sqrt 2 * Δ * (c.toReal + 0)) := by
          refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
          have hsub : {q ∈ K | inrad K q ≤ c} ⊆
              {q ∈ K | inrad K q < ENNReal.ofReal (c.toReal + ε)} := fun q hq => ⟨hq.1, by
            calc inrad K q ≤ c := hq.2
              _ = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc).symm
              _ < ENNReal.ofReal (c.toReal + ε) :=
                (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)⟩
          exact (measure_mono hsub).trans
            (volume_inrad_lt_le hK hKo hΔ0 hΔ (r := c.toReal + ε) (by positivity))
      _ = ENNReal.ofReal (4 * Real.sqrt 2 * Δ) * c := by
          rw [add_zero, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hc]

/-! ### Layer cake -/

/-- Layer cake for `ℝ≥0∞`-valued functions. -/
lemma lintegral_eq_lintegral_meas_lt_ennreal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SFinite μ] {h : α → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂μ = ∫⁻ y in Ioi (0 : ℝ), μ {x | ENNReal.ofReal y < h x} := by
  have hpt : ∀ x, h x = ∫⁻ y in Ioi (0 : ℝ), {y : ℝ | ENNReal.ofReal y < h x}.indicator 1 y := by
    intro x
    rw [lintegral_indicator_one (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      Measure.restrict_apply' measurableSet_Ioi]
    by_cases hx : h x = ⊤
    · rw [hx]
      simp
    · have : {y : ℝ | ENNReal.ofReal y < h x} ∩ Ioi 0 = Ioo 0 (h x).toReal := by
        ext y
        simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
        exact ⟨fun hy => ⟨hy.2, (ENNReal.ofReal_lt_iff_lt_toReal hy.2.le hx).mp hy.1⟩,
          fun hy => ⟨(ENNReal.ofReal_lt_iff_lt_toReal hy.1.le hx).mpr hy.2, hy.1⟩⟩
      rw [this, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hx]
  have hmeas : MeasurableSet {p : α × ℝ | ENNReal.ofReal p.2 < h p.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hh.comp measurable_fst)
  have key : ∀ x (y : ℝ), {y : ℝ | ENNReal.ofReal y < h x}.indicator (1 : ℝ → ℝ≥0∞) y =
      {x : α | ENNReal.ofReal y < h x}.indicator (1 : α → ℝ≥0∞) x := fun _ _ => rfl
  calc ∫⁻ x, h x ∂μ
      = ∫⁻ x, (∫⁻ y in Ioi (0 : ℝ), {y : ℝ | ENNReal.ofReal y < h x}.indicator 1 y) ∂μ :=
        lintegral_congr fun x => hpt x
    _ = ∫⁻ y in Ioi (0 : ℝ), (∫⁻ x, {y : ℝ | ENNReal.ofReal y < h x}.indicator 1 y ∂μ) := by
        apply lintegral_lintegral_swap
        have : Function.uncurry
            (fun x (y : ℝ) => {y : ℝ | ENNReal.ofReal y < h x}.indicator (1 : ℝ → ℝ≥0∞) y) =
            {p : α × ℝ | ENNReal.ofReal p.2 < h p.1}.indicator 1 := rfl
        rw [this]
        exact (measurable_one.indicator hmeas).aemeasurable
    _ = ∫⁻ y in Ioi (0 : ℝ), μ {x | ENNReal.ofReal y < h x} :=
        lintegral_congr fun y => (lintegral_congr fun x => key x y).trans
          (lintegral_indicator_one (measurableSet_lt measurable_const hh))

theorem lintegral_inrad_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKo : IsOpen K) {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ : DiamLE K Δ) {ψ : ℝ≥0∞ → ℝ≥0∞} (hψ : Antitone ψ) :
    ∫⁻ q in K, ψ (inrad K q) ≤
      ENNReal.ofReal (4 * Real.sqrt 2 * Δ) * ∫⁻ r in Ioi (0 : ℝ), ψ (ENNReal.ofReal r) := by
  have hψm : Measurable ψ := hψ.measurable
  have hKm := hKo.measurableSet
  have e1 : ∫⁻ q in K, ψ (inrad K q) =
      ∫⁻ y in Ioi (0 : ℝ), volume.restrict K {q | ENNReal.ofReal y < ψ (inrad K q)} :=
    lintegral_eq_lintegral_meas_lt_ennreal _ (hψm.comp (measurable_inrad K))
  have e2 : ∫⁻ r in Ioi (0 : ℝ), ψ (ENNReal.ofReal r) =
      ∫⁻ y in Ioi (0 : ℝ),
        volume.restrict (Ioi (0 : ℝ)) {r | ENNReal.ofReal y < ψ (ENNReal.ofReal r)} :=
    lintegral_eq_lintegral_meas_lt_ennreal _ (hψm.comp ENNReal.measurable_ofReal)
  rw [e1, e2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [Measure.restrict_apply' hKm, Measure.restrict_apply' measurableSet_Ioi]
  set L := volume ({r | ENNReal.ofReal y < ψ (ENNReal.ofReal r)} ∩ Ioi (0 : ℝ))
  have hsub : {q | ENNReal.ofReal y < ψ (inrad K q)} ∩ K ⊆ {q ∈ K | inrad K q ≤ L} := by
    intro q hq
    refine ⟨hq.2, ?_⟩
    have htop := inrad_lt_top hΔ q
    calc inrad K q = ENNReal.ofReal (inrad K q).toReal := (ENNReal.ofReal_toReal htop.ne).symm
      _ = volume (Ioo 0 (inrad K q).toReal) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ L := measure_mono fun r hr =>
          ⟨hq.1.trans_le (hψ (ENNReal.ofReal_le_of_le_toReal hr.2.le)), hr.1⟩
  exact (measure_mono hsub).trans (volume_inrad_le_le hK hKo hΔ0 hΔ L)

end KHoles
