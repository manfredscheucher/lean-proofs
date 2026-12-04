/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.TriangleArea
import KHoles.HullMeasurable
import KHoles.ThreeTies
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# A unimodular image of small diameter

The box lemma on normalizing the diameter in the follow-up paper on holes in random point sets
(in preparation). A convex `K ⊆ ℝ²` of area `1` is bounded
(`isBounded_of_convex_volume_eq_one`) and has an image of Euclidean diameter at most `2` under a
linear map of determinant `1` (`exists_diamLE_two`).

Proof. Boundedness: `K` has an interior point `x₀` (otherwise it lies in a line), so it contains
`x₀ ± (s, 0)` and `x₀ ± (0, s)`; triangles with these as base and apex in `K` have area at most
`1`, which bounds both coordinates. For the box, let `C = closure K` (compact, convex, area at
most `1`) and `p, p'` a diameter pair of `C`, `d = p' - p`, `Δ² = |d|²`. For `x ∈ C`,
`s(x) = ⟨x - p, d⟩ ∈ [0, Δ²]`, and `t(x) = triDet p p' x` ranges over an interval of length at
most `2`: the triangles `p p' qhi`, `p p' qlo` (`qhi`, `qlo` maximise / minimise `t`) lie in `C` on
opposite sides of the line `pp'`. The map `x ↦ (√2 ⟨x, d⟩ / Δ², det (d, x) / √2)` has
determinant `1` and squared diameter at most `2 + 2 = 4` on `K`. No rotation is needed.
-/

open MeasureTheory Set Bornology
open scoped ENNReal

namespace KHoles

/-- `triDet p p'` is affine. -/
lemma triDet_combo (p p' x y : ℝ × ℝ) {a b : ℝ} (hab : a + b = 1) :
    triDet p p' (a • x + b • y) = a * triDet p p' x + b * triDet p p' y := by
  simp only [triDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination ((p'.1 - p.1) * p.2 - (p'.2 - p.2) * p.1) * hab

lemma convex_triDet_nonneg (p p' : ℝ × ℝ) : Convex ℝ {x | 0 ≤ triDet p p' x} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, triDet_combo p p' x y hab] at hx hy ⊢
  positivity

lemma convex_triDet_nonpos (p p' : ℝ × ℝ) : Convex ℝ {x | triDet p p' x ≤ 0} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, triDet_combo p p' x y hab] at hx hy ⊢
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hx, mul_nonpos_of_nonneg_of_nonpos hb hy]

lemma continuous_triDet (p p' : ℝ × ℝ) : Continuous fun x => triDet p p' x := by
  unfold triDet; fun_prop

/-- A triangle with vertices in a convex `K` has area `|triDet| / 2 ≤ volume K`. -/
lemma triDet_le_volume {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) {a b c : ℝ × ℝ} (ha : a ∈ K)
    (hb : b ∈ K) (hc : c ∈ K) : ENNReal.ofReal (|triDet a b c| / 2) ≤ volume K := by
  have h := hullArea_le hK (q := tri3 a b c) fun i => by fin_cases i <;> simpa
  rwa [hullArea_fin3] at h

/-- A convex set of positive area has an interior point. -/
lemma interior_nonempty_of_convex {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hK0 : volume K ≠ 0) :
    (interior K).Nonempty := by
  rw [Convex.interior_nonempty_iff_affineSpan_eq_top hK]
  by_contra h
  exact hK0 (measure_mono_null (subset_affineSpan ℝ K) (Measure.addHaar_affineSubspace _ _ h))

/-- An interior point `x₀` of `K` with the four points `x₀ ± (s, 0)`, `x₀ ± (0, s)` in `K`. -/
lemma exists_cross {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hK0 : volume K ≠ 0) :
    ∃ x₀ ∈ K, ∃ s > 0, x₀ + (s, 0) ∈ K ∧ x₀ - (s, 0) ∈ K ∧ x₀ + (0, s) ∈ K ∧ x₀ - (0, s) ∈ K := by
  obtain ⟨x₀, hx₀⟩ := interior_nonempty_of_convex hK hK0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hs : 0 < ε / 2 := half_pos hε
  have hmem : ∀ v : ℝ × ℝ, ‖v‖ < ε → x₀ + v ∈ K := fun v hv =>
    hball (by rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left])
  have hn : ∀ u v : ℝ, |u| ≤ ε / 2 → |v| ≤ ε / 2 → ‖((u, v) : ℝ × ℝ)‖ < ε := fun u v hu hv => by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (by linarith) (by linarith)
  have hp : |ε / 2| ≤ ε / 2 := (abs_of_pos hs).le
  have hm : |-(ε / 2)| ≤ ε / 2 := by rwa [abs_neg]
  have h0 : |(0 : ℝ)| ≤ ε / 2 := by rw [abs_zero]; exact hs.le
  refine ⟨x₀, interior_subset hx₀, ε / 2, hs, hmem _ (hn _ _ hp h0), ?_, hmem _ (hn _ _ h0 hp), ?_⟩
  · rw [show x₀ - (ε / 2, 0) = x₀ + (-(ε / 2), 0) by ext <;> simp [sub_eq_add_neg]]
    exact hmem _ (hn _ _ hm h0)
  · rw [show x₀ - (0, ε / 2) = x₀ + (0, -(ε / 2)) by ext <;> simp [sub_eq_add_neg]]
    exact hmem _ (hn _ _ h0 hm)

/-- A convex set of finite positive area is bounded. -/
theorem isBounded_of_convex {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hK0 : volume K ≠ 0)
    (hKt : volume K ≠ ⊤) : IsBounded K := by
  obtain ⟨x₀, -, s, hs, h1, h2, h3, h4⟩ := exists_cross hK hK0
  set V := (volume K).toReal
  have hV : ∀ {a b c}, a ∈ K → b ∈ K → c ∈ K → |triDet a b c| ≤ 2 * V := fun ha hb hc => by
    have h := triDet_le_volume hK ha hb hc
    rw [← ENNReal.ofReal_toReal hKt, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h
    linarith
  refine (Metric.isBounded_closedBall (x := x₀) (r := V / s)).subset fun y hy => ?_
  have hx := hV h1 h2 hy
  have hy' := hV h3 h4 hy
  simp only [triDet, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hx hy'
  rw [abs_le] at hx hy'
  have k₁ : |(y.1 - x₀.1) * s| ≤ V := abs_le.mpr ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  have k₂ : |(y.2 - x₀.2) * s| ≤ V := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [abs_mul, abs_of_pos hs] at k₁ k₂
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le ((le_div_iff₀ hs).mpr k₁) ((le_div_iff₀ hs).mpr k₂)

theorem isBounded_of_convex_volume_eq_one {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    (hK1 : volume K = 1) : IsBounded K :=
  isBounded_of_convex hK (by simp [hK1]) (by simp [hK1])

lemma triDet_self_left (p p' : ℝ × ℝ) : triDet p p' p = 0 := by unfold triDet; ring

lemma triDet_self_right (p p' : ℝ × ℝ) : triDet p p' p' = 0 := by unfold triDet; ring

/-- The triangles `p p' qhi` and `p p' qlo` on opposite sides of the line `pp'` (`p ≠ p'`) have
total area `(t_hi - t_lo) / 2 ≤ volume C`. -/
lemma triDet_sub_le_volume {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {p p' qhi qlo : ℝ × ℝ}
    (hpp : p ≠ p') (hp : p ∈ C) (hp' : p' ∈ C) (hqhi : qhi ∈ C) (hqlo : qlo ∈ C)
    (hhi : 0 ≤ triDet p p' qhi) (hlo : triDet p p' qlo ≤ 0) :
    ENNReal.ofReal ((triDet p p' qhi - triDet p p' qlo) / 2) ≤ volume C := by
  set Thi := convexHull ℝ (range (tri3 p p' qhi))
  set Tlo := convexHull ℝ (range (tri3 p p' qlo))
  have hThi : Thi ⊆ {x | 0 ≤ triDet p p' x} :=
    convexHull_min (range_subset_iff.2 fun i => by
      fin_cases i <;> simp [triDet_self_left, triDet_self_right, hhi]) (convex_triDet_nonneg p p')
  have hTlo : Tlo ⊆ {x | triDet p p' x ≤ 0} :=
    convexHull_min (range_subset_iff.2 fun i => by
      fin_cases i <;> simp [triDet_self_left, triDet_self_right, hlo]) (convex_triDet_nonpos p p')
  have hline : (0 : ℝ) ≠ 0 ∨ -(p'.2 - p.2) ≠ 0 ∨ p'.1 - p.1 ≠ 0 := by
    right
    by_contra h
    simp only [not_or, not_not, neg_eq_zero, sub_eq_zero] at h
    exact hpp (Prod.ext h.2.symm h.1.symm)
  have hnull : volume (Thi ∩ Tlo) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (volume_quad_eq_zero
      (D := (p'.2 - p.2) * p.1 - (p'.1 - p.1) * p.2) hline)
    have h0 : triDet p p' x = 0 := le_antisymm (hTlo hx.2) (hThi hx.1)
    simp only [triDet] at h0
    simp only [mem_ofPred_eq]
    linear_combination h0
  have hunion : volume (Thi ∪ Tlo) = volume Thi + volume Tlo :=
    measure_union₀ (isCompact_convexHull_range _).isClosed.measurableSet.nullMeasurableSet hnull
  have hsub : Thi ∪ Tlo ⊆ C :=
    union_subset (convexHull_range_subset hC fun i => by fin_cases i <;> simpa)
      (convexHull_range_subset hC fun i => by fin_cases i <;> simpa)
  have ehi : volume Thi = ENNReal.ofReal (|triDet p p' qhi| / 2) := hullArea_fin3 (tri3 p p' qhi)
  have elo : volume Tlo = ENNReal.ofReal (|triDet p p' qlo| / 2) := hullArea_fin3 (tri3 p p' qlo)
  rw [abs_of_nonneg hhi] at ehi
  rw [abs_of_nonpos hlo] at elo
  calc ENNReal.ofReal ((triDet p p' qhi - triDet p p' qlo) / 2)
      = volume Thi + volume Tlo := by
        rw [ehi, elo, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
    _ = volume (Thi ∪ Tlo) := hunion.symm
    _ ≤ volume C := measure_mono hsub

/-- Every convex `K` of area `1` has a unimodular linear image of Euclidean diameter at most
`2`. -/
theorem exists_diamLE_two {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hK1 : volume K = 1) :
    ∃ L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), LinearMap.det L = 1 ∧ DiamLE (L '' K) 2 := by
  -- `C = closure K`: compact, convex, of area at most `1`
  have hC : Convex ℝ (closure K) := hK.closure
  have hCc : IsCompact (closure K) := Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (isBounded_of_convex_volume_eq_one hK hK1).closure
  have hC1 : volume (closure K) ≤ 1 := by
    rw [closure_eq_self_union_frontier]
    calc volume (K ∪ frontier K) ≤ volume K + volume (frontier K) := measure_union_le _ _
      _ = 1 := by rw [hK1, hK.addHaar_frontier volume, add_zero]
  obtain ⟨x₀, hx₀, s, hs, h1, -, -, -⟩ := exists_cross hK (by simp [hK1])
  have hne : (closure K).Nonempty := ⟨x₀, subset_closure hx₀⟩
  -- a diameter pair `p, p'` of `C`, `D = |p - p'|²`
  obtain ⟨z, hz, hzmax⟩ := (hCc.prod hCc).exists_isMaxOn (hne.prod hne)
    (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => sqDist 1 z.1 z.2)
    (by unfold sqDist; fun_prop : Continuous _).continuousOn
  obtain ⟨p, p'⟩ := z
  obtain ⟨hp, hp'⟩ := hz
  have hmax : ∀ a ∈ closure K, ∀ b ∈ closure K, sqDist 1 a b ≤ sqDist 1 p p' :=
    fun a ha b hb => isMaxOn_iff.mp hzmax (a, b) ⟨ha, hb⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = sqDist 1 p p' := ⟨_, rfl⟩
  have hx₀s : x₀ + (s, 0) ≠ x₀ := fun h => by
    have := congrArg Prod.fst h
    simp at this
    linarith
  have hD : 0 < D := hDdef ▸ (sqDist_one_pos hx₀s).trans_le
    (hmax _ (subset_closure h1) _ (subset_closure hx₀))
  have hpp : p ≠ p' := fun h => by
    rw [h, (sqDist_one_eq_zero_iff p' p').mpr rfl] at hDdef
    exact hD.ne' hDdef
  -- first coordinate: `s(x) = ⟨x - p, p' - p⟩ ∈ [0, D]`
  have hsC : ∀ x ∈ closure K, 0 ≤ (p'.1 - p.1) * (x.1 - p.1) + (p'.2 - p.2) * (x.2 - p.2) ∧
      (p'.1 - p.1) * (x.1 - p.1) + (p'.2 - p.2) * (x.2 - p.2) ≤ D := fun x hx => by
    have e : 2 * ((p'.1 - p.1) * (x.1 - p.1) + (p'.2 - p.2) * (x.2 - p.2)) =
        sqDist 1 x p + sqDist 1 p p' - sqDist 1 x p' := by unfold sqDist; ring
    have h₁ := hmax x hx p hp
    have h₂ := hmax x hx p' hp'
    have n₁ : 0 ≤ sqDist 1 x p := by unfold sqDist; positivity
    have n₂ : 0 ≤ sqDist 1 x p' := by unfold sqDist; positivity
    constructor <;> linarith
  -- second coordinate: `t(x) = triDet p p' x ∈ [t_lo, t_hi]`, `t_hi - t_lo ≤ 2`
  obtain ⟨qhi, hqhi, hqhimax⟩ := hCc.exists_isMaxOn hne (continuous_triDet p p').continuousOn
  obtain ⟨qlo, hqlo, hqlomin⟩ := hCc.exists_isMinOn hne (continuous_triDet p p').continuousOn
  have hthi : ∀ x ∈ closure K, triDet p p' x ≤ triDet p p' qhi := isMaxOn_iff.mp hqhimax
  have htlo : ∀ x ∈ closure K, triDet p p' qlo ≤ triDet p p' x := isMinOn_iff.mp hqlomin
  have hhi : 0 ≤ triDet p p' qhi := triDet_self_left p p' ▸ hthi p hp
  have hlo : triDet p p' qlo ≤ 0 := triDet_self_left p p' ▸ htlo p hp
  have hwidth : triDet p p' qhi - triDet p p' qlo ≤ 2 := by
    have h := (triDet_sub_le_volume hC hpp hp hp' hqhi hqlo hhi hlo).trans hC1
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h
    linarith
  -- the linear map `x ↦ (α ⟨x, d⟩, β det (d, x))`, `d = p' - p`, `α = √2 / D`, `β = √2 / 2`
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨α, hα⟩ : ∃ α, α = √2 / D := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = √2 / 2 := ⟨_, rfl⟩
  have hαD : α * D = √2 := by rw [hα]; field_simp
  have hαβ : α * β * D = 1 := by
    rw [mul_right_comm, hαD, hβ, ← mul_div_assoc, h2]; norm_num
  have hβ2 : β * β = 1 / 2 := by rw [hβ, div_mul_div_comm, h2]; norm_num
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    (α • ((p'.1 - p.1) • LinearMap.fst ℝ ℝ ℝ + (p'.2 - p.2) • LinearMap.snd ℝ ℝ ℝ)).prod
      (β • ((p'.1 - p.1) • LinearMap.snd ℝ ℝ ℝ - (p'.2 - p.2) • LinearMap.fst ℝ ℝ ℝ))
  have hL : ∀ x, L x = (α * ((p'.1 - p.1) * x.1 + (p'.2 - p.2) * x.2),
      β * ((p'.1 - p.1) * x.2 - (p'.2 - p.2) * x.1)) := fun x => by simp [L]; ring
  refine ⟨L, ?_, ?_⟩
  · rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, hL, Module.Basis.finTwoProd_zero,
      Module.Basis.finTwoProd_one]
    rw [hDdef, sqDist] at hαβ
    simp
    linear_combination hαβ
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have ha' := subset_closure ha
    have hb' := subset_closure hb
    obtain ⟨sa0, sa1⟩ := hsC a ha'
    obtain ⟨sb0, sb1⟩ := hsC b hb'
    have hu : ((p'.1 - p.1) * (a.1 - b.1) + (p'.2 - p.2) * (a.2 - b.2)) ^ 2 ≤ D ^ 2 := by
      nlinarith
    have hv : (triDet p p' a - triDet p p' b) ^ 2 ≤ 2 ^ 2 := by
      have := hthi a ha'; have := htlo a ha'; have := hthi b hb'; have := htlo b hb'
      nlinarith
    have e : sqDist 1 (L a) (L b) =
        (α * D) ^ 2 * (((p'.1 - p.1) * (a.1 - b.1) + (p'.2 - p.2) * (a.2 - b.2)) ^ 2 / D ^ 2) +
          (β * β) * (triDet p p' a - triDet p p' b) ^ 2 := by
      rw [hL, hL]
      unfold sqDist triDet
      field_simp
      ring
    rw [e, hαD, hβ2, sq √2, h2]
    have : ((p'.1 - p.1) * (a.1 - b.1) + (p'.2 - p.2) * (a.2 - b.2)) ^ 2 / D ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).mpr hu
    nlinarith

end KHoles
