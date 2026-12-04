/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.TriSlice
import KHoles.FFun
import KHoles.CanonCalc
import KHoles.ExactIn
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The flat limit, pointwise part

Pointwise ingredients of the flat-limit lemma of the follow-up paper on holes in random point
sets (in preparation), in the physical frame (base points `(0,0)`, `(ℓ,0)`, apex `(x,h)`):

* `measurable_aP`, `aP_lt_top`: `q ↦ aP K₀ ℓ q` is measurable and finite.
* `segK K₀ ℓ = {s ∈ [0,ℓ] : (s,0) ∈ K₀}` and `Aseg K₀ ℓ x = ∫_{segK} τ_x` (the quantity `A_x`
  of the paper); `Aseg_le`: `A_x ≤ ℓ`.
* `tendsto_aP_div`: `a(x,h)/h → A_x` as `h → 0⁺` if the axis meets `frontier K₀` in a null set
  (dominated convergence over the vertical slices).
* `exists_aP_ge`: if `(0,0) ∈ interior K₀`, then `a(x,h) ≥ c h` for `0 < x, h < ℓ`.
* `tendsto_one_sub_pow_exp`: `(n-3) a_n → b` implies `(1 - a_n)^(n-3) → e^{-b}`.
* `flatG K₀ ℓ n (x,Y)`: the integrand of the upper half after the substitution `h = Y/N`,
  `N = n - 2`; `tendsto_flatG` (its pointwise limit `1[Y>0, (x,0) ∈ K₀] e^{-Y A_x}`),
  `flatG_le` (the bound `e^{-cY/2}`), `flatG_eq_zero`.
* `lintegral_Ioi_exp_neg`: `∫_0^∞ e^{-bY} dY = 1/b` (`= ⊤` for `b = 0`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KHoles

variable {K₀ : Set (ℝ × ℝ)} {ℓ : ℝ}

/-! ### `aP` is measurable and finite -/

lemma aP_eq_hullAreaIn (K₀ : Set (ℝ × ℝ)) (ℓ : ℝ) (q : ℝ × ℝ) :
    aP K₀ ℓ q = hullAreaIn K₀ (tri3 (0, 0) (ℓ, 0) q) := by
  rw [aP, hullAreaIn, range_tri3, triP]

theorem measurable_aP (hK₀ : MeasurableSet K₀) (ℓ : ℝ) : Measurable (aP K₀ ℓ) := by
  have hc : Continuous fun q : ℝ × ℝ => tri3 (0, 0) (ℓ, 0) q :=
    continuous_tri3.comp (by fun_prop :
      Continuous fun q : ℝ × ℝ => (((0 : ℝ), (0 : ℝ)), ((ℓ, (0 : ℝ)), q)))
  rw [show aP K₀ ℓ = fun q => hullAreaIn K₀ (tri3 (0, 0) (ℓ, 0) q) from
    funext (aP_eq_hullAreaIn K₀ ℓ)]
  exact (measurable_hullAreaIn hK₀ (Fin 3)).comp hc.measurable

theorem aP_lt_top (K₀ : Set (ℝ × ℝ)) (ℓ : ℝ) (q : ℝ × ℝ) : aP K₀ ℓ q < ⊤ := by
  have hfin : ({((0 : ℝ), (0 : ℝ)), (ℓ, 0), q} : Set (ℝ × ℝ)).Finite :=
    ((finite_singleton q).insert _).insert _
  exact (measure_mono inter_subset_left).trans_lt
    (hfin.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top

/-! ### Slices of `K₀` near the axis -/

/-- A neighbourhood of `(s, 0)` contains the vertical segment `{s} × (-ε, ε)`. -/
lemma exists_slice_of_mem_nhds {U : Set (ℝ × ℝ)} {s : ℝ} (hU : U ∈ 𝓝 (s, (0 : ℝ))) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → (s, t) ∈ U := by
  have hc : Tendsto (fun t : ℝ => (s, t)) (𝓝 0) (𝓝 (s, 0)) :=
    (continuous_const.prodMk continuous_id).tendsto' 0 (s, 0) rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hc hU)
  exact ⟨ε, hε, fun t ht => hball (by simpa [Real.dist_eq] using ht)⟩

/-- Off the frontier, a short vertical segment through `(s, 0)` lies in `K₀` or misses it. -/
lemma slice_dichotomy {s : ℝ} (hs : (s, (0 : ℝ)) ∉ frontier K₀) :
    ∃ ε > 0, ((s, (0 : ℝ)) ∈ K₀ ∧ ∀ t : ℝ, |t| < ε → (s, t) ∈ K₀) ∨
      ((s, (0 : ℝ)) ∉ K₀ ∧ ∀ t : ℝ, |t| < ε → (s, t) ∉ K₀) := by
  by_cases hi : (s, (0 : ℝ)) ∈ interior K₀
  · obtain ⟨ε, hε, h⟩ := exists_slice_of_mem_nhds (mem_interior_iff_mem_nhds.1 hi)
    exact ⟨ε, hε, Or.inl ⟨interior_subset hi, h⟩⟩
  · have hc : (s, (0 : ℝ)) ∉ closure K₀ := fun hc => hs ⟨hc, hi⟩
    obtain ⟨ε, hε, h⟩ := exists_slice_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hc)
    exact ⟨ε, hε, Or.inr ⟨fun h0 => hc (subset_closure h0),
      fun t ht hK => h t ht (subset_closure hK)⟩⟩

/-! ### The quantity `A_x` -/

/-- The part of the base segment `[0, ℓ]` that lies in `K₀`. -/
def segK (K₀ : Set (ℝ × ℝ)) (ℓ : ℝ) : Set ℝ :=
  {s | s ∈ Icc 0 ℓ ∧ (s, (0 : ℝ)) ∈ K₀}

/-- `A_x = ∫_0^ℓ τ_x(s) 1[(s,0) ∈ K₀] ds`. -/
noncomputable def Aseg (K₀ : Set (ℝ × ℝ)) (ℓ x : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in segK K₀ ℓ, ENNReal.ofReal (tentP ℓ x s)

lemma measurableSet_axis (hK₀ : MeasurableSet K₀) :
    MeasurableSet {s : ℝ | (s, (0 : ℝ)) ∈ K₀} :=
  hK₀.preimage (measurable_id.prodMk measurable_const)

lemma measurableSet_segK (hK₀ : MeasurableSet K₀) (ℓ : ℝ) : MeasurableSet (segK K₀ ℓ) :=
  measurableSet_Icc.inter (measurableSet_axis hK₀)

lemma Aseg_le {x : ℝ} (hx : 0 < x) (hxℓ : x < ℓ) : Aseg K₀ ℓ x ≤ ENNReal.ofReal ℓ := by
  calc Aseg K₀ ℓ x ≤ ∫⁻ s in Icc 0 ℓ, ENNReal.ofReal (tentP ℓ x s) :=
        lintegral_mono_set fun s hs => hs.1
    _ ≤ ∫⁻ _ in Icc 0 ℓ, 1 :=
        lintegral_mono fun s => ENNReal.ofReal_le_one.2 (tentP_le_one hx hxℓ s)
    _ = ENNReal.ofReal ℓ := by rw [setLIntegral_const, Real.volume_Icc, one_mul, sub_zero]

lemma Aseg_ne_top {x : ℝ} (hx : 0 < x) (hxℓ : x < ℓ) : Aseg K₀ ℓ x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Aseg_le hx hxℓ)

/-- `a(x,h)/h → A_x` as `h → 0⁺`, when the axis meets `frontier K₀` in a null set. -/
theorem tendsto_aP_div (hK₀ : MeasurableSet K₀) {x : ℝ} (hx : 0 < x) (hxℓ : x < ℓ)
    (hfr : volume {s : ℝ | s ∈ Icc 0 ℓ ∧ (s, (0 : ℝ)) ∈ frontier K₀} = 0) :
    Tendsto (fun h => aP K₀ ℓ (x, h) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 (Aseg K₀ ℓ x)) := by
  have hAx : MeasurableSet {s : ℝ | (s, (0 : ℝ)) ∈ K₀} := measurableSet_axis hK₀
  have hAseg : Aseg K₀ ℓ x = ∫⁻ s in Icc 0 ℓ,
      {s : ℝ | (s, (0 : ℝ)) ∈ K₀}.indicator (fun s => ENNReal.ofReal (tentP ℓ x s)) s := by
    have hset : segK K₀ ℓ = {s : ℝ | (s, (0 : ℝ)) ∈ K₀} ∩ Icc 0 ℓ := by
      ext s; simp [segK, and_comm]
    rw [Aseg, hset, lintegral_indicator hAx, Measure.restrict_restrict hAx]
  -- the slice of `K₀` over `s` below height `h τ_x(s)`
  have hmeas : ∀ h : ℝ, Measurable fun s : ℝ =>
      volume {t : ℝ | t ∈ Icc 0 (h * tentP ℓ x s) ∧ (s, t) ∈ K₀} / ENNReal.ofReal h := by
    intro h
    have hS : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Icc 0 (h * tentP ℓ x p.1) ∧ p ∈ K₀} :=
      ((measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd
        (measurable_const.mul ((measurable_tentP ℓ x).comp measurable_fst)))).inter hK₀
    exact (measurable_measure_prodMk_left hS).div_const _
  have heq : ∀ᶠ h in 𝓝[>] (0 : ℝ), aP K₀ ℓ (x, h) / ENNReal.ofReal h = ∫⁻ s in Icc 0 ℓ,
      volume {t : ℝ | t ∈ Icc 0 (h * tentP ℓ x s) ∧ (s, t) ∈ K₀} / ENNReal.ofReal h := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : ENNReal.ofReal h ≠ 0 := by simpa using hh
    simp_rw [div_eq_mul_inv]
    rw [aP_eq_lintegral hx hxℓ hh hK₀, lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hh')]
  rw [hAseg]
  refine (tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall hmeas) ?_ ?_ ?_).congr' (heq.mono fun h hh => hh.symm)
  · -- the slice ratio is at most `τ_x(s) ≤ 1`
    filter_upwards [self_mem_nhdsWithin] with h hh
    refine Eventually.of_forall fun s => ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    calc volume {t : ℝ | t ∈ Icc 0 (h * tentP ℓ x s) ∧ (s, t) ∈ K₀}
        ≤ volume (Icc 0 (h * tentP ℓ x s)) := measure_mono fun t ht => ht.1
      _ ≤ ENNReal.ofReal h := by
        rw [Real.volume_Icc, sub_zero]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_right (mem_Ioi.1 hh).le (tentP_le_one hx hxℓ s))
  · simp [Real.volume_Icc]
  · -- pointwise limit off the frontier
    have hae : ∀ᵐ s : ℝ, s ∈ Icc 0 ℓ → (s, (0 : ℝ)) ∉ frontier K₀ := by
      rw [ae_iff]
      refine measure_mono_null (fun s hs => ?_) hfr
      obtain ⟨h1, h2⟩ := Classical.not_imp.1 hs
      exact ⟨h1, not_not.1 h2⟩
    refine (ae_restrict_iff' measurableSet_Icc).2 (hae.mono fun s hs hsI => ?_)
    obtain ⟨ε, hε, hcase⟩ := slice_dichotomy (hs hsI)
    have hτ0 : 0 ≤ tentP ℓ x s := tentP_nonneg hx hxℓ hsI
    have hτ1 : tentP ℓ x s ≤ 1 := tentP_le_one hx hxℓ s
    -- for `0 < h < ε` the slice lies in `{s} × (-ε, ε)`
    have hsmall : ∀ h : ℝ, h ∈ Ioo 0 ε → ∀ t ∈ Icc 0 (h * tentP ℓ x s), |t| < ε := by
      intro h hh t ht
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((mul_le_of_le_one_right hh.1.le hτ1).trans_lt hh.2)
    rcases hcase with ⟨hin, hK⟩ | ⟨hout, hK⟩
    · rw [indicator_of_mem (show s ∈ {s : ℝ | (s, (0 : ℝ)) ∈ K₀} from hin)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hε] with h hh
      have hset : {t : ℝ | t ∈ Icc 0 (h * tentP ℓ x s) ∧ (s, t) ∈ K₀} =
          Icc 0 (h * tentP ℓ x s) :=
        Set.ext fun t => ⟨fun ht => ht.1, fun ht => ⟨ht, hK t (hsmall h hh t ht)⟩⟩
      rw [hset, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_div_of_pos hh.1,
        mul_div_cancel_left₀ _ hh.1.ne']
    · rw [indicator_of_notMem (show s ∉ {s : ℝ | (s, (0 : ℝ)) ∈ K₀} from hout)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hε] with h hh
      have hset : {t : ℝ | t ∈ Icc 0 (h * tentP ℓ x s) ∧ (s, t) ∈ K₀} = ∅ :=
        Set.eq_empty_of_forall_notMem fun t ht => hK t (hsmall h hh t ht.1) ht.2
      rw [hset, measure_empty, ENNReal.zero_div]

/-! ### A linear lower bound for `a(x,h)` -/

lemma div_le_tentP {x s : ℝ} (hx : 0 < x) (hxℓ : x < ℓ) (hs0 : 0 ≤ s) (hs : s ≤ ℓ / 2) :
    s / ℓ ≤ tentP ℓ x s := by
  unfold tentP
  split_ifs with h
  · exact div_le_div_of_nonneg_left hs0 hx hxℓ.le
  · push Not at h
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg hs0 hx.le]

/-- If `(0,0)` is an interior point of `K₀`, then `a(x,h) ≥ c h` for `0 < x < ℓ`, `0 < h < ℓ`
(a rectangle near `(0,0)` lies in the triangle `triP ℓ (x, h δ/ℓ)` and in `K₀`). -/
theorem exists_aP_ge (hℓ : 0 < ℓ) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ interior K₀) :
    ∃ c > 0, ∀ x h : ℝ, 0 < x → x < ℓ → 0 < h → h < ℓ →
      ENNReal.ofReal (c * h) ≤ aP K₀ ℓ (x, h) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  set δ := min ε ℓ / 2 with hδ
  have hmin : 0 < min ε ℓ := lt_min hε hℓ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ < ε := by have := min_le_left ε ℓ; linarith
  have hδℓ : δ ≤ ℓ / 2 := by have := min_le_right ε ℓ; linarith
  refine ⟨δ ^ 3 / (4 * ℓ ^ 2), by positivity, fun x h hx hxℓ hh hhℓ => ?_⟩
  set h' := h * δ / ℓ with hh'def
  have hh' : 0 < h' := by positivity
  have hh'h : h' ≤ h := by
    rw [hh'def, div_le_iff₀ hℓ]
    nlinarith
  have hh'δ : h' < δ := by
    rw [hh'def, div_lt_iff₀ hℓ]
    nlinarith
  set w := h' * δ / (2 * ℓ) with hw
  have hwh' : w ≤ h' := by
    rw [hw, div_le_iff₀ (by positivity)]
    nlinarith
  have hR : Icc (δ / 2) δ ×ˢ Icc 0 w ⊆ triP ℓ (x, h') ∩ K₀ := by
    rintro ⟨s, t⟩ ⟨⟨hs1, hs2⟩, ⟨ht1, ht2⟩⟩
    have hτ : δ / (2 * ℓ) ≤ tentP ℓ x s :=
      calc δ / (2 * ℓ) = (δ / 2) / ℓ := by ring
        _ ≤ s / ℓ := div_le_div_of_nonneg_right hs1 hℓ.le
        _ ≤ tentP ℓ x s := div_le_tentP hx hxℓ (by linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · rw [triP_eq_slices hx hxℓ hh']
      refine ⟨by linarith, by linarith, ht1, ?_⟩
      calc t ≤ w := ht2
        _ = h' * (δ / (2 * ℓ)) := by rw [hw]; ring
        _ ≤ h' * tentP ℓ x s := mul_le_mul_of_nonneg_left hτ hh'.le
    · apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
        sub_zero, abs_of_nonneg (by linarith), abs_of_nonneg ht1]
      exact ⟨by linarith, by linarith⟩
  calc ENNReal.ofReal (δ ^ 3 / (4 * ℓ ^ 2) * h)
      = volume (Icc (δ / 2) δ ×ˢ Icc 0 w) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by linarith)]
        congr 1
        rw [hw, hh'def]
        field_simp
        ring
    _ ≤ aP K₀ ℓ (x, h') := measure_mono hR
    _ ≤ aP K₀ ℓ (x, h) := aP_mono hx hxℓ hh' hh'h

/-! ### `(1 - a_n)^(n-3) → e^{-b}` -/

theorem tendsto_one_sub_pow_exp {a : ℕ → ℝ≥0∞} (hfin : ∀ n, a n ≠ ⊤) {b : ℝ}
    (h : Tendsto (fun n => ((n - 3 : ℕ) : ℝ) * (a n).toReal) atTop (𝓝 b)) :
    Tendsto (fun n => (1 - a n) ^ (n - 3)) atTop (𝓝 (ENNReal.ofReal (Real.exp (-b)))) := by
  rw [← tendsto_add_atTop_iff_nat 3]
  have hk : Tendsto (fun k : ℕ => (k : ℝ) * (a (k + 3)).toReal) atTop (𝓝 b) := by
    have := (tendsto_add_atTop_iff_nat 3).2 h
    simpa only [Nat.add_sub_cancel] using this
  have hR := Real.tendsto_one_add_pow_exp_of_tendsto
    (g := fun k : ℕ => -(a (k + 3)).toReal) (by simpa only [mul_neg] using hk.neg)
  have h0 : Tendsto (fun k : ℕ => (a (k + 3)).toReal) atTop (𝓝 0) := by
    refine (hk.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk1
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
  refine (ENNReal.tendsto_ofReal hR).congr' ?_
  filter_upwards [h0.eventually_lt_const one_pos] with k hk1
  simp only [Nat.add_sub_cancel]
  rw [ENNReal.ofReal_pow (by linarith), ← sub_eq_add_neg,
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (hfin _)]

/-! ### The substituted integrand -/

/-- The integrand of the upper half (`h > 0`) after the substitution `h = Y / N`,
`N = n - 2`: `1[(x, Y/N) ∈ L ∩ K₀, Y/N > 0] (1 - a(x, Y/N))^(n-3)`. -/
noncomputable def flatG (K₀ : Set (ℝ × ℝ)) (ℓ : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  (lensP ℓ ∩ K₀ ∩ {q : ℝ × ℝ | 0 < q.2}).indicator (fun q => (1 - aP K₀ ℓ q) ^ (n - 3))
    (p.1, p.2 / ((n - 2 : ℕ) : ℝ))

lemma measurableSet_upper (hK₀ : MeasurableSet K₀) (ℓ : ℝ) :
    MeasurableSet (lensP ℓ ∩ K₀ ∩ {q : ℝ × ℝ | 0 < q.2}) :=
  ((measurableSet_lensP ℓ).inter hK₀).inter (measurableSet_lt measurable_const measurable_snd)

theorem measurable_flatG (hK₀ : MeasurableSet K₀) (ℓ : ℝ) (n : ℕ) :
    Measurable (flatG K₀ ℓ n) :=
  (((measurable_const.sub (measurable_aP hK₀ ℓ)).pow_const _).indicator
    (measurableSet_upper hK₀ ℓ)).comp (measurable_fst.prodMk (measurable_snd.div_const _))

lemma flatG_eq_zero (hℓ : 0 < ℓ) {x : ℝ} (hx : x ∉ Ioo 0 ℓ) (n : ℕ) (Y : ℝ) :
    flatG K₀ ℓ n (x, Y) = 0 := by
  refine indicator_of_notMem (fun hq => hx ?_) _
  have := lensP_bounds hℓ hq.1.1
  exact ⟨this.1, this.2.1⟩

open scoped Classical in
/-- Pointwise limit of the substituted integrand. -/
theorem tendsto_flatG {x : ℝ} (hx : 0 < x) (hxℓ : x < ℓ)
    (hxf : (x, (0 : ℝ)) ∉ frontier K₀) {A : ℝ≥0∞} (hAt : A ≠ ⊤)
    (hA : Tendsto (fun h => aP K₀ ℓ (x, h) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 A)) (Y : ℝ) :
    Tendsto (fun n => flatG K₀ ℓ n (x, Y)) atTop
      (𝓝 (if 0 < Y ∧ (x, (0 : ℝ)) ∈ K₀ then ENNReal.ofReal (Real.exp (-(A.toReal * Y)))
        else 0)) := by
  have hN : Tendsto (fun n : ℕ => ((n - 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 2)
  have hY0 : Tendsto (fun n : ℕ => Y / ((n - 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  by_cases hY : 0 < Y
  swap
  · rw [if_neg fun h => hY h.1]
    refine tendsto_const_nhds.congr fun n => (indicator_of_notMem (fun hq => ?_) _).symm
    have : Y / ((n - 2 : ℕ) : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.1 hY) (Nat.cast_nonneg _)
    exact absurd hq.2 (not_lt.2 this)
  obtain ⟨ε, hε, hcase⟩ := slice_dichotomy hxf
  have hev : ∀ᶠ n : ℕ in atTop, |Y / ((n - 2 : ℕ) : ℝ)| < ε ∧ 0 < Y / ((n - 2 : ℕ) : ℝ) ∧
      (x, Y / ((n - 2 : ℕ) : ℝ)) ∈ lensP ℓ := by
    filter_upwards [(hY0.abs).eventually_lt_const (by simpa using hε),
      hN.eventually_gt_atTop 0, hY0.eventually (eventually_mem_lensP hx hxℓ)] with n h1 h2 h3
    exact ⟨h1, div_pos hY h2, h3⟩
  rcases hcase with ⟨hin, hK⟩ | ⟨hout, hK⟩
  · rw [if_pos ⟨hY, hin⟩]
    have hY0' : Tendsto (fun n : ℕ => Y / ((n - 2 : ℕ) : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hY0, by
        filter_upwards [hN.eventually_gt_atTop 0] with n hn using div_pos hY hn⟩
    have hr := (ENNReal.tendsto_toReal hAt).comp (hA.comp hY0')
    have hq : Tendsto (fun n : ℕ => ((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => 1 - (((n - 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hN)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      have h32 : ((n - 3 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) - 1 := by
        rw [show n - 2 = (n - 3) + 1 by omega]; push_cast; ring
      have hpos : ((n - 2 : ℕ) : ℝ) ≠ 0 := by
        have : 0 < n - 2 := by omega
        positivity
      rw [h32]
      field_simp
    have hlim := (hq.const_mul Y).mul hr
    rw [mul_one, mul_comm] at hlim
    have hseq : Tendsto (fun n => (1 - aP K₀ ℓ (x, Y / ((n - 2 : ℕ) : ℝ))) ^ (n - 3)) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-(A.toReal * Y))))) := by
      refine tendsto_one_sub_pow_exp (fun n => (aP_lt_top _ _ _).ne) (hlim.congr' ?_)
      filter_upwards [hN.eventually_gt_atTop 0] with n hn
      simp only [Function.comp_apply]
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (div_pos hY hn).le]
      field_simp
    refine hseq.congr' ?_
    filter_upwards [hev] with n hn
    exact (indicator_of_mem (show (x, Y / ((n - 2 : ℕ) : ℝ)) ∈
      lensP ℓ ∩ K₀ ∩ {q : ℝ × ℝ | 0 < q.2} from ⟨⟨hn.2.2, hK _ hn.1⟩, hn.2.1⟩)
      (fun q => (1 - aP K₀ ℓ q) ^ (n - 3))).symm
  · rw [if_neg fun h => hout h.2]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    exact (indicator_of_notMem (fun hq => hK _ hn.1 hq.1.2) _).symm

/-- The domination `flatG ≤ 1[Y > 0] e^{-cY/2}` from `a(x,h) ≥ c h`. -/
theorem flatG_le (hℓ : 0 < ℓ) {c : ℝ} (hc : 0 < c)
    (hge : ∀ x h : ℝ, 0 < x → x < ℓ → 0 < h → h < ℓ → ENNReal.ofReal (c * h) ≤ aP K₀ ℓ (x, h))
    {n : ℕ} (hn : 4 ≤ n) (p : ℝ × ℝ) :
    flatG K₀ ℓ n p ≤
      (Ioi (0 : ℝ)).indicator (fun Y => ENNReal.ofReal (Real.exp (-(c / 2 * Y)))) p.2 := by
  unfold flatG
  by_cases hq : (p.1, p.2 / ((n - 2 : ℕ) : ℝ)) ∈ lensP ℓ ∩ K₀ ∩ {q : ℝ × ℝ | 0 < q.2}
  · rw [indicator_of_mem hq]
    obtain ⟨⟨hL, -⟩, hpos⟩ := hq
    have hb := lensP_bounds hℓ hL
    have hN : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
      have : 0 < n - 2 := by omega
      exact_mod_cast this
    simp only [mem_ofPred_eq] at hpos hb
    have hY : 0 < p.2 := (div_pos_iff_of_pos_right hN).1 hpos
    rw [indicator_of_mem (show p.2 ∈ Ioi 0 from hY)]
    have ha := hge p.1 _ hb.1 hb.2.1 hpos (abs_lt.1 hb.2.2).2
    have h2 := natSub_two_le hn
    calc (1 - aP K₀ ℓ (p.1, p.2 / ((n - 2 : ℕ) : ℝ))) ^ (n - 3)
        ≤ (1 - ENNReal.ofReal (c * (p.2 / ((n - 2 : ℕ) : ℝ)))) ^ (n - 3) :=
          pow_le_pow_left₀ zero_le (tsub_le_tsub_left ha 1) _
      _ ≤ ENNReal.ofReal (Real.exp (-((n - 3 : ℕ) : ℝ) *
            (ENNReal.ofReal (c * (p.2 / ((n - 2 : ℕ) : ℝ)))).toReal)) :=
          one_sub_pow_le_exp _ _
      _ ≤ ENNReal.ofReal (Real.exp (-(c / 2 * p.2))) := by
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.2
          rw [ENNReal.toReal_ofReal (by positivity), neg_mul, neg_le_neg_iff,
            show ((n - 3 : ℕ) : ℝ) * (c * (p.2 / ((n - 2 : ℕ) : ℝ))) =
              (c * p.2) * (((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) by ring]
          have h12 : (1 : ℝ) / 2 ≤ ((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ two_pos hN]
            linarith
          nlinarith [mul_le_mul_of_nonneg_left h12 (mul_pos hc hY).le]
  · rw [indicator_of_notMem hq]
    exact zero_le

/-! ### `∫_0^∞ e^{-bY} dY = 1/b` -/

theorem lintegral_Ioi_exp_neg {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ Y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(b * Y))) = (ENNReal.ofReal b)⁻¹ := by
  rcases hb.eq_or_lt with rfl | hb
  · simp
  · simp_rw [← neg_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) 0)
      (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi (by linarith) 0,
      mul_zero, Real.exp_zero, neg_div_neg_eq, one_div, ENNReal.ofReal_inv_of_pos hb]

end KHoles
