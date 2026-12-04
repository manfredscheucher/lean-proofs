/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.SmoothGeom
import KHoles.SmoothModel

/-!
# Smooth bodies: the limit of `z^{1/3} Ψ_K(z)`

For the proof of the theorem on smooth bodies in Section "Smooth bodies" of the follow-up paper
on holes in random point sets (in preparation) (the local asymptotics of `P_φ` and `a_φ`,
paragraph "The model", parts (I)–(III) of the proof). `K = bodyOf f` for a smooth support
function `f`; the chord direction `θ` (see `SmoothGeom.lean`) has outer normal `u_φ`,
`φ = θ + π/2`, and `ρ = ρ(θ + π/2)`.

* Local asymptotics: `a(t)/t² → 1/(8ρ)` (`tendsto_endA_div_sq`, via `c(a(t)) = t`,
  `cDepth_endA_eq`) and `P(x)/x^{3/2} → (2/3)√(8ρ) = (4√2/3)ρ^{1/2}` for the cap area
  `P(x) = ∫_0^x c` (`tendsto_cap_div`); `P(w²Y_w)/w³ → (2/3)√(8ρ) (Y₀)_+^{3/2}` if `Y_w → Y₀`
  (`tendsto_scaled_three_halves`, the paper's uniform convergence on compact sets).
* The substitution `z = w³`, `h = w²H` (the paper's `h = z^{2/3}H`):
  `w ψ_θ(w³) = ∫_0^∞ gW w H dH` with `gW w H = Λ_θ(w²H, 2w/H)/(wH)³`
  (`mul_psiEnd_eq_integral_gW`); `gW w H → modelInt ρ H` as `w → 0⁺` (`tendsto_gW`, part (I)).
* The majorant (`abs_gW_bound`, uniform in `θ` and `0 < w ≤ 1`): `|gW| ≤ A`, and
  `|gW| ≤ B H^{-3/2}` for `H > R`. The cases are those of the paper: (III) `h > η` by
  `|Λ| ≤ 2hμ` (instead of `|Λ| ≤ 1`, so that no area normalisation is needed); (II) `h ≤ η`,
  `a > 2η` by the Lipschitz bound, which only occurs for `H < 2/τ`, `τ = √(8ρ₋η) ≤ c(2η)`;
  (I) `h ≤ η`, `a ≤ 2η` by bound (iii), split at `h = a/2`. Here `η = d₀/4`,
  `d₀ = ρ₋²/(2ρ₊)`. In the paper, the contributions of (II) and (III) are shown to vanish
  separately; here all three parts go into one dominated convergence in `H`.
* Results: `tendsto_psiEnd_smooth` (`z^{1/3} ψ_θ(z) → M ρ(θ+π/2)^{2/3}`), `bound_psiEnd_smooth`,
  `tendsto_PsiK_smooth` (`z^{1/3} Ψ_K(z) → M ap(K)`, dominated convergence in `θ`), and
  `bound_PsiK_smooth`.
-/

open MeasureTheory Set Real Filter Topology

namespace KHoles

/-- Rescaled limit of a function with `P(x) ~ L x^{3/2}` as `x → 0⁺` and `P = 0` on `(-∞, 0]`:
`P(w² Y_w)/w³ → L (Y_0)_+^{3/2}` if `Y_w → Y_0`. -/
lemma tendsto_scaled_three_halves {P : ℝ → ℝ} {L : ℝ} (hP0 : ∀ x ≤ 0, P x = 0)
    (hP : Tendsto (fun x => P x / x ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 L)) {Y : ℝ → ℝ} {Y0 : ℝ}
    (hY : Tendsto Y (𝓝[>] 0) (𝓝 Y0)) :
    Tendsto (fun w => P (w ^ 2 * Y w) / w ^ 3) (𝓝[>] 0) (𝓝 (L * max Y0 0 ^ (3 / 2 : ℝ))) := by
  set Q : ℝ → ℝ := fun x => P x / x ^ (3 / 2 : ℝ) with hQ
  have key : ∀ w : ℝ, 0 < w →
      P (w ^ 2 * Y w) / w ^ 3 = Q (w ^ 2 * max (Y w) 0) * max (Y w) 0 ^ (3 / 2 : ℝ) := by
    intro w hw
    rcases le_or_gt (Y w) 0 with hy | hy
    · rw [max_eq_right hy, hP0 _ (mul_nonpos_of_nonneg_of_nonpos (by positivity) hy),
        zero_rpow (by norm_num), mul_zero, zero_div]
    · rw [max_eq_left hy.le, hQ]
      dsimp only
      have hw2 : (w ^ 2) ^ (3 / 2 : ℝ) = w ^ 3 := by
        rw [← rpow_natCast, ← rpow_mul hw.le]; norm_num
      rw [mul_rpow (by positivity) hy.le, hw2]
      have : 0 < Y w ^ (3 / 2 : ℝ) := rpow_pos_of_pos hy _
      field_simp
  have hmax : Tendsto (fun w => max (Y w) 0) (𝓝[>] 0) (𝓝 (max Y0 0)) :=
    hY.max tendsto_const_nhds
  have hpow : Tendsto (fun w => max (Y w) 0 ^ (3 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 (max Y0 0 ^ (3 / 2 : ℝ))) := hmax.rpow_const (Or.inr (by norm_num))
  have hx0 : Tendsto (fun w : ℝ => w ^ 2 * max (Y w) 0) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun w : ℝ => w ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    simpa using h2.mul hmax
  have hev : (fun w => Q (w ^ 2 * max (Y w) 0) * max (Y w) 0 ^ (3 / 2 : ℝ)) =ᶠ[𝓝[>] 0]
      fun w => P (w ^ 2 * Y w) / w ^ 3 := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (key w hw).symm
  refine Tendsto.congr' hev ?_
  rcases lt_or_ge 0 Y0 with hY0 | hY0
  · have hxw : Tendsto (fun w : ℝ => w ^ 2 * max (Y w) 0) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hx0, ?_⟩
      filter_upwards [self_mem_nhdsWithin, hY.eventually (lt_mem_nhds hY0)] with w hw hyw
      have hw' : 0 < w := hw
      show 0 < w ^ 2 * max (Y w) 0
      rw [max_eq_left hyw.le]
      positivity
    exact (hP.comp hxw).mul hpow
  · rw [max_eq_right hY0, zero_rpow (by norm_num), mul_zero]
    have hpow0 : Tendsto (fun w => max (Y w) 0 ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have := hpow
      rwa [max_eq_right hY0, zero_rpow (by norm_num)] at this
    -- `Q` is bounded near `0`
    obtain ⟨δ, hδ, hQδ⟩ := Metric.tendsto_nhdsWithin_nhds.1 hP 1 one_pos
    have hbd : ∀ᶠ w in 𝓝[>] (0 : ℝ), ‖Q (w ^ 2 * max (Y w) 0)‖ ≤ |L| + 1 := by
      filter_upwards [hx0.eventually (Metric.ball_mem_nhds 0 hδ)] with w hw
      set x := w ^ 2 * max (Y w) 0
      rcases le_or_gt x 0 with hx | hx
      · rw [hQ]
        dsimp only
        rw [hP0 x hx, zero_div, norm_zero]
        positivity
      · have := hQδ hx (by simpa using hw)
        rw [Real.dist_eq] at this
        rw [Real.norm_eq_abs]
        calc |Q x| = |(Q x - L) + L| := by ring_nf
          _ ≤ |Q x - L| + |L| := abs_add_le _ _
          _ ≤ |L| + 1 := by linarith
    have := hpow0.zero_mul_isBoundedUnder_le (g := fun w => Q (w ^ 2 * max (Y w) 0))
      ⟨|L| + 1, hbd⟩
    simpa [mul_comm] using this

/-- If `c(x) ~ √(kx)` as `x → 0⁺`, then `∫_0^x c ~ (2/3)√k x^{3/2}`. -/
lemma tendsto_integral_div_rpow {c : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hc : Tendsto (fun x => c x / √(k * x)) (𝓝[>] 0) (𝓝 1))
    (hi : ∀ x, IntervalIntegrable c volume 0 x) :
    Tendsto (fun x => (∫ u in (0 : ℝ)..x, c u) / x ^ (3 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 (2 / 3 * √k)) := by
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  have hroot : ∀ x, 0 ≤ x → ∫ u in (0 : ℝ)..x, √(k * u) = 2 / 3 * √k * x ^ (3 / 2 : ℝ) := by
    intro x hx
    have e : ∫ u in (0 : ℝ)..x, √(k * u) = ∫ u in (0 : ℝ)..x, √k * u ^ (1 / 2 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hx] at hu
      rw [Real.sqrt_mul hk.le, Real.sqrt_eq_rpow u]
    rw [e, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
      zero_rpow (by norm_num)]
    norm_num
    ring
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcδ⟩ := Metric.tendsto_nhdsWithin_nhds.1 hc (ε / √k) (div_pos hε hsk)
  refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
  have hx : 0 < x := hx
  rw [Real.dist_eq, abs_sub_lt_iff] at hxδ
  have hpt : ∀ u ∈ Ioc 0 x, |c u - √(k * u)| ≤ ε / √k * √(k * u) := by
    intro u hu
    have hku : 0 < √(k * u) := Real.sqrt_pos.2 (mul_pos hk hu.1)
    have := hcδ hu.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; linarith [hu.2])
    rw [Real.dist_eq, div_sub_one hku.ne', abs_div, abs_of_pos hku, div_lt_iff₀ hku] at this
    exact this.le
  have hint : |(∫ u in (0 : ℝ)..x, c u) - ∫ u in (0 : ℝ)..x, √(k * u)| ≤
      ε / √k * (2 / 3 * √k * x ^ (3 / 2 : ℝ)) := by
    have hsq : IntervalIntegrable (fun u => √(k * u)) volume 0 x :=
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hi x) hsq, ← hroot x hx.le,
      ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hx.le
      (ae_of_all _ fun u hu => ?_) (hsq.const_mul (ε / √k))
    rw [Real.norm_eq_abs]
    exact hpt u hu
  have hxp : 0 < x ^ (3 / 2 : ℝ) := rpow_pos_of_pos hx _
  rw [hroot x hx.le] at hint
  have e : (∫ u in (0 : ℝ)..x, c u) / x ^ (3 / 2 : ℝ) - 2 / 3 * √k =
      ((∫ u in (0 : ℝ)..x, c u) - 2 / 3 * √k * x ^ (3 / 2 : ℝ)) / x ^ (3 / 2 : ℝ) := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hxp, div_lt_iff₀ hxp]
  calc _ ≤ ε / √k * (2 / 3 * √k * x ^ (3 / 2 : ℝ)) := hint
    _ = 2 / 3 * ε * x ^ (3 / 2 : ℝ) := by field_simp
    _ < ε * x ^ (3 / 2 : ℝ) := by nlinarith

/-! ### The end point `a(t)` near the support line -/

section Smooth

variable {f : ℝ → ℝ} {m M : ℝ}

/-- From the inner rolling disk: `a(t) ≤ t²/(4ρ₋)` for `0 < t ≤ 2ρ₋`. -/
lemma endA_le_sq (hs : SmoothSupport f) (hρm : ∀ φ, m ≤ rhoS f φ) (hρM : ∀ φ, rhoS f φ ≤ M)
    (hm : 0 < m) (θ : ℝ) {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2 * m) :
    endA (bodyOf f) θ t ≤ t ^ 2 / (4 * m) := by
  by_contra hlt
  have h1 := cDepth_lt_of_lt_endA (isCompact_bodyOf f) ht (not_le.1 hlt)
  have h2 := (rolling hs hρm hρM hm.le θ (x := t ^ 2 / (4 * m)) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith)).1
  rw [show 4 * m * (t ^ 2 / (4 * m)) = t ^ 2 by field_simp, Real.sqrt_sq ht.le] at h2
  linarith

/-- From the outer rolling disk: `t² ≤ 8ρ₊ a(t)` if `a(t) ≤ ρ₋`. -/
lemma sq_le_endA (hs : SmoothSupport f) (hρm : ∀ φ, m ≤ rhoS f φ) (hρM : ∀ φ, rhoS f φ ≤ M)
    (hm : 0 < m) (θ : ℝ) {t : ℝ} (ht : 0 < t) (htM : t ≤ chordMax (bodyOf f) θ)
    (ham : endA (bodyOf f) θ t ≤ m) : t ^ 2 ≤ 8 * M * endA (bodyOf f) θ t := by
  have h0 := endA_nonneg (convex_bodyOf f) (isCompact_bodyOf f) ht htM
  have h1 := le_cDepth_endA (convex_bodyOf f) (isCompact_bodyOf f) ht htM
  have h2 := (rolling hs hρm hρM hm.le θ h0 ham).2
  have h3 := pow_le_pow_left₀ ht.le (h1.trans h2) 2
  rwa [Real.sq_sqrt (mul_nonneg (by linarith [(hρm 0).trans (hρM 0)]) h0)] at h3

lemma endA_pos (hs : SmoothSupport f) (θ : ℝ) {t : ℝ} (ht : 0 < t)
    (htM : t ≤ chordMax (bodyOf f) θ) : 0 < endA (bodyOf f) θ t := by
  refine lt_of_le_of_ne (endA_nonneg (convex_bodyOf f) (isCompact_bodyOf f) ht htM) fun h => ?_
  have := le_cDepth_endA (convex_bodyOf f) (isCompact_bodyOf f) ht htM
  rw [← h, cDepth_zero hs] at this
  linarith

/-- `c(a(t)) = t` if `a(t) < width` (continuity of `c` on `[0, width)`). -/
lemma cDepth_endA_eq (hs : SmoothSupport f) (θ : ℝ) {t : ℝ} (ht : 0 < t)
    (htM : t ≤ chordMax (bodyOf f) θ) (hw : endA (bodyOf f) θ t < width (bodyOf f) θ) :
    cDepth (bodyOf f) θ (endA (bodyOf f) θ t) = t := by
  set a := endA (bodyOf f) θ t
  have ha := endA_pos hs θ ht htM
  refine le_antisymm ?_ (le_cDepth_endA (convex_bodyOf f) (isCompact_bodyOf f) ht htM)
  have hc : ContinuousAt (cDepth (bodyOf f) θ) a :=
    (continuousOn_cDepth_smooth hs θ).continuousAt (Ico_mem_nhds ha hw)
  refine le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio a))) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (cDepth_lt_of_lt_endA (isCompact_bodyOf f) ht hx).le

/-- Local asymptotics of the end point: `a(t)/t² → 1/(8ρ)` as `t → 0⁺`. -/
lemma tendsto_endA_div_sq (hs : SmoothSupport f) (θ : ℝ) :
    Tendsto (fun t => endA (bodyOf f) θ t / t ^ 2) (𝓝[>] 0)
      (𝓝 (1 / (8 * rhoS f (θ + π / 2)))) := by
  obtain ⟨m, M, hm, hb⟩ := exists_rhoS_bounds hs
  have hρm : ∀ φ, m ≤ rhoS f φ := fun φ => (hb φ).1
  have hρM : ∀ φ, rhoS f φ ≤ M := fun φ => (hb φ).2
  set ρ := rhoS f (θ + π / 2)
  have hρ : 0 < ρ := rhoS_pos hs _
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 2 * m := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith : (0 : ℝ) < 2 * m))] with t h1 h2
    exact ⟨h1, h2⟩
  have hμ : ∀ t, t ≤ 2 * m → t ≤ chordMax (bodyOf f) θ := fun t h =>
    h.trans (two_mul_le_chordMax hs hρm hm.le θ)
  have hwid := two_mul_le_width hs hρm hm.le θ
  -- `a(t) → 0⁺`
  have hsq : Tendsto (fun t : ℝ => t ^ 2 / (4 * m)) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_pow 2).div_const (4 * m)).tendsto (0 : ℝ)
    simpa using this.mono_left nhdsWithin_le_nhds
  have ha : Tendsto (fun t => endA (bodyOf f) θ t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hsq ?_ ?_, ?_⟩
    · filter_upwards [hev] with t ht
      exact (endA_pos hs θ ht.1 (hμ t ht.2)).le
    · filter_upwards [hev] with t ht
      exact endA_le_sq hs hρm hρM hm θ ht.1 ht.2
    · filter_upwards [hev] with t ht
      exact endA_pos hs θ ht.1 (hμ t ht.2)
  have hlim := ((tendsto_cDepth_sq_div hs hρm hρM hm θ).comp ha).const_mul (8 * ρ)
  have hlim' := hlim.inv₀ (by positivity)
  rw [mul_one] at hlim'
  rw [one_div]
  refine hlim'.congr' ?_
  filter_upwards [hev] with t ht
  have hap := endA_pos hs θ ht.1 (hμ t ht.2)
  have hc := cDepth_endA_eq hs θ ht.1 (hμ t ht.2) (by
    have := endA_le_sq hs hρm hρM hm θ ht.1 ht.2
    have : t ^ 2 / (4 * m) ≤ m := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith)
  have alg : ∀ r a t : ℝ, r ≠ 0 → a ≠ 0 → t ≠ 0 →
      (8 * r * (t ^ 2 / (8 * r * a)))⁻¹ = a / t ^ 2 :=
    fun r a t hr ha ht => by field_simp
  simp only [Function.comp_apply]
  rw [hc]
  exact alg _ _ _ hρ.ne' hap.ne' ht.1.ne'

/-- Local asymptotics of the cap area: `P(x)/x^{3/2} → (2/3)√(8ρ)` as `x → 0⁺`. -/
lemma tendsto_cap_div (hs : SmoothSupport f) (θ : ℝ) :
    Tendsto (fun x => (∫ u in (0 : ℝ)..x, cDepth (bodyOf f) θ u) / x ^ (3 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 (2 / 3 * √(8 * rhoS f (θ + π / 2)))) :=
  tendsto_integral_div_rpow (mul_pos (by norm_num) (rhoS_pos hs _))
    (tendsto_cDepth_div_sqrt hs θ)
    fun _ => (integrable_cDepth (isCompact_bodyOf f) θ).intervalIntegrable

end Smooth

/-- The integrand of `z^{1/3} ψ_θ(z)` after the substitution `z = w³`, `h = w² H`:
`Λ_θ(w²H, 2w/H) / (wH)³`. -/
noncomputable def gW (K : Set (ℝ × ℝ)) (θ w H : ℝ) : ℝ :=
  LamK K θ (w ^ 2 * H) (2 * w / H) / (w * H) ^ 3

/-- The substitution `h = w² H`: `w ψ_θ(w³) = ∫_0^∞ gW w H dH`. -/
lemma mul_psiEnd_eq_integral_gW (K : Set (ℝ × ℝ)) (θ : ℝ) {w : ℝ} (hw : 0 < w) :
    w * psiEnd K θ (w ^ 3) = ∫ H in Ioi 0, gW K θ w H := by
  have hsub := integral_comp_mul_left_Ioi (fun h => LamK K θ h (2 * w ^ 3 / h) / h ^ 3) 0
    (pow_pos hw 2)
  rw [mul_zero, smul_eq_mul] at hsub
  have e : ∀ H ∈ Ioi (0 : ℝ), gW K θ w H =
      w ^ 3 * (LamK K θ (w ^ 2 * H) (2 * w ^ 3 / (w ^ 2 * H)) / (w ^ 2 * H) ^ 3) := by
    intro H hH
    have hH : (0 : ℝ) < H := hH
    rw [gW, show 2 * w ^ 3 / (w ^ 2 * H) = 2 * w / H by field_simp]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, hsub, psiEnd]
  field_simp

section Smooth

variable {f : ℝ → ℝ}

/-- The cap area `P(x) = ∫_0^x c` vanishes for `x ≤ 0`. -/
lemma cap_eq_zero (hs : SmoothSupport f) (θ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    ∫ u in (0 : ℝ)..x, cDepth (bodyOf f) θ u = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_ge hx] at hu
  rcases hu.2.lt_or_eq with h | h
  · exact cDepth_eq_zero_of_neg (isCompact_bodyOf f) h
  · rw [h]
    exact cDepth_zero hs θ

/-- Paper, part (I): pointwise limit of the rescaled integrand, the model integrand for a
circle of radius `ρ(θ + π/2)`. -/
lemma tendsto_gW (hs : SmoothSupport f) (θ : ℝ) {H : ℝ} (hH : 0 < H) :
    Tendsto (fun w => gW (bodyOf f) θ w H) (𝓝[>] 0)
      (𝓝 (modelInt (rhoS f (θ + π / 2)) H)) := by
  obtain ⟨m, M, hm, hb⟩ := exists_rhoS_bounds hs
  set K := bodyOf f
  set ρ := rhoS f (θ + π / 2) with hρdef
  have hρ : 0 < ρ := rhoS_pos hs _
  set P : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, cDepth K θ u with hPdef
  set L := 2 / 3 * √(8 * ρ) with hLdef
  set X := 1 / (2 * ρ * H ^ 2) with hXdef
  have hX : 0 < X := by positivity
  have hi : ∀ u v, IntervalIntegrable (cDepth K θ) volume u v := fun _ _ =>
    (integrable_cDepth (isCompact_bodyOf f) θ).intervalIntegrable
  have hP0 : ∀ x ≤ 0, P x = 0 := fun x hx => cap_eq_zero hs θ hx
  have hPl : Tendsto (fun x => P x / x ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 L) := tendsto_cap_div hs θ
  -- `t = 2w/H → 0⁺`
  have ht : Tendsto (fun w : ℝ => 2 * w / H) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (by fun_prop : Continuous fun w : ℝ => 2 * w / H).tendsto 0
      simpa using this.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw : (0 : ℝ) < w := hw
      show 0 < 2 * w / H
      positivity
  -- `a/w² → X`
  set Y : ℝ → ℝ := fun w => endA K θ (2 * w / H) / w ^ 2 with hYdef
  have hY : Tendsto Y (𝓝[>] 0) (𝓝 X) := by
    have h1 := ((tendsto_endA_div_sq hs θ).comp ht).mul_const (4 / H ^ 2)
    rw [show 1 / (8 * ρ) * (4 / H ^ 2) = X by rw [hXdef]; field_simp; ring] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw : (0 : ℝ) < w := hw
    simp only [Function.comp_apply, hYdef]
    field_simp
    ring
  have h1 := tendsto_scaled_three_halves hP0 hPl (hY.add_const H)
  have h2 := tendsto_scaled_three_halves hP0 hPl hY
  have h3 := tendsto_scaled_three_halves hP0 hPl (hY.sub_const H)
  have hlim := ((h1.sub (h2.const_mul 2)).add h3).div_const (H ^ 3)
  have hval : (L * max (X + H) 0 ^ (3 / 2 : ℝ) - 2 * (L * max X 0 ^ (3 / 2 : ℝ)) +
      L * max (X - H) 0 ^ (3 / 2 : ℝ)) / H ^ 3 = modelInt ρ H := by
    have h8 : √8 = 2 * √2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hL : L = 4 * √2 / 3 * ρ ^ (1 / 2 : ℝ) := by
      rw [hLdef, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), h8]
      ring
    rw [modelInt, sdiff32, ← hXdef, max_eq_left (by positivity : (0 : ℝ) ≤ X + H),
      max_eq_left hX.le, hL]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  -- eventually `t ≤ μ`, and `Λ = P(a+h) - 2P(a) + P(a-h)`
  have hμ := two_mul_le_chordMax hs (fun φ => (hb φ).1) hm.le θ
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_nhds_of_tendsto_nhdsWithin ht).eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < 2 * m))]
    with w hw htw
  have hw : (0 : ℝ) < w := hw
  have htw : 2 * w / H ≤ 2 * m := htw
  have htpos : 0 < 2 * w / H := by positivity
  have hP : ∀ x y, P y - P x = ∫ s in x..y, cDepth K θ s := fun x y =>
    intervalIntegral.integral_interval_sub_left (hi 0 y) (hi 0 x)
  have hΛ := ends_Lambda_eq (fun u v => hi u v) hP (endA K θ (2 * w / H)) (w ^ 2 * H)
  rw [gW, LamK, if_pos ⟨htpos, htw.trans hμ⟩, ← hΛ]
  have e : ∀ s : ℝ, w ^ 2 * (Y w + s) = endA K θ (2 * w / H) + w ^ 2 * s := fun s => by
    simp only [hYdef]
    field_simp
  have e0 : w ^ 2 * Y w = endA K θ (2 * w / H) := by
    simp only [hYdef]
    field_simp
  rw [e, e0, sub_eq_add_neg (Y w) H, e]
  field_simp
  ring_nf

end Smooth


section Bound

variable {f : ℝ → ℝ}

lemma rpow_neg_three_halves {H : ℝ} (hH : 0 < H) : H ^ (-(3 / 2) : ℝ) = 1 / √H ^ 3 := by
  rw [rpow_neg hH.le, Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hH.le, one_div]
  norm_num

/-! ### Arithmetic for the cases of `abs_gW_bound` (`h = w²q²`, `t q² = 2w`, `H = q²`). -/

lemma ar_III_A {w q η M μ Λ : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hq : 0 < q) (hη : 0 < η)
    (hM : 0 < M) (hμM : μ ≤ 2 * M) (hηh : η < w ^ 2 * q ^ 2)
    (hΛ : |Λ| ≤ 2 * (w ^ 2 * q ^ 2) * μ) : |Λ| ≤ 4 * M / η ^ 2 * (w * q ^ 2) ^ 3 := by
  have h1 : w ^ 2 * q ^ 2 ≤ w * q ^ 2 := by
    calc w ^ 2 * q ^ 2 = w * (w * q ^ 2) := by ring
      _ ≤ 1 * (w * q ^ 2) := mul_le_mul_of_nonneg_right hw1 (by positivity)
      _ = w * q ^ 2 := one_mul _
  have h2 : η ^ 2 * (w ^ 2 * q ^ 2) ≤ (w * q ^ 2) ^ 3 := by
    calc η ^ 2 * (w ^ 2 * q ^ 2) ≤ (w * q ^ 2) ^ 2 * (w * q ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ hη.le (hηh.le.trans h1) 2) h1 (by positivity)
            (by positivity)
      _ = (w * q ^ 2) ^ 3 := by ring
  have h3 := mul_le_mul_of_nonneg_left hμM (by positivity : (0 : ℝ) ≤ 2 * (w ^ 2 * q ^ 2))
  have h4 : 4 * M * (w ^ 2 * q ^ 2) ≤ 4 * M / η ^ 2 * (w * q ^ 2) ^ 3 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * M)
    linarith
  linarith

lemma ar_III_B {w q η M μ Λ : ℝ} (hw : 0 < w) (hq : 0 < q) (hη : 0 < η)
    (hM : 0 < M) (hμM : μ ≤ 2 * M) (hηh : η < w ^ 2 * q ^ 2)
    (hΛ : |Λ| ≤ 2 * (w ^ 2 * q ^ 2) * μ) : |Λ| ≤ 4 * M / √η * (w * q) ^ 3 := by
  have hsη : 0 < √η := Real.sqrt_pos.2 hη
  have hwq : √η < w * q := by
    rw [show w * q = √((w * q) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt hη.le (by rw [mul_pow]; exact hηh)
  have h2 : (w * q) ^ 2 * √η ≤ (w * q) ^ 3 := by
    calc (w * q) ^ 2 * √η ≤ (w * q) ^ 2 * (w * q) :=
          mul_le_mul_of_nonneg_left hwq.le (sq_nonneg _)
      _ = (w * q) ^ 3 := by ring
  have h3 := mul_le_mul_of_nonneg_left hμM (by positivity : (0 : ℝ) ≤ 2 * (w ^ 2 * q ^ 2))
  have h4 : 4 * M * (w ^ 2 * q ^ 2) ≤ 4 * M / √η * (w * q) ^ 3 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsη]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * M)
    linarith
  linarith

lemma ar_II_A {w q η M μ Λ : ℝ} (hw : 0 < w) (hq : 0 < q) (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμM : μ ≤ 2 * M) (h1 : 2 * w ≤ μ * q ^ 2) (hΛ : |Λ| ≤ (w ^ 2 * q ^ 2) ^ 2 * (μ / η)) :
    |Λ| ≤ 2 * M ^ 2 / η * (w * q ^ 2) ^ 3 := by
  have a1 := mul_le_mul_of_nonneg_right h1 hμ0
  have a2 : μ * μ ≤ 2 * M * (2 * M) := mul_le_mul hμM hμM hμ0 (by linarith)
  have a3 := mul_le_mul_of_nonneg_right a2 (sq_nonneg q)
  have h3 : w * μ ≤ 2 * M ^ 2 * q ^ 2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ w ^ 3 * q ^ 4)
  have e1 : (w ^ 2 * q ^ 2) ^ 2 * (μ / η) = w ^ 3 * q ^ 4 * (w * μ) / η := by ring
  have e2 : 2 * M ^ 2 / η * (w * q ^ 2) ^ 3 = w ^ 3 * q ^ 4 * (2 * M ^ 2 * q ^ 2) / η := by ring
  rw [e1] at hΛ
  rw [e2]
  exact hΛ.trans (div_le_div_of_nonneg_right h4 hη.le)

lemma ar_II_B {w q τ t : ℝ} (hw1 : w ≤ 1) (hq : 0 < q) (hτ : 0 < τ) (htq : t * q ^ 2 = 2 * w)
    (hτt : τ < t) : q ^ 2 < 2 / τ := by
  rw [lt_div_iff₀ hτ]
  have := mul_lt_mul_of_pos_right hτt (by positivity : (0 : ℝ) < q ^ 2)
  linarith

lemma ar_Ia_A {w q M t a Λ : ℝ} (hw : 0 < w) (hq : 0 < q) (ht : 0 < t)
    (ha : 0 < a) (htq : t * q ^ 2 = 2 * w) (hsq : t ^ 2 ≤ 8 * M * a)
    (hΛ : Λ ≤ 2 * (w ^ 2 * q ^ 2) ^ 2 * t / a) : Λ ≤ 8 * M * (w * q ^ 2) ^ 3 := by
  refine hΛ.trans ?_
  rw [div_le_iff₀ ha]
  have e : (w * q ^ 2) ^ 3 * t = 2 * (w ^ 2 * q ^ 2) ^ 2 := by
    rw [show (w * q ^ 2) ^ 3 * t = w ^ 3 * q ^ 4 * (t * q ^ 2) by ring, htq]
    ring
  refine le_of_mul_le_mul_right ?_ ht
  calc 2 * (w ^ 2 * q ^ 2) ^ 2 * t * t = ((w * q ^ 2) ^ 3 * t) * t ^ 2 := by rw [e]; ring
    _ ≤ ((w * q ^ 2) ^ 3 * t) * (8 * M * a) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 8 * M * (w * q ^ 2) ^ 3 * a * t := by ring

lemma ar_Ia_B {w q m t a : ℝ} (hw : 0 < w) (hq : 0 < q) (hm : 0 < m)
    (htq : t * q ^ 2 = 2 * w) (hat : a * (4 * m) ≤ t ^ 2) (hah : w ^ 2 * q ^ 2 ≤ a / 2)
    (hq2 : 1 < q ^ 2) (h2m : 1 < 2 * m * q ^ 2) : False := by
  have e : t ^ 2 * q ^ 4 = 4 * w ^ 2 := by
    rw [show t ^ 2 * q ^ 4 = (t * q ^ 2) ^ 2 by ring, htq]
    ring
  have s0 := mul_le_mul_of_nonneg_left hah (by positivity : (0 : ℝ) ≤ 8 * m)
  have s1 : 8 * m * (w ^ 2 * q ^ 2) ≤ t ^ 2 := by linarith
  have s2 := mul_le_mul_of_nonneg_right s1 (by positivity : (0 : ℝ) ≤ q ^ 4)
  rw [e] at s2
  have s3 : w ^ 2 * (2 * m * q ^ 6) ≤ w ^ 2 * 1 := by linarith
  have s4 := le_of_mul_le_mul_left s3 (by positivity)
  have s5 : q ^ 2 ≤ q ^ 6 := by
    calc q ^ 2 = q ^ 2 * 1 := (mul_one _).symm
      _ ≤ q ^ 2 * (q ^ 2) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hq2.le) (sq_nonneg q)
      _ = q ^ 6 := by ring
  have s6 := mul_le_mul_of_nonneg_left s5 (by positivity : (0 : ℝ) ≤ 2 * m)
  linarith

lemma ar_Ib_A {w q M t a : ℝ} (hw : 0 < w) (hq : 0 < q) (hM : 0 < M)
    (htq : t * q ^ 2 = 2 * w) (hsq : t ^ 2 ≤ 8 * M * a) (hah : a < 2 * (w ^ 2 * q ^ 2)) :
    √(24 * M) * (w * q) ^ 3 ≤ 18 * M * (w * q ^ 2) ^ 3 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ M = s ^ 2 :=
    ⟨√M, Real.sqrt_pos.2 hM, (Real.sq_sqrt hM.le).symm⟩
  have e : t ^ 2 * q ^ 4 = 4 * w ^ 2 := by
    rw [show t ^ 2 * q ^ 4 = (t * q ^ 2) ^ 2 by ring, htq]
    ring
  have s0 := mul_lt_mul_of_pos_left hah (by positivity : (0 : ℝ) < 8 * s ^ 2)
  have s1 : t ^ 2 < 16 * s ^ 2 * (w ^ 2 * q ^ 2) := by linarith
  have s2 := mul_lt_mul_of_pos_right s1 (by positivity : (0 : ℝ) < q ^ 4)
  rw [e] at s2
  have s3 : w ^ 2 * 1 < w ^ 2 * (4 * s ^ 2 * q ^ 6) := by linarith
  have s4 := lt_of_mul_lt_mul_left s3 (by positivity)
  have s5 : 1 < 2 * s * q ^ 3 := by
    by_contra hc
    have hp : 0 ≤ 2 * s * q ^ 3 := by positivity
    have := mul_le_mul (not_lt.1 hc) (not_lt.1 hc) hp zero_le_one
    nlinarith
  have h24 : √(24 * s ^ 2) ≤ 5 * s := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hs.le]
    refine mul_le_mul_of_nonneg_right ?_ hs.le
    rw [show (5 : ℝ) = √(5 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hwq : 0 ≤ (w * q) ^ 3 := by positivity
  have s6 := mul_le_mul_of_nonneg_right h24 hwq
  have s7 := mul_le_mul_of_nonneg_left s5.le (by positivity : (0 : ℝ) ≤ 9 * s * (w * q) ^ 3)
  have e2 : 18 * s ^ 2 * (w * q ^ 2) ^ 3 = 9 * s * (w * q) ^ 3 * (2 * s * q ^ 3) := by ring
  have s8 : 5 * s * (w * q) ^ 3 ≤ 9 * s * (w * q) ^ 3 := by nlinarith
  linarith

lemma ar_Ib_c {w q M a : ℝ} (hM : 0 < M) (hah : a < 2 * (w ^ 2 * q ^ 2)) :
    8 * M * (a + w ^ 2 * q ^ 2) ≤ 24 * M * (w * q) ^ 2 := by
  have := mul_le_mul_of_nonneg_left hah.le (by positivity : (0 : ℝ) ≤ 8 * M)
  nlinarith

lemma le_add_mul_left {x a b X : ℝ} (h : x ≤ a * X) (hb : 0 ≤ b * X) : x ≤ (a + b) * X := by
  rw [add_mul]; linarith

lemma le_add_mul_right {x a b X : ℝ} (h : x ≤ b * X) (ha : 0 ≤ a * X) : x ≤ (a + b) * X := by
  rw [add_mul]; linarith

/-- Paper, parts (I)–(III): the rescaled integrand is bounded, uniformly in `θ` and `w ∈ (0,1]`,
by `A` and, for `H > R`, by `B H^{-3/2}`. -/
lemma abs_gW_bound (hs : SmoothSupport f) : ∃ R A B : ℝ, 1 ≤ R ∧ 0 ≤ A ∧ 0 ≤ B ∧
    ∀ θ w H, 0 < w → w ≤ 1 → 0 < H → |gW (bodyOf f) θ w H| ≤ A ∧
      (R < H → |gW (bodyOf f) θ w H| ≤ B * H ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨m, M, hm, hb⟩ := exists_rhoS_bounds hs
  have hρm : ∀ φ, m ≤ rhoS f φ := fun φ => (hb φ).1
  have hρM : ∀ φ, rhoS f φ ≤ M := fun φ => (hb φ).2
  have hmM : m ≤ M := (hρm 0).trans (hρM 0)
  have hM : 0 < M := hm.trans_le hmM
  set K := bodyOf f
  -- `η = d₀/4`, `τ = √(8ρ₋η) ≤ c(2η)`
  set η := m ^ 2 / (8 * M) with hηdef
  have hη : 0 < η := by positivity
  have hd0 : 4 * η = m ^ 2 / (2 * M) := by rw [hηdef]; field_simp; ring
  have h4η : 4 * η ≤ m := by
    rw [hd0, div_le_iff₀ (by positivity)]
    nlinarith
  set τ := √(4 * m * (2 * η))
  have hτ : 0 < τ := Real.sqrt_pos.2 (by positivity)
  set R := 2 / τ + 1 / m + 1 / (2 * m) + 1 with hRdef
  set A := 4 * M / η ^ 2 + 2 * M ^ 2 / η + 18 * M with hAdef
  set B := 4 * M / √η + √(24 * M) with hBdef
  have hτR : 2 / τ ≤ R := by
    have : 0 ≤ 1 / m + 1 / (2 * m) + 1 := by positivity
    linarith
  have hmR : 1 / m ≤ R := by
    have : 0 ≤ 2 / τ + 1 / (2 * m) + 1 := by positivity
    linarith
  have h2mR : 1 / (2 * m) ≤ R := by
    have : 0 ≤ 2 / τ + 1 / m + 1 := by positivity
    linarith
  have h1R : 1 ≤ R := by
    have : 0 ≤ 2 / τ + 1 / m + 1 / (2 * m) := by positivity
    linarith
  refine ⟨R, A, B, h1R, by positivity, by positivity, fun θ w H hw hw1 hH => ?_⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q, 0 < q ∧ H = q ^ 2 :=
    ⟨√H, Real.sqrt_pos.2 hH, (Real.sq_sqrt hH.le).symm⟩
  rw [rpow_neg_three_halves (by positivity), Real.sqrt_sq hq.le]
  set Λ := LamK K θ (w ^ 2 * q ^ 2) (2 * w / q ^ 2) with hΛdef
  have hgW : gW K θ w (q ^ 2) = Λ / (w * q ^ 2) ^ 3 := rfl
  have hwq : 0 < (w * q ^ 2) ^ 3 := by positivity
  have hX : 0 ≤ (w * q ^ 2) ^ 3 := hwq.le
  have hY : 0 ≤ (w * q) ^ 3 := by positivity
  suffices hΛ : |Λ| ≤ A * (w * q ^ 2) ^ 3 ∧ (R < q ^ 2 → |Λ| ≤ B * (w * q) ^ 3) by
    rw [hgW, abs_div, abs_of_pos hwq, div_le_iff₀ hwq]
    refine ⟨hΛ.1, fun hR => ?_⟩
    rw [div_le_iff₀ hwq]
    calc |Λ| ≤ B * (w * q) ^ 3 := hΛ.2 hR
      _ = B * (1 / q ^ 3) * (w * q ^ 2) ^ 3 := by field_simp
  set μ := chordMax K θ
  have hμ0 : 0 ≤ μ := chordMax_nonneg (isCompact_bodyOf f) θ
  have hμM : μ ≤ 2 * M := chordMax_le hs hρM θ
  set t := 2 * w / q ^ 2 with htdef
  set h := w ^ 2 * q ^ 2 with hhdef
  have ht : 0 < t := by positivity
  have hh : 0 < h := by positivity
  have htq : t * q ^ 2 = 2 * w := by rw [htdef]; field_simp
  have hAX : ∀ x, x ≤ 8 * M * (w * q ^ 2) ^ 3 → x ≤ A * (w * q ^ 2) ^ 3 := fun x hx =>
    le_add_mul_right (hx.trans (mul_le_mul_of_nonneg_right (by linarith) hX)) (by positivity)
  rcases le_or_gt t μ with htμ | htμ
  swap
  · rw [hΛdef, LamK_eq_zero_of_lt htμ, abs_zero]
    exact ⟨by positivity, fun _ => by positivity⟩
  set a := endA K θ t with hadef
  have ha0 : 0 ≤ a := endA_nonneg (convex_bodyOf f) (isCompact_bodyOf f) ht htμ
  rcases lt_or_ge η h with hhη | hhη
  · -- (III) `h > η`: `|Λ| ≤ 2hμ`
    have hΛ := abs_LamK_le_mu (isCompact_bodyOf f) θ hh.le (t := t)
    exact ⟨le_add_mul_left (le_add_mul_left (ar_III_A hw hw1 hq hη hM hμM hhη hΛ)
      (by positivity)) (by positivity),
      fun _ => le_add_mul_left (ar_III_B hw hq hη hM hμM hhη hΛ) (by positivity)⟩
  rcases lt_or_ge (2 * η) a with haη | haη
  · -- (II) `h ≤ η < 2η < a`: Lipschitz bound on `[η, width - η]`
    have hc2 : cDepth K θ (2 * η) < t := cDepth_lt_of_lt_endA (isCompact_bodyOf f) ht haη
    have hτc : τ ≤ cDepth K θ (2 * η) := (rolling hs hρm hρM hm.le θ (by positivity)
      (by linarith)).1
    have haw : a ≤ width K θ - 2 * η := by
      by_contra hlt
      have hle : width K θ - 4 * η ≤ a := by linarith
      have hanti := antitoneOn_cDepth_smooth hs hρm hρM hm θ
      rw [← hd0] at hanti
      have h1 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hle) hle
      have h2 := cDepth_lt_of_lt_endA (isCompact_bodyOf f) ht
        (show width K θ - 4 * η < a by linarith)
      have h3 := le_cDepth_endA (convex_bodyOf f) (isCompact_bodyOf f) ht htμ
      linarith
    have hL := (lipschitzOnWith_cDepth (convex_bodyOf f) (isCompact_bodyOf f)
      (bodyOf_nonempty hs) (θ := θ) hη).mono
      (Icc_subset_Icc (by linarith) (by linarith) : Icc (a - h) (a + h) ⊆ Icc η (width K θ - η))
    have hΛ := abs_LamK_le_lipschitz hh.le hL
    rw [Real.coe_toNNReal _ (div_nonneg hμ0 hη.le)] at hΛ
    have h1 : 2 * w ≤ μ * q ^ 2 := by
      rw [← htq]; exact mul_le_mul_of_nonneg_right htμ (by positivity)
    refine ⟨le_add_mul_left (le_add_mul_right (ar_II_A hw hq hη hμ0 hμM h1 hΛ) (by positivity))
      (by positivity), fun hR => absurd hR (not_lt.2 ?_)⟩
    -- `τ < t = 2w/q²`, so `q² < 2/τ ≤ R`
    exact (ar_II_B hw1 hq hτ htq (hτc.trans_lt hc2)).le.trans hτR
  -- (I) `h ≤ η`, `a ≤ 2η`: `c` is nondecreasing on `(-∞, a+h] ⊆ (-∞, d₀]`
  have hmono : MonotoneOn (cDepth K θ) (Iic (a + h)) :=
    (monotoneOn_cDepth_smooth hs hρm hρM hm θ).mono (Iic_subset_Iic.2 (by rw [← hd0]; linarith))
  have hsq : t ^ 2 ≤ 8 * M * a := sq_le_endA hs hρm hρM hm θ ht htμ (by linarith)
  obtain ⟨hΛ0, hΛh⟩ := LamK_iii_le ht htμ hh.le hmono
  rw [abs_of_nonneg hΛ0]
  rcases le_or_gt h (a / 2) with hha | hha
  · -- (Ia) `h ≤ a/2`: `Λ ≤ 2h²t/a ≤ 8M (wq²)³`; impossible for `q² > R`
    have ha : 0 < a := endA_pos hs θ ht htμ
    have hΛc := LamK_iii_concave (convex_bodyOf f) (isCompact_bodyOf f) ht htμ hmono ha hh.le hha
    refine ⟨hAX _ (ar_Ia_A hw hq ht ha htq hsq hΛc), fun hR => (ar_Ia_B hw hq hm htq ?_ hha
      (h1R.trans_lt hR) ?_).elim⟩
    · -- `t ≤ 2/q² < 2/R ≤ 2ρ₋`, so `a ≤ t²/(4ρ₋)`
      have h2 : 1 < m * q ^ 2 := by
        have := (div_lt_iff₀ hm).1 (hmR.trans_lt hR)
        linarith
      have ht2 : t ≤ 2 * m := by
        have h3 : t * q ^ 2 ≤ 2 := by rw [htq]; linarith
        nlinarith
      have hat := endA_le_sq hs hρm hρM hm θ ht ht2
      rwa [le_div_iff₀ (by positivity)] at hat
    · have := (div_lt_iff₀ (by positivity)).1 (h2mR.trans_lt hR)
      linarith
  · -- (Ib) `a/2 < h`: `Λ ≤ h c(a+h) ≤ h √(24Mh) = √(24M) (wq)³`
    have hah : a < 2 * (w ^ 2 * q ^ 2) := by rw [hhdef] at hha; linarith
    have hc := (rolling hs hρm hρM hm.le θ (x := a + h) (by linarith) (by linarith)).2
    have h1 : cDepth K θ (a + h) ≤ √(24 * M) * (w * q) := by
      calc cDepth K θ (a + h) ≤ √(8 * M * (a + h)) := hc
        _ ≤ √(24 * M * (w * q) ^ 2) := Real.sqrt_le_sqrt (ar_Ib_c hM hah)
        _ = √(24 * M) * (w * q) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hB : Λ ≤ √(24 * M) * (w * q) ^ 3 := by
      calc Λ ≤ h * cDepth K θ (a + h) := hΛh
        _ ≤ h * (√(24 * M) * (w * q)) := mul_le_mul_of_nonneg_left h1 hh.le
        _ = √(24 * M) * (w * q) ^ 3 := by rw [hhdef]; ring
    exact ⟨le_add_mul_right (hB.trans (ar_Ib_A hw hq hM htq hsq hah)) (by positivity),
      fun _ => le_add_mul_right hB (by positivity)⟩

end Bound

/-! ### Dominated convergence -/

section Limit

variable {f : ℝ → ℝ}

/-- The majorant `A` on `(0, R]` and `B H^{-3/2}` on `(R, ∞)`. -/
noncomputable def majW (R A B H : ℝ) : ℝ := if H ≤ R then A else B * H ^ (-(3 / 2) : ℝ)

lemma integrableOn_majW {R : ℝ} (hR : 0 < R) (A B : ℝ) : IntegrableOn (majW R A B) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi hR.le]
  refine IntegrableOn.union ?_ ?_
  · exact (integrableOn_const (C := A) measure_Ioc_lt_top.ne).congr_fun
      (fun H hH => (if_pos hH.2).symm) measurableSet_Ioc
  · have hi : IntegrableOn (fun H : ℝ => B * H ^ (-(3 / 2) : ℝ)) (Ioi R) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hR).const_mul B
    exact hi.congr_fun (fun H hH => (if_neg (not_le.2 hH)).symm) measurableSet_Ioi

lemma measurable_gW {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKc : IsCompact K) (θ w : ℝ) :
    Measurable (gW K θ w) :=
  ((measurable_LamK hK hKc).comp (f := fun H : ℝ => (θ, w ^ 2 * H, 2 * w / H))
    (by fun_prop)).div (by fun_prop)

/-- The uniform majorant of `gW` for `w ∈ (0,1]`. -/
lemma exists_majW (hs : SmoothSupport f) : ∃ R A B : ℝ, 0 < R ∧
    ∀ θ w H, 0 < w → w ≤ 1 → 0 < H → |gW (bodyOf f) θ w H| ≤ majW R A B H := by
  obtain ⟨R, A, B, hR1, -, -, hbd⟩ := abs_gW_bound hs
  refine ⟨R, A, B, by linarith, fun θ w H hw hw1 hH => ?_⟩
  rw [majW]
  split_ifs with hHR
  · exact (hbd θ w H hw hw1 hH).1
  · exact (hbd θ w H hw hw1 hH).2 (not_le.1 hHR)

lemma tendsto_integral_gW (hs : SmoothSupport f) (θ : ℝ) :
    Tendsto (fun w => ∫ H in Ioi 0, gW (bodyOf f) θ w H) (𝓝[>] 0)
      (𝓝 (Mconst * rhoS f (θ + π / 2) ^ (2 / 3 : ℝ))) := by
  obtain ⟨R, A, B, hR, hbd⟩ := exists_majW hs
  rw [← integral_modelInt (rhoS_pos hs _)]
  refine tendsto_integral_filter_of_dominated_convergence (majW R A B)
    (Eventually.of_forall fun w =>
      (measurable_gW (convex_bodyOf f) (isCompact_bodyOf f) θ w).aestronglyMeasurable)
    ?_ (integrableOn_majW hR A B) ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)]
      with w hw hw1
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun H hH => by
      rw [Real.norm_eq_abs]
      exact hbd θ w H hw hw1 hH)
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun H hH => tendsto_gW hs θ hH)

lemma tendsto_rpow_third : Tendsto (fun z : ℝ => z ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).tendsto 0
    rw [zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact rpow_pos_of_pos hz _

lemma rpow_third_pow {z : ℝ} (hz : 0 ≤ z) : (z ^ (1 / 3 : ℝ)) ^ 3 = z := by
  rw [← rpow_natCast, ← rpow_mul hz]
  norm_num

lemma rpow_third_mul_psiEnd (K : Set (ℝ × ℝ)) (θ : ℝ) {z : ℝ} (hz : 0 < z) :
    z ^ (1 / 3 : ℝ) * psiEnd K θ z = ∫ H in Ioi 0, gW K θ (z ^ (1 / 3 : ℝ)) H := by
  rw [← mul_psiEnd_eq_integral_gW K θ (rpow_pos_of_pos hz _), rpow_third_pow hz.le]

/-- The theorem on smooth bodies, proof, parts (I)–(III) for one direction:
`z^{1/3} ψ_θ(z) → M ρ(θ+π/2)^{2/3}` as `z → 0⁺`. -/
theorem tendsto_psiEnd_smooth (hs : SmoothSupport f) (θ : ℝ) :
    Tendsto (fun z => z ^ (1 / 3 : ℝ) * psiEnd (bodyOf f) θ z) (𝓝[>] 0)
      (𝓝 (Mconst * rhoS f (θ + π / 2) ^ (2 / 3 : ℝ))) := by
  refine ((tendsto_integral_gW hs θ).comp tendsto_rpow_third).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (rpow_third_mul_psiEnd _ θ hz).symm

/-- `z^{1/3} ψ_θ(z)` is bounded for `0 < z ≤ 1`, uniformly in `θ`. -/
theorem bound_psiEnd_smooth (hs : SmoothSupport f) :
    ∃ B, ∀ θ, ∀ z ∈ Ioc (0 : ℝ) 1, |z ^ (1 / 3 : ℝ) * psiEnd (bodyOf f) θ z| ≤ B := by
  obtain ⟨R, A, B, hR, hbd⟩ := exists_majW hs
  refine ⟨∫ H in Ioi 0, majW R A B H, fun θ z hz => ?_⟩
  have hw := rpow_pos_of_pos hz.1 (1 / 3 : ℝ)
  have hw1 : z ^ (1 / 3 : ℝ) ≤ 1 := rpow_le_one hz.1.le hz.2 (by norm_num)
  rw [rpow_third_mul_psiEnd _ θ hz.1, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (integrableOn_majW hR A B)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun H hH => by
      rw [Real.norm_eq_abs]
      exact hbd θ _ H hw hw1 hH))

/-- `z^{1/3} Ψ_K(z) → M ap(K)` as `z → 0⁺` (dominated convergence in `θ`). -/
theorem tendsto_PsiK_smooth (hs : SmoothSupport f) :
    Tendsto (fun z => z ^ (1 / 3 : ℝ) * PsiK (bodyOf f) z) (𝓝[>] 0) (𝓝 (Mconst * affPerim f)) := by
  obtain ⟨C, hC⟩ := bound_psiEnd_smooth hs
  rw [← integral_rhoS_shift hs, ← integral_const_mul]
  refine (tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun z => (((measurable_psiEnd (convex_bodyOf f) (isCompact_bodyOf f)).comp
      (f := fun θ : ℝ => (θ, z)) (by fun_prop)).const_mul _).aestronglyMeasurable) ?_
    (integrableOn_const (C := C) measure_Ioo_lt_top.ne)
    (ae_of_all _ fun θ => tendsto_psiEnd_smooth hs θ)).congr' ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)]
      with z hz hz1
    exact ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs]
      exact hC θ z ⟨hz, hz1⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [PsiK_eq_psiEnd (convex_bodyOf f) (isCompact_bodyOf f) hz, integral_const_mul]
    rfl

/-- `z^{1/3} Ψ_K(z)` is bounded for `0 < z ≤ 1`. -/
theorem bound_PsiK_smooth (hs : SmoothSupport f) :
    ∃ B, ∀ z ∈ Ioc (0 : ℝ) 1, |z ^ (1 / 3 : ℝ) * PsiK (bodyOf f) z| ≤ B := by
  obtain ⟨C, hC⟩ := bound_psiEnd_smooth hs
  refine ⟨C * volume.real (Ioo (-π) π), fun z hz => ?_⟩
  rw [PsiK_eq_psiEnd (convex_bodyOf f) (isCompact_bodyOf f) hz.1, ← integral_const_mul,
    ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun θ _ => by
    rw [Real.norm_eq_abs]
    exact hC θ z hz

end Limit

end KHoles
