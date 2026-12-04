/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.Inradius
import KHoles.BoundaryCalc
import KHoles.BoundaryStrip
import KHoles.ErrDefs
import KHoles.ExactRep
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The boundary term `D_B`

An upper bound on the boundary term `D_B` of the exact formula for the deficit (Section "An
exact formula for the deficit" of the follow-up paper on holes in random point sets (in
preparation)): for a convex open `K` with `volume K = 1` and Euclidean diameter at most `Δ`,
`D_B(n) ≤ 256 π Δ n (n - 1) / (n - 2)^(3/2) ≤ 512 √π Δ n (n - 1) / (n - 2)^(3/2)`.

With `N = n - 2`, `ℓ = |p₁ p₂|`, `q_t = p₁ + t (p₂ - p₁)`, `d = inrad K`:

* `secInt_diff_pairPre_le`: the integrand of `D_B` is `≤ 4/N ∫₀¹ exp(-N ℓ d(q_t)/2) dt`;
* `lintegral_bE_le`: for fixed `t`, the shear `(p₁, p₂) ↦ (q_t, p₂ - p₁)` and Tonelli give
  `E[exp(-N ℓ d(q_t)/2)] ≤ ∫_K ψ_t(d(q)) dq` (`lintegral_v_le`: the `v`-integral is at most
  `ψ_t(d) = min (32/(N² d²)) (4/(N t (1-t)))`), and `lintegral_q_le` bounds this by
  `128 Δ N^(-3/2) / √(t (1-t))`;
* `DB_le_pi`: integrating `1/√(t(1-t))` over `(0,1)` gives `π`, and `3 binom(n,3) · 4/N = 2 n (n-1)`;
* `DB_le`: `256 π ≤ 512 √π` (`π ≤ 4`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KHoles

/-! ### The `v`-integral for fixed `q` and `t` -/

/-- For `q ∈ K` and `t ∈ (0,1)`, the integral over `v` with `q - t v, q + (1-t) v ∈ K` of
`exp(-N |v| d(q) / 2)` is at most `min (32/(N² d²)) (4/(N t (1-t)))`; it vanishes for `q ∉ K`. -/
lemma lintegral_v_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKo : IsOpen K) {Δ : ℝ}
    (hΔ : DiamLE K Δ) {N t : ℝ} (hN : 0 < N) (ht0 : 0 < t) (ht1 : t < 1) (q : ℝ × ℝ) :
    ∫⁻ v, {v : ℝ × ℝ | q - t • v ∈ K ∧ q + (1 - t) • v ∈ K}.indicator
        (fun v => ENNReal.ofReal (Real.exp (-(N * eucDist 0 v * (inrad K q).toReal / 2)))) v ≤
      K.indicator (fun q => min (ENNReal.ofReal (32 / N ^ 2) / inrad K q ^ 2)
        (ENNReal.ofReal (4 / (N * t * (1 - t))))) q := by
  by_cases hq : q ∈ K
  swap
  · have h0 : ∀ v, {v : ℝ × ℝ | q - t • v ∈ K ∧ q + (1 - t) • v ∈ K}.indicator
        (fun v => ENNReal.ofReal (Real.exp (-(N * eucDist 0 v * (inrad K q).toReal / 2)))) v =
          0 := by
      intro v
      refine indicator_of_notMem (fun hv => hq ?_) _
      have := hK hv.1 hv.2 (sub_nonneg.2 ht1.le) ht0.le (by ring)
      convert this using 1
      ext <;> simp <;> ring
    simp [h0]
  rw [indicator_of_mem hq]
  set d0 := inrad K q with hd0
  have hd0pos : 0 < d0 := inrad_pos hKo hq
  have hd0top : d0 < ⊤ := inrad_lt_top hΔ q
  set d := d0.toReal with hd
  have hdpos : 0 < d := ENNReal.toReal_pos hd0pos.ne' hd0top.ne
  have hd0eq : d0 = ENNReal.ofReal d := (ENNReal.ofReal_toReal hd0top.ne).symm
  set a := N * d / 2 with ha
  have hapos : 0 < a := by positivity
  have hF : (fun v : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(N * eucDist 0 v * d / 2)))) =
      fun v => ENNReal.ofReal (Real.exp (-(a * eucDist 0 v))) := by
    funext v; rw [ha]; ring_nf
  rw [hF]
  set S := {v : ℝ × ℝ | q - t • v ∈ K ∧ q + (1 - t) • v ∈ K}
  refine le_min ?_ ?_
  · calc _ ≤ ∫⁻ v, ENNReal.ofReal (Real.exp (-(a * eucDist 0 v))) :=
          lintegral_mono fun v => indicator_le_self _ _ v
      _ ≤ ENNReal.ofReal (8 / a ^ 2) := lintegral_exp_neg_eucDist_le hapos
      _ = ENNReal.ofReal (32 / N ^ 2) / d0 ^ 2 := by
          rw [hd0eq, ← ENNReal.ofReal_pow hdpos.le,
            ← ENNReal.ofReal_div_of_pos (by positivity), ha]
          congr 1; field_simp; ring
  · set c := (1 / (1 - t) + 1 / t) * (2 / a) with hc
    have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (r * c)) (𝓝[>] d)
        (𝓝 (ENNReal.ofReal (d * c))) :=
      ((ENNReal.continuous_ofReal.comp (continuous_mul_const c)).tendsto d).mono_left
        nhdsWithin_le_nhds
    have h1t : 0 < 1 - t := by linarith
    have hdc : d * c = 4 / (N * t * (1 - t)) := by
      rw [hc, ha]; field_simp; ring
    rw [← hdc]
    refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr => ?_)
    have hr : d < r := hr
    have hr0 : 0 < r := hdpos.trans hr
    have hlt : inrad K q < ENNReal.ofReal r := by
      show d0 < _
      rw [hd0eq]; exact (ENNReal.ofReal_lt_ofReal_iff hr0).2 hr
    obtain ⟨u, hu, hKu⟩ := exists_halfplane hK hKo hlt
    have hsub : S ⊆ {v : ℝ × ℝ | -r / t ≤ u.1 * v.1 + u.2 * v.2 ∧
        u.1 * v.1 + u.2 * v.2 ≤ r / (1 - t)} := by
      rintro v ⟨h1, h2⟩
      have e1 := hKu _ h1
      have e2 := hKu _ h2
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] at e1 e2
      constructor
      · rw [div_le_iff₀ ht0]; nlinarith
      · rw [le_div_iff₀ h1t]; nlinarith
    calc _ ≤ ∫⁻ v, {v : ℝ × ℝ | -r / t ≤ u.1 * v.1 + u.2 * v.2 ∧
            u.1 * v.1 + u.2 * v.2 ≤ r / (1 - t)}.indicator
              (fun v => ENNReal.ofReal (Real.exp (-(a * eucDist 0 v)))) v :=
          lintegral_mono fun v => indicator_le_indicator_of_subset hsub (fun _ => bot_le) v
      _ ≤ ENNReal.ofReal ((r / (1 - t) - -r / t) * (2 / a)) := lintegral_slab_exp_le hapos hu _ _
      _ = ENNReal.ofReal (r * c) := by rw [hc]; congr 1; ring

/-! ### The `q`-integral -/

/-- `∫_K ψ_t(d(q)) dq ≤ 128 Δ N^(-3/2) / √(t (1-t))`. -/
lemma lintegral_q_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKo : IsOpen K) {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ : DiamLE K Δ) {N t : ℝ} (hN : 0 < N) (ht0 : 0 < t) (ht1 : t < 1) :
    ∫⁻ q in K, min (ENNReal.ofReal (32 / N ^ 2) / inrad K q ^ 2)
        (ENNReal.ofReal (4 / (N * t * (1 - t)))) ≤
      ENNReal.ofReal (128 * Δ / (N * Real.sqrt N)) *
        ENNReal.ofReal (1 / Real.sqrt (t * (1 - t))) := by
  have hψ : Antitone fun x : ℝ≥0∞ => min (ENNReal.ofReal (32 / N ^ 2) / x ^ 2)
      (ENNReal.ofReal (4 / (N * t * (1 - t)))) := fun x y hxy =>
    min_le_min (ENNReal.div_le_div_left (pow_le_pow_left₀ bot_le hxy 2) _) le_rfl
  have h1t : 0 < 1 - t := by linarith
  have hs : 0 < t * (1 - t) := mul_pos ht0 h1t
  have hA : 0 < 32 / N ^ 2 := by positivity
  have hc : 0 < 4 / (N * t * (1 - t)) := by positivity
  refine (lintegral_inrad_le hK hKo hΔ0 hΔ hψ).trans ?_
  refine (mul_le_mul_right (lintegral_min_div_sq_le hA hc) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  have key : 32 / N ^ 2 * (4 / (N * t * (1 - t))) =
      (8 * Real.sqrt 2 / (N * Real.sqrt N * Real.sqrt (t * (1 - t)))) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hN.le,
      Real.sq_sqrt hs.le]
    field_simp
    ring
  rw [key, Real.sqrt_sq (by positivity),
    show 4 * Real.sqrt 2 * Δ * (2 * (8 * Real.sqrt 2 / (N * Real.sqrt N *
      Real.sqrt (t * (1 - t))))) = 64 * (Real.sqrt 2 * Real.sqrt 2) * Δ /
        (N * Real.sqrt N * Real.sqrt (t * (1 - t))) by ring,
    Real.mul_self_sqrt (by norm_num)]
  ring

/-! ### The shear -/

/-- The integrand of the strip estimate, as a function of the pair `p` and of `t`. -/
noncomputable def bE (K : Set (ℝ × ℝ)) (N : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(N * eucDist p.1 p.2 * (inrad K (p.1 + t • (p.2 - p.1))).toReal / 2)))

/-- The same integrand in the coordinates `z = (q_t, p₂ - p₁)`, restricted to `p₁, p₂ ∈ K`. -/
noncomputable def bF (K : Set (ℝ × ℝ)) (N t : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ :=
  {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1 - t • z.2 ∈ K ∧ z.1 + (1 - t) • z.2 ∈ K}.indicator
    (fun z => ENNReal.ofReal (Real.exp (-(N * eucDist 0 z.2 * (inrad K z.1).toReal / 2)))) z

lemma bF_mk (K : Set (ℝ × ℝ)) (N t : ℝ) (q v : ℝ × ℝ) :
    bF K N t (q, v) = {v : ℝ × ℝ | q - t • v ∈ K ∧ q + (1 - t) • v ∈ K}.indicator
      (fun v => ENNReal.ofReal (Real.exp (-(N * eucDist 0 v * (inrad K q).toReal / 2)))) v :=
  rfl

lemma measurable_bE (K : Set (ℝ × ℝ)) (N : ℝ) : Measurable (Function.uncurry (bE K N)) := by
  have := measurable_inrad K
  show Measurable fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => bE K N x.1 x.2
  unfold bE eucDist sqDist
  fun_prop

lemma measurable_bF {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) (N t : ℝ) :
    Measurable (bF K N t) := by
  have := measurable_inrad K
  refine Measurable.indicator ?_ ((hKm.preimage (by fun_prop)).inter (hKm.preimage (by fun_prop)))
  unfold eucDist sqDist
  fun_prop

lemma eucDist_zero_sub_eq (a b : ℝ × ℝ) : eucDist 0 (b - a) = eucDist a b := by
  unfold eucDist sqDist
  congr 1
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
  ring

lemma indicator_bE_eq (K : Set (ℝ × ℝ)) (N t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    (K ×ˢ K).indicator (fun p => bE K N p t) p =
      bF K N t (p.1 + t • (p.2 - p.1), p.2 - p.1) := by
  have h1 : p.1 + t • (p.2 - p.1) - t • (p.2 - p.1) = p.1 := add_sub_cancel_right _ _
  have h2 : p.1 + t • (p.2 - p.1) + (1 - t) • (p.2 - p.1) = p.2 := by
    ext <;> simp <;> ring
  rw [bF_mk]
  by_cases hp : p ∈ K ×ˢ K
  · rw [indicator_of_mem hp, indicator_of_mem (show _ ∈ {v : ℝ × ℝ | _ ∧ _} by
      rw [mem_ofPred_eq, h1, h2]; exact hp), bE, eucDist_zero_sub_eq]
  · rw [indicator_of_notMem hp, indicator_of_notMem (show _ ∉ {v : ℝ × ℝ | _ ∧ _} by
      rw [mem_ofPred_eq, h1, h2]; exact hp)]

/-- For fixed `t ∈ (0,1)`: `E[exp(-N ℓ d(q_t)/2)] ≤ 128 Δ N^(-3/2) / √(t (1-t))`. -/
lemma lintegral_bE_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKo : IsOpen K) {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ : DiamLE K Δ) {N t : ℝ} (hN : 0 < N) (ht0 : 0 < t) (ht1 : t < 1) :
    ∫⁻ p, bE K N p t ∂pairLaw K ≤ ENNReal.ofReal (128 * Δ / (N * Real.sqrt N)) *
      ENNReal.ofReal (1 / Real.sqrt (t * (1 - t))) := by
  have hKm := hKo.measurableSet
  have hF := measurable_bF hKm N t
  calc ∫⁻ p, bE K N p t ∂pairLaw K = ∫⁻ p, (K ×ˢ K).indicator (fun p => bE K N p t) p := by
        rw [lintegral_indicator (hKm.prod hKm), pairLaw_def, Measure.prod_restrict,
          ← Measure.volume_eq_prod]
    _ = ∫⁻ z, bF K N t z := by
        simp_rw [indicator_bE_eq]; exact lintegral_comp_shear t hF
    _ = ∫⁻ q, ∫⁻ v, bF K N t (q, v) := by
        rw [Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), lintegral_prod _ hF.aemeasurable]
    _ ≤ ∫⁻ q, K.indicator (fun q => min (ENNReal.ofReal (32 / N ^ 2) / inrad K q ^ 2)
          (ENNReal.ofReal (4 / (N * t * (1 - t))))) q := by
        refine lintegral_mono fun q => ?_
        simp only [bF_mk]
        exact lintegral_v_le hK hKo hΔ hN ht0 ht1 q
    _ = ∫⁻ q in K, min (ENNReal.ofReal (32 / N ^ 2) / inrad K q ^ 2)
          (ENNReal.ofReal (4 / (N * t * (1 - t)))) := lintegral_indicator hKm _
    _ ≤ _ := lintegral_q_le hK hKo hΔ0 hΔ hN ht0 ht1

/-! ### The boundary term -/

theorem DB_le_pi {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKo : IsOpen K)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : DiamLE K Δ) {n : ℕ} (hn : 3 ≤ n) :
    DB K n ≤ ENNReal.ofReal (256 * Real.pi * Δ * (n * (n - 1)) /
      ((n : ℝ) - 2) ^ (3 / 2 : ℝ)) := by
  set N : ℝ := ((n - 3 : ℕ) : ℝ) + 1 with hNdef
  have hN : 0 < N := by positivity
  have hNn : N = (n : ℝ) - 2 := by rw [hNdef, Nat.cast_sub hn]; push_cast; ring
  set C := ENNReal.ofReal (128 * Δ / (N * Real.sqrt N)) with hC
  have h1 : DB K n ≤ 3 * n.choose 3 * ∫⁻ p, 4 / (((n - 3 : ℕ) : ℝ≥0∞) + 1) *
      (∫⁻ t in Ioo (0 : ℝ) 1, bE K N p t) ∂pairLaw K := by
    unfold DB
    refine mul_le_mul_right (lintegral_mono_ae ((ae_pairLaw_ne K).mono fun p hp => ?_)) _
    exact secInt_diff_pairPre_le K hp (n - 3)
  have : SFinite (pairLaw K) := by rw [pairLaw_def]; infer_instance
  have h2 : ∫⁻ p, 4 / (((n - 3 : ℕ) : ℝ≥0∞) + 1) *
      (∫⁻ t in Ioo (0 : ℝ) 1, bE K N p t) ∂pairLaw K =
      4 / (((n - 3 : ℕ) : ℝ≥0∞) + 1) * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ p, bE K N p t ∂pairLaw K := by
    rw [lintegral_const_mul' _ _ (ENNReal.div_ne_top ENNReal.ofNat_ne_top (by positivity)),
      lintegral_lintegral_swap (measurable_bE K N).aemeasurable]
  have h3 : ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ p, bE K N p t ∂pairLaw K ≤ C * ENNReal.ofReal Real.pi := by
    rw [← lintegral_inv_sqrt_mul_one_sub, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
    exact lintegral_bE_le hK hKo hΔ0 hΔ hN ht.1 ht.2
  have e4 : (4 : ℝ≥0∞) * (n.choose 2 : ℝ≥0∞) = ENNReal.ofReal (4 * (n.choose 2 : ℝ)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have hr : ((n : ℝ) - 2) ^ (3 / 2 : ℝ) = N * Real.sqrt N := by
    rw [← hNn, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hN, Real.rpow_one,
      Real.sqrt_eq_rpow]
  calc DB K n ≤ 3 * n.choose 3 * (4 / (((n - 3 : ℕ) : ℝ≥0∞) + 1) *
        (C * ENNReal.ofReal Real.pi)) := by
        rw [h2] at h1; exact h1.trans (mul_le_mul_right (mul_le_mul_right h3 _) _)
    _ = 4 * (n.choose 2 : ℝ≥0∞) * (C * ENNReal.ofReal Real.pi) := by
        rw [← mul_assoc, three_choose_mul_div hn]
    _ = ENNReal.ofReal (256 * Real.pi * Δ * (n * (n - 1)) / ((n : ℝ) - 2) ^ (3 / 2 : ℝ)) := by
        rw [e4, hC, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Nat.cast_choose_two, hr]
        ring

theorem DB_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKo : IsOpen K) (hK1 : volume K = 1)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : DiamLE K Δ) {n : ℕ} (hn : 3 ≤ n) :
    DB K n ≤ ENNReal.ofReal (512 * Real.sqrt Real.pi * Δ * (n * (n - 1)) /
      ((n : ℝ) - 2) ^ (3 / 2 : ℝ)) := by
  refine (DB_le_pi hK hKo hΔ0 hΔ hn).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : 0 ≤ Δ * (n * (n - 1)) / ((n : ℝ) - 2) ^ (3 / 2 : ℝ) :=
    div_nonneg (mul_nonneg hΔ0 (mul_nonneg (by linarith) (by linarith)))
      (Real.rpow_nonneg (by linarith) _)
  have hpi : 256 * Real.pi ≤ 512 * Real.sqrt Real.pi := by
    have h1 : Real.sqrt Real.pi ≤ 2 := by
      calc Real.sqrt Real.pi ≤ Real.sqrt (2 ^ 2) :=
            Real.sqrt_le_sqrt (Real.pi_le_four.trans (by norm_num))
        _ = 2 := Real.sqrt_sq (by norm_num)
    have h2 := Real.mul_self_sqrt Real.pi_pos.le
    nlinarith [Real.sqrt_nonneg Real.pi]
  calc 256 * Real.pi * Δ * (n * (n - 1)) / ((n : ℝ) - 2) ^ (3 / 2 : ℝ) =
        (256 * Real.pi) * (Δ * (n * (n - 1)) / ((n : ℝ) - 2) ^ (3 / 2 : ℝ)) := by ring
    _ ≤ (512 * Real.sqrt Real.pi) * (Δ * (n * (n - 1)) / ((n : ℝ) - 2) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hpi hX
    _ = _ := by ring

end KHoles
