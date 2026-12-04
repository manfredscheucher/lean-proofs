/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ExactRep
import KHoles.LensSlice
import KHoles.LensMellin
import KHoles.LensBeta
import KHoles.C2Bound
import KHoles.DistLaw
import KHoles.DistCov

/-!
# The lens term: upper and lower bounds

The proposition on the lens term in Section "The lens term" of the follow-up paper on holes in
random point sets (in preparation), and a cruder lower bound in terms of the diameter. With
`L = sqDist 1 p₁ p₂` (`> 0` a.e.), `m = n - 2`, `Δ` a diameter bound:

* `DL_eq_lintegral_gammaN`: `D_L(n) = 3 binom(n,3) E[γ_n(√L)]` (lens slice lemma,
  `secInt_strip_diff_lens`);
* `lintegral_gammaN_eq` (Tonelli): `E[γ_n(√L)] = 4 ∫_0^1 ∫_0^{√3/2} (1-t)^(n-3) φ'(v)
  P(L ≤ 2t/v) dv dt`. Proof: `φ(2t/L) = ∫ 1[v < 2t/L] φ'(v) dv` (`ofReal_phiL_eq_lintegral`),
  `v < 2t/L ⟺ L v < 2t`, swap the `p`-integral inside (`lintegral_lintegral_swap`), and
  `P(L < a) = P(L ≤ a)` since `{L = a}` is null (`pairLaw_sqDist_eq`);
* `DL_le`: `P(L ≤ s²) ≤ π s²` gives `D_L ≤ 3 binom(n,3) · 4 · 2π B(2,m) · 2π/3 = 8π²n/3`;
* `DL_ge_diam`: `P(L ≤ s²) ≥ min(1, s²/Δ²) ≥ t min(1, 4/(√3Δ²))` for `v < √3/2`, `t < 1`, giving
  `D_L ≥ min(2n, 8n/(√3Δ²))`;
* `DL_ge`: `P(L ≤ s²) ≥ π s² - (2/3) πΔ s³` with `s³ = 2√2 t^(3/2) v^(-3/2)`; the cubic term
  integrates to `(2/3) πΔ 2√2 B(5/2,m) (3/2) c₂`, and `3 binom(n,3) · 4 · B(5/2,m) ≤ 2n √2/√n`
  (`lintegral_beta_five_halves_le`), so `D_L ≥ 8π²n/3 - 8 c₂ πΔ √n` (argued in `ℝ≥0∞` as
  `main ≤ D_L + error`, then `toReal`, using `DL_ne_top`).

The constant identity `3 binom(n,3) · 4 / (m(m+1)) = 2n` is `lensChoose_pref`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-! ### The Tonelli identity -/

/-- The integrand `(p, t, v) ↦ (1 - t)^(n-3) φ'(v) 1[L(p) v < 2 t]` of the Tonelli identity. -/
private noncomputable def lensKer (n : ℕ) (p : (ℝ × ℝ) × (ℝ × ℝ)) (t v : ℝ) : ℝ≥0∞ :=
  {q : (ℝ × ℝ) × (ℝ × ℝ) | sqDist 1 q.1 q.2 * v < 2 * t}.indicator
    (fun _ => ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v)) p

private lemma measurable_lensKer (n : ℕ) :
    Measurable fun x : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × ℝ => lensKer n x.1.1 x.1.2 x.2 := by
  have hs : MeasurableSet {x : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × ℝ |
      sqDist 1 x.1.1.1 x.1.1.2 * x.2 < 2 * x.1.2} :=
    measurableSet_lt ((measurable_sqDist_pair.comp measurable_fst.fst).mul measurable_snd)
      (measurable_const.mul measurable_fst.snd)
  have hf : Measurable fun x : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × ℝ =>
      ENNReal.ofReal ((1 - x.1.2) ^ (n - 3) * phiD x.2) :=
    (((measurable_const.sub measurable_fst.snd).pow_const _).mul
      (measurable_phiD.comp measurable_snd)).ennreal_ofReal
  convert hf.indicator hs using 1
  funext x
  simp only [lensKer, indicator_apply, mem_ofPred_eq]

/-- Pointwise Tonelli representation of `γ_n(√L)` for `L > 0`. -/
private lemma gammaN_eq_lensKer {n : ℕ} {p : (ℝ × ℝ) × (ℝ × ℝ)} (hp : 0 < sqDist 1 p.1 p.2) :
    gammaN n (Real.sqrt (sqDist 1 p.1 p.2)) =
      4 * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2), lensKer n p t v := by
  rw [gammaN, Real.sq_sqrt hp.le]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  have ha : 0 ≤ (1 - t) ^ (n - 3) := pow_nonneg (by linarith [ht.2]) _
  have hu : 0 ≤ 2 * t / sqDist 1 p.1 p.2 := div_nonneg (by linarith [ht.1]) hp.le
  rw [mul_comm, ENNReal.ofReal_mul ha, ofReal_phiL_eq_lintegral hu,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun v _ => ?_)
  have hiff : v < 2 * t / sqDist 1 p.1 p.2 ↔ sqDist 1 p.1 p.2 * v < 2 * t := by
    rw [lt_div_iff₀ hp, mul_comm]
  by_cases h : sqDist 1 p.1 p.2 * v < 2 * t
  · simp [lensKer, h, hiff.2 h, ENNReal.ofReal_mul ha]
  · simp [lensKer, h, mt hiff.1 h]

private lemma pairLaw_mul_lt_eq (K : Set (ℝ × ℝ)) (t : ℝ) {v : ℝ} (hv : 0 < v) :
    pairLaw K {p | sqDist 1 p.1 p.2 * v < 2 * t} =
      pairLaw K {p | sqDist 1 p.1 p.2 ≤ 2 * t / v} := by
  have hset : {p : (ℝ × ℝ) × (ℝ × ℝ) | sqDist 1 p.1 p.2 * v < 2 * t} =
      {p | sqDist 1 p.1 p.2 < 2 * t / v} := by
    ext p; simp only [mem_ofPred_eq, lt_div_iff₀ hv]
  rw [hset]
  refine le_antisymm (measure_mono fun p hp => show sqDist 1 p.1 p.2 ≤ 2 * t / v from le_of_lt hp) ?_
  calc pairLaw K {p | sqDist 1 p.1 p.2 ≤ 2 * t / v}
      ≤ pairLaw K ({p | sqDist 1 p.1 p.2 < 2 * t / v} ∪ {p | sqDist 1 p.1 p.2 = 2 * t / v}) :=
        measure_mono fun p hp =>
          show p ∈ {p | sqDist 1 p.1 p.2 < 2 * t / v} ∪ {p | sqDist 1 p.1 p.2 = 2 * t / v} from
            lt_or_eq_of_le (show sqDist 1 p.1 p.2 ≤ 2 * t / v from hp)
    _ ≤ pairLaw K {p | sqDist 1 p.1 p.2 < 2 * t / v} +
          pairLaw K {p | sqDist 1 p.1 p.2 = 2 * t / v} := measure_union_le _ _
    _ = pairLaw K {p | sqDist 1 p.1 p.2 < 2 * t / v} := by rw [pairLaw_sqDist_eq, add_zero]

theorem DL_eq_lintegral_gammaN (K : Set (ℝ × ℝ)) (n : ℕ) :
    DL K n = 3 * n.choose 3 * ∫⁻ p, gammaN n (Real.sqrt (sqDist 1 p.1 p.2)) ∂pairLaw K := by
  rw [DL]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pairLaw_ne K] with p hp
  exact secInt_strip_diff_lens (sqDist_one_pos hp) n

theorem lintegral_gammaN_eq (K : Set (ℝ × ℝ)) (n : ℕ) :
    ∫⁻ p, gammaN n (Real.sqrt (sqDist 1 p.1 p.2)) ∂pairLaw K =
      4 * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2),
        ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) *
          pairLaw K {p | sqDist 1 p.1 p.2 ≤ 2 * t / v} := by
  have : SFinite (pairLaw K) := by rw [pairLaw_def]; infer_instance
  have hae : ∀ᵐ p ∂pairLaw K, gammaN n (Real.sqrt (sqDist 1 p.1 p.2)) =
      4 * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2), lensKer n p t v := by
    filter_upwards [ae_pairLaw_ne K] with p hp
    exact gammaN_eq_lensKer (sqDist_one_pos hp)
  have hm1 : Measurable (Function.uncurry fun (p : (ℝ × ℝ) × (ℝ × ℝ)) (t : ℝ) =>
      ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2), lensKer n p t v) :=
    (measurable_lensKer n).lintegral_prod_right'
  rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  congr 1
  rw [lintegral_lintegral_swap hm1.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun t _ => ?_)
  have hm := (measurable_lensKer n).comp
    ((measurable_fst.prodMk (measurable_const (a := t))).prodMk measurable_snd)
  rw [lintegral_lintegral_swap (f := fun p v => lensKer n p t v) hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun v hv => ?_)
  have hs : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | sqDist 1 q.1 q.2 * v < 2 * t} :=
    measurableSet_lt (measurable_sqDist_pair.mul_const _) measurable_const
  simp only [lensKer]
  rw [lintegral_indicator_const hs, pairLaw_mul_lt_eq K t hv.1]

/-! ### Separation of the double integrals -/

lemma lensDbl_mono {F G : ℝ → ℝ → ℝ≥0∞}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) (Real.sqrt 3 / 2), F t v ≤ G t v) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2), F t v ≤
      ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2), G t v :=
  setLIntegral_mono' measurableSet_Ioo fun t ht =>
    setLIntegral_mono' measurableSet_Ioo fun v hv => h t ht v hv

/-- A double integral of `c f(t) g(v)` (on the domain) factorises. -/
lemma lensDbl_sep {F : ℝ → ℝ → ℝ≥0∞} (c : ℝ≥0∞) (f g : ℝ → ℝ≥0∞) (hc : c ≠ ⊤)
    (hf : ∀ t, f t ≠ ⊤) (hg : ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2), g v ≠ ⊤)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) (Real.sqrt 3 / 2), F t v = c * f t * g v) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2), F t v =
      c * (∫⁻ t in Ioo (0 : ℝ) 1, f t) * ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2), g v := by
  rw [le_antisymm (lensDbl_mono fun t ht v hv => (h t ht v hv).le)
    (lensDbl_mono fun t ht v hv => (h t ht v hv).ge),
    lintegral_congr fun t => lintegral_const_mul' (c * f t) g (ENNReal.mul_ne_top hc (hf t)),
    lintegral_mul_const' _ _ hg, lintegral_const_mul' _ _ hc]

/-! ### Constants -/

/-- `3 binom(n,3) · 4 / (m (m+1)) = 2 n` for `m = n - 2`. -/
lemma lensChoose_pref {n : ℕ} (hn : 3 ≤ n) :
    3 * (n.choose 3 : ℝ) * 4 / (((n - 2 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) + 1)) = 2 * n := by
  have h1 : n.choose 3 * 3 = n.choose 2 * (n - 2) := Nat.choose_succ_right_eq n 2
  have h2 : n.choose 2 * 2 = n * (n - 1) := by
    have := Nat.choose_succ_right_eq n 1; simpa using this
  have h1' : (n.choose 3 : ℝ) * 3 = n.choose 2 * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : (n.choose 2 : ℝ) * 2 = n * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2
  have e2 : ((n - 2 : ℕ) : ℝ) = n - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have e1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [e2] at h1' ⊢
  rw [e1] at h2'
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_eq_iff (by nlinarith)]
  linear_combination 4 * h1' + 2 * ((n : ℝ) - 2) * h2'

lemma lensPref_ofReal {n : ℕ} (hn : 3 ≤ n) {x y z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    3 * (n.choose 3 : ℝ≥0∞) * (4 * (ENNReal.ofReal x *
      ENNReal.ofReal (z / (((n - 2 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) + 1))) * ENNReal.ofReal y)) =
      ENNReal.ofReal (2 * n * x * z * y) := by
  have hD : 0 ≤ z / (((n - 2 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) + 1)) := by positivity
  rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul (mul_nonneg hx hD),
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
    show (3 : ℝ≥0∞) * (n.choose 3 : ℝ≥0∞) = ENNReal.ofReal (3 * n.choose 3) by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; simp,
    ← ENNReal.ofReal_mul (by positivity), ← lensChoose_pref hn]
  congr 1
  ring

/-- `(√(2t/v))³ = 2√2 t^(3/2) v^(-3/2)`. -/
lemma lensSqrt_cube_eq {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    Real.sqrt (2 * t / v) ^ 3 = 2 * Real.sqrt 2 * (t ^ (3 / 2 : ℝ) * v ^ (-(3 / 2 : ℝ))) := by
  have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  have ht' : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
    rw [h32, Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow]
  have hv' : v ^ (-(3 / 2 : ℝ)) = (v * Real.sqrt v)⁻¹ := by
    rw [Real.rpow_neg hv.le, h32, Real.rpow_add hv, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [ht', hv', pow_succ, Real.sq_sqrt (by positivity), Real.sqrt_div (by positivity) v,
    Real.sqrt_mul (by norm_num) t]
  ring

/-- The main term: `3 binom(n,3) · 4 ∫∫ (1-t)^(n-3) φ'(v) · π 2t/v = 8π²n/3`. -/
lemma lensMain_eq {n : ℕ} (hn : 3 ≤ n) :
    3 * (n.choose 3 : ℝ≥0∞) * (4 * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2),
      ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) * ENNReal.ofReal (Real.pi * (2 * t / v))) =
      ENNReal.ofReal (8 * Real.pi ^ 2 / 3 * n) := by
  have hB := lintegral_beta_two (m := n - 2) (by omega)
  rw [show n - 2 - 1 = n - 3 by omega] at hB
  have hI : ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2),
      ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) * ENNReal.ofReal (Real.pi * (2 * t / v)) =
      ENNReal.ofReal (2 * Real.pi) * (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t * (1 - t) ^ (n - 3))) *
        ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2), ENNReal.ofReal (phiD v / v) :=
    lensDbl_sep _ _ _ ENNReal.ofReal_ne_top (fun _ => ENNReal.ofReal_ne_top)
      (by rw [lintegral_phiD_div]; exact ENNReal.ofReal_ne_top) fun t ht v hv => by
        have ha : 0 ≤ (1 - t) ^ (n - 3) := pow_nonneg (by linarith [ht.2]) _
        rw [← ENNReal.ofReal_mul (mul_nonneg ha (phiD_nonneg hv.1.le)),
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
          ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (mul_nonneg ht.1.le ha))]
        congr 1
        ring
  rw [hI, hB, lintegral_phiD_div, lensPref_ofReal hn (by positivity) zero_le_one]
  congr 1
  ring

/-! ### The bounds -/

theorem DL_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K) (hK1 : volume K = 1)
    {n : ℕ} (hn : 3 ≤ n) : DL K n ≤ ENNReal.ofReal (8 * Real.pi ^ 2 / 3 * n) := by
  rw [← lensMain_eq hn, DL_eq_lintegral_gammaN, lintegral_gammaN_eq]
  refine mul_le_mul_right (mul_le_mul_right (lensDbl_mono fun t ht v hv => mul_le_mul_right ?_ _) _) _
  have h := pairLaw_le_le hK1 (Real.sqrt (2 * t / v))
  rwa [Real.sq_sqrt (div_pos (by linarith [ht.1]) hv.1).le] at h

theorem DL_ge_diam {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK1 : volume K = 1) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ : DiamLE K Δ) {n : ℕ} (hn : 3 ≤ n) :
    ENNReal.ofReal (min (2 * n) (8 * n / (Real.sqrt 3 * Δ ^ 2))) ≤ DL K n := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hM0 : 0 ≤ min 1 (4 / (Real.sqrt 3 * Δ ^ 2)) := le_min zero_le_one (by positivity)
  have hB := lintegral_beta_two (m := n - 2) (by omega)
  rw [show n - 2 - 1 = n - 3 by omega] at hB
  have hI : ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2),
      ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) *
        ENNReal.ofReal (t * min 1 (4 / (Real.sqrt 3 * Δ ^ 2))) =
      ENNReal.ofReal (min 1 (4 / (Real.sqrt 3 * Δ ^ 2))) *
        (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t * (1 - t) ^ (n - 3))) *
        ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2), ENNReal.ofReal (phiD v) :=
    lensDbl_sep _ _ _ ENNReal.ofReal_ne_top (fun _ => ENNReal.ofReal_ne_top)
      (by rw [lintegral_phiD]; exact ENNReal.one_ne_top) fun t ht v hv => by
        have ha : 0 ≤ (1 - t) ^ (n - 3) := pow_nonneg (by linarith [ht.2]) _
        rw [← ENNReal.ofReal_mul (mul_nonneg ha (phiD_nonneg hv.1.le)), ← ENNReal.ofReal_mul hM0,
          ← ENNReal.ofReal_mul (mul_nonneg hM0 (mul_nonneg ht.1.le ha))]
        congr 1
        ring
  have hval : ENNReal.ofReal (min (2 * n) (8 * n / (Real.sqrt 3 * Δ ^ 2))) =
      3 * (n.choose 3 : ℝ≥0∞) * (4 * ∫⁻ t in Ioo (0 : ℝ) 1,
        ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2), ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) *
          ENNReal.ofReal (t * min 1 (4 / (Real.sqrt 3 * Δ ^ 2)))) := by
    rw [hI, hB, lintegral_phiD, ← ENNReal.ofReal_one, lensPref_ofReal hn hM0 zero_le_one,
      mul_one, mul_one, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 * n), mul_one]
    congr 2
    ring
  rw [hval, DL_eq_lintegral_gammaN, lintegral_gammaN_eq]
  refine mul_le_mul_right (mul_le_mul_right (lensDbl_mono fun t ht v hv => mul_le_mul_right ?_ _) _) _
  have htv : 0 < 2 * t / v := div_pos (by linarith [ht.1]) hv.1
  have h := pairLaw_ge_diam hK hKm hK1 hΔ (Real.sqrt_nonneg (2 * t / v))
  rw [Real.sq_sqrt htv.le] at h
  refine (ENNReal.ofReal_le_ofReal ?_).trans h
  have key : 4 / (Real.sqrt 3 * Δ ^ 2) ≤ 2 / v / Δ ^ 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (mul_pos hv.1 (by positivity))]
    have := mul_lt_mul_of_pos_right (show 2 * v < Real.sqrt 3 by linarith [hv.2])
      (show (0 : ℝ) < 2 * Δ ^ 2 by positivity)
    nlinarith
  refine le_min ((mul_le_of_le_one_right ht.1.le (min_le_left _ _)).trans ht.2.le) ?_
  calc t * min 1 (4 / (Real.sqrt 3 * Δ ^ 2)) ≤ t * (2 / v / Δ ^ 2) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans key) ht.1.le
    _ = 2 * t / v / Δ ^ 2 := by ring

theorem DL_ge {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK1 : volume K = 1) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : DiamLE K Δ) {n : ℕ} (hn : 3 ≤ n) :
    8 * Real.pi ^ 2 / 3 * n - 8 * c2 * (Real.pi * Δ) * Real.sqrt n ≤ (DL K n).toReal := by
  have hB := lintegral_beta_five_halves_le (m := n - 2) (by omega)
  rw [show n - 2 - 1 = n - 3 by omega] at hB
  have hcQ : 0 ≤ 2 / 3 * (Real.pi * Δ) * (2 * Real.sqrt 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le hΔ0)) (by positivity)
  have hE0 : 0 ≤ 8 * c2 * (Real.pi * Δ) * Real.sqrt n :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) c2_nonneg) (mul_nonneg Real.pi_pos.le hΔ0))
      (Real.sqrt_nonneg _)
  have h32 : (3 / 2 : ℝ≥0∞) * ENNReal.ofReal c2 = ENNReal.ofReal (3 / 2 * c2) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos two_pos]; simp
  -- the subtracted term, as a function of `(t, v)`
  have hG : ∀ t, ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2),
      ENNReal.ofReal (2 / 3 * (Real.pi * Δ) * (2 * Real.sqrt 2)) *
        ENNReal.ofReal (t ^ (3 / 2 : ℝ) * (1 - t) ^ (n - 3)) *
        ENNReal.ofReal (phiD v * v ^ (-(3 / 2 : ℝ))) =
      ENNReal.ofReal (2 / 3 * (Real.pi * Δ) * (2 * Real.sqrt 2)) *
        ENNReal.ofReal (t ^ (3 / 2 : ℝ) * (1 - t) ^ (n - 3)) * ENNReal.ofReal (3 / 2 * c2) :=
    fun t => by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
        lintegral_phiD_rpow, ← c2_eq, h32]
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) (Real.sqrt 3 / 2),
      ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) * ENNReal.ofReal (Real.pi * (2 * t / v)) ≤
        ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) *
          pairLaw K {p | sqDist 1 p.1 p.2 ≤ 2 * t / v} +
        ENNReal.ofReal (2 / 3 * (Real.pi * Δ) * (2 * Real.sqrt 2)) *
          ENNReal.ofReal (t ^ (3 / 2 : ℝ) * (1 - t) ^ (n - 3)) *
          ENNReal.ofReal (phiD v * v ^ (-(3 / 2 : ℝ))) := by
    intro t ht v hv
    have ha : 0 ≤ (1 - t) ^ (n - 3) := pow_nonneg (by linarith [ht.2]) _
    have hw : 0 ≤ (1 - t) ^ (n - 3) * phiD v := mul_nonneg ha (phiD_nonneg hv.1.le)
    have htv : 0 < 2 * t / v := div_pos (by linarith [ht.1]) hv.1
    have h := pairLaw_ge_cov hK hKm hK1 hΔ0 hΔ (Real.sqrt_nonneg (2 * t / v))
    rw [Real.sq_sqrt htv.le, lensSqrt_cube_eq ht.1 hv.1] at h
    set Q := 2 / 3 * (Real.pi * Δ) * (2 * Real.sqrt 2 * (t ^ (3 / 2 : ℝ) * v ^ (-(3 / 2 : ℝ))))
    calc ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) * ENNReal.ofReal (Real.pi * (2 * t / v))
        ≤ ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) *
            (ENNReal.ofReal (Real.pi * (2 * t / v) - Q) + ENNReal.ofReal Q) := by
          refine mul_le_mul_right ?_ _
          calc ENNReal.ofReal (Real.pi * (2 * t / v))
              = ENNReal.ofReal (Real.pi * (2 * t / v) - Q + Q) := by rw [sub_add_cancel]
            _ ≤ _ := ENNReal.ofReal_add_le
      _ = ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) *
            ENNReal.ofReal (Real.pi * (2 * t / v) - Q) +
          ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) * ENNReal.ofReal Q := mul_add _ _ _
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_right h _) (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul hcQ, ← ENNReal.ofReal_mul
            (mul_nonneg hcQ (mul_nonneg (Real.rpow_nonneg ht.1.le _) ha))]
          congr 1
          ring
  have hint : ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2),
      ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) * ENNReal.ofReal (Real.pi * (2 * t / v)) ≤
      (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2),
        ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) *
          pairLaw K {p | sqDist 1 p.1 p.2 ≤ 2 * t / v}) +
      ENNReal.ofReal (2 / 3 * (Real.pi * Δ) * (2 * Real.sqrt 2)) *
        (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (3 / 2 : ℝ) * (1 - t) ^ (n - 3))) *
        ENNReal.ofReal (3 / 2 * c2) := by
    have hGv : ∀ t, Measurable fun v : ℝ =>
        ENNReal.ofReal (2 / 3 * (Real.pi * Δ) * (2 * Real.sqrt 2)) *
          ENNReal.ofReal (t ^ (3 / 2 : ℝ) * (1 - t) ^ (n - 3)) *
          ENNReal.ofReal (phiD v * v ^ (-(3 / 2 : ℝ))) := fun t =>
      measurable_const.mul (measurable_phiD.mul (measurable_id.pow_const _)).ennreal_ofReal
    have hGt : Measurable fun t : ℝ =>
        ENNReal.ofReal (2 / 3 * (Real.pi * Δ) * (2 * Real.sqrt 2)) *
          ENNReal.ofReal (t ^ (3 / 2 : ℝ) * (1 - t) ^ (n - 3)) * ENNReal.ofReal (3 / 2 * c2) :=
      (measurable_const.mul ((measurable_id.pow_const _).mul
        ((measurable_const.sub measurable_id).pow_const _)).ennreal_ofReal).mul_const _
    refine (lensDbl_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_congr fun t => (lintegral_add_right _ (hGv t)).trans (congrArg _ (hG t)),
      lintegral_add_right _ hGt, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hE : 3 * (n.choose 3 : ℝ≥0∞) * (4 * (ENNReal.ofReal (2 / 3 * (Real.pi * Δ) *
      (2 * Real.sqrt 2)) * (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (3 / 2 : ℝ) *
        (1 - t) ^ (n - 3))) * ENNReal.ofReal (3 / 2 * c2))) ≤
      ENNReal.ofReal (8 * c2 * (Real.pi * Δ) * Real.sqrt n) := by
    have hn2 : ((n - 2 : ℕ) : ℝ) + 2 = n := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right hB _) _) _)
      _).trans (le_of_eq ?_)
    rw [show Real.sqrt 2 / (((n - 2 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) + 1) *
        Real.sqrt (((n - 2 : ℕ) : ℝ) + 2)) = Real.sqrt 2 / Real.sqrt (((n - 2 : ℕ) : ℝ) + 2) /
          (((n - 2 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) + 1)) by rw [div_div, mul_comm (Real.sqrt _)],
      lensPref_ofReal hn hcQ (by positivity), hn2]
    congr 1
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc 2 * (n : ℝ) * (2 / 3 * (Real.pi * Δ) * (2 * Real.sqrt 2)) *
          (Real.sqrt 2 / Real.sqrt n) * (3 / 2 * c2)
        = 4 * (Real.sqrt 2 * Real.sqrt 2) * (n / Real.sqrt n) * (Real.pi * Δ) * c2 := by ring
      _ = 8 * c2 * (Real.pi * Δ) * Real.sqrt n := by rw [h2, Real.div_sqrt]; ring
  have key : ENNReal.ofReal (8 * Real.pi ^ 2 / 3 * n) ≤
      DL K n + ENNReal.ofReal (8 * c2 * (Real.pi * Δ) * Real.sqrt n) := by
    rw [← lensMain_eq hn, DL_eq_lintegral_gammaN, lintegral_gammaN_eq]
    calc _ ≤ 3 * (n.choose 3 : ℝ≥0∞) * (4 * ((∫⁻ t in Ioo (0 : ℝ) 1,
          ∫⁻ v in Ioo (0 : ℝ) (Real.sqrt 3 / 2), ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) *
            pairLaw K {p | sqDist 1 p.1 p.2 ≤ 2 * t / v}) +
          ENNReal.ofReal (2 / 3 * (Real.pi * Δ) * (2 * Real.sqrt 2)) *
            (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (3 / 2 : ℝ) * (1 - t) ^ (n - 3))) *
            ENNReal.ofReal (3 / 2 * c2))) := mul_le_mul_right (mul_le_mul_right hint _) _
      _ = _ := by rw [mul_add, mul_add]
      _ ≤ _ := add_le_add le_rfl hE
  have hDL := DL_ne_top hK hKm hK1 hn
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hDL, ENNReal.ofReal_ne_top⟩) key
  rw [ENNReal.toReal_add hDL ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hE0] at h
  linarith

end KHoles
