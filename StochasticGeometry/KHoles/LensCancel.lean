/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.LensCancelRem

/-!
# Cancellation of the perimeter terms: the expansion of the lens term

Proof of the expansion of `D_L(n)` in the remark on the cancellation of the perimeter terms in
the follow-up paper on holes in random point sets (in preparation)
("Proof of the expansion of `D_L(n)`"), from a refined distance law taken as a hypothesis:
if `Pr[ℓ ≤ s] = π s² - a s³ + R(s)` with `|R(s)| ≤ C min(s⁴, s³)`, then
`D_L(n) = (8π²/3) n - (9/2) √(2π) c₂ a √n + O(ln n)` (`DL_expand_of_pairLaw`).
With `a = (2/3) per(K)` this is the paper's `(8π²/3) n - 3√(2π) c₂ per(K) √n + O(ln n)`.

As in `LensBounds.lean`, `D_L(n) = 3 binom(n,3) · 4 ∫_0^1 ∫_0^{√3/2} (1-t)^(n-3) φ'(v) P(t,v) dv dt`
with `P(t,v) = Pr[ℓ² ≤ 2t/v]`, and the three terms of the distance law give

* `π s²`: exactly `(8π²/3) n` (`lensMain_eq`);
* `a s³`, `s³ = 2√2 t^{3/2} v^{-3/2}`: exactly `36√2 a c₂ binom(n,3) B(5/2, n-2)`
  (`lintegral_beta_five_halves`, `lintegral_phiD_rpow`), and
  `|binom(n,3) B(5/2, n-2) - (√π/8) √n| ≤ 1` (`choose_mul_beta_sub_le`), by the Gautschi-type
  bounds `1/x ≤ (Γ(x)/Γ(x+1/2))² ≤ (x+1/2)/x²` from the log-convexity of `Γ`
  (`Gamma_ratio_sq_bounds`) instead of the expansion `B(5/2,N) = (3√π/4) N^{-5/2}(1 + O(1/N))`;
* the remainder: with `φ'(v) ≤ 4v`, the part `v ≥ 2t` (`s ≤ 1`, bound `s⁴`) gives at most
  `16 t² ln(1/t)` and the part `v < 2t` (bound `s³`) gives `32 t²`; then
  `ln(1/t) ≤ ln n + 1/(nt)` reduces the `t`-integral to `B(3, n-2)` and `B(2, n-2)/n`
  (`lintegral_beta_three`, `lintegral_beta_two`), so the remainder is `O(ln n)`.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace KHoles

/-! ### The cubic term -/

/-- The cubic term of `D_L(n)`: exactly `36√2 a c₂ binom(n,3) B(5/2, n-2)`. -/
lemma lensCub_eq {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    3 * (n.choose 3 : ℝ≥0∞) * (4 * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (√3 / 2),
      ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) * ENNReal.ofReal (a * √(2 * t / v) ^ 3)) =
      ENNReal.ofReal (36 * √2 * a * c2 * ((n.choose 3 : ℝ) *
        (Gamma (5 / 2) * Gamma ((n : ℝ) - 2) / Gamma (5 / 2 + ((n : ℝ) - 2))))) := by
  have hc : 0 ≤ a * (2 * √2) := by positivity
  have hsep := lensDbl_sep (F := fun t v => ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) *
      ENNReal.ofReal (a * √(2 * t / v) ^ 3)) (ENNReal.ofReal (a * (2 * √2)))
    (fun t => ENNReal.ofReal (t ^ (3 / 2 : ℝ) * (1 - t) ^ (n - 3)))
    (fun v => ENNReal.ofReal (phiD v * v ^ (-(3 / 2 : ℝ)))) ENNReal.ofReal_ne_top
    (fun _ => ENNReal.ofReal_ne_top)
    (by rw [lintegral_phiD_rpow]; exact ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.ofNat_ne_top two_ne_zero) lintegral_c2_ne_top)
    fun t ht v hv => by
      have ha' : 0 ≤ (1 - t) ^ (n - 3) := pow_nonneg (by linarith [ht.2]) _
      have hp := phiD_nonneg hv.1.le
      have := ht.1
      rw [lensSqrt_cube_eq ht.1 hv.1, ← ENNReal.ofReal_mul hc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
  have h32 : (3 / 2 : ℝ≥0∞) * ENNReal.ofReal c2 = ENNReal.ofReal (3 / 2 * c2) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos two_pos]; simp
  have hB := beta_five_halves_nonneg hn
  rw [hsep, lintegral_beta_five_halves hn, lintegral_phiD_rpow, ← c2_eq, h32,
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (mul_nonneg hc hB),
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
    show (3 : ℝ≥0∞) * (n.choose 3 : ℝ≥0∞) = ENNReal.ofReal (3 * n.choose 3) by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; simp,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-! ### The expansion -/

/-- Additivity of the double integral of `D_L(n)` in the factor `F + G` (`G` measurable). -/
lemma lensDbl_add {n : ℕ} (F G : ℝ → ℝ → ℝ≥0∞) (hG : Measurable (Function.uncurry G)) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (√3 / 2),
        ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) * (F t v + G t v) =
      (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (√3 / 2),
        ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) * F t v) +
      ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (√3 / 2),
        ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) * G t v := by
  have hW : Measurable (Function.uncurry fun t v : ℝ =>
      ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v)) :=
    (((measurable_const.sub measurable_fst).pow_const _).mul
      (measurable_phiD.comp measurable_snd)).ennreal_ofReal
  have hWG : Measurable (Function.uncurry fun t v : ℝ =>
      ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) * G t v) := hW.mul hG
  have hm : Measurable fun t => ∫⁻ v in Ioo (0 : ℝ) (√3 / 2),
      ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v) * G t v := hWG.lintegral_prod_right'
  simp_rw [mul_add]
  rw [← lintegral_add_right _ hm]
  exact lintegral_congr fun t => lintegral_add_right _ (hWG.comp measurable_prodMk_left)

/-- **The expansion of `D_L(n)`**, from a refined distance law
`|Pr[ℓ ≤ s] - (π s² - a s³)| ≤ C min(s⁴, s³)`:
`D_L(n) = (8π²/3) n - (9/2) √(2π) c₂ a √n + O(ln n)`. -/
theorem DL_expand_of_pairLaw {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK1 : volume K = 1) {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hP : ∀ s : ℝ, 0 < s → |(pairLaw K {p | sqDist 1 p.1 p.2 ≤ s ^ 2}).toReal -
      (π * s ^ 2 - a * s ^ 3)| ≤ C * min (s ^ 4) (s ^ 3)) :
    ∃ C' : ℝ, ∀ n : ℕ, 3 ≤ n →
      |(DL K n).toReal - (8 * π ^ 2 / 3 * n - 9 / 2 * √(2 * π) * c2 * a * √n)| ≤
        C' * log n := by
  have hc2 := c2_nonneg
  refine ⟨224 * C + 36 * √2 * a * c2, fun n hn => ?_⟩
  have hlog1 : 1 ≤ log n := by
    rw [le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < n))]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [exp_one_lt_d9]
  set W : ℝ → ℝ → ℝ≥0∞ := fun t v => ENNReal.ofReal ((1 - t) ^ (n - 3) * phiD v)
  set P : ℝ → ℝ → ℝ≥0∞ := fun t v => pairLaw K {p | sqDist 1 p.1 p.2 ≤ 2 * t / v}
  set M : ℝ → ℝ → ℝ≥0∞ := fun t v => ENNReal.ofReal (π * (2 * t / v))
  set Q : ℝ → ℝ → ℝ≥0∞ := fun t v => ENNReal.ofReal (a * √(2 * t / v) ^ 3)
  set R : ℝ → ℝ → ℝ≥0∞ := fun t v =>
    ENNReal.ofReal (C * min (√(2 * t / v) ^ 4) (√(2 * t / v) ^ 3))
  set I : (ℝ → ℝ → ℝ≥0∞) → ℝ≥0∞ := fun F =>
    3 * (n.choose 3 : ℝ≥0∞) * (4 * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (√3 / 2),
      W t v * F t v)
  have hQm : Measurable (Function.uncurry Q) := by
    simp only [Q, Function.uncurry_def]; fun_prop
  have hRm : Measurable (Function.uncurry R) := by
    simp only [R, Function.uncurry_def]; fun_prop
  have hadd : ∀ F G, Measurable (Function.uncurry G) → I (fun t v => F t v + G t v) = I F + I G :=
    fun F G hG => by simp only [I]; rw [lensDbl_add (n := n) F G hG, mul_add, mul_add]
  have hmono : ∀ F G : ℝ → ℝ → ℝ≥0∞, (∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) (√3 / 2),
      F t v ≤ G t v) → I F ≤ I G := fun F G h => by
    exact mul_le_mul_right (mul_le_mul_right
      (lensDbl_mono fun t ht v hv => mul_le_mul_right (h t ht v hv) _) _) _
  -- `D_L(n) = I(P)`, and the three terms
  have hDL : DL K n = I P := by
    simp only [I, W, P]; rw [DL_eq_lintegral_gammaN, lintegral_gammaN_eq]
  have hM : I M = ENNReal.ofReal (8 * π ^ 2 / 3 * n) := lensMain_eq hn
  set Bv := (n.choose 3 : ℝ) *
    (Gamma (5 / 2) * Gamma ((n : ℝ) - 2) / Gamma (5 / 2 + ((n : ℝ) - 2)))
  have hBv0 : 0 ≤ Bv := mul_nonneg (Nat.cast_nonneg _) (beta_five_halves_nonneg hn)
  have hQ : I Q = ENNReal.ofReal (36 * √2 * a * c2 * Bv) := lensCub_eq hn ha
  have hR : I R ≤ ENNReal.ofReal (C * (160 + 64 * log n)) := lensRem_le hn hC
  -- pointwise comparison
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) (√3 / 2),
      M t v ≤ P t v + Q t v + R t v ∧ P t v + Q t v ≤ M t v + R t v := by
    intro t ht v hv
    have hs : 0 < √(2 * t / v) := sqrt_pos.2 (div_pos (by linarith [ht.1]) hv.1)
    have h := hP _ hs
    rw [sq_sqrt (div_pos (by linarith [ht.1]) hv.1).le] at h
    have hPt : P t v ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := pairLaw K univ) ?_ (measure_mono (subset_univ _))
      rw [pairLaw_univ hK1]; exact ENNReal.one_ne_top
    have hm0 : 0 ≤ C * min (√(2 * t / v) ^ 4) (√(2 * t / v) ^ 3) := by positivity
    have hq0 : 0 ≤ a * √(2 * t / v) ^ 3 := by positivity
    have hm0' : 0 ≤ π * (2 * t / v) := by have := ht.1; have := hv.1; positivity
    simp only [M, Q, R]
    rw [← ENNReal.ofReal_toReal hPt, abs_le] at *
    constructor
    · rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hq0,
        ← ENNReal.ofReal_add (by positivity) hm0]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hq0, ← ENNReal.ofReal_add hm0' hm0]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have h1 : I M ≤ I P + I Q + I R := by
    rw [← hadd _ _ hQm, ← hadd _ _ hRm]
    exact hmono _ _ fun t ht v hv => (hpt t ht v hv).1
  have h2 : I P + I Q ≤ I M + I R := by
    rw [← hadd _ _ hQm, ← hadd _ _ hRm]
    exact hmono _ _ fun t ht v hv => (hpt t ht v hv).2
  -- back to real numbers
  have hDLt : I P ≠ ⊤ := hDL ▸ DL_ne_top hK hKm hK1 hn
  have hRt : I R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR
  have hRr : (I R).toReal ≤ C * (160 + 64 * log n) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hR
  rw [hM, hQ] at h1 h2
  have h1' := ENNReal.toReal_mono (by finiteness) h1
  have h2' := ENNReal.toReal_mono (by finiteness) h2
  rw [ENNReal.toReal_add (by finiteness) hRt, ENNReal.toReal_add hDLt ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h1'
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hRt, ENNReal.toReal_add hDLt ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h2'
  have hBv := choose_mul_beta_sub_le hn
  rw [abs_le] at hBv ⊢
  have hcub : 9 / 2 * √(2 * π) * c2 * a * √n = 36 * √2 * a * c2 * (√π / 8 * √n) := by
    rw [sqrt_mul (by norm_num)]; ring
  have hk : 0 ≤ 36 * √2 * a * c2 := by positivity
  rw [hDL, hcub]
  have e1 : 0 ≤ C * (log n - 1) := mul_nonneg hC (by linarith)
  have e2 : 0 ≤ 36 * √2 * a * c2 * (log n - 1) := mul_nonneg hk (by linarith)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hBv.1 hk, mul_le_mul_of_nonneg_left hBv.2 hk]

end KHoles
