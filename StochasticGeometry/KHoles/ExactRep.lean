/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ErrDefs
import KHoles.Exchange
import KHoles.PairScaling
import KHoles.TriangleArea
import KHoles.ThreeTies
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The exact Valtr-type representation for 3-holes

The exact formula for the deficit (Section "An exact formula for the deficit" of the follow-up
paper on holes in random point sets (in preparation)). For a convex measurable `K` with
`volume K = 1` and `n ≥ 3`:

* `lens_subset`, `lens_inter_pairPre_subset_strip`: the lens lies over `0 < x < 1`, and the
  part of the lens inside `K` lies in the strip `L |y| ≤ 2` (the triangle has area `≤ 1`);
* `secInt_strip`: the strip integral is `L ∫_S w = 4 / (N + 1)`;
* `pairSection_three_eq`: for `p₁ ≠ p₂` the section of `diamProb` at `(p₁, p₂)` is
  `secInt N L (lens ∩ pairPre K p₁ p₂)` (substitution `r = pairMap p₁ p₂ 1 w`, Jacobian `L`;
  the line `w.2 = 0`, where convex independence fails, is null);
* `EH_three_eq`: `EH_3 = 3 binom(n,3) E[secInt (lens ∩ K)]`;
* `four_choose_two_eq`: `4 binom(n,2) = EH_3 + D_L + D_B` (the strip splits into
  `lens ∩ K`, `S \ L` and `(S ∩ L) \ K`, and `3 binom(n,3) · 4 / (n - 2) = 4 binom(n,2)`);
* consequences: `DL_ne_top`, `DB_ne_top`, `Dfct_eq`, `EH_three_le`.

Helpers: `measurable_secInt` (measurability of `p ↦ secInt N (L p) (A p)` for a jointly
measurable family `A`), `ae_pairLaw_ne` (the diagonal is `pairLaw`-null), `ae_pairLaw_mem`,
`secInt_split`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KHoles


theorem lens_subset : lens ⊆ {w : ℝ × ℝ | 0 < w.1 ∧ w.1 < 1} := by
  rintro ⟨x, y⟩ ⟨h0, h1⟩
  simp only [sqDist] at h0 h1
  constructor <;> nlinarith [sq_nonneg y, sq_nonneg (x - 1)]

theorem lens_inter_pairPre_subset_strip {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    (hK1 : volume K ≤ 1) {p₁ p₂ : ℝ × ℝ} (h₁ : p₁ ∈ K) (h₂ : p₂ ∈ K) :
    lens ∩ pairPre K p₁ p₂ ⊆ strip (sqDist 1 p₁ p₂) := by
  rintro w ⟨hl, hp⟩
  obtain ⟨hx0, hx1⟩ := lens_subset hl
  refine ⟨hx0.le, hx1.le, ?_⟩
  have hmem : ∀ i, tri3 p₁ p₂ (pairMap p₁ p₂ 1 w) i ∈ K := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact hp
  have h := (hullArea_le hK hmem).trans hK1
  rw [hullArea_tri3_pairMap, ENNReal.ofReal_le_one] at h
  linarith

lemma measurable_wgt (N : ℕ) (L : ℝ) : Measurable (wgt N L) := by
  unfold wgt
  refine (measurable_const.sub (ENNReal.measurable_ofReal.comp ?_)).pow_const N
  exact (continuous_const.mul (continuous_abs.comp continuous_snd)).div_const 2 |>.measurable

/-- The weight on the strip as a real function of `|y|`. -/
lemma wgt_eq_ofReal {L : ℝ} (hL : 0 < L) (N : ℕ) (w : ℝ × ℝ) :
    {w : ℝ × ℝ | L * |w.2| ≤ 2}.indicator (wgt N L) w =
      ENNReal.ofReal ((Iic (2 / L)).indicator (fun t => (1 - L * t / 2) ^ N) |w.2|) := by
  by_cases hw : L * |w.2| ≤ 2
  · have hw' : |w.2| ∈ Iic (2 / L) := by
      rw [mem_Iic, le_div_iff₀ hL]; linarith
    rw [indicator_of_mem (show w ∈ {w : ℝ × ℝ | L * |w.2| ≤ 2} from hw), indicator_of_mem hw',
      wgt, ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_one,
      ENNReal.ofReal_sub _ (by positivity)]
  · have hw' : |w.2| ∉ Iic (2 / L) := by
      rw [mem_Iic, le_div_iff₀ hL]; linarith
    rw [indicator_of_notMem (show w ∉ {w : ℝ × ℝ | L * |w.2| ≤ 2} from hw),
      indicator_of_notMem hw', ENNReal.ofReal_zero]

/-- The real integral `∫_{-2/L}^{2/L} (1 - L |y| / 2)^N dy = 4 / (L (N + 1))`. -/
lemma integral_wgt_real {L : ℝ} (hL : 0 < L) (N : ℕ) :
    ∫ y, (Iic (2 / L)).indicator (fun t => (1 - L * t / 2) ^ N) |y| = 4 / (L * (N + 1)) := by
  rw [integral_comp_abs (f := fun t => (Iic (2 / L)).indicator (fun t => (1 - L * t / 2) ^ N) t)]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi, ← intervalIntegral.integral_of_le (by positivity)]
  have hc : L / 2 ≠ 0 := by positivity
  have := intervalIntegral.integral_comp_sub_mul (fun x : ℝ => x ^ N) hc (a := 0) (b := 2 / L) 1
  have he : (fun t : ℝ => (1 - L * t / 2) ^ N) = fun t => (1 - L / 2 * t) ^ N := by
    funext t; ring_nf
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [he, this, integral_pow, show L / 2 * (2 / L) = 1 by field_simp]
  simp only [smul_eq_mul, mul_zero, sub_zero, sub_self, one_pow]
  rw [zero_pow (Nat.succ_ne_zero N)]
  field_simp
  ring

lemma integrable_wgt_real (L : ℝ) (N : ℕ) :
    Integrable fun y : ℝ => (Iic (2 / L)).indicator (fun t => (1 - L * t / 2) ^ N) |y| := by
  have he : (fun y : ℝ => (Iic (2 / L)).indicator (fun t => (1 - L * t / 2) ^ N) |y|) =
      (Icc (-(2 / L)) (2 / L)).indicator (fun y => (1 - L * |y| / 2) ^ N) := by
    funext y
    by_cases hy : |y| ≤ 2 / L
    · rw [indicator_of_mem (show |y| ∈ Iic (2 / L) from hy),
        indicator_of_mem (show y ∈ Icc (-(2 / L)) (2 / L) from abs_le.mp hy)]
    · rw [indicator_of_notMem (show |y| ∉ Iic (2 / L) from hy),
        indicator_of_notMem (show y ∉ Icc (-(2 / L)) (2 / L) from fun h => hy (abs_le.mpr h))]
  rw [he, integrable_indicator_iff measurableSet_Icc]
  exact (by fun_prop : Continuous fun y : ℝ => (1 - L * |y| / 2) ^ N).integrableOn_Icc

theorem secInt_strip {L : ℝ} (hL : 0 < L) (N : ℕ) :
    secInt N L (strip L) = 4 / ((N : ℝ≥0∞) + 1) := by
  have hs : strip L = Icc (0 : ℝ) 1 ×ˢ {y : ℝ | L * |y| ≤ 2} := by
    ext w; simp [strip, and_assoc]
  have hy : ∫⁻ y in {y : ℝ | L * |y| ≤ 2}, (1 - ENNReal.ofReal (L * |y| / 2)) ^ N =
      ENNReal.ofReal (4 / (L * (N + 1))) := by
    rw [← integral_wgt_real hL N, ofReal_integral_eq_lintegral_ofReal (integrable_wgt_real L N)
      (Eventually.of_forall fun y => ?_)]
    · rw [← lintegral_indicator (measurableSet_le (by fun_prop) measurable_const)]
      refine lintegral_congr fun y => ?_
      have := wgt_eq_ofReal hL N (0, y)
      simp only [indicator, mem_ofPred_eq, wgt] at this ⊢
      exact this
    · simp only [Pi.zero_apply]
      refine indicator_nonneg (fun t ht => pow_nonneg ?_ N) _
      rw [mem_Iic, le_div_iff₀ hL] at ht; linarith
  rw [secInt, hs, Measure.volume_eq_prod, setLIntegral_prod _ (measurable_wgt N L).aemeasurable]
  simp only [wgt]
  rw [hy, setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_mul hL.le,
    show L * (4 / (L * (N + 1))) = 4 / ((N : ℝ) + 1) by field_simp,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one]
  simp

/-! ### Measurability -/

lemma continuous_pairMap_one (p₁ p₂ : ℝ × ℝ) : Continuous (pairMap p₁ p₂ 1) := by
  unfold pairMap perp; fun_prop

lemma continuous_pairMap_pair :
    Continuous fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => pairMap x.1.1 x.1.2 1 x.2 := by
  unfold pairMap perp; fun_prop

lemma continuous_sqDist_one : Continuous fun x : (ℝ × ℝ) × (ℝ × ℝ) => sqDist 1 x.1 x.2 := by
  unfold sqDist; fun_prop

lemma isOpen_lens : IsOpen lens := by
  have h1 : Continuous fun w : ℝ × ℝ => sqDist 1 w (0, 0) :=
    continuous_sqDist_one.comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous fun w : ℝ × ℝ => sqDist 1 w (1, 0) :=
    continuous_sqDist_one.comp (continuous_id.prodMk continuous_const)
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

lemma measurableSet_lens : MeasurableSet lens := isOpen_lens.measurableSet

lemma measurableSet_pairPre {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) (p₁ p₂ : ℝ × ℝ) :
    MeasurableSet (pairPre K p₁ p₂) :=
  hKm.preimage (continuous_pairMap_one p₁ p₂).measurable

/-! ### The section integral for `m = 1` -/

lemma volume_snd_eq_zero : (volume : Measure (ℝ × ℝ)) {w | w.2 = 0} = 0 := by
  have : {w : ℝ × ℝ | w.2 = 0} = univ ×ˢ {0} := by ext w; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma ae_snd_ne_zero : ∀ᵐ w : ℝ × ℝ, w.2 ≠ 0 := by
  rw [ae_iff]
  simpa using volume_snd_eq_zero

theorem pairSection_three_eq {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) {p₁ p₂ : ℝ × ℝ}
    (h : p₁ ≠ p₂) (N : ℕ) :
    pairSection K (m := 1) (fun q => IsDiamLT 1 q 0 1) p₁ p₂ N =
      secInt N (sqDist 1 p₁ p₂) (lens ∩ pairPre K p₁ p₂) := by
  set L := sqDist 1 p₁ p₂ with hLdef
  have hL : 0 < L := sqDist_one_pos h
  set S : Set (Fin 1 → ℝ × ℝ) := {r | cons2 p₁ p₂ r ∈ ciSet (Fin 3) ∧
    IsDiamLT 1 (cons2 p₁ p₂ r) 0 1}
  set F : (Fin 1 → ℝ × ℝ) → ℝ≥0∞ := fun r => (1 - hullArea (cons2 p₁ p₂ r)) ^ N
  set G : (Fin 1 → ℝ × ℝ) → ℝ≥0∞ := (univ.pi fun _ => K).indicator (S.indicator F)
  have h1 : pairSection K (m := 1) (fun q => IsDiamLT 1 q 0 1) p₁ p₂ N = ∫⁻ r, G r := by
    rw [pairSection, ptLaw_def, ← Measure.restrict_pi_pi, ← volume_pi,
      lintegral_indicator (MeasurableSet.univ_pi fun _ => hKm)]
  have h2 := lintegral_comp_pairMap (ε := 1) 1 h one_ne_zero G
  rw [one_mul, pow_one] at h2
  have h3 : ∫⁻ r, G r = ENNReal.ofReal L *
      ∫⁻ z : Fin 1 → ℝ × ℝ, G (fun i => pairMap p₁ p₂ 1 (z i)) := by
    rw [h2, ← mul_assoc, abs_of_pos (inv_pos.mpr hL), ← ENNReal.ofReal_mul hL.le,
      mul_inv_cancel₀ hL.ne', ENNReal.ofReal_one, one_mul]
  have h4 := (volume_preserving_funUnique (Fin 1) (ℝ × ℝ)).symm.lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) (fun z : Fin 1 → ℝ × ℝ => G (fun i => pairMap p₁ p₂ 1 (z i)))
  rw [h1, h3, secInt, ← lintegral_indicator
    ((measurableSet_lens).inter (measurableSet_pairPre hKm p₁ p₂))]
  congr 1
  refine h4.symm.trans ?_
  refine lintegral_congr_ae (ae_snd_ne_zero.mono fun w hw => ?_)
  have hci : ConvexIndependent ℝ (tri3 p₁ p₂ (pairMap p₁ p₂ 1 w)) :=
    convexIndependent_of_triDet_ne_zero (by
      simp only [tri3_zero, tri3_one, tri3_two]
      rw [triDet_pairMap]
      exact mul_ne_zero hL.ne' hw)
  have he : (MeasurableEquiv.funUnique (Fin 1) (ℝ × ℝ)).symm w = fun _ => w := by
    funext i; fin_cases i; rfl
  beta_reduce
  rw [he]
  have hci' : ConvexIndependent ℝ (cons2 (m := 1) p₁ p₂ fun _ => pairMap p₁ p₂ 1 w) := hci
  have hD : IsDiamLT 1 (cons2 (m := 1) p₁ p₂ fun _ => pairMap p₁ p₂ 1 w) 0 1 ↔ w ∈ lens :=
    isDiamLT_tri3_pairMap_iff h w
  have hA : hullArea (cons2 (m := 1) p₁ p₂ fun _ => pairMap p₁ p₂ 1 w) =
      ENNReal.ofReal (L * |w.2| / 2) := hullArea_tri3_pairMap p₁ p₂ w
  simp only [G, S, F, indicator, mem_ofPred_eq, mem_ciSet, mem_inter_iff, mem_pairPre]
  split_ifs
  all_goals first
    | rfl
    | exact congrArg (fun a => (1 - a) ^ N) hA
    | (exfalso; rename_i h1 h2 h3
       first
        | exact h3 ⟨hD.1 h2.2, h1 0 (mem_univ _)⟩
        | exact h2 ⟨hci', hD.2 h3.1⟩)
    | (exfalso; rename_i h1 h2; exact h1 (fun _ _ => h2.2))


/-! ### Measurability in the pair -/

lemma measurable_secInt (N : ℕ) {X : Type*} [MeasurableSpace X] {L : X → ℝ} (hL : Measurable L)
    (A : X → Set (ℝ × ℝ)) (hA : MeasurableSet {x : X × (ℝ × ℝ) | x.2 ∈ A x.1}) :
    Measurable fun p => secInt N (L p) (A p) := by
  unfold secInt
  refine (ENNReal.measurable_ofReal.comp hL).mul ?_
  have hW : Measurable fun x : X × (ℝ × ℝ) => wgt N (L x.1) x.2 := by
    unfold wgt
    refine (measurable_const.sub (ENNReal.measurable_ofReal.comp ?_)).pow_const N
    exact ((hL.comp measurable_fst).mul (continuous_abs.measurable.comp measurable_snd.snd)).div_const 2
  have he : (fun p => ∫⁻ w in A p, wgt N (L p) w) = fun p =>
      ∫⁻ w, {x : X × (ℝ × ℝ) | x.2 ∈ A x.1}.indicator (fun x => wgt N (L x.1) x.2) (p, w) := by
    funext p
    rw [← lintegral_indicator (show MeasurableSet (A p) from measurable_prodMk_left hA)]
    rfl
  rw [he]
  exact (hW.indicator hA).lintegral_prod_right'

lemma measurable_sqDist_pair : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => sqDist 1 p.1 p.2 :=
  continuous_sqDist_one.measurable

lemma measurableSet_strip_pair :
    MeasurableSet {x : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) | x.2 ∈ strip (sqDist 1 x.1.1 x.1.2)} := by
  have h1 : Measurable fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => x.2.1 := measurable_snd.fst
  have h3 : Measurable fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      sqDist 1 x.1.1 x.1.2 * |x.2.2| :=
    (measurable_sqDist_pair.comp measurable_fst).mul
      (continuous_abs.measurable.comp measurable_snd.snd)
  exact (measurableSet_le measurable_const h1).inter
    ((measurableSet_le h1 measurable_const).inter (measurableSet_le h3 measurable_const))

lemma measurableSet_lens_pair :
    MeasurableSet {x : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) | x.2 ∈ lens} :=
  measurableSet_lens.preimage measurable_snd

lemma measurableSet_pairPre_pair {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) :
    MeasurableSet {x : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) | x.2 ∈ pairPre K x.1.1 x.1.2} :=
  hKm.preimage continuous_pairMap_pair.measurable

lemma measurable_secInt_lens_pairPre {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) (N : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      secInt N (sqDist 1 p.1 p.2) (lens ∩ pairPre K p.1 p.2) :=
  measurable_secInt N measurable_sqDist_pair _
    (measurableSet_lens_pair.inter (measurableSet_pairPre_pair hKm))

lemma measurable_secInt_strip_diff_lens (N : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      secInt N (sqDist 1 p.1 p.2) (strip (sqDist 1 p.1 p.2) \ lens) :=
  measurable_secInt N measurable_sqDist_pair _ (measurableSet_strip_pair.diff measurableSet_lens_pair)

/-! ### The pair law -/

lemma ae_pairLaw_ne (K : Set (ℝ × ℝ)) : ∀ᵐ p ∂pairLaw K, p.1 ≠ p.2 := by
  have hS : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [pairLaw_def, Measure.prod_apply hS]
  simp

lemma ae_pairLaw_mem {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) :
    ∀ᵐ p ∂pairLaw K, p.1 ∈ K ∧ p.2 ∈ K := by
  rw [pairLaw_def, Measure.prod_restrict]
  exact ae_restrict_mem (hKm.prod hKm)

lemma pairLaw_univ {K : Set (ℝ × ℝ)} (hK1 : volume K = 1) : pairLaw K univ = 1 := by
  rw [pairLaw_def, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, hK1, one_mul]

/-! ### The exact representation -/

theorem EH_three_eq {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK1 : volume K = 1) (n : ℕ) :
    EH K n 3 = 3 * n.choose 3 * ∫⁻ p, secInt (n - 3) (sqDist 1 p.1 p.2)
      (lens ∩ pairPre K p.1 p.2) ∂pairLaw K := by
  rw [EH_eq_choose_mul hK hKm hK1 n 3, emptyProb_three_eq,
    diamProb_eq_lintegral_pairSection K hKm _ (measurableSet_isDiamLT 1 0 1) (n - 3),
    ← pairLaw_def, ← mul_assoc, mul_comm (n.choose 3 : ℝ≥0∞) 3]
  congr 1
  exact lintegral_congr_ae ((ae_pairLaw_ne K).mono fun p hp => pairSection_three_eq hKm hp _)

lemma secInt_union {N : ℕ} {L : ℝ} {s t : Set (ℝ × ℝ)} (ht : MeasurableSet t)
    (hd : Disjoint s t) : secInt N L (s ∪ t) = secInt N L s + secInt N L t := by
  rw [secInt, secInt, secInt, lintegral_union ht hd, mul_add]

lemma measurableSet_strip (L : ℝ) : MeasurableSet (strip L) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (measurable_const.mul (continuous_abs.measurable.comp measurable_snd))
        measurable_const))

/-- The decomposition of the strip: `secInt (lens ∩ K) + secInt (S \ L) + secInt ((S ∩ L) \ K)`
is the full strip integral `4 / (N + 1)`. -/
lemma secInt_split {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK1 : volume K ≤ 1) {p₁ p₂ : ℝ × ℝ} (h₁ : p₁ ∈ K) (h₂ : p₂ ∈ K) (h : p₁ ≠ p₂) (N : ℕ) :
    secInt N (sqDist 1 p₁ p₂) (lens ∩ pairPre K p₁ p₂) +
        secInt N (sqDist 1 p₁ p₂) (strip (sqDist 1 p₁ p₂) \ lens) +
        secInt N (sqDist 1 p₁ p₂) ((strip (sqDist 1 p₁ p₂) ∩ lens) \ pairPre K p₁ p₂) =
      4 / ((N : ℝ≥0∞) + 1) := by
  set L := sqDist 1 p₁ p₂
  set P := pairPre K p₁ p₂
  have hsub := lens_inter_pairPre_subset_strip hK hK1 h₁ h₂
  have hsets : strip L = ((lens ∩ P) ∪ (strip L \ lens)) ∪ ((strip L ∩ lens) \ P) := by
    ext w
    have := @hsub w
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff] at this ⊢
    tauto
  have hd1 : Disjoint (lens ∩ P) (strip L \ lens) :=
    Disjoint.mono_left inter_subset_left disjoint_sdiff_right
  have hd2 : Disjoint ((lens ∩ P) ∪ (strip L \ lens)) ((strip L ∩ lens) \ P) := by
    rw [Set.disjoint_left]
    intro w hw hw'
    rcases hw with hw | hw
    · exact hw'.2 hw.2
    · exact hw.2 hw'.1.2
  have hB : MeasurableSet (strip L \ lens) := (measurableSet_strip L).diff measurableSet_lens
  have hC : MeasurableSet ((strip L ∩ lens) \ P) :=
    ((measurableSet_strip L).inter measurableSet_lens).diff (measurableSet_pairPre hKm p₁ p₂)
  rw [← secInt_union hB hd1, ← secInt_union hC hd2, ← hsets, secInt_strip (sqDist_one_pos h) N]

/-- `3 binom(n,3) · 4 / (n - 2) = 4 binom(n,2)`. -/
lemma three_choose_mul_div {n : ℕ} (hn : 3 ≤ n) :
    3 * (n.choose 3 : ℝ≥0∞) * (4 / (((n - 3 : ℕ) : ℝ≥0∞) + 1)) = 4 * (n.choose 2 : ℝ≥0∞) := by
  have hnat : 3 * n.choose 3 = n.choose 2 * (n - 2) := by
    rw [mul_comm]; exact Nat.choose_succ_right_eq n 2
  have hM : ((n - 3 : ℕ) : ℝ≥0∞) + 1 = ((n - 2 : ℕ) : ℝ≥0∞) := by
    rw [show n - 2 = n - 3 + 1 by omega]; push_cast; rfl
  have hc : 3 * (n.choose 3 : ℝ≥0∞) = (n.choose 2 : ℝ≥0∞) * ((n - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hnat
  have hM0 : ((n - 2 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n - 2 ≠ 0)
  rw [hM, hc, mul_assoc, ENNReal.mul_div_cancel hM0 (ENNReal.natCast_ne_top _), mul_comm]

theorem four_choose_two_eq {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK1 : volume K = 1) {n : ℕ} (hn : 3 ≤ n) :
    4 * (n.choose 2 : ℝ≥0∞) = EH K n 3 + DL K n + DB K n := by
  have hA := measurable_secInt_lens_pairPre hKm (n - 3)
  have hB := measurable_secInt_strip_diff_lens (n - 3)
  have hAB : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      secInt (n - 3) (sqDist 1 p.1 p.2) (lens ∩ pairPre K p.1 p.2) +
        secInt (n - 3) (sqDist 1 p.1 p.2) (strip (sqDist 1 p.1 p.2) \ lens) := hA.add hB
  have hae : ∀ᵐ p ∂pairLaw K,
      secInt (n - 3) (sqDist 1 p.1 p.2) (lens ∩ pairPre K p.1 p.2) +
        secInt (n - 3) (sqDist 1 p.1 p.2) (strip (sqDist 1 p.1 p.2) \ lens) +
        secInt (n - 3) (sqDist 1 p.1 p.2)
          ((strip (sqDist 1 p.1 p.2) ∩ lens) \ pairPre K p.1 p.2) =
      4 / (((n - 3 : ℕ) : ℝ≥0∞) + 1) := by
    filter_upwards [ae_pairLaw_ne K, ae_pairLaw_mem hKm] with p hp hpK
    exact secInt_split hK hKm hK1.le hpK.1 hpK.2 hp (n - 3)
  rw [EH_three_eq hK hKm hK1 n, DL, DB, ← mul_add, ← mul_add, ← lintegral_add_left hA,
    ← lintegral_add_left hAB, lintegral_congr_ae hae, lintegral_const, pairLaw_univ hK1, mul_one,
    three_choose_mul_div hn]

lemma four_choose_two_ne_top (n : ℕ) : 4 * (n.choose 2 : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)

theorem DL_ne_top {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK1 : volume K = 1) {n : ℕ} (hn : 3 ≤ n) : DL K n ≠ ⊤ := by
  refine ne_top_of_le_ne_top (four_choose_two_ne_top n) ?_
  rw [four_choose_two_eq hK hKm hK1 hn]
  exact le_add_self.trans le_self_add

theorem DB_ne_top {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK1 : volume K = 1) {n : ℕ} (hn : 3 ≤ n) : DB K n ≠ ⊤ := by
  refine ne_top_of_le_ne_top (four_choose_two_ne_top n) ?_
  rw [four_choose_two_eq hK hKm hK1 hn]
  exact le_add_self

theorem EH_three_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK1 : volume K = 1) {n : ℕ} (hn : 3 ≤ n) : EH K n 3 ≤ 4 * (n.choose 2 : ℝ≥0∞) := by
  rw [four_choose_two_eq hK hKm hK1 hn]
  exact le_self_add.trans le_self_add

theorem Dfct_eq {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK1 : volume K = 1) {n : ℕ} (hn : 3 ≤ n) :
    Dfct K n = (DL K n).toReal + (DB K n).toReal := by
  have hEH := ne_top_of_le_ne_top (four_choose_two_ne_top n) (EH_three_le hK hKm hK1 hn)
  have hDL := DL_ne_top hK hKm hK1 hn
  have hDB := DB_ne_top hK hKm hK1 hn
  have h := congrArg ENNReal.toReal (four_choose_two_eq hK hKm hK1 hn)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hEH, hDL⟩) hDB, ENNReal.toReal_add hEH hDL,
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  rw [Dfct]
  norm_num at h
  linarith

end KHoles
