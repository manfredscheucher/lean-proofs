/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ExchangeIn
import KHoles.FrameGeom

/-!
# The exact formula for non-convex regions

The exact formula for `EH_3` of Section "The exact formula and the flat limit" of the follow-up
paper on holes in random point sets (in preparation). For a measurable `K` (not necessarily convex)
with `volume K = 1` and `n ≥ 3`:

* `lintegral_three_eq_diam`: for a measurable permutation-symmetric `g` on triples,
  `∫ g = 3 ∫_{(0,1) strict diameter pair} g` (a.e. the three side lengths are distinct, so
  exactly one unordered pair is the strict diameter pair);
* `emptyProbIn_three_eq`: `emptyProbIn K 3 N = 3 E[gP (framePre K p₁ p₂) |p₁ p₂| N]`
  (Fubini over the first two points, then the third point is written as
  `rframe p₁ p₂ q`; the line `q.2 = 0`, where convex independence fails, is null);
* `EH_three_eq_in`: `EH_3 = binom(n, 2) E[f_n(p₁, p₂)]`;
* `measurable_fN`: `f_n` is measurable (on the diagonal the lens `lensP 0` is empty).

Helpers: `isDiamLT_three_iff_01/02/12` (strict diameter pairs of three points),
`lintegral_ptLaw_three` (splitting off the first two points), `measurableSet_lensP`,
`measurableSet_framePre`, `measurableSet_lensP_pair`, `measurable_tri3_rframe`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-! ### Strict diameter pairs of three points -/

lemma isDiamLT_three_iff_01 (q : Fin 3 → ℝ × ℝ) :
    IsDiamLT 1 q 0 1 ↔ sqDist 1 (q 0) (q 2) < sqDist 1 (q 0) (q 1) ∧
      sqDist 1 (q 1) (q 2) < sqDist 1 (q 0) (q 1) := by
  refine ⟨fun h => ⟨h 0 2 (by decide) (by decide) (by decide),
    h 1 2 (by decide) (by decide) (by decide)⟩, ?_⟩
  rintro ⟨h1, h2⟩ a b hab h01 h10
  fin_cases a <;> fin_cases b <;> simp_all [sqDist_comm 1 (q 2)]

lemma isDiamLT_three_iff_02 (q : Fin 3 → ℝ × ℝ) :
    IsDiamLT 1 q 0 2 ↔ sqDist 1 (q 0) (q 1) < sqDist 1 (q 0) (q 2) ∧
      sqDist 1 (q 1) (q 2) < sqDist 1 (q 0) (q 2) := by
  refine ⟨fun h => ⟨h 0 1 (by decide) (by decide) (by decide),
    h 1 2 (by decide) (by decide) (by decide)⟩, ?_⟩
  rintro ⟨h1, h2⟩ a b hab h01 h10
  fin_cases a <;> fin_cases b <;> simp_all [sqDist_comm 1 (q 2), sqDist_comm 1 (q 1) (q 0)]

lemma isDiamLT_three_iff_12 (q : Fin 3 → ℝ × ℝ) :
    IsDiamLT 1 q 1 2 ↔ sqDist 1 (q 0) (q 1) < sqDist 1 (q 1) (q 2) ∧
      sqDist 1 (q 0) (q 2) < sqDist 1 (q 1) (q 2) := by
  refine ⟨fun h => ⟨h 0 1 (by decide) (by decide) (by decide),
    h 0 2 (by decide) (by decide) (by decide)⟩, ?_⟩
  rintro ⟨h1, h2⟩ a b hab h01 h10
  fin_cases a <;> fin_cases b <;> simp_all [sqDist_comm 1 (q 2), sqDist_comm 1 (q 1) (q 0)]

/-- Of three distinct reals exactly one is the strict maximum. -/
lemma three_max_cases {a b c : ℝ} (e1 : a ≠ b) (e2 : a ≠ c) (e3 : b ≠ c) :
    (b < a ∧ c < a) ∧ ¬(a < b ∧ c < b) ∧ ¬(a < c ∧ b < c) ∨
    ¬(b < a ∧ c < a) ∧ (a < b ∧ c < b) ∧ ¬(a < c ∧ b < c) ∨
    ¬(b < a ∧ c < a) ∧ ¬(a < b ∧ c < b) ∧ (a < c ∧ b < c) := by
  rcases lt_or_gt_of_ne e1 with h1 | h1 <;> rcases lt_or_gt_of_ne e2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne e3 with h3 | h3 <;>
  first
    | (exfalso; linarith)
    | (left; refine ⟨⟨by linarith, by linarith⟩, fun h => ?_, fun h => ?_⟩ <;>
        linarith [h.1, h.2])
    | (right; left; refine ⟨fun h => ?_, ⟨by linarith, by linarith⟩, fun h => ?_⟩ <;>
        linarith [h.1, h.2])
    | (right; right; refine ⟨fun h => ?_, fun h => ?_, ⟨by linarith, by linarith⟩⟩ <;>
        linarith [h.1, h.2])

/-- Without ties, exactly one of the pairs `(0,1)`, `(0,2)`, `(1,2)` is the strict diameter
pair. -/
lemma eq_sum_indicator_isDiamLT {q : Fin 3 → ℝ × ℝ}
    (hq : sqDist 1 (q 0) (q 1) ≠ sqDist 1 (q 0) (q 2) ∧
      sqDist 1 (q 0) (q 1) ≠ sqDist 1 (q 1) (q 2) ∧
      sqDist 1 (q 0) (q 2) ≠ sqDist 1 (q 1) (q 2))
    (g : (Fin 3 → ℝ × ℝ) → ℝ≥0∞) :
    g q = {q | IsDiamLT 1 q 0 1}.indicator g q + {q | IsDiamLT 1 q 0 2}.indicator g q +
      {q | IsDiamLT 1 q 1 2}.indicator g q := by
  obtain ⟨e1, e2, e3⟩ := hq
  simp only [indicator, mem_ofPred_eq, isDiamLT_three_iff_01, isDiamLT_three_iff_02,
    isDiamLT_three_iff_12]
  rcases three_max_cases e1 e2 e3 with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
  · rw [if_pos hA, if_neg hB, if_neg hC, add_zero, add_zero]
  · rw [if_neg hA, if_pos hB, if_neg hC, zero_add, add_zero]
  · rw [if_neg hA, if_neg hB, if_pos hC, zero_add, zero_add]

theorem lintegral_three_eq_diam (K : Set (ℝ × ℝ)) (g : (Fin 3 → ℝ × ℝ) → ℝ≥0∞)
    (hg : Measurable g) (hsymm : ∀ (σ : Equiv.Perm (Fin 3)) q, g (q ∘ σ) = g q) :
    ∫⁻ q, g q ∂ptLaw K 3 = 3 * ∫⁻ q, {q | IsDiamLT 1 q 0 1}.indicator g q ∂ptLaw K 3 := by
  have hperm : ∀ {i j : Fin 3}, i ≠ j →
      ∫⁻ q, {q | IsDiamLT 1 q i j}.indicator g q ∂ptLaw K 3 =
        ∫⁻ q, {q | IsDiamLT 1 q 0 1}.indicator g q ∂ptLaw K 3 := by
    classical
    intro i j hij
    obtain ⟨σ, h0, h1⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j :=
      exists_perm_zero_one (m := 1) hij
    rw [ptLaw_def, ← lintegral_comp_perm_pi (volume.restrict K) σ
      ({q | IsDiamLT 1 q 0 1}.indicator g)]
    congr 1
    funext q
    simp only [indicator, mem_ofPred_eq, isDiamLT_comp_perm, h0, h1, hsymm]
  have hm : ∀ i j : Fin 3, Measurable ({q | IsDiamLT 1 q i j}.indicator g) :=
    fun i j => hg.indicator (measurableSet_isDiamLT 1 i j)
  rw [lintegral_congr_ae (ae_ptLaw_of_ae (K := K)
      (ae_sqDist_ne.mono fun q hq => eq_sum_indicator_isDiamLT hq g)),
    lintegral_add_left (f := fun q => {q | IsDiamLT 1 q 0 1}.indicator g q +
      {q | IsDiamLT 1 q 0 2}.indicator g q) ((hm 0 1).add (hm 0 2)),
    lintegral_add_left (hm 0 1),
    hperm (i := 0) (j := 2) (by decide), hperm (i := 1) (j := 2) (by decide)]
  ring

/-! ### Splitting off the first two points -/

private instance sigmaFinite_ptLaw_in (K : Set (ℝ × ℝ)) (n : ℕ) : SigmaFinite (ptLaw K n) := by
  rw [ptLaw_def]; infer_instance

/-- Splitting off the first coordinate of a `ptLaw` integral. -/
lemma lintegral_ptLaw_cons (K : Set (ℝ × ℝ)) (n : ℕ) (f : (Fin (n + 1) → ℝ × ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ q, f q ∂ptLaw K (n + 1) =
      ∫⁻ x, ∫⁻ r, f (Fin.cons x r) ∂ptLaw K n ∂(volume.restrict K) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => volume.restrict K)
    0).symm
  have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) f
  rw [ptLaw_def, ← h1, lintegral_prod]
  · refine lintegral_congr fun x => lintegral_congr fun r => ?_
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    simp [Fin.insertNth_zero']
  · exact (hf.comp (MeasurableEquiv.measurable _)).aemeasurable

lemma continuous_tri3 :
    Continuous fun x : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => tri3 x.1 x.2.1 x.2.2 :=
  (continuous_cons2 1).comp
    (continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_pi fun _ => continuous_snd.snd)))

/-- `∫ f dptLaw_3 = E_{(p₁, p₂)} ∫_K f (p₁, p₂, x) dx`. -/
lemma lintegral_ptLaw_three (K : Set (ℝ × ℝ)) (f : (Fin 3 → ℝ × ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ q, f q ∂ptLaw K 3 =
      ∫⁻ p, ∫⁻ x, f (tri3 p.1 p.2 x) ∂(volume.restrict K) ∂pairLaw K := by
  have hF : Measurable fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => f (tri3 x.1.1 x.1.2 x.2) :=
    hf.comp (continuous_tri3.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).measurable
  have he : ∀ z : ℝ × ℝ, (MeasurableEquiv.funUnique (Fin 1) (ℝ × ℝ)).symm z = fun _ => z :=
    fun z => by funext i; fin_cases i; rfl
  have h1 : ∀ φ : (Fin 1 → ℝ × ℝ) → ℝ≥0∞,
      ∫⁻ r, φ r ∂ptLaw K 1 = ∫⁻ z, φ (fun _ => z) ∂(volume.restrict K) := by
    intro φ
    have h := (measurePreserving_funUnique (volume.restrict K) (Fin 1)).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _) φ
    rw [ptLaw_def]
    refine h.symm.trans ?_
    simp only [he]
  rw [lintegral_ptLaw_cons K 2 f hf, pairLaw_def, lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lintegral_ptLaw_cons K 1 (fun r => f (Fin.cons x r))
    (hf.comp (continuous_const.finCons continuous_id).measurable)]
  refine lintegral_congr fun y => ?_
  rw [h1]
  rfl

/-! ### The section at a pair -/

lemma measurableSet_lensP (ℓ : ℝ) : MeasurableSet (lensP ℓ) := by
  have hc : ∀ c : ℝ × ℝ, Measurable fun q : ℝ × ℝ => sqDist 1 q c := fun c =>
    (continuous_sqDist_one.comp (continuous_id.prodMk continuous_const)).measurable
  exact (measurableSet_lt (hc _) measurable_const).inter (measurableSet_lt (hc _) measurable_const)

lemma measurableSet_framePre {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) (p₁ p₂ : ℝ × ℝ) :
    MeasurableSet (framePre K p₁ p₂) :=
  hKm.preimage (continuous_rframe p₁ p₂).measurable

/-- For `p₁ ≠ p₂`, the section of the strict-diameter integrand at the first two points
is `gP (framePre K p₁ p₂) |p₁ p₂| N`. -/
lemma section_three_eq {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) {p₁ p₂ : ℝ × ℝ}
    (h : p₁ ≠ p₂) (N : ℕ) :
    ∫⁻ x, {q | IsDiamLT 1 q 0 1}.indicator
        ((ciSet (Fin 3)).indicator fun q => (1 - hullAreaIn K q) ^ N) (tri3 p₁ p₂ x)
        ∂(volume.restrict K) =
      gP (framePre K p₁ p₂) (eucDist p₁ p₂) N := by
  rw [← lintegral_indicator hKm, ← lintegral_comp_rframe h, gP,
    ← lintegral_indicator ((measurableSet_lensP _).inter (measurableSet_framePre hKm p₁ p₂))]
  refine lintegral_congr_ae (ae_snd_ne_zero.mono fun q hq => ?_)
  have hci : ConvexIndependent ℝ (tri3 p₁ p₂ (rframe p₁ p₂ q)) := by
    apply convexIndependent_of_triDet_ne_zero
    simp only [tri3_zero, tri3_one, tri3_two]
    rw [rframe, triDet_pairMap]
    refine mul_ne_zero (sqDist_one_pos h).ne' ?_
    rw [Prod.smul_snd, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (eucDist_ne_zero h)) hq
  by_cases hK : rframe p₁ p₂ q ∈ K <;> by_cases hL : q ∈ lensP (eucDist p₁ p₂) <;>
    simp [mem_framePre, isDiamLT_tri3_rframe_iff h, hullAreaIn_tri3_rframe h,
      hci, hK, hL]

/-! ### The main formulas -/

theorem emptyProbIn_three_eq {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) (N : ℕ) :
    emptyProbIn K 3 N =
      3 * ∫⁻ p, gP (framePre K p.1 p.2) (eucDist p.1 p.2) N ∂pairLaw K := by
  set g : (Fin 3 → ℝ × ℝ) → ℝ≥0∞ :=
    (ciSet (Fin 3)).indicator fun q => (1 - hullAreaIn K q) ^ N with hgdef
  have hg : Measurable g :=
    ((measurable_const.sub (measurable_hullAreaIn hKm _)).pow_const N).indicator
      (measurableSet_ciSet _)
  have hsymm : ∀ (σ : Equiv.Perm (Fin 3)) q, g (q ∘ σ) = g q := by
    classical
    intro σ q
    simp only [g, indicator, mem_ciSet, convexIndependent_comp_equiv_iff,
      hullAreaIn_comp_equiv]
  rw [emptyProbIn, lintegral_three_eq_diam K g hg hsymm,
    lintegral_ptLaw_three K _ (hg.indicator (measurableSet_isDiamLT 1 0 1))]
  congr 1
  exact lintegral_congr_ae ((ae_pairLaw_ne K).mono fun p hp => section_three_eq hKm hp N)

theorem EH_three_eq_in {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) (hK1 : volume K = 1)
    {n : ℕ} (_hn : 3 ≤ n) :
    EH K n 3 = (n.choose 2 : ℝ≥0∞) * ∫⁻ p, fN K n p ∂pairLaw K := by
  have hnat : n.choose 3 * 3 = n.choose 2 * (n - 2) := Nat.choose_succ_right_eq n 2
  simp only [fN_def]
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), EH_eq_choose_mul_in hKm hK1,
    emptyProbIn_three_eq hKm, ← mul_assoc, ← mul_assoc]
  congr 1
  exact_mod_cast hnat

/-! ### Measurability of `f_n` -/

lemma measurableSet_lensP_pair :
    MeasurableSet {x : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) | x.2 ∈ lensP (eucDist x.1.1 x.1.2)} := by
  have hd : Continuous fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => eucDist x.1.1 x.1.2 :=
    Real.continuous_sqrt.comp (continuous_sqDist_one.comp continuous_fst)
  have h0 : Continuous fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => sqDist 1 x.2 (0, 0) :=
    continuous_sqDist_one.comp (continuous_snd.prodMk continuous_const)
  have h1 : Continuous fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      sqDist 1 x.2 (eucDist x.1.1 x.1.2, 0) :=
    continuous_sqDist_one.comp (continuous_snd.prodMk (hd.prodMk continuous_const))
  exact (measurableSet_lt h0.measurable (hd.pow 2).measurable).inter
    (measurableSet_lt h1.measurable (hd.pow 2).measurable)

lemma measurable_tri3_rframe :
    Measurable fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      tri3 x.1.1 x.1.2 (rframe x.1.1 x.1.2 x.2) :=
  continuous_tri3.measurable.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_rframe_pair))

/-- On the diagonal the lens is empty. -/
lemma ne_of_mem_lensP {p₁ p₂ q : ℝ × ℝ} (hq : q ∈ lensP (eucDist p₁ p₂)) : p₁ ≠ p₂ := by
  rintro rfl
  have h0 : eucDist p₁ p₁ = 0 := by simp [eucDist, sqDist]
  rw [mem_lensP, h0] at hq
  linarith [hq.1, sqDist_nonneg zero_le_one q (0, 0)]

theorem measurable_fN {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) (n : ℕ) :
    Measurable (fN K n) := by
  set S : Set (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :=
    {x | x.2 ∈ lensP (eucDist x.1.1 x.1.2)} ∩ {x | rframe x.1.1 x.1.2 x.2 ∈ K} with hSdef
  have hS : MeasurableSet S :=
    measurableSet_lensP_pair.inter (hKm.preimage measurable_rframe_pair)
  set G : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) → ℝ≥0∞ := S.indicator fun x =>
    (1 - hullAreaIn K (tri3 x.1.1 x.1.2 (rframe x.1.1 x.1.2 x.2))) ^ (n - 3) with hGdef
  have hG : Measurable G :=
    ((measurable_const.sub ((measurable_hullAreaIn hKm (Fin 3)).comp
      measurable_tri3_rframe)).pow_const _).indicator hS
  have heq : fN K n = fun p => ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q, G (p, q) := by
    classical
    funext p
    rw [fN_def, gP,
      ← lintegral_indicator ((measurableSet_lensP _).inter (measurableSet_framePre hKm _ _))]
    congr 1
    refine lintegral_congr fun q => ?_
    by_cases hq : q ∈ lensP (eucDist p.1 p.2)
    · have hp := ne_of_mem_lensP hq
      simp [G, S, indicator, mem_framePre, hullAreaIn_tri3_rframe hp, hq]
    · simp [G, S, indicator, hq]
  rw [heq]
  exact measurable_const.mul hG.lintegral_prod_right'

end KHoles
