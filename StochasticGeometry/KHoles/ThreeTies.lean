/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ErrDefs
import KHoles.DiamSqueeze
import KHoles.HullMeasurable
import KHoles.Symmetrize
import KHoles.PiLinear
import Mathlib.Algebra.Polynomial.Roots

/-!
# Ties have measure zero; `emptyProb` for three points

* `ae_sqDist_ne`: for almost every triple the three squared side lengths are pairwise distinct.
* `emptyProb_three_eq`: `emptyProb K 3 N = 3 · diamProb_LT` (with `m = 1` in `DiamSqueeze`:
  since there are a.e. no ties, the weak and the strict diameter events agree a.e.).
* `isDiamLT_tri3_pairMap_iff`: in the normalised coordinates of the pair `p₁, p₂`, the pair
  `(0, 1)` is the strict diameter pair of `p₁, p₂, p` iff the coordinate `w` of `p` lies in
  the lens.

Null sets are handled by Fubini: `ae_of_slice` reduces a null set in `(ℝ × ℝ)^3` to null slices
in the third point (for distinct first two points), and `volume_quad_eq_zero` shows that the
zero set of `A (x² + y²) + B x + C y + D` with `(A, B, C) ≠ 0` (a Euclidean circle or a line) is
null, since its vertical slices are finite (except at most one, when it is a vertical line).

Further helpers: `ptLaw_absolutelyContinuous`, `ae_ptLaw_of_ae` (transfer of
`volume`-a.e. statements to `ptLaw K n`), `ae_ne_zero_one`, `isDiamLE_iff_isDiamLT`,
`isDiamLT_iff_of_sqDist_eq`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace KHoles

lemma finite_quad_slice {A C E : ℝ} (h : A ≠ 0 ∨ C ≠ 0) :
    {y : ℝ | A * y ^ 2 + C * y + E = 0}.Finite := by
  classical
  set p : Polynomial ℝ := Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C C * Polynomial.X +
    Polynomial.C E with hp
  have hp0 : p ≠ 0 := by
    intro h0
    have h2 := congrArg (fun p => Polynomial.coeff p 2) h0
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h0
    simp [hp, Polynomial.coeff_C] at h1 h2
    rcases h with h | h <;> simp_all
  refine (p.roots.toFinset.finite_toSet).subset fun y hy => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0,
    Polynomial.IsRoot.def]
  simpa [hp] using hy

lemma volume_quad_eq_zero {A B C D : ℝ} (h : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    (volume : Measure (ℝ × ℝ))
      {c | A * (c.1 ^ 2 + c.2 ^ 2) + B * c.1 + C * c.2 + D = 0} = 0 := by
  have hm : MeasurableSet {c : ℝ × ℝ | A * (c.1 ^ 2 + c.2 ^ 2) + B * c.1 + C * c.2 + D = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
  by_cases hAC : A ≠ 0 ∨ C ≠ 0
  · refine Eventually.of_forall fun x => ?_
    refine Set.Finite.measure_zero ?_ _
    refine (finite_quad_slice (E := A * x ^ 2 + B * x + D) hAC).subset fun y hy => ?_
    simp only [mem_preimage, mem_ofPred_eq] at hy ⊢
    linear_combination hy
  · push Not at hAC
    have hB : B ≠ 0 := by rcases h with h | h | h <;> simp_all
    filter_upwards [Measure.ae_ne volume (-D / B)] with x hx
    have : Prod.mk x ⁻¹' {c : ℝ × ℝ | A * (c.1 ^ 2 + c.2 ^ 2) + B * c.1 + C * c.2 + D = 0}
        = ∅ := by
      ext y
      simp only [mem_preimage, mem_ofPred_eq, hAC.1, hAC.2, zero_mul, zero_add, mem_empty_iff_false,
        iff_false]
      intro h'
      apply hx
      field_simp
      linarith
    simp [this]


lemma insertNth_two_eq (x : ℝ × ℝ) (y : Fin 2 → ℝ × ℝ) :
    Fin.insertNth (2 : Fin 3) x y = ![y 0, y 1, x] := by
  funext i
  fin_cases i <;> rfl

lemma insertNthEquiv_two_eq (x : ℝ × ℝ) (y : Fin 2 → ℝ × ℝ) :
    (Fin.insertNthEquiv (fun _ : Fin 3 => ℝ × ℝ) 2) (x, y) = ![y 0, y 1, x] := by
  funext i
  fin_cases i <;> rfl

lemma ae_of_slice (P : (Fin 3 → ℝ × ℝ) → Prop) (hP : MeasurableSet {q | P q})
    (h : ∀ a b : ℝ × ℝ, a ≠ b → (volume : Measure (ℝ × ℝ)) {c | P ![a, b, c]} = 0) :
    ∀ᵐ q : Fin 3 → ℝ × ℝ ∂volume, q 0 ≠ q 1 → ¬ P q := by
  set S : Set (Fin 3 → ℝ × ℝ) := {q | q 0 ≠ q 1 ∧ P q} with hS
  have hSm : MeasurableSet S :=
    (isClosed_eq (continuous_apply 0) (continuous_apply 1)).measurableSet.compl.inter hP
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ × ℝ) 2
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ × ℝ) 2
  have hT : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hSm
  have hST : S = e ⁻¹' (e.symm ⁻¹' S) := by
    ext q; simp
  have h0 : volume S = 0 := by
    rw [hST, he.measure_preimage hT.nullMeasurableSet]
    change (volume.prod volume) _ = 0
    rw [Measure.prod_apply_symm hT]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y => ?_)
    by_cases hy : y 0 = y 1
    · have : (fun x => (x, y)) ⁻¹' (e.symm ⁻¹' S) = ∅ := by
        ext x
        simp [e, S, MeasurableEquiv.piFinSuccAbove_symm_apply, insertNth_two_eq, hy]
      simp [this]
    · refine measure_mono_null (fun x hx => ?_) (h (y 0) (y 1) hy)
      simp only [mem_preimage, e, S, MeasurableEquiv.piFinSuccAbove_symm_apply, mem_ofPred_eq] at hx
      rw [insertNthEquiv_two_eq] at hx
      exact hx.2
  rw [ae_iff]
  refine measure_mono_null (fun q hq => ?_) h0
  simp only [mem_ofPred_eq, Classical.not_imp, not_not] at hq
  exact hq

lemma ae_ne_zero_one : ∀ᵐ q : Fin 3 → ℝ × ℝ ∂volume, q 0 ≠ q 1 := by
  rw [ae_iff]
  refine measure_mono_null (fun q hq => ?_) (volume_fst_eq_fst (i := 0) (j := 1) (by decide))
  simp only [mem_ofPred_eq, not_not] at hq
  simp [hq]

lemma ne_or_ne_of_ne {a b : ℝ × ℝ} (h : a ≠ b) : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
  by_contra h'
  push Not at h'
  exact h (Prod.ext h'.1 h'.2)

lemma measurableSet_sqDist_eq (i j k l : Fin 3) :
    MeasurableSet {q : Fin 3 → ℝ × ℝ | sqDist 1 (q i) (q j) = sqDist 1 (q k) (q l)} :=
  (isClosed_eq (by unfold sqDist; fun_prop) (by unfold sqDist; fun_prop)).measurableSet

theorem ae_sqDist_ne :
    ∀ᵐ q : Fin 3 → ℝ × ℝ ∂volume, sqDist 1 (q 0) (q 1) ≠ sqDist 1 (q 0) (q 2) ∧
      sqDist 1 (q 0) (q 1) ≠ sqDist 1 (q 1) (q 2) ∧
      sqDist 1 (q 0) (q 2) ≠ sqDist 1 (q 1) (q 2) := by
  have h1 : ∀ a b : ℝ × ℝ, a ≠ b → (volume : Measure (ℝ × ℝ))
      {c | sqDist 1 (![a, b, c] 0) (![a, b, c] 1) = sqDist 1 (![a, b, c] 0) (![a, b, c] 2)} = 0 := by
    intro a b _
    refine measure_mono_null (fun c hc => ?_) (volume_quad_eq_zero (A := 1)
      (B := -2 * a.1) (C := -2 * a.2) (D := a.1 ^ 2 + a.2 ^ 2 - (a.1 - b.1) ^ 2 - (a.2 - b.2) ^ 2)
      (Or.inl one_ne_zero))
    simp only [mem_ofPred_eq, sqDist, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hc ⊢
    linear_combination -hc
  have h2 : ∀ a b : ℝ × ℝ, a ≠ b → (volume : Measure (ℝ × ℝ))
      {c | sqDist 1 (![a, b, c] 0) (![a, b, c] 1) = sqDist 1 (![a, b, c] 1) (![a, b, c] 2)} = 0 := by
    intro a b _
    refine measure_mono_null (fun c hc => ?_) (volume_quad_eq_zero (A := 1)
      (B := -2 * b.1) (C := -2 * b.2) (D := b.1 ^ 2 + b.2 ^ 2 - (a.1 - b.1) ^ 2 - (a.2 - b.2) ^ 2)
      (Or.inl one_ne_zero))
    simp only [mem_ofPred_eq, sqDist, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hc ⊢
    linear_combination -hc
  have h3 : ∀ a b : ℝ × ℝ, a ≠ b → (volume : Measure (ℝ × ℝ))
      {c | sqDist 1 (![a, b, c] 0) (![a, b, c] 2) = sqDist 1 (![a, b, c] 1) (![a, b, c] 2)} = 0 := by
    intro a b hab
    refine measure_mono_null (fun c hc => ?_) (volume_quad_eq_zero (A := 0)
      (B := -2 * (a.1 - b.1)) (C := -2 * (a.2 - b.2)) (D := a.1 ^ 2 + a.2 ^ 2 - b.1 ^ 2 - b.2 ^ 2) ?_)
    · simp only [mem_ofPred_eq, sqDist, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hc ⊢
      linear_combination hc
    · rcases ne_or_ne_of_ne hab with h | h
      · exact Or.inr (Or.inl (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h)))
      · exact Or.inr (Or.inr (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h)))
  filter_upwards [ae_of_slice _ (measurableSet_sqDist_eq 0 1 0 2) h1,
    ae_of_slice _ (measurableSet_sqDist_eq 0 1 1 2) h2,
    ae_of_slice _ (measurableSet_sqDist_eq 0 2 1 2) h3, ae_ne_zero_one] with q e1 e2 e3 h
  exact ⟨e1 h, e2 h, e3 h⟩

lemma ptLaw_absolutelyContinuous (K : Set (ℝ × ℝ)) (n : ℕ) :
    ptLaw K n ≪ (volume : Measure (Fin n → ℝ × ℝ)) := by
  rw [ptLaw, ← Measure.restrict_pi_pi]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self

lemma ae_ptLaw_of_ae {K : Set (ℝ × ℝ)} {n : ℕ} {P : (Fin n → ℝ × ℝ) → Prop}
    (h : ∀ᵐ q ∂volume, P q) : ∀ᵐ q ∂ptLaw K n, P q :=
  (ptLaw_absolutelyContinuous K n).ae_le h

lemma isDiamLE_iff_isDiamLT {q : Fin 3 → ℝ × ℝ}
    (hq : sqDist 1 (q 0) (q 1) ≠ sqDist 1 (q 0) (q 2) ∧
      sqDist 1 (q 0) (q 1) ≠ sqDist 1 (q 1) (q 2) ∧
      sqDist 1 (q 0) (q 2) ≠ sqDist 1 (q 1) (q 2)) :
    IsDiamLE 1 q 0 1 ↔ IsDiamLT 1 q 0 1 := by
  obtain ⟨e1, e2, -⟩ := hq
  constructor
  · intro h a b hab h1 h2
    have key : ∀ a b, sqDist 1 (q a) (q b) ≠ sqDist 1 (q 0) (q 1) →
        sqDist 1 (q a) (q b) < sqDist 1 (q 0) (q 1) := fun a b hne => lt_of_le_of_ne (h a b) hne
    apply key
    fin_cases a <;> fin_cases b <;> simp at hab h1 h2 ⊢
    · exact Ne.symm e1
    · exact Ne.symm e2
    · rw [sqDist_comm]; exact Ne.symm e1
    · rw [sqDist_comm]; exact Ne.symm e2
  · intro h a b
    by_cases hab : a = b
    · subst hab; simp [sqDist_nonneg zero_le_one]
    by_cases h1 : (a, b) = (0, 1)
    · simp only [Prod.mk.injEq] at h1; rw [h1.1, h1.2]
    by_cases h2 : (a, b) = (1, 0)
    · simp only [Prod.mk.injEq] at h2; rw [h2.1, h2.2, sqDist_comm]
    exact (h a b hab h1 h2).le

theorem emptyProb_three_eq (K : Set (ℝ × ℝ)) (N : ℕ) :
    emptyProb K 3 N = 3 * diamProb K 1 (fun q => IsDiamLT 1 q 0 1) N := by
  have heq : diamProb K 1 (fun q => IsDiamLE 1 q 0 1) N =
      diamProb K 1 (fun q => IsDiamLT 1 q 0 1) N := by
    unfold diamProb
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ptLaw_of_ae (K := K) ae_sqDist_ne] with q hq
    have hiff : IsDiamLE 1 q 0 1 ↔ IsDiamLT 1 q 0 1 := isDiamLE_iff_isDiamLT hq
    simp only [Set.indicator, mem_ofPred_eq]
    split_ifs with ha hb hb
    · rfl
    · exact absurd ⟨ha.1, hiff.mp ha.2⟩ hb
    · exact absurd ⟨hb.1, hiff.mpr hb.2⟩ ha
    · rfl
  have hLT := diamProb_lt_le K 1 N
  have hLE := two_mul_emptyProb_le K 1 N
  rw [heq] at hLE
  norm_num at hLT hLE
  have h2 : 2 * emptyProb K 3 N = 2 * (3 * diamProb K 1 (fun q => IsDiamLT 1 q 0 1) N) := by
    rw [← mul_assoc]; norm_num
    exact le_antisymm hLE hLT
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp h2

lemma isDiamLT_iff_of_sqDist_eq {k : ℕ} {q v : Fin k → ℝ × ℝ} {L : ℝ} (hL : 0 < L)
    (h : ∀ a b, sqDist 1 (q a) (q b) = L * sqDist 1 (v a) (v b)) (i j : Fin k) :
    IsDiamLT 1 q i j ↔ IsDiamLT 1 v i j := by
  simp only [IsDiamLT, h, mul_lt_mul_iff_right₀ hL]

theorem isDiamLT_tri3_pairMap_iff {p₁ p₂ : ℝ × ℝ} (h : p₁ ≠ p₂) (w : ℝ × ℝ) :
    IsDiamLT 1 (tri3 p₁ p₂ (pairMap p₁ p₂ 1 w)) 0 1 ↔ w ∈ lens := by
  set v : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), w] with hv
  have hq : tri3 p₁ p₂ (pairMap p₁ p₂ 1 w) = fun i => pairMap p₁ p₂ 1 (v i) := by
    funext i
    fin_cases i <;> simp [hv, tri3, cons2]
    rfl
  rw [hq, isDiamLT_iff_of_sqDist_eq (q := fun i => pairMap p₁ p₂ 1 (v i)) (v := v)
    (sqDist_one_pos h) (fun a b => by rw [sqDist_pairMap, one_pow])]
  rw [mem_lens]
  constructor
  · intro hd
    have h20 := hd 2 0 (by decide) (by decide) (by decide)
    have h21 := hd 2 1 (by decide) (by decide) (by decide)
    norm_num [hv, sqDist] at h20 h21 ⊢
    exact ⟨h20, h21⟩
  · rintro ⟨h0, h1⟩ a b hab ha hb
    simp only [sqDist] at h0 h1
    fin_cases a <;> fin_cases b
    all_goals first
      | exact absurd rfl hab
      | exact absurd rfl ha
      | exact absurd rfl hb
      | (simp [hv, sqDist]; nlinarith)

end KHoles
