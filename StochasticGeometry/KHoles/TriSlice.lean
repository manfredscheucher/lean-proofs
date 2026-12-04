/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.NcDefs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The frame triangle as a tent region

For a pair in its frame (base points `(0,0)` and `(ℓ,0)`) and an apex `(x, h)` with
`0 < x < ℓ`, `0 < h`, the triangle `triP ℓ (x,h)` is the region under the tent `h · tentP ℓ x`:

* `tentP_eq_min`, `tentP_nonneg`, `tentP_le_one`, `tentP_self`, `tentP_eq_left`,
  `tentP_eq_right`, `tentP_eq_tent` (scaling), `tentP_le_of_sub` (tent comparison on a
  subinterval), and the integrals `lintegral_tentP` (`∫_0^ℓ tentP = ℓ/2`) and
  `lintegral_tentP_Icc_ge` (`∫_α^β tentP ≥ (β-α)/2` when `α ≤ x ≤ β`).
* `triP_eq_slices`: the triangle as `{0 ≤ s ≤ ℓ, 0 ≤ t ≤ h · tentP ℓ x s}`;
  `aP_eq_lintegral`: `aP` as an integral over the slices `s ∈ [0, ℓ]`.
* `triP_subset`, `aP_mono` (monotone in the height).
* Reflections `(s,t) ↦ (s,-t)` and `(s,t) ↦ (ℓ-s,t)`: `aP_reflect_y`, `aP_reflect_x`,
  invariance of `lensP`, `lensP_bounds`, `eventually_mem_lensP`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KHoles

/-! ### Tent facts -/

section Tent

variable {ℓ x : ℝ}

lemma measurable_tentP (ℓ x : ℝ) : Measurable (tentP ℓ x) := by
  unfold tentP
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

/-- Left of the apex the tent is `s / x`. -/
lemma tentP_eq_left {s : ℝ} (hs : s ≤ x) : tentP ℓ x s = s / x := by
  simp [tentP, hs]

/-- Right of the apex (apex included) the tent is `(ℓ - s) / (ℓ - x)`. -/
lemma tentP_eq_right (hx : 0 < x) (hxℓ : x < ℓ) {s : ℝ} (hs : x ≤ s) :
    tentP ℓ x s = (ℓ - s) / (ℓ - x) := by
  unfold tentP
  split_ifs with h
  · have : s = x := le_antisymm h hs
    subst this
    rw [div_self hx.ne', div_self (sub_pos.2 hxℓ).ne']
  · rfl

lemma tentP_self (hx : 0 < x) : tentP ℓ x x = 1 := by
  rw [tentP_eq_left le_rfl, div_self hx.ne']

/-- For `0 < x < ℓ` the tent is the minimum of its two linear pieces. -/
lemma tentP_eq_min (hx : 0 < x) (hxℓ : x < ℓ) (s : ℝ) :
    tentP ℓ x s = min (s / x) ((ℓ - s) / (ℓ - x)) := by
  have hl : 0 < ℓ - x := sub_pos.2 hxℓ
  rcases le_total s x with hs | hs
  · rw [tentP_eq_left hs, min_eq_left]
    calc s / x ≤ 1 := (div_le_one hx).2 hs
      _ ≤ (ℓ - s) / (ℓ - x) := (one_le_div hl).2 (by linarith)
  · rw [tentP_eq_right hx hxℓ hs, min_eq_right]
    calc (ℓ - s) / (ℓ - x) ≤ 1 := (div_le_one hl).2 (by linarith)
      _ ≤ s / x := (one_le_div hx).2 hs

lemma tentP_nonneg (hx : 0 < x) (hxℓ : x < ℓ) {s : ℝ} (hs : s ∈ Icc 0 ℓ) : 0 ≤ tentP ℓ x s := by
  rw [tentP_eq_min hx hxℓ]
  exact le_min (div_nonneg hs.1 hx.le) (div_nonneg (by linarith [hs.2]) (by linarith))

lemma tentP_le_one (hx : 0 < x) (hxℓ : x < ℓ) (s : ℝ) : tentP ℓ x s ≤ 1 := by
  rcases le_total s x with hs | hs
  · rw [tentP_eq_left hs]; exact (div_le_one hx).2 hs
  · rw [tentP_eq_right hx hxℓ hs]; exact (div_le_one (by linarith)).2 (by linarith)

/-- Scaling: `tentP ℓ x s = τ_{x/ℓ}(s/ℓ)`. -/
lemma tentP_eq_tent (hℓ : 0 < ℓ) (x s : ℝ) : tentP ℓ x s = tent (x / ℓ) (s / ℓ) := by
  have h1 : ∀ a : ℝ, 1 - a / ℓ = (ℓ - a) / ℓ := fun a => by field_simp
  simp only [tent_def, tentP, div_le_div_iff_of_pos_right hℓ, h1,
    div_div_div_cancel_right₀ hℓ.ne']

/-- Tent comparison: on a subinterval `[α, β] ∋ x` of `[0, ℓ]` the tent of `[α, β]` with the
same apex lies below the tent of `[0, ℓ]`. -/
lemma tentP_le_of_sub (hx : 0 < x) (hxℓ : x < ℓ) {α β s : ℝ} (hα : 0 ≤ α) (hαx : α ≤ x)
    (hβ : β ≤ ℓ) (hs : s ∈ Icc α β) :
    tentP (β - α) (x - α) (s - α) ≤ tentP ℓ x s := by
  rcases le_or_gt s x with h | h
  · rw [tentP_eq_left h, tentP_eq_left (by linarith)]
    rcases eq_or_lt_of_le hαx with he | hlt
    · have : s - α = 0 := by linarith [hs.1]
      rw [this, zero_div]
      exact div_nonneg (by linarith [hs.1]) hx.le
    · rw [div_le_div_iff₀ (by linarith) hx]
      nlinarith [hs.1]
  · rw [tentP_eq_right hx hxℓ h.le, tentP]
    rw [if_neg (by linarith)]
    have hβx : 0 < β - x := by linarith [hs.2]
    rw [show β - α - (s - α) = β - s by ring, show β - α - (x - α) = β - x by ring,
      div_le_div_iff₀ hβx (by linarith)]
    nlinarith [hs.2]

/-- `∫⁻` of `ofReal f` over `[a, b]` for a continuous `f ≥ 0` on `[a, b]`. -/
lemma lintegral_Icc_ofReal {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h0 : ∀ s ∈ Icc a b, 0 ≤ f s) :
    ∫⁻ s in Icc a b, ENNReal.ofReal (f s) = ENNReal.ofReal (∫ s in a..b, f s) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc)]
  exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall h0)

/-- Splitting `∫⁻` over `[α, β]` at `x ∈ [α, β]`. -/
lemma lintegral_Icc_split (f : ℝ → ℝ≥0∞) {α x β : ℝ} (hαx : α ≤ x) (hxβ : x ≤ β) :
    ∫⁻ s in Icc α β, f s = (∫⁻ s in Icc α x, f s) + ∫⁻ s in Icc x β, f s := by
  rw [← Icc_union_Ioc_eq_Icc hαx hxβ, lintegral_union measurableSet_Ioc
    (Set.disjoint_left.2 fun s h1 h2 => by linarith [h1.2, h2.1]),
    setLIntegral_congr Ioc_ae_eq_Icc]

/-- Left piece: `∫_α^x tentP = (x² - α²) / (2x)` for `0 ≤ α ≤ x`. -/
lemma lintegral_tentP_left (hx : 0 < x) {α : ℝ} (hα : 0 ≤ α) (hαx : α ≤ x) :
    ∫⁻ s in Icc α x, ENNReal.ofReal (tentP ℓ x s) = ENNReal.ofReal ((x ^ 2 - α ^ 2) / (2 * x)) := by
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun s => ENNReal.ofReal (s / x))
    (fun s hs => by rw [tentP_eq_left hs.2]),
    lintegral_Icc_ofReal (by fun_prop) hαx (fun s hs => div_nonneg (by linarith [hs.1]) hx.le),
    intervalIntegral.integral_div, integral_id]
  congr 1
  field_simp

/-- Right piece: `∫_x^β tentP = ((ℓ-x)² - (ℓ-β)²) / (2(ℓ-x))` for `x ≤ β ≤ ℓ`. -/
lemma lintegral_tentP_right (hx : 0 < x) (hxℓ : x < ℓ) {β : ℝ} (hxβ : x ≤ β) (hβ : β ≤ ℓ) :
    ∫⁻ s in Icc x β, ENNReal.ofReal (tentP ℓ x s) =
      ENNReal.ofReal (((ℓ - x) ^ 2 - (ℓ - β) ^ 2) / (2 * (ℓ - x))) := by
  have hl : 0 < ℓ - x := sub_pos.2 hxℓ
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun s => ENNReal.ofReal ((ℓ - s) / (ℓ - x)))
    (fun s hs => by rw [tentP_eq_right hx hxℓ hs.1]),
    lintegral_Icc_ofReal (by fun_prop) hxβ (fun s hs => div_nonneg (by linarith [hs.2]) hl.le),
    intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  congr 1
  field_simp
  ring

/-- `∫_0^ℓ tentP ℓ x = ℓ / 2`. -/
theorem lintegral_tentP (hx : 0 < x) (hxℓ : x < ℓ) :
    ∫⁻ s in Icc 0 ℓ, ENNReal.ofReal (tentP ℓ x s) = ENNReal.ofReal (ℓ / 2) := by
  have hl : 0 < ℓ - x := sub_pos.2 hxℓ
  rw [lintegral_Icc_split _ hx.le hxℓ.le, lintegral_tentP_left hx le_rfl hx.le,
    lintegral_tentP_right hx hxℓ hxℓ.le le_rfl,
    ← ENNReal.ofReal_add (div_nonneg (by nlinarith) (by linarith))
      (div_nonneg (by nlinarith) (by linarith))]
  congr 1
  field_simp
  ring

/-- `∫_α^β tentP ℓ x ≥ (β - α) / 2` for `0 ≤ α ≤ x ≤ β ≤ ℓ`. -/
theorem lintegral_tentP_Icc_ge (hx : 0 < x) (hxℓ : x < ℓ) {α β : ℝ} (hα : 0 ≤ α)
    (hαx : α ≤ x) (hxβ : x ≤ β) (hβ : β ≤ ℓ) :
    ENNReal.ofReal ((β - α) / 2) ≤ ∫⁻ s in Icc α β, ENNReal.ofReal (tentP ℓ x s) := by
  have hl : 0 < ℓ - x := sub_pos.2 hxℓ
  rw [lintegral_Icc_split _ hαx hxβ, lintegral_tentP_left hx hα hαx,
    lintegral_tentP_right hx hxℓ hxβ hβ]
  have e : (β - α) / 2 = (x - α) / 2 + (β - x) / 2 := by ring
  rw [e, ENNReal.ofReal_add (by linarith) (by linarith)]
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [le_div_iff₀ (by positivity)]; nlinarith

end Tent

/-! ### The triangle as a tent region -/

section Triangle

variable {ℓ x h : ℝ}

/-- Membership in the tent region in linear form. -/
lemma mem_slices_iff (hx : 0 < x) (hxℓ : x < ℓ) (hh : 0 < h) (q : ℝ × ℝ) :
    (0 ≤ q.1 ∧ q.1 ≤ ℓ ∧ 0 ≤ q.2 ∧ q.2 ≤ h * tentP ℓ x q.1) ↔
      (0 ≤ q.2 ∧ x * q.2 ≤ h * q.1 ∧ (ℓ - x) * q.2 ≤ h * (ℓ - q.1)) := by
  have hl : 0 < ℓ - x := sub_pos.2 hxℓ
  rw [tentP_eq_min hx hxℓ, mul_min_of_nonneg _ _ hh.le, le_min_iff, ← mul_div_assoc,
    ← mul_div_assoc, le_div_iff₀ hx, le_div_iff₀ hl]
  constructor
  · rintro ⟨-, -, h2, h3, h4⟩
    exact ⟨h2, by linarith, by linarith⟩
  · rintro ⟨h2, h3, h4⟩
    refine ⟨?_, ?_, h2, by linarith, by linarith⟩
    · nlinarith [mul_nonneg hx.le h2]
    · nlinarith [mul_nonneg hl.le h2]

/-- The triangle `conv {(0,0), (ℓ,0), (x,h)}` is the region under the tent `h · tentP ℓ x`. -/
theorem triP_eq_slices (hx : 0 < x) (hxℓ : x < ℓ) (hh : 0 < h) :
    triP ℓ (x, h) = {q | 0 ≤ q.1 ∧ q.1 ≤ ℓ ∧ 0 ≤ q.2 ∧ q.2 ≤ h * tentP ℓ x q.1} := by
  have hl : 0 < ℓ - x := sub_pos.2 hxℓ
  have hS : {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ ℓ ∧ 0 ≤ q.2 ∧ q.2 ≤ h * tentP ℓ x q.1} =
      {q | 0 ≤ q.2 ∧ x * q.2 ≤ h * q.1 ∧ (ℓ - x) * q.2 ≤ h * (ℓ - q.1)} :=
    Set.ext fun q => mem_slices_iff hx hxℓ hh q
  rw [hS]
  apply Subset.antisymm
  · refine convexHull_min ?_ ?_
    · intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> simp only [mem_ofPred_eq] <;>
        refine ⟨by linarith, by nlinarith, by nlinarith⟩
    · intro p hp q hq a b ha hb hab
      simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hp hq ⊢
      have hb' : b = 1 - a := by linarith
      subst hb'
      refine ⟨by nlinarith, ?_, ?_⟩
      · nlinarith [mul_le_mul_of_nonneg_left hp.2.1 ha, mul_le_mul_of_nonneg_left hq.2.1 hb]
      · nlinarith [mul_le_mul_of_nonneg_left hp.2.2 ha, mul_le_mul_of_nonneg_left hq.2.2 hb]
  · rintro ⟨s, t⟩ ⟨h2, h3, h4⟩
    set l₃ := t / h
    set l₂ := (h * s - x * t) / (h * ℓ)
    set l₁ := (h * (ℓ - s) - (ℓ - x) * t) / (h * ℓ)
    have hℓ : 0 < ℓ := by linarith
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ (![l₁, l₂, l₃] : Fin 3 → ℝ) i := by
      intro i _
      fin_cases i
      · exact div_nonneg (by linarith) (by positivity)
      · exact div_nonneg (by linarith) (by positivity)
      · exact div_nonneg h2 hh.le
    have hsum : ∑ i, (![l₁, l₂, l₃] : Fin 3 → ℝ) i = 1 := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, l₁, l₂, l₃]
      field_simp
      ring
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        (![((0 : ℝ), (0 : ℝ)), (ℓ, 0), (x, h)] : Fin 3 → ℝ × ℝ) i ∈
          convexHull ℝ {((0 : ℝ), (0 : ℝ)), (ℓ, 0), (x, h)} := by
      intro i _
      apply subset_convexHull
      fin_cases i <;> simp
    have hmem := (convex_convexHull ℝ _).sum_mem hw hsum hz
    have key : ∑ i, (![l₁, l₂, l₃] : Fin 3 → ℝ) i •
        (![((0 : ℝ), (0 : ℝ)), (ℓ, 0), (x, h)] : Fin 3 → ℝ × ℝ) i = (s, t) := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, l₁, l₂, l₃]
        field_simp
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, l₁, l₂, l₃]
        field_simp
        ring
    rw [key] at hmem
    exact hmem

lemma measurableSet_slices (ℓ x h : ℝ) :
    MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ ℓ ∧ 0 ≤ q.2 ∧ q.2 ≤ h * tentP ℓ x q.1} := by
  have hm : Measurable fun q : ℝ × ℝ => h * tentP ℓ x q.1 :=
    measurable_const.mul ((measurable_tentP ℓ x).comp measurable_fst)
  simp only [ofPred_and]
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd hm)))

/-- `a(x,h)` as an integral over the vertical slices `s ∈ [0, ℓ]`. -/
theorem aP_eq_lintegral (hx : 0 < x) (hxℓ : x < ℓ) (hh : 0 < h) {K₀ : Set (ℝ × ℝ)}
    (hK₀ : MeasurableSet K₀) :
    aP K₀ ℓ (x, h) =
      ∫⁻ s in Icc 0 ℓ, volume {t | t ∈ Icc 0 (h * tentP ℓ x s) ∧ (s, t) ∈ K₀} := by
  rw [aP, triP_eq_slices hx hxℓ hh, Measure.volume_eq_prod,
    Measure.prod_apply ((measurableSet_slices ℓ x h).inter hK₀),
    ← lintegral_indicator measurableSet_Icc]
  congr 1
  funext s
  by_cases hs : s ∈ Icc 0 ℓ
  · rw [indicator_of_mem hs]
    congr 1
    ext t
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_Icc]
    exact ⟨fun h => ⟨h.1.2.2, h.2⟩, fun h => ⟨⟨hs.1, hs.2, h.1⟩, h.2⟩⟩
  · rw [indicator_of_notMem hs]
    convert measure_empty (μ := (volume : Measure ℝ))
    ext t
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h => hs ⟨h.1.1, h.1.2.1⟩

/-- A convex set containing the three vertices contains the triangle. -/
theorem triP_subset {C₀ : Set (ℝ × ℝ)} (hC : Convex ℝ C₀) {q : ℝ × ℝ} (h0 : ((0 : ℝ), (0 : ℝ)) ∈ C₀)
    (hℓ : (ℓ, (0 : ℝ)) ∈ C₀) (hq : q ∈ C₀) : triP ℓ q ⊆ C₀ :=
  convexHull_min (insert_subset_iff.2 ⟨h0, insert_subset_iff.2 ⟨hℓ, singleton_subset_iff.2 hq⟩⟩) hC

/-- The triangle grows with the height of the apex. -/
lemma triP_mono (hx : 0 < x) (hxℓ : x < ℓ) (hh : 0 < h) {h' : ℝ} (hhh : h ≤ h') :
    triP ℓ (x, h) ⊆ triP ℓ (x, h') := by
  have hh' : 0 < h' := hh.trans_le hhh
  refine triP_subset (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
    (subset_convexHull ℝ _ (by simp)) ?_
  show (x, h) ∈ triP ℓ (x, h')
  rw [triP_eq_slices hx hxℓ hh']
  exact ⟨hx.le, hxℓ.le, hh.le, by rw [tentP_self hx, mul_one]; exact hhh⟩

theorem aP_mono (hx : 0 < x) (hxℓ : x < ℓ) {K₀ : Set (ℝ × ℝ)} (hh : 0 < h) {h' : ℝ}
    (hhh : h ≤ h') : aP K₀ ℓ (x, h) ≤ aP K₀ ℓ (x, h') :=
  measure_mono (inter_subset_inter_left _ (triP_mono hx hxℓ hh hhh))

end Triangle

/-! ### Reflections -/

section Reflect

/-- The reflection `(s,t) ↦ (s,-t)` as a measurable equivalence. -/
private def reflYEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun q := (q.1, -q.2)
  invFun q := (q.1, -q.2)
  left_inv q := by simp
  right_inv q := by simp
  measurable_toFun := (measurable_fst.prodMk measurable_snd.neg :
    Measurable fun q : ℝ × ℝ => (q.1, -q.2))
  measurable_invFun := (measurable_fst.prodMk measurable_snd.neg :
    Measurable fun q : ℝ × ℝ => (q.1, -q.2))

/-- The reflection `(s,t) ↦ (ℓ-s,t)` as a measurable equivalence. -/
private def reflXEquiv (ℓ : ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun q := (ℓ - q.1, q.2)
  invFun q := (ℓ - q.1, q.2)
  left_inv q := by simp
  right_inv q := by simp
  measurable_toFun := ((measurable_const.sub measurable_fst).prodMk measurable_snd :
    Measurable fun q : ℝ × ℝ => (ℓ - q.1, q.2))
  measurable_invFun := ((measurable_const.sub measurable_fst).prodMk measurable_snd :
    Measurable fun q : ℝ × ℝ => (ℓ - q.1, q.2))

private lemma reflYEquiv_mp : MeasurePreserving reflYEquiv volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

private lemma reflXEquiv_mp (ℓ : ℝ) : MeasurePreserving (reflXEquiv ℓ) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_sub_left volume ℓ).prod (MeasurePreserving.id volume)

/-- The reflection `(s,t) ↦ (s,-t)` as an affine map. -/
private def reflYAff : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) where
  toFun q := (q.1, -q.2)
  linear := LinearMap.prodMap LinearMap.id (-LinearMap.id)
  map_vadd' p v := by
    ext
    · simp [vadd_eq_add]
    · simp [vadd_eq_add]; ring

/-- The reflection `(s,t) ↦ (ℓ-s,t)` as an affine map. -/
private def reflXAff (ℓ : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) where
  toFun q := (ℓ - q.1, q.2)
  linear := LinearMap.prodMap (-LinearMap.id) LinearMap.id
  map_vadd' p v := by
    ext
    · simp [vadd_eq_add]; ring
    · simp [vadd_eq_add]

/-- `aP` of an involutive affine measure-preserving map: shared step of the reflections. -/
private lemma aP_reflect_aux (e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) (he : MeasurePreserving e volume volume)
    (f : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (hfe : ∀ q, f q = e q) (hinv : ∀ q, e (e q) = q)
    (K₀ : Set (ℝ × ℝ)) (ℓ : ℝ) (q q' : ℝ × ℝ)
    (hV : f '' {((0 : ℝ), (0 : ℝ)), (ℓ, 0), q} = {((0 : ℝ), (0 : ℝ)), (ℓ, 0), q'}) :
    aP K₀ ℓ q' = aP (e ⁻¹' K₀) ℓ q := by
  have hT : triP ℓ q' = e ⁻¹' triP ℓ q := by
    have hinv' : Function.Involutive e := hinv
    have hfe' : (f : ℝ × ℝ → ℝ × ℝ) = e := funext hfe
    rw [triP, triP, ← hV, ← AffineMap.image_convexHull, hfe', hinv'.image_eq_preimage_symm]
  have : triP ℓ q' ∩ K₀ = e ⁻¹' (triP ℓ q ∩ e ⁻¹' K₀) := by
    rw [preimage_inter, ← hT, ← preimage_comp]
    congr 1
    ext p
    simp [hinv]
  rw [aP, aP, this, he.measure_preimage_equiv]

/-- Reflection in the base line: `a(x,-h)` for `K₀` is `a(x,h)` for the reflected set. -/
theorem aP_reflect_y (K₀ : Set (ℝ × ℝ)) (ℓ x h : ℝ) :
    aP K₀ ℓ (x, -h) = aP ((fun q : ℝ × ℝ => (q.1, -q.2)) ⁻¹' K₀) ℓ (x, h) :=
  aP_reflect_aux reflYEquiv reflYEquiv_mp reflYAff (fun _ => rfl)
    (fun q => by simp [reflYEquiv]) K₀ ℓ (x, h) (x, -h) (by
      simp [image_insert_eq, reflYAff])

/-- Reflection in the perpendicular bisector of the base. -/
theorem aP_reflect_x (K₀ : Set (ℝ × ℝ)) (ℓ x h : ℝ) :
    aP K₀ ℓ (ℓ - x, h) = aP ((fun q : ℝ × ℝ => (ℓ - q.1, q.2)) ⁻¹' K₀) ℓ (x, h) :=
  aP_reflect_aux (reflXEquiv ℓ) (reflXEquiv_mp ℓ) (reflXAff ℓ) (fun _ => rfl)
    (fun q => by simp [reflXEquiv]) K₀ ℓ (x, h) (ℓ - x, h) (by
      simp [image_insert_eq, reflXAff, insert_comm])

theorem lensP_reflect_y (ℓ : ℝ) :
    (fun q : ℝ × ℝ => (q.1, -q.2)) ⁻¹' lensP ℓ = lensP ℓ := by
  ext q
  simp only [mem_preimage, mem_lensP, sqDist]
  ring_nf

theorem lensP_reflect_x (ℓ : ℝ) :
    (fun q : ℝ × ℝ => (ℓ - q.1, q.2)) ⁻¹' lensP ℓ = lensP ℓ := by
  ext q
  simp only [mem_preimage, mem_lensP, sqDist]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩

/-- The lens lies in the strip `0 < s < ℓ` and has height less than `ℓ`. -/
theorem lensP_bounds {ℓ : ℝ} (hℓ : 0 < ℓ) {q : ℝ × ℝ} (hq : q ∈ lensP ℓ) :
    0 < q.1 ∧ q.1 < ℓ ∧ |q.2| < ℓ := by
  obtain ⟨h1, h2⟩ := hq
  simp only [sqDist, one_mul, sub_zero] at h1 h2
  refine ⟨by nlinarith [sq_nonneg q.2], ?_, ?_⟩
  · nlinarith [sq_nonneg q.2, sq_nonneg (q.1 + ℓ)]
  · exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg q.1]) hℓ.le

/-- Points `(x, y)` with `0 < x < ℓ` and `y` near `0` lie in the lens. -/
theorem eventually_mem_lensP {ℓ x : ℝ} (hx : 0 < x) (hxℓ : x < ℓ) :
    ∀ᶠ y in 𝓝 (0 : ℝ), ((x, y) : ℝ × ℝ) ∈ lensP ℓ := by
  have h1 : Tendsto (fun y : ℝ => sqDist 1 (x, y) (0, 0)) (𝓝 0) (𝓝 (x ^ 2)) := by
    have := ((by unfold sqDist; fun_prop :
      Continuous fun y : ℝ => sqDist 1 (x, y) (0, 0))).tendsto 0
    simpa [sqDist] using this
  have h2 : Tendsto (fun y : ℝ => sqDist 1 (x, y) (ℓ, 0)) (𝓝 0) (𝓝 ((x - ℓ) ^ 2)) := by
    have := ((by unfold sqDist; fun_prop :
      Continuous fun y : ℝ => sqDist 1 (x, y) (ℓ, 0))).tendsto 0
    simpa [sqDist] using this
  filter_upwards [h1.eventually_lt_const (show x ^ 2 < ℓ ^ 2 by nlinarith),
    h2.eventually_lt_const (show (x - ℓ) ^ 2 < ℓ ^ 2 by nlinarith)]
    with y hy1 hy2
  exact ⟨hy1, hy2⟩

end Reflect

end KHoles
