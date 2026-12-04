/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.CanonCalc
import KHoles.Layer

/-!
# Region bounds for the per-pair domination

Shared by `CanonMiss.lean` and `CanonCross.lean`. Throughout `a : ℝ × ℝ → ℝ≥0∞` is an arbitrary
function (in the applications `a = aP K₀ ℓ`), `4 ≤ n`, `N = n - 2`, `m = n - 3`, and every bound
is for `N ∫_R (1 - a(q))^m dq` over a region `R` on which `a` has a lower bound:

* `one_sub_pow_le_exp_of_le`: `ofReal X ≤ A ⇒ (1 - A)^m ≤ e^{-m X}`;
* `mul_setLIntegral_le_union`: splitting `R ⊆ R₁ ∪ R₂`;
* `region_strip_le`: `R ⊆ I × (0, ∞)`, `|I| ≤ w`, `a(q) ≥ q₂ A` ⇒ bound `w · 2/A`;
* `region_tall_le`: `R` above height `h₀ > 0`, `q₁ ∈ I` with `|I| ≤ w`, `a(q) ≥ q₂²/4`
  ⇒ bound `w · 8/h₀`;
* `region_layer_le`: `R ⊆ K`, `a(q) ≥ max(α, d(q)²/4)` (`d = inrad K`, `LayerBound K CK`)
  ⇒ bound `8 (CK + 1)/√α`;
* `region_high_le`: the combination used above a threshold `h₀`: `a ≥ α` and
  `a ≥ min(d, q₂)²/4` (the form of `aP_ge_sector`), and `q₁ ∈ I` whenever `d(q) ≥ q₂`
  ⇒ bound `w · 8/h₀ + 8 (CK + 1)/√α`.

No measurability of `R` or of `a` is needed.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-- `(1 - A)^m ≤ e^{-m X}` whenever `0 ≤ X` and `ofReal X ≤ A`. -/
theorem one_sub_pow_le_exp_of_le {A : ℝ≥0∞} {X : ℝ} (hX : 0 ≤ X) (hXA : ENNReal.ofReal X ≤ A)
    (m : ℕ) : (1 - A) ^ m ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) * X)) := by
  calc (1 - A) ^ m ≤ (1 - ENNReal.ofReal X) ^ m := by gcongr
    _ ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) * (ENNReal.ofReal X).toReal)) :=
        one_sub_pow_le_exp _ m
    _ = ENNReal.ofReal (Real.exp (-(m : ℝ) * X)) := by rw [ENNReal.toReal_ofReal hX]

/-- `c ∫_R f ≤ c ∫_{R₁} f + c ∫_{R₂} f` for `R ⊆ R₁ ∪ R₂`. -/
theorem mul_setLIntegral_le_union (c : ℝ≥0∞) (f : ℝ × ℝ → ℝ≥0∞) {R R₁ R₂ : Set (ℝ × ℝ)}
    (hR : R ⊆ R₁ ∪ R₂) :
    c * ∫⁻ q in R, f q ≤ c * (∫⁻ q in R₁, f q) + c * ∫⁻ q in R₂, f q := by
  rw [← mul_add]
  exact mul_le_mul_right ((lintegral_mono_set hR).trans (lintegral_union_le _ _ _)) c

/-- `N (1 - A)^m ≤ ofReal (N e^{-m X})` for `0 ≤ X ≤ A`. -/
lemma natSub_mul_one_sub_pow_le {n : ℕ} {A : ℝ≥0∞} {X : ℝ} (hX : 0 ≤ X)
    (hXA : ENNReal.ofReal X ≤ A) :
    ((n - 2 : ℕ) : ℝ≥0∞) * (1 - A) ^ (n - 3) ≤
      ENNReal.ofReal (((n - 2 : ℕ) : ℝ) * Real.exp (-((n - 3 : ℕ) : ℝ) * X)) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  gcongr
  exact one_sub_pow_le_exp_of_le hX hXA _

/-- Strip bound: if `R ⊆ I × (0, ∞)`, `|I| ≤ w` and `a(q) ≥ q₂ A` on `R`, then
`N ∫_R (1 - a)^m ≤ w · 2/A`. -/
theorem region_strip_le {n : ℕ} (hn : 4 ≤ n) {a : ℝ × ℝ → ℝ≥0∞} {A w : ℝ} (hA : 0 < A)
    {I : Set ℝ} (hI : volume I ≤ ENNReal.ofReal w) {R : Set (ℝ × ℝ)} (hR : R ⊆ I ×ˢ Ioi 0)
    (ha : ∀ q ∈ R, ENNReal.ofReal (q.2 * A) ≤ a q) :
    ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in R, (1 - a q) ^ (n - 3) ≤
      ENNReal.ofReal w * ENNReal.ofReal (2 / A) := by
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine le_trans ?_ (setLIntegral_strip_exp_le hn hA hI hR)
  refine setLIntegral_mono (by fun_prop) fun q hq => ?_
  have hq2 : 0 < q.2 := (hR hq).2
  exact natSub_mul_one_sub_pow_le (by positivity) (ha q hq)

/-- Tall bound: if every `q ∈ R` has `q₂ > h₀ > 0` and `q₁ ∈ I` with `|I| ≤ w`, and
`a(q) ≥ q₂²/4` on `R`, then `N ∫_R (1 - a)^m ≤ w · 8/h₀`. -/
theorem region_tall_le {n : ℕ} (hn : 4 ≤ n) {a : ℝ × ℝ → ℝ≥0∞} {h₀ w : ℝ} (hh₀ : 0 < h₀)
    {I : Set ℝ} (hI : volume I ≤ ENNReal.ofReal w) {R : Set (ℝ × ℝ)}
    (hR : ∀ q ∈ R, h₀ < q.2 ∧ q.1 ∈ I) (ha : ∀ q ∈ R, ENNReal.ofReal (q.2 ^ 2 / 4) ≤ a q) :
    ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in R, (1 - a q) ^ (n - 3) ≤
      ENNReal.ofReal w * ENNReal.ofReal (8 / h₀) := by
  set T := toMeasurable volume I
  have hT : MeasurableSet (T ×ˢ Ioi h₀) := (measurableSet_toMeasurable _ _).prod measurableSet_Ioi
  have hf : Measurable fun h : ℝ => ENNReal.ofReal (8 / h ^ 2) := by fun_prop
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  calc ∫⁻ q in R, ((n - 2 : ℕ) : ℝ≥0∞) * (1 - a q) ^ (n - 3)
      ≤ ∫⁻ q in R, ENNReal.ofReal (8 / q.2 ^ 2) := by
        refine setLIntegral_mono (hf.comp measurable_snd) fun q hq => ?_
        have hq2 : 0 < q.2 := hh₀.trans (hR q hq).1
        exact (natSub_mul_one_sub_pow_le (by positivity) (ha q hq)).trans
          (ENNReal.ofReal_le_ofReal (N_exp_sq_le hn hq2))
    _ ≤ ∫⁻ q in T ×ˢ Ioi h₀, ENNReal.ofReal (8 / q.2 ^ 2) :=
        lintegral_mono_set fun q hq =>
          ⟨subset_toMeasurable _ _ (hR q hq).2, (hR q hq).1⟩
    _ ≤ ∫⁻ h in Ioi h₀, ENNReal.ofReal w * ENNReal.ofReal (8 / h ^ 2) :=
        setLIntegral_le_of_fiber hT measurableSet_Ioi hf (I := fun _ => T)
          (fun q hq => ⟨hq.2, hq.1⟩) fun _ _ => by rw [measure_toMeasurable]; exact hI
    _ = ENNReal.ofReal w * ENNReal.ofReal (8 / h₀) := by
        rw [lintegral_const_mul _ hf, lintegral_inv_sq_Ioi hh₀]

/-- Layer bound: if `R ⊆ K` and `a(q) ≥ α` and `a(q) ≥ d(q)²/4` on `R` (`d = inrad K`), then
`N ∫_R (1 - a)^m ≤ 8 (CK + 1)/√α`. -/
theorem region_layer_le {K : Set (ℝ × ℝ)} {CK : ℝ} (hLB : LayerBound K CK) (hCK : 0 ≤ CK)
    (hKm : MeasurableSet K) (hKc : Kᶜ.Nonempty) {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 4 ≤ n)
    {a : ℝ × ℝ → ℝ≥0∞} {R : Set (ℝ × ℝ)} (hRK : R ⊆ K)
    (ha : ∀ q ∈ R, ENNReal.ofReal α ≤ a q ∧
      ENNReal.ofReal ((inrad K q).toReal ^ 2 / 4) ≤ a q) :
    ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in R, (1 - a q) ^ (n - 3) ≤
      ENNReal.ofReal (8 * (CK + 1) / Real.sqrt α) := by
  refine le_trans (mul_le_mul_right ?_ _) (lintegral_layer_le hLB hCK hKm hKc hα hn)
  calc ∫⁻ q in R, (1 - a q) ^ (n - 3)
      ≤ ∫⁻ q in R, ENNReal.ofReal
          (Real.exp (-((n - 3 : ℕ) : ℝ) * max α ((inrad K q).toReal ^ 2 / 4))) := by
        have hd : Measurable fun q => (inrad K q).toReal := (measurable_inrad K).ennreal_toReal
        refine setLIntegral_mono (by fun_prop) fun q hq => ?_
        refine one_sub_pow_le_exp_of_le (hα.le.trans (le_max_left _ _)) ?_ _
        rw [ENNReal.ofReal_max]
        exact max_le (ha q hq).1 (ha q hq).2
    _ ≤ _ := lintegral_mono_set hRK

/-- Above a threshold `h₀ > 0`: if `R ⊆ K`, `q₂ > h₀` on `R`, `a(q) ≥ α` and
`a(q) ≥ min(d(q), q₂)²/4` on `R`, and `q₁ ∈ I` (`|I| ≤ w`) whenever `d(q) ≥ q₂`, then
`N ∫_R (1 - a)^m ≤ w · 8/h₀ + 8 (CK + 1)/√α`. -/
theorem region_high_le {K : Set (ℝ × ℝ)} {CK : ℝ} (hLB : LayerBound K CK) (hCK : 0 ≤ CK)
    (hKm : MeasurableSet K) (hKc : Kᶜ.Nonempty) {α h₀ w : ℝ} (hα : 0 < α) (hh₀ : 0 < h₀)
    {n : ℕ} (hn : 4 ≤ n) {I : Set ℝ} (hI : volume I ≤ ENNReal.ofReal w)
    {a : ℝ × ℝ → ℝ≥0∞} {R : Set (ℝ × ℝ)} (hRK : R ⊆ K) (hR : ∀ q ∈ R, h₀ < q.2)
    (hRI : ∀ q ∈ R, ENNReal.ofReal q.2 ≤ inrad K q → q.1 ∈ I)
    (ha : ∀ q ∈ R, ENNReal.ofReal α ≤ a q ∧
      min (inrad K q) (ENNReal.ofReal q.2) ^ 2 / 4 ≤ a q) :
    ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in R, (1 - a q) ^ (n - 3) ≤
      ENNReal.ofReal w * ENNReal.ofReal (8 / h₀) +
        ENNReal.ofReal (8 * (CK + 1) / Real.sqrt α) := by
  have hsq : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t ^ 2 / 4 = ENNReal.ofReal (t ^ 2 / 4) :=
    fun t ht => by
      rw [← ENNReal.ofReal_pow ht, ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
  have hcover : R ⊆ {q | q ∈ R ∧ ENNReal.ofReal q.2 ≤ inrad K q} ∪
      {q | q ∈ R ∧ inrad K q < ENNReal.ofReal q.2} := fun q hq => by
    rcases le_or_gt (ENNReal.ofReal q.2) (inrad K q) with h | h
    · exact Or.inl ⟨hq, h⟩
    · exact Or.inr ⟨hq, h⟩
  refine (mul_setLIntegral_le_union _ _ hcover).trans ?_
  gcongr ?_ + ?_
  · refine region_tall_le hn hh₀ hI (fun q hq => ⟨hR q hq.1, hRI q hq.1 hq.2⟩) fun q hq => ?_
    have h := (ha q hq.1).2
    rwa [min_eq_right hq.2, hsq _ (hh₀.trans (hR q hq.1)).le] at h
  · refine region_layer_le hLB hCK hKm hKc hα hn (fun q hq => hRK hq.1) fun q hq =>
      ⟨(ha q hq.1).1, ?_⟩
    have h := (ha q hq.1).2
    rwa [min_eq_left hq.2.le, ← ENNReal.ofReal_toReal (hq.2.trans ENNReal.ofReal_lt_top).ne,
      hsq _ ENNReal.toReal_nonneg] at h

end KHoles
