/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.TriSlice
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Properties of the functional `F(E)`

Properties of `Ffun E = ∫_E dx / a_E(x)` (see `KHoles.NcDefs`), following the lemma on bounds
for `F`, the one-gap lemma and the `σ → 1` part of the proof of part (c) of the theorem on
non-convex regions of the follow-up paper on holes in random point sets (in preparation).

* `lintegral_tent_left`, `lintegral_tent_right`: the integral of the tent over an interval on
  one side of its apex.
* `aE_Icc`, `Ffun_Icc`: `a_{[0,1]} = 1/2` on `[0,1]` and `F([0,1]) = 2`.
* `setLIntegral_inv_aE_le_two`, `Ffun_le_two`, `Ffun_diff_le_four`: an order-connected piece
  of `E` contributes at most `2` to `F(E)` (tent comparison); hence `F([0,1] \ J) ≤ 4`.
* `aE_le_half`, `two_mul_volume_le_Ffun`: `a_E ≤ 1/2` and `2 λ(E) ≤ F(E)`.
* `Fgap`, `Ffun_gap`: the closed form of `F([0,u] ∪ [v,1])`, and `tendsto_Fgap`: its limit
  `4 log 2` when both pieces shrink at comparable rates.
* `Ffun_eq_phys`: `F` computed on a segment of length `ℓ` (scaling invariance).
* `Ffun_congr_ae`: `F` only depends on `E` up to null sets.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KHoles

/-! ### Integrals of tents -/

/-- Fundamental theorem of calculus for the lower integral of a nonnegative continuous
derivative over `(a, b]`. -/
lemma lintegral_Ioc_ofReal_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (Icc a b))
    (hnn : ∀ x ∈ Ioc a b, 0 ≤ f' x) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (f' x) = ENNReal.ofReal (f b - f a) := by
  have hint : IntegrableOn f' (Ioc a b) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hnn)),
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hab])
      (hc.intervalIntegrable_of_Icc hab)]

/-- The tent `τ_x` over an interval `(a, b]` left of its apex. -/
lemma lintegral_tent_left {x a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbx : b ≤ x) :
    ∫⁻ s in Ioc a b, ENNReal.ofReal (tent x s) = ENNReal.ofReal ((b ^ 2 - a ^ 2) / (2 * x)) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hx : 0 < x := by linarith
  have hd : ∀ s ∈ Icc a b, HasDerivAt (fun s => s * s / (2 * x)) (s / x) s := fun s _ =>
    (((hasDerivAt_id' s).mul (hasDerivAt_id' s)).div_const (2 * x)).congr_deriv (by
      rw [div_eq_div_iff (by positivity) hx.ne']; ring)
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun s => ENNReal.ofReal (s / x))
      (fun s hs => by simp only [tent_def, if_pos (hs.2.trans hbx)]),
    lintegral_Ioc_ofReal_deriv hab hd (by fun_prop)
      (fun s hs => div_nonneg (by linarith [hs.1]) hx.le)]
  congr 1
  ring

/-- The tent `τ_x` over an interval `(a, b] ⊆ [x, 1]` right of its apex. -/
lemma lintegral_tent_right {x a b : ℝ} (hxa : x ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫⁻ s in Ioc a b, ENNReal.ofReal (tent x s) =
      ENNReal.ofReal (((1 - a) ^ 2 - (1 - b) ^ 2) / (2 * (1 - x))) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hx : 0 < 1 - x := by linarith
  have hd : ∀ s ∈ Icc a b, HasDerivAt (fun s => (2 * s - s * s) / (2 * (1 - x)))
      ((1 - s) / (1 - x)) s := fun s _ =>
    ((((hasDerivAt_id' s).const_mul 2).sub ((hasDerivAt_id' s).mul (hasDerivAt_id' s))).div_const
      (2 * (1 - x))).congr_deriv (by rw [div_eq_div_iff (by positivity) hx.ne']; ring)
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun s => ENNReal.ofReal ((1 - s) / (1 - x)))
      (fun s hs => by simp only [tent_def, if_neg (not_le.2 (hxa.trans_lt hs.1))]),
    lintegral_Ioc_ofReal_deriv hab hd (by fun_prop)
      (fun s hs => div_nonneg (by linarith [hs.2]) hx.le)]
  congr 1
  ring

/-- `x² / (2x) = x / 2`, also for `x = 0`. -/
private lemma sq_div_two_mul (x : ℝ) : x ^ 2 / (2 * x) = x / 2 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · field_simp

/-! ### The unit interval -/

/-- `a_{[0,1]}(x) = 1/2` for `x ∈ [0, 1]`. -/
lemma aE_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : aE (Icc 0 1) x = 2⁻¹ := by
  rw [aE, setLIntegral_congr (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm,
    ← Ioc_union_Ioc_eq_Ioc hx.1 hx.2,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    lintegral_tent_left le_rfl hx.1 le_rfl, lintegral_tent_right le_rfl hx.2 le_rfl]
  have h1 : ((1 : ℝ) - x) ^ 2 - (1 - 1) ^ 2 = (1 - x) ^ 2 := by ring
  rw [h1, show x ^ 2 - (0 : ℝ) ^ 2 = x ^ 2 by ring, sq_div_two_mul, sq_div_two_mul,
    ← ENNReal.ofReal_add (by linarith [hx.1]) (by linarith [hx.2]), show x / 2 + (1 - x) / 2 = (2 : ℝ)⁻¹ by ring,
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- `F([0, 1]) = 2`. -/
theorem Ffun_Icc : Ffun (Icc 0 1) = 2 := by
  rw [Ffun, setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 2)
      (fun x hx => by simp only [aE_Icc hx, inv_inv]),
    setLIntegral_const, Real.volume_Icc]
  simp

/-- `a_E ≤ 1/2` on `[0, 1]` for `E ⊆ [0, 1]`. -/
lemma aE_le_half {E : Set ℝ} (hE : E ⊆ Icc 0 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    aE E x ≤ 2⁻¹ :=
  (lintegral_mono_set hE).trans_eq (aE_Icc hx)

/-- `2 λ(E) ≤ F(E)` for `E ⊆ [0, 1]` (lower bound of the lemma on bounds for `F`). -/
lemma two_mul_volume_le_Ffun {E : Set ℝ} (hE : E ⊆ Icc 0 1) : 2 * volume E ≤ Ffun E := by
  rw [← setLIntegral_const, Ffun]
  refine lintegral_mono_ae (ae_mono (Measure.restrict_mono hE le_rfl) ?_)
  exact (ae_restrict_iff' measurableSet_Icc).2
    (Eventually.of_forall fun x hx => ENNReal.le_inv_iff_le_inv.1 (aE_le_half hE hx))

/-! ### The upper bound of the lemma on bounds for `F` -/

/-- Tent comparison: if `(α, β) ⊆ E` with `0 ≤ α < x < β ≤ 1`, then `a_E(x) ≥ (β - α) / 2`. -/
lemma ofReal_le_aE {E : Set ℝ} {α β x : ℝ} (hα : 0 ≤ α) (hαx : α < x) (hxβ : x < β)
    (hβ : β ≤ 1) (hE : Ioo α β ⊆ E) : ENNReal.ofReal ((β - α) / 2) ≤ aE E x := by
  have hx : 0 < x := by linarith
  have hx1 : 0 < 1 - x := by linarith
  refine le_trans ?_ (lintegral_mono_set hE)
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← Ioc_union_Ioc_eq_Ioc hαx.le hxβ.le,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    lintegral_tent_left hα hαx.le le_rfl, lintegral_tent_right le_rfl hxβ.le hβ,
    show (β - α) / 2 = (x - α) / 2 + (β - x) / 2 by ring,
    ENNReal.ofReal_add (by linarith) (by linarith)]
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hα (sub_nonneg.2 hαx.le)]
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hxβ.le) (sub_nonneg.2 hβ)]

/-- An order-connected piece `I ⊆ E ∩ [0, 1]` contributes at most `2` to `F(E)`. -/
lemma setLIntegral_inv_aE_le_two {E I : Set ℝ} (hI : I.OrdConnected) (hIE : I ⊆ E)
    (hI01 : I ⊆ Icc 0 1) : ∫⁻ x in I, (aE E x)⁻¹ ≤ 2 := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  have hbdd : BddBelow I := ⟨0, fun y hy => (hI01 hy).1⟩
  have hbdd' : BddAbove I := ⟨1, fun y hy => (hI01 hy).2⟩
  have hα : 0 ≤ sInf I := le_csInf hne fun y hy => (hI01 hy).1
  have hβ : sSup I ≤ 1 := csSup_le hne fun y hy => (hI01 hy).2
  have hsub : I ⊆ Icc (sInf I) (sSup I) := fun y hy => ⟨csInf_le hbdd hy, le_csSup hbdd' hy⟩
  have hIoo : Ioo (sInf I) (sSup I) ⊆ I := by
    intro y hy
    obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt hne hy.1
    obtain ⟨b, hb, hyb⟩ := exists_lt_of_lt_csSup hne hy.2
    exact hI.out ha hb ⟨hay.le, hyb.le⟩
  calc ∫⁻ x in I, (aE E x)⁻¹ ≤ ∫⁻ x in Icc (sInf I) (sSup I), (aE E x)⁻¹ :=
        lintegral_mono_set hsub
    _ = ∫⁻ x in Ioo (sInf I) (sSup I), (aE E x)⁻¹ := setLIntegral_congr Ioo_ae_eq_Icc.symm
    _ ≤ ∫⁻ _ in Ioo (sInf I) (sSup I), (ENNReal.ofReal ((sSup I - sInf I) / 2))⁻¹ :=
        setLIntegral_mono' measurableSet_Ioo fun x hx =>
          ENNReal.inv_le_inv.2 (ofReal_le_aE hα hx.1 hx.2 hβ (hIoo.trans hIE))
    _ ≤ 2 := by
      rw [setLIntegral_const, Real.volume_Ioo]
      rcases le_or_gt (sSup I) (sInf I) with h | h
      · simp [ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 h)]
      · rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by positivity),
          show ((sSup I - sInf I) / 2)⁻¹ * (sSup I - sInf I) = 2 by
            field_simp [(sub_pos.2 h).ne']]
        simp

/-- `F(I) ≤ 2` for an order-connected `I ⊆ [0, 1]` (one interval in the lemma on bounds for `F`). -/
theorem Ffun_le_two {I : Set ℝ} (hI : I.OrdConnected) (hI01 : I ⊆ Icc 0 1) : Ffun I ≤ 2 :=
  setLIntegral_inv_aE_le_two hI subset_rfl hI01

/-- `F([0, 1] \ J) ≤ 4` for an order-connected `J` (two intervals in the lemma on bounds for
`F`). -/
theorem Ffun_diff_le_four {J : Set ℝ} (hJ : J.OrdConnected) : Ffun (Icc 0 1 \ J) ≤ 4 := by
  set A := {x ∈ Icc (0 : ℝ) 1 | ∀ j ∈ J, x < j}
  set B := {x ∈ Icc (0 : ℝ) 1 | ∀ j ∈ J, j < x}
  have hA : A.OrdConnected := ⟨fun a ha b hb y hy =>
    ⟨⟨ha.1.1.trans hy.1, hy.2.trans hb.1.2⟩, fun j hj => hy.2.trans_lt (hb.2 j hj)⟩⟩
  have hB : B.OrdConnected := ⟨fun a ha b hb y hy =>
    ⟨⟨ha.1.1.trans hy.1, hy.2.trans hb.1.2⟩, fun j hj => (ha.2 j hj).trans_le hy.1⟩⟩
  have hAE : A ⊆ Icc 0 1 \ J := fun x hx => ⟨hx.1, fun hxJ => lt_irrefl x (hx.2 x hxJ)⟩
  have hBE : B ⊆ Icc 0 1 \ J := fun x hx => ⟨hx.1, fun hxJ => lt_irrefl x (hx.2 x hxJ)⟩
  have hcover : Icc 0 1 \ J ⊆ A ∪ B := by
    intro x hx
    by_contra h
    simp only [mem_union, A, B, mem_ofPred_eq, not_or, not_and, not_forall, not_lt] at h
    obtain ⟨j₁, hj₁, h₁⟩ := h.1 hx.1
    obtain ⟨j₂, hj₂, h₂⟩ := h.2 hx.1
    exact hx.2 (hJ.out hj₁ hj₂ ⟨h₁, h₂⟩)
  calc Ffun (Icc 0 1 \ J) ≤ ∫⁻ x in A ∪ B, (aE (Icc 0 1 \ J) x)⁻¹ := lintegral_mono_set hcover
    _ ≤ (∫⁻ x in A, (aE (Icc 0 1 \ J) x)⁻¹) + ∫⁻ x in B, (aE (Icc 0 1 \ J) x)⁻¹ :=
        lintegral_union_le _ _ _
    _ ≤ 2 + 2 := add_le_add (setLIntegral_inv_aE_le_two hA hAE fun _ hx => hx.1)
        (setLIntegral_inv_aE_le_two hB hBE fun _ hx => hx.1)
    _ = 4 := by norm_num

/-! ### One gap -/

/-- `Q = (1 - u)² - (1 - v)²` of the one-gap lemma. -/
noncomputable def gapQ (u v : ℝ) : ℝ := (1 - u) ^ 2 - (1 - v) ^ 2

/-- `Q' = v² - u²` of the one-gap lemma. -/
noncomputable def gapQ' (u v : ℝ) : ℝ := v ^ 2 - u ^ 2

/-- The closed form of `F([0, u] ∪ [v, 1])` (one-gap lemma). -/
noncomputable def Fgap (u v : ℝ) : ℝ :=
  2 * u + 2 * gapQ u v * Real.log ((1 - gapQ u v) / (1 - u - gapQ u v)) + 2 * (1 - v) +
    2 * gapQ' u v * Real.log ((1 - gapQ' u v) / (v - gapQ' u v))

/-- `E = [0, u] ∪ [v, 1]` agrees a.e. with `(0, u] ∪ (v, 1]`. -/
private lemma gap_ae_eq (u v : ℝ) :
    (Ioc 0 u ∪ Ioc v 1 : Set ℝ) =ᵐ[volume] (Icc 0 u ∪ Icc v 1 : Set ℝ) :=
  Ioc_ae_eq_Icc.union Ioc_ae_eq_Icc

/-- `a_E(x) = 1/2 - Q / (2(1 - x))` for `x ∈ [0, u]`. -/
lemma aE_gap_left {u v x : ℝ} (huv : u < v) (hv : v < 1) (hx : x ∈ Icc 0 u) :
    aE (Icc 0 u ∪ Icc v 1) x = ENNReal.ofReal (1 / 2 - gapQ u v / (2 * (1 - x))) := by
  have hx0 := hx.1
  have hxu := hx.2
  have hx1 : 0 < 1 - x := by linarith
  rw [aE, setLIntegral_congr (gap_ae_eq u v).symm, ← Ioc_union_Ioc_eq_Ioc hx0 hxu,
    lintegral_union measurableSet_Ioc (Disjoint.union_left
      (Ioc_disjoint_Ioc_of_le (hxu.trans huv.le)) (Ioc_disjoint_Ioc_of_le huv.le)),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    lintegral_tent_left le_rfl hx0 le_rfl, lintegral_tent_right le_rfl hxu (by linarith),
    lintegral_tent_right (by linarith) hv.le le_rfl, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
  · congr 1
    rw [show x ^ 2 - (0 : ℝ) ^ 2 = x ^ 2 by ring, sq_div_two_mul, gapQ]
    field_simp
    ring
  all_goals first
    | exact div_nonneg (by nlinarith) (by linarith)
    | exact add_nonneg (div_nonneg (by nlinarith) (by linarith))
        (div_nonneg (by nlinarith) (by linarith))

/-- `a_E(x) = 1/2 - Q' / (2x)` for `x ∈ [v, 1]`. -/
lemma aE_gap_right {u v x : ℝ} (hu : 0 < u) (huv : u < v) (hx : x ∈ Icc v 1) :
    aE (Icc 0 u ∪ Icc v 1) x = ENNReal.ofReal (1 / 2 - gapQ' u v / (2 * x)) := by
  have hvx := hx.1
  have hx1 := hx.2
  have hx0 : 0 < x := by linarith
  rw [aE, setLIntegral_congr (gap_ae_eq u v).symm, ← Ioc_union_Ioc_eq_Ioc hvx hx1,
    lintegral_union (measurableSet_Ioc.union measurableSet_Ioc) (Disjoint.union_right
      (Ioc_disjoint_Ioc_of_le huv.le) (Ioc_disjoint_Ioc_of_le (huv.le.trans hvx))),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    lintegral_tent_left le_rfl hu.le (by linarith),
    lintegral_tent_left (by linarith) hvx le_rfl, lintegral_tent_right le_rfl hx1 le_rfl,
    ← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
  · congr 1
    rw [show (1 - x) ^ 2 - (1 - (1 : ℝ)) ^ 2 = (1 - x) ^ 2 by ring, sq_div_two_mul, gapQ']
    field_simp
    ring
  all_goals first
    | exact div_nonneg (by nlinarith) (by linarith)
    | exact add_nonneg (div_nonneg (by nlinarith) (by linarith))
        (div_nonneg (by nlinarith) (by linarith))

/-- One-gap lemma: `F([0, u] ∪ [v, 1]) = Fgap u v`. -/
theorem Ffun_gap {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    Ffun (Icc 0 u ∪ Icc v 1) = ENNReal.ofReal (Fgap u v) := by
  set Q := gapQ u v with hQ
  set Q' := gapQ' u v with hQ'
  have hQ0 : 0 ≤ Q := by rw [hQ, gapQ]; nlinarith
  have hQ'0 : 0 ≤ Q' := by rw [hQ', gapQ']; nlinarith
  have hd : 0 < 1 - u - Q := by rw [hQ, gapQ]; nlinarith
  have hd' : 0 < v - Q' := by rw [hQ', gapQ']; nlinarith
  rw [Ffun, setLIntegral_congr (gap_ae_eq u v).symm,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le huv.le)]
  -- the part over `(0, u]`, with the antiderivative `2x - 2Q log(1 - x - Q)`
  have hL : ∫⁻ x in Ioc 0 u, (aE (Icc 0 u ∪ Icc v 1) x)⁻¹ =
      ENNReal.ofReal (2 * u + 2 * Q * Real.log ((1 - Q) / (1 - u - Q))) := by
    have hpos : ∀ x ∈ Icc 0 u, 0 < 1 - x - Q := fun x hx => by linarith [hx.2]
    have hcongr : EqOn (fun x => (aE (Icc 0 u ∪ Icc v 1) x)⁻¹)
        (fun x => ENNReal.ofReal (2 + 2 * Q / (1 - x - Q))) (Ioc 0 u) := by
      intro x hx
      have hx' : x ∈ Icc 0 u := Ioc_subset_Icc_self hx
      have h1 : 0 < 1 - x := by linarith [hx'.2]
      have h2 := hpos x hx'
      have he : 1 / 2 - Q / (2 * (1 - x)) = (1 - x - Q) / (2 * (1 - x)) := by
        field_simp
      simp only
      rw [aE_gap_left huv hv hx', ← hQ, he, ← ENNReal.ofReal_inv_of_pos (by positivity),
        inv_div]
      congr 1
      rw [div_eq_iff h2.ne', add_mul, div_mul_cancel₀ _ h2.ne']
      ring
    have hderiv : ∀ x ∈ Icc 0 u, HasDerivAt (fun x => 2 * x - 2 * Q * Real.log (1 - x - Q))
        (2 + 2 * Q / (1 - x - Q)) x := fun x hx =>
      (((hasDerivAt_id' x).const_mul 2).sub ((((hasDerivAt_id' x).const_sub 1).sub_const Q).log
        (hpos x hx).ne' |>.const_mul (2 * Q))).congr_deriv (by ring)
    have hcont : ContinuousOn (fun x => 2 + 2 * Q / (1 - x - Q)) (Icc 0 u) :=
      continuousOn_const.add (continuousOn_const.div (by fun_prop) fun x hx => (hpos x hx).ne')
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, lintegral_Ioc_ofReal_deriv hu.le hderiv
      hcont fun x hx => add_nonneg (by norm_num)
        (div_nonneg (by linarith) (hpos x (Ioc_subset_Icc_self hx)).le)]
    congr 1
    rw [Real.log_div (by linarith) hd.ne']
    ring_nf
  -- the part over `(v, 1]`, with the antiderivative `2x + 2Q' log(x - Q')`
  have hR : ∫⁻ x in Ioc v 1, (aE (Icc 0 u ∪ Icc v 1) x)⁻¹ =
      ENNReal.ofReal (2 * (1 - v) + 2 * Q' * Real.log ((1 - Q') / (v - Q'))) := by
    have hpos : ∀ x ∈ Icc v 1, 0 < x - Q' := fun x hx => by linarith [hx.1]
    have hcongr : EqOn (fun x => (aE (Icc 0 u ∪ Icc v 1) x)⁻¹)
        (fun x => ENNReal.ofReal (2 + 2 * Q' / (x - Q'))) (Ioc v 1) := by
      intro x hx
      have hx' : x ∈ Icc v 1 := Ioc_subset_Icc_self hx
      have h1 : 0 < x := by linarith [hx'.1]
      have h2 := hpos x hx'
      have he : 1 / 2 - Q' / (2 * x) = (x - Q') / (2 * x) := by
        field_simp
      simp only
      rw [aE_gap_right hu huv hx', ← hQ', he, ← ENNReal.ofReal_inv_of_pos (by positivity),
        inv_div]
      congr 1
      rw [div_eq_iff h2.ne', add_mul, div_mul_cancel₀ _ h2.ne']
      ring
    have hderiv : ∀ x ∈ Icc v 1, HasDerivAt (fun x => 2 * x + 2 * Q' * Real.log (x - Q'))
        (2 + 2 * Q' / (x - Q')) x := fun x hx =>
      (((hasDerivAt_id' x).const_mul 2).add (((hasDerivAt_id' x).sub_const Q').log
        (hpos x hx).ne' |>.const_mul (2 * Q'))).congr_deriv (by ring)
    have hcont : ContinuousOn (fun x => 2 + 2 * Q' / (x - Q')) (Icc v 1) :=
      continuousOn_const.add (continuousOn_const.div (by fun_prop) fun x hx => (hpos x hx).ne')
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, lintegral_Ioc_ofReal_deriv hv.le hderiv
      hcont fun x hx => add_nonneg (by norm_num)
        (div_nonneg (by linarith) (hpos x (Ioc_subset_Icc_self hx)).le)]
    congr 1
    rw [Real.log_div (by linarith [hpos 1 ⟨hv.le, le_rfl⟩]) hd'.ne']
    ring_nf
  have hL0 : 0 ≤ 2 * u + 2 * Q * Real.log ((1 - Q) / (1 - u - Q)) :=
    add_nonneg (by linarith) (mul_nonneg (by linarith)
      (Real.log_nonneg ((one_le_div hd).2 (by linarith))))
  have hR0 : 0 ≤ 2 * (1 - v) + 2 * Q' * Real.log ((1 - Q') / (v - Q')) :=
    add_nonneg (by linarith) (mul_nonneg (by linarith)
      (Real.log_nonneg ((one_le_div hd').2 (by linarith))))
  rw [hL, hR, ← ENNReal.ofReal_add hL0 hR0, Fgap, ← hQ, ← hQ']
  congr 1
  ring

/-! ### The limit `σ → 1` -/

/-- If `a → 0⁺`, `b → 0` and `b / a → d`, then
`(2a - a² + b²) / (a - a² + b²) → 2`. -/
private lemma tendsto_gap_ratio {ι : Type*} {l : Filter ι} {a b : ι → ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝 0)) {d : ℝ}
    (hd : Tendsto (fun i => b i / a i) l (𝓝 d)) :
    Tendsto (fun i => (2 * a i - a i ^ 2 + b i ^ 2) / (a i - a i ^ 2 + b i ^ 2)) l (𝓝 2) := by
  have ha0 : Tendsto a l (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin ha
  have hpos : ∀ᶠ i in l, a i ∈ Ioi (0 : ℝ) := ha.eventually self_mem_nhdsWithin
  have key : Tendsto (fun i => (2 - a i + b i * (b i / a i)) / (1 - a i + b i * (b i / a i)))
      l (𝓝 ((2 - 0 + 0 * d) / (1 - 0 + 0 * d))) :=
    (((tendsto_const_nhds (x := (2 : ℝ))).sub ha0).add (hb.mul hd)).div
      (((tendsto_const_nhds (x := (1 : ℝ))).sub ha0).add (hb.mul hd)) (by norm_num)
  rw [show ((2 : ℝ) - 0 + 0 * d) / (1 - 0 + 0 * d) = 2 by norm_num] at key
  refine key.congr' (hpos.mono fun i hi => ?_)
  have hi : a i ≠ 0 := (mem_Ioi.1 hi).ne'
  rw [show 2 - a i + b i * (b i / a i) = (2 * a i - a i ^ 2 + b i ^ 2) / a i by
      field_simp,
    show 1 - a i + b i * (b i / a i) = (a i - a i ^ 2 + b i ^ 2) / a i by field_simp,
    div_div_div_cancel_right₀ hi]

/-- `Fgap u (1 - u') → 4 log 2` when `u, u' → 0⁺` with `u / u' → c > 0`. -/
theorem tendsto_Fgap {ι : Type*} {l : Filter ι} {u u' : ι → ℝ} (hu : Tendsto u l (𝓝[>] 0))
    (hu' : Tendsto u' l (𝓝[>] 0)) {c : ℝ} (hc : 0 < c)
    (hr : Tendsto (fun i => u i / u' i) l (𝓝 c)) :
    Tendsto (fun i => Fgap (u i) (1 - u' i)) l (𝓝 (4 * Real.log 2)) := by
  have hu0 : Tendsto u l (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hu
  have hu'0 : Tendsto u' l (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hu'
  have hr' : Tendsto (fun i => u' i / u i) l (𝓝 c⁻¹) := by
    simpa only [inv_div] using hr.inv₀ hc.ne'
  have h1 := (Real.continuousAt_log two_ne_zero).tendsto.comp (tendsto_gap_ratio hu hu'0 hr')
  have h2 := (Real.continuousAt_log two_ne_zero).tendsto.comp (tendsto_gap_ratio hu' hu0 hr)
  have hQ := ((tendsto_const_nhds (x := (1 : ℝ))).sub hu0).pow 2 |>.sub (hu'0.pow 2)
  have hQ' := ((tendsto_const_nhds (x := (1 : ℝ))).sub hu'0).pow 2 |>.sub (hu0.pow 2)
  have h := (((hu0.const_mul 2).add ((hQ.const_mul 2).mul h1)).add (hu'0.const_mul 2)).add
    ((hQ'.const_mul 2).mul h2)
  have hlim : 2 * 0 + 2 * ((1 - 0) ^ 2 - 0 ^ 2) * Real.log 2 + 2 * 0 +
      2 * ((1 - 0) ^ 2 - 0 ^ 2) * Real.log 2 = 4 * Real.log 2 := by ring
  rw [hlim] at h
  refine h.congr fun i => ?_
  simp only [Function.comp_apply, Fgap, gapQ, gapQ']
  rw [show (1 - ((1 - u i) ^ 2 - (1 - (1 - u' i)) ^ 2)) /
        (1 - u i - ((1 - u i) ^ 2 - (1 - (1 - u' i)) ^ 2)) =
        (2 * u i - u i ^ 2 + u' i ^ 2) / (u i - u i ^ 2 + u' i ^ 2) by congr 1 <;> ring,
    show (1 - ((1 - u' i) ^ 2 - u i ^ 2)) / (1 - u' i - ((1 - u' i) ^ 2 - u i ^ 2)) =
        (2 * u' i - u' i ^ 2 + u i ^ 2) / (u' i - u' i ^ 2 + u i ^ 2) by congr 1 <;> ring]
  ring

/-! ### Scaling invariance and null sets -/

/-- Substitution `x = ℓ y` in a set integral over `{x | x / ℓ ∈ E}` (any `E`). -/
lemma lintegral_preimage_div {ℓ : ℝ} (hℓ : 0 < ℓ) (E : Set ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in {x | x / ℓ ∈ E}, g (x / ℓ) = ENNReal.ofReal ℓ * ∫⁻ y in E, g y := by
  have hℓ' : ℓ⁻¹ ≠ 0 := inv_ne_zero hℓ.ne'
  have hf := measurableEmbedding_mulLeft₀ hℓ'
  have hset : {x : ℝ | x / ℓ ∈ E} = (ℓ⁻¹ * ·) ⁻¹' E := by
    ext x; simp [div_eq_inv_mul]
  simp_rw [hset, div_eq_inv_mul]
  calc ∫⁻ x in (ℓ⁻¹ * ·) ⁻¹' E, g (ℓ⁻¹ * x)
      = ∫⁻ y, g y ∂(volume.restrict ((ℓ⁻¹ * ·) ⁻¹' E)).map (ℓ⁻¹ * ·) :=
        (hf.lintegral_map _).symm
    _ = ∫⁻ y, g y ∂(volume.map (ℓ⁻¹ * ·)).restrict E := by rw [hf.restrict_map]
    _ = ENNReal.ofReal ℓ * ∫⁻ y in E, g y := by
        rw [Real.map_volume_mul_left hℓ', Measure.restrict_smul, lintegral_smul_measure,
          inv_inv, abs_of_pos hℓ, smul_eq_mul]

/-- `F` computed on a segment of length `ℓ`: `F(E) = ∫_{ℓE} dx / ∫_{ℓE} τ^ℓ_x(s) ds`. -/
theorem Ffun_eq_phys {ℓ : ℝ} (hℓ : 0 < ℓ) (E : Set ℝ) :
    Ffun E = ∫⁻ x in {x | x / ℓ ∈ E},
      (∫⁻ s in {s | s / ℓ ∈ E}, ENNReal.ofReal (tentP ℓ x s))⁻¹ := by
  have hin : ∀ x, ∫⁻ s in {s | s / ℓ ∈ E}, ENNReal.ofReal (tentP ℓ x s) =
      ENNReal.ofReal ℓ * aE E (x / ℓ) := fun x => by
    simp_rw [tentP_eq_tent hℓ]
    exact lintegral_preimage_div hℓ E (fun y => ENNReal.ofReal (tent (x / ℓ) y))
  have h0 : ENNReal.ofReal ℓ ≠ 0 := by simpa using hℓ
  have ht : ENNReal.ofReal ℓ ≠ ∞ := ENNReal.ofReal_ne_top
  simp_rw [hin]
  rw [lintegral_preimage_div hℓ E (fun y => (ENNReal.ofReal ℓ * aE E y)⁻¹)]
  simp_rw [ENNReal.mul_inv (Or.inl h0) (Or.inl ht)]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h0), ← mul_assoc,
    ENNReal.mul_inv_cancel h0 ht, one_mul, Ffun]

/-- `F(E)` only depends on `E` up to null sets. -/
theorem Ffun_congr_ae {E E' : Set ℝ} (h : E =ᵐ[volume] E') : Ffun E = Ffun E' := by
  have hE : ∀ x, aE E x = aE E' x := fun x => setLIntegral_congr h
  simp only [Ffun, hE]
  exact setLIntegral_congr h

end KHoles
