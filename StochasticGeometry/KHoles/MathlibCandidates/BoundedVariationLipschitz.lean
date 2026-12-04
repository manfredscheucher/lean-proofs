/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.Analysis.ConstantSpeed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Curves of bounded variation are images of Lipschitz curves

A function `f : ℝ → E` of bounded variation on a compact interval `[a, b]` (a "rectifiable curve",
not necessarily continuous) has its image contained in the image of `[0, 1]` under a Lipschitz map,
provided `E` is a finite-dimensional real normed space. The proof reparametrises `f` by arc length
(`naturalParameterization`), which has unit speed and hence is `1`-Lipschitz on the set of attained
arc-length values, extends this map to a Lipschitz map on `ℝ`
(`LipschitzOnWith.extend_finite_dimension`), and rescales `[0, 1]` onto `[0, V]`, where `V` is the
total variation of `f` on `[a, b]`.

## Main results

* `HasConstantSpeedOnWith.lipschitzOnWith`: a function with constant speed `l` on `s` is
  `l`-Lipschitz on `s`.
* `HasUnitSpeedOn.lipschitzOnWith`: a function with unit speed on `s` is `1`-Lipschitz on `s`.
* `BoundedVariationOn.exists_lipschitzOnWith_image_superset`: if `f` has bounded variation on
  `Icc a b`, then `f '' Icc a b ⊆ g '' Icc 0 1` for some map `g` which is Lipschitz on `Icc 0 1`.

## Tags

bounded variation, rectifiable curve, arc-length, Lipschitz, reparameterization
-/

open scoped NNReal ENNReal

open Set

section ConstantSpeed

variable {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E} {s : Set ℝ} {l : ℝ≥0}

/-- A function with constant speed `l` on `s` is `l`-Lipschitz on `s`. -/
theorem HasConstantSpeedOnWith.lipschitzOnWith (h : HasConstantSpeedOnWith f s l) :
    LipschitzOnWith l f s := by
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [edist_comm, edist_comm x]
    exact this hy hx (le_of_not_ge hxy)
  calc edist (f x) (f y) ≤ eVariationOn f (s ∩ Icc x y) :=
        eVariationOn.edist_le f ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩
    _ = ENNReal.ofReal (l * (y - x)) := h hx hy
    _ = l * edist x y := by
      rw [edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy),
        ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_mul l.prop

/-- A function with unit speed on `s` is `1`-Lipschitz on `s`. -/
theorem HasUnitSpeedOn.lipschitzOnWith (h : HasUnitSpeedOn f s) : LipschitzOnWith 1 f s :=
  HasConstantSpeedOnWith.lipschitzOnWith h

end ConstantSpeed

/-- A function of bounded variation on a compact interval `Icc a b`, with values in a
finite-dimensional real normed space, has its image on `Icc a b` contained in the image of
`Icc 0 1` under a map which is Lipschitz on `Icc 0 1`. Continuity of `f` is not needed. -/
theorem BoundedVariationOn.exists_lipschitzOnWith_image_superset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E} {a b : ℝ} (hf : BoundedVariationOn f (Icc a b)) :
    ∃ (g : ℝ → E) (L : ℝ≥0), LipschitzOnWith L g (Icc 0 1) ∧ f '' Icc a b ⊆ g '' Icc 0 1 := by
  rcases lt_or_ge b a with hba | hab
  · refine ⟨0, 0, LipschitzWith.const' 0 |>.lipschitzOnWith, ?_⟩
    simp [Icc_eq_empty_of_lt hba]
  set s := Icc a b with hs_def
  have as : a ∈ s := ⟨le_rfl, hab⟩
  have hl : LocallyBoundedVariationOn f s := hf.locallyBoundedVariationOn
  set φ := naturalParameterization f s a
  obtain ⟨ψ, hψ, hφψ⟩ :=
    (has_unit_speed_naturalParameterization f hl as).lipschitzOnWith.extend_finite_dimension
  set V := (eVariationOn f s).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hmul : LipschitzWith V.toNNReal (fun t : ℝ => V * t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hV,
      Real.coe_toNNReal _ hV]
  refine ⟨fun t => ψ (V * t), _, (hψ.comp hmul).lipschitzOnWith, ?_⟩
  rintro _ ⟨x, xs, rfl⟩
  set u := variationOnFromTo f s a x
  have hu0 : 0 ≤ u := variationOnFromTo.nonneg_of_le f s xs.1
  have huV : u ≤ V := (le_abs_self u).trans (variationOnFromTo.abs_le_eVariationOn hf)
  have hVu : V * (u / V) = u := by
    rcases hV.eq_or_lt with hV0 | hVpos
    · rw [← hV0, zero_mul]
      exact (le_antisymm (hV0 ▸ huV) hu0).symm
    · exact mul_div_cancel₀ u hVpos.ne'
  refine ⟨u / V, ⟨div_nonneg hu0 hV, div_le_one_of_le₀ huV hV⟩, ?_⟩
  change ψ (V * (u / V)) = f x
  rw [hVu, ← hφψ (mem_image_of_mem _ xs)]
  exact edist_eq_zero.mp (edist_naturalParameterization_eq_zero hl as xs)
