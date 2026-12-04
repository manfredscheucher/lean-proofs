/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.CancelDefs
import KHoles.ChordBasic
import KHoles.MathlibCandidates.CauchyFormula

/-!
# Cancellation of the perimeter terms: `∫ |I_θ| dθ = 2 per(K)`

Part of the formalisation of the remark on the cancellation of the perimeter terms in the
follow-up paper on holes in random point sets (in preparation), see `doc/kholes/kholes.md`.

* `Ilen_eq_width`: for a convex body `K`, the support `I_θ = {s | c_θ(s) > 0}` of the chord
  function has length equal to the width `sup_K ⟨p, ν_θ⟩ - inf_K ⟨p, ν_θ⟩` of `K` in direction
  `ν_θ` (open-interval values are attained in the interior, where chords have positive length).
* `interior_nonempty_of_volume_ne_zero`: a planar convex compact set of positive area has
  nonempty interior.
* `integral_Ilen_eq_two_perim`: `∫₀^{2π} |I_θ| dθ = 2 per(K)` for a convex body of area one,
  by Cauchy's formula (`Convex.integral_supportFunction_add_supportFunction_add_pi_eq`) after
  transporting `K` to `ℂ`.
-/

open MeasureTheory Set Real Complex
open scoped ENNReal InnerProductSpace

namespace KHoles

variable {K : Set (ℝ × ℝ)}

/-- For a convex body, every value strictly between the extreme values of `nCoord θ` on `K` is
attained in the interior of `K`. -/
lemma Ioo_subset_image_interior (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) (θ : ℝ) :
    Ioo (sInf (nCoord θ '' K)) (sSup (nCoord θ '' K)) ⊆ nCoord θ '' interior K := by
  set S := nCoord θ '' K
  set I := nCoord θ '' interior K
  have hSc : IsCompact S := hKc.image (continuous_nCoord θ)
  have hSne : S.Nonempty := (hKi.mono interior_subset).image _
  have hI : I.OrdConnected := (hK.interior.isPreconnected.image _
    (continuous_nCoord θ).continuousOn).ordConnected
  have hScl : S ⊆ closure I := by
    calc S ⊆ nCoord θ '' closure (interior K) := by
          rw [hK.closure_interior_eq_closure_of_nonempty_interior hKi]
          exact image_mono subset_closure
      _ ⊆ closure I := image_closure_subset_closure_image (continuous_nCoord θ)
  intro s ⟨hs₁, hs₂⟩
  obtain ⟨a, has, haI⟩ := mem_closure_iff_nhds.1 (hScl (hSc.sInf_mem hSne)) (Iio s)
    (Iio_mem_nhds hs₁)
  obtain ⟨b, hbs, hbI⟩ := mem_closure_iff_nhds.1 (hScl (hSc.sSup_mem hSne)) (Ioi s)
    (Ioi_mem_nhds hs₂)
  exact hI.out haI hbI ⟨le_of_lt has, le_of_lt hbs⟩

/-- The chord through an interior point has positive length. -/
lemma chord_pos_of_mem_interior (hKc : IsCompact K) {θ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ interior K) : 0 < chord K θ (nCoord θ p) := by
  set U := {t : ℝ | rot θ (t, nCoord θ p) ∈ interior K}
  have hU : IsOpen U := isOpen_interior.preimage
    ((continuous_rot θ).comp (continuous_id.prodMk continuous_const))
  have hU0 : (U).Nonempty := ⟨eCoord θ p, by simpa only [U, mem_ofPred_eq, rot_coords] using hp⟩
  have hsub : U ⊆ chordSet K θ (nCoord θ p) := fun t ht =>
    show rot θ (t, nCoord θ p) ∈ K from interior_subset ht
  exact ENNReal.toReal_pos ((hU.measure_pos volume hU0).trans_le (measure_mono hsub)).ne'
    (isCompact_chordSet hKc θ _).measure_lt_top.ne

/-- `|I_θ|` is the width of `K` in direction `ν_θ`. -/
theorem Ilen_eq_width (hK : Convex ℝ K) (hKc : IsCompact K) (hKi : (interior K).Nonempty)
    (θ : ℝ) : Ilen K θ = sSup (nCoord θ '' K) - sInf (nCoord θ '' K) := by
  set S := nCoord θ '' K
  have hSc : IsCompact S := hKc.image (continuous_nCoord θ)
  have hSne : S.Nonempty := (hKi.mono interior_subset).image _
  obtain ⟨m, hm⟩ := hSne
  have hle : sInf S ≤ sSup S := (csInf_le hSc.bddBelow hm).trans (le_csSup hSc.bddAbove hm)
  have hsub : {s | 0 < chord K θ s} ⊆ Icc (sInf S) (sSup S) := by
    intro s hs
    obtain ⟨t, ht⟩ : (chordSet K θ s).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      simp [chord_def, h] at hs
    have hsS : s ∈ S := ⟨_, ht, nCoord_rot θ (t, s)⟩
    exact ⟨csInf_le hSc.bddBelow hsS, le_csSup hSc.bddAbove hsS⟩
  have hsup : Ioo (sInf S) (sSup S) ⊆ {s | 0 < chord K θ s} := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Ioo_subset_image_interior hK hKc hKi θ hs
    exact chord_pos_of_mem_interior hKc hp
  have hvol : volume {s | 0 < chord K θ s} = ENNReal.ofReal (sSup S - sInf S) :=
    le_antisymm ((measure_mono hsub).trans_eq Real.volume_Icc)
      (Real.volume_Ioo ▸ measure_mono hsup)
  rw [Ilen, hvol, ENNReal.toReal_ofReal (sub_nonneg.2 hle)]

/-- A convex set of positive area in the plane has nonempty interior. -/
lemma interior_nonempty_of_volume_ne_zero (hK : Convex ℝ K) (hKc : IsCompact K)
    (hK0 : volume K ≠ 0) : (interior K).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro h
  apply hK0
  rw [← Convex.addHaar_frontier volume hK, frontier, hKc.isClosed.closure_eq, h, sdiff_empty]

/-- `nCoord θ` in complex notation: `⟨p, ν_θ⟩ = ⟨p, e^{i(θ + π/2)}⟩`. -/
lemma nCoord_eq_inner (θ : ℝ) (p : ℝ × ℝ) :
    nCoord θ p = ⟪equivRealProd.symm p, exp (↑(θ + π / 2) * I)⟫_ℝ := by
  rw [Complex.inner, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two, nCoord]
  simp [equivRealProd_symm_apply, Complex.sin_ofReal_re, Complex.cos_ofReal_re]
  ring

/-- `-nCoord θ` in complex notation: `-⟨p, ν_θ⟩ = ⟨p, e^{i(θ - π/2)}⟩`. -/
lemma neg_nCoord_eq_inner (θ : ℝ) (p : ℝ × ℝ) :
    -nCoord θ p = ⟪equivRealProd.symm p, exp (↑(θ - π / 2) * I)⟫_ℝ := by
  rw [Complex.inner, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two, nCoord]
  simp [equivRealProd_symm_apply, Complex.sin_ofReal_re, Complex.cos_ofReal_re]
  ring

/-! ### Cauchy's formula for `Ilen` -/

/-- `∫₀^{2π} |I_θ| dθ = 2 per(K)` for a convex body of area one: `|I_θ|` is the width of `K` in
direction `ν_θ`, and Cauchy's formula expresses the integrated width as twice the perimeter. -/
theorem integral_Ilen_eq_two_perim (hK : Convex ℝ K) (hKc : IsCompact K) (hK1 : volume K = 1) :
    ∫ θ in (0 : ℝ)..2 * π, Ilen K θ = 2 * perim K := by
  have hKi := interior_nonempty_of_volume_ne_zero hK hKc (by rw [hK1]; exact one_ne_zero)
  set e : (ℝ × ℝ) ≃L[ℝ] ℂ := equivRealProdCLM.symm
  have he : ⇑e = equivRealProd.symm := rfl
  set K' := e '' K
  have hK' : Convex ℝ K' := hK.linear_image (e : ℝ × ℝ →ₗ[ℝ] ℂ)
  have hKc' : IsCompact K' := hKc.image e.continuous
  have hint : e '' interior K = interior K' := e.toHomeomorph.image_interior K
  have hfr : e '' frontier K = frontier K' := e.toHomeomorph.image_frontier K
  have hKi' : (interior K').Nonempty := hint ▸ hKi.image _
  set h := supportFunction K'
  have hp : Function.Periodic h (2 * π) := periodic_supportFunction
  have hsup : ∀ θ, sSup (nCoord θ '' K) = h (θ + π / 2) := fun θ => by
    simp only [h, supportFunction, K', image_image, he, ← nCoord_eq_inner]
  have hinf : ∀ θ, -sInf (nCoord θ '' K) = h (θ + π / 2 + π) := fun θ => by
    rw [← Real.sSup_neg, ← image_neg_eq_neg, image_image,
      show θ + π / 2 + π = θ - π / 2 + 2 * π by ring, hp]
    simp only [h, supportFunction, K', image_image, he, ← neg_nCoord_eq_inner]
  set F : ℝ → ℝ := fun x => h x + h (x + π)
  have hF : Function.Periodic F (2 * π) := fun x => by
    simp only [F]
    rw [hp, show x + 2 * π + π = x + π + 2 * π by ring, hp]
  calc ∫ θ in (0 : ℝ)..2 * π, Ilen K θ = ∫ θ in (0 : ℝ)..2 * π, F (θ + π / 2) := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [Ilen_eq_width hK hKc hKi, sub_eq_add_neg, hsup, hinf]
    _ = ∫ x in π / 2..π / 2 + 2 * π, F x := by
        rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * π)]
    _ = ∫ x in (0 : ℝ)..0 + 2 * π, F x := hF.intervalIntegral_add_eq _ _
    _ = 2 * perim K := by
        rw [zero_add, hK'.integral_supportFunction_add_supportFunction_add_pi_eq hKc' hKi', perim,
          ← he, hfr]

end KHoles
