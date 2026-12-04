/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.NcDefs
import KHoles.PiLinear
import KHoles.ThreeTies
import KHoles.ExactRep
import KHoles.AffineInvHoles

/-!
# Geometry of the rigid frame of a pair

For `p₁ ≠ p₂` and `ℓ = eucDist p₁ p₂ > 0`,
`rframe p₁ p₂ q = p₁ + (q.1/ℓ)(p₂ - p₁) + (q.2/ℓ)(p₂ - p₁)^⊥` (`NcDefs.lean`) is an orientation
preserving isometry of the plane with `rframe (0,0) = p₁` and `rframe (ℓ,0) = p₂`.

* Linear algebra: `rframe_apply`, `rframeLin` (linear part, `det_rframeLin = 1`),
  `rframe_eq_add`, `rframeAff` (as an affine map), `rframeHomeo`, `rframeEquiv` (as a
  homeomorphism / measurable equivalence, `p₁ ≠ p₂`).
* Points: `rframe_zero`, `rframe_ell`, `rframe_axis`, `rframe_swap`.
* Isometry: `sqDist_rframe`, `eucDist_rframe`; `diamLE_framePre`.
* Measure: `measurePreserving_rframe`, `lintegral_comp_rframe` (any `f`),
  `volume_framePre`, `volume_image_rframe` (any set); `continuous_rframe`,
  `measurable_rframe_pair` (joint measurability in `(p₁, p₂, q)`).
* Triangles: `image_rframe_triP`, `hullAreaIn_tri3_rframe`, `isDiamLT_tri3_rframe_iff`.
* Sets in the frame: `convex_framePre`, `framePre_diff`, `exists_framePre_eucBall`,
  `inrad_framePre`, `frontier_framePre`, `interior_framePre`, `closure_framePre`,
  `segSet_eq_frame`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

variable {p₁ p₂ : ℝ × ℝ}

/-! ### Elementary facts on `eucDist` and `sqDist` -/

lemma eucDist_pos (h : p₁ ≠ p₂) : 0 < eucDist p₁ p₂ :=
  Real.sqrt_pos.mpr (sqDist_one_pos h)

lemma eucDist_ne_zero (h : p₁ ≠ p₂) : eucDist p₁ p₂ ≠ 0 :=
  (eucDist_pos h).ne'

lemma eucDist_sq (a b : ℝ × ℝ) : eucDist a b ^ 2 = sqDist 1 a b :=
  Real.sq_sqrt (sqDist_nonneg zero_le_one a b)

lemma eucDist_comm (a b : ℝ × ℝ) : eucDist a b = eucDist b a := by
  rw [eucDist, eucDist, sqDist_comm]

lemma sqDist_smul (c : ℝ) (a b : ℝ × ℝ) : sqDist 1 (c • a) (c • b) = c ^ 2 * sqDist 1 a b := by
  simp only [sqDist, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-! ### `rframe` as an affine map -/

lemma rframe_apply (p₁ p₂ q : ℝ × ℝ) :
    rframe p₁ p₂ q = p₁ + (q.1 / eucDist p₁ p₂) • (p₂ - p₁) +
      (q.2 / eucDist p₁ p₂) • perp (p₂ - p₁) := by
  simp only [rframe, pairMap, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, one_mul, div_eq_inv_mul]

/-- The linear part of `rframe p₁ p₂`. -/
noncomputable def rframeLin (p₁ p₂ : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (eucDist p₁ p₂)⁻¹ • pairLin p₁ p₂ 1

lemma rframe_eq_add (p₁ p₂ q : ℝ × ℝ) : rframe p₁ p₂ q = p₁ + rframeLin p₁ p₂ q := by
  rw [rframe, pairMap_eq_add_pairLin, rframeLin, LinearMap.smul_apply, map_smul]

theorem det_rframeLin (h : p₁ ≠ p₂) : LinearMap.det (rframeLin p₁ p₂) = 1 := by
  rw [rframeLin, LinearMap.det_smul, det_pairLin, one_mul, ← eucDist_sq]
  simp only [Module.finrank_prod, Module.finrank_self]
  rw [one_add_one_eq_two, ← mul_pow, inv_mul_cancel₀ (eucDist_ne_zero h), one_pow]

/-- `rframe p₁ p₂` as an affine map. -/
noncomputable def rframeAff (p₁ p₂ : ℝ × ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
  (AffineEquiv.constVAdd ℝ (ℝ × ℝ) p₁).toAffineMap.comp (rframeLin p₁ p₂).toAffineMap

@[simp] lemma coe_rframeAff (p₁ p₂ : ℝ × ℝ) : ⇑(rframeAff p₁ p₂) = rframe p₁ p₂ := by
  funext q
  rw [rframe_eq_add]
  rfl

theorem continuous_rframe (p₁ p₂ : ℝ × ℝ) : Continuous (rframe p₁ p₂) := by
  unfold rframe pairMap perp
  fun_prop

lemma det_rframeLin_ne_zero (h : p₁ ≠ p₂) : LinearMap.det (rframeLin p₁ p₂) ≠ 0 := by
  rw [det_rframeLin h]
  exact one_ne_zero

/-- `rframe p₁ p₂` as a homeomorphism (`p₁ ≠ p₂`). -/
noncomputable def rframeHomeo (h : p₁ ≠ p₂) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  ((rframeLin p₁ p₂).equivOfDetNeZero (det_rframeLin_ne_zero h)).toContinuousLinearEquiv
    |>.toHomeomorph.trans (Homeomorph.addLeft p₁)

@[simp] lemma coe_rframeHomeo (h : p₁ ≠ p₂) : ⇑(rframeHomeo h) = rframe p₁ p₂ := by
  funext q
  rw [rframe_eq_add]
  rfl

/-- `rframe p₁ p₂` as a measurable equivalence (`p₁ ≠ p₂`). -/
noncomputable def rframeEquiv (h : p₁ ≠ p₂) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (rframeHomeo h).toMeasurableEquiv

@[simp] lemma coe_rframeEquiv (h : p₁ ≠ p₂) : ⇑(rframeEquiv h) = rframe p₁ p₂ :=
  coe_rframeHomeo h

lemma rframe_bijective (h : p₁ ≠ p₂) : Function.Bijective (rframe p₁ p₂) := by
  rw [← coe_rframeHomeo h]
  exact (rframeHomeo h).bijective

lemma rframe_rframeEquiv_symm (h : p₁ ≠ p₂) (z : ℝ × ℝ) :
    rframe p₁ p₂ ((rframeEquiv h).symm z) = z := by
  rw [← coe_rframeEquiv h]
  exact (rframeEquiv h).apply_symm_apply z

/-! ### Special points -/

@[simp] theorem rframe_zero (p₁ p₂ : ℝ × ℝ) : rframe p₁ p₂ (0, 0) = p₁ := by
  simp [rframe_apply]

theorem rframe_axis (p₁ p₂ : ℝ × ℝ) (x : ℝ) :
    rframe p₁ p₂ (x, 0) = p₁ + (x / eucDist p₁ p₂) • (p₂ - p₁) := by
  simp [rframe_apply]

theorem rframe_ell (h : p₁ ≠ p₂) : rframe p₁ p₂ (eucDist p₁ p₂, 0) = p₂ := by
  rw [rframe_axis, div_self (eucDist_ne_zero h), one_smul, add_sub_cancel]

theorem rframe_swap (h : p₁ ≠ p₂) (q : ℝ × ℝ) :
    rframe p₂ p₁ q = rframe p₁ p₂ (eucDist p₁ p₂ - q.1, -q.2) := by
  have hℓ := eucDist_ne_zero h
  rw [rframe_apply, rframe_apply, eucDist_comm p₂ p₁]
  ext <;> simp only [perp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> field_simp <;> ring

/-! ### Isometry -/

theorem sqDist_rframe (h : p₁ ≠ p₂) (a b : ℝ × ℝ) :
    sqDist 1 (rframe p₁ p₂ a) (rframe p₁ p₂ b) = sqDist 1 a b := by
  rw [rframe, rframe, sqDist_pairMap, one_pow, sqDist_smul, ← eucDist_sq, ← mul_assoc,
    ← mul_pow, mul_inv_cancel₀ (eucDist_ne_zero h), one_pow, one_mul]

theorem eucDist_rframe (h : p₁ ≠ p₂) (a b : ℝ × ℝ) :
    eucDist (rframe p₁ p₂ a) (rframe p₁ p₂ b) = eucDist a b := by
  rw [eucDist, sqDist_rframe h, eucDist]

theorem diamLE_framePre (h : p₁ ≠ p₂) {K : Set (ℝ × ℝ)} {Δ : ℝ} (hK : DiamLE K Δ) :
    DiamLE (framePre K p₁ p₂) Δ := fun a ha b hb => by
  rw [← sqDist_rframe h]
  exact hK _ ha _ hb

/-! ### Measure -/

theorem measurePreserving_rframe (h : p₁ ≠ p₂) :
    MeasurePreserving (rframe p₁ p₂) volume volume := by
  refine ⟨(continuous_rframe p₁ p₂).measurable, ?_⟩
  have hf : rframe p₁ p₂ = fun x => p₁ + rframeLin p₁ p₂ x := funext (rframe_eq_add p₁ p₂)
  rw [hf, map_affine_volume _ (by rw [det_rframeLin h, abs_one])]

/-- Change of variables `p = rframe p₁ p₂ q` (no measurability of `f` needed). -/
theorem lintegral_comp_rframe (h : p₁ ≠ p₂) (f : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q, f (rframe p₁ p₂ q) = ∫⁻ q, f q := by
  have hmap : Measure.map (rframeEquiv h) volume = volume := by
    rw [coe_rframeEquiv]
    exact (measurePreserving_rframe h).map_eq
  rw [← coe_rframeEquiv h, ← lintegral_map_equiv f (rframeEquiv h), hmap]

theorem volume_framePre (h : p₁ ≠ p₂) (S : Set (ℝ × ℝ)) :
    volume (framePre S p₁ p₂) = volume S := by
  have hmap : Measure.map (rframeEquiv h) volume = volume := by
    rw [coe_rframeEquiv]
    exact (measurePreserving_rframe h).map_eq
  rw [framePre, ← coe_rframeEquiv h, ← MeasurableEquiv.map_apply, hmap]

theorem volume_image_rframe (h : p₁ ≠ p₂) (S : Set (ℝ × ℝ)) :
    volume (rframe p₁ p₂ '' S) = volume S := by
  rw [← volume_framePre h, framePre, (rframe_bijective h).injective.preimage_image]

/-- Joint measurability of `(p₁, p₂, q) ↦ rframe p₁ p₂ q`. -/
theorem measurable_rframe_pair :
    Measurable fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => rframe x.1.1 x.1.2 x.2 := by
  have hℓ : Measurable fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (eucDist x.1.1 x.1.2)⁻¹ := by
    unfold eucDist sqDist
    exact (Real.continuous_sqrt.measurable.comp (by fun_prop)).inv
  exact continuous_pairMap_pair.measurable.comp
    (measurable_fst.prodMk (hℓ.smul measurable_snd))

/-! ### Triangles -/

lemma range_tri3 (p₁ p₂ p : ℝ × ℝ) : range (tri3 p₁ p₂ p) = {p₁, p₂, p} := by
  rw [tri3, range_cons2, range_const]

theorem image_rframe_triP (h : p₁ ≠ p₂) (q : ℝ × ℝ) :
    rframe p₁ p₂ '' triP (eucDist p₁ p₂) q =
      convexHull ℝ (range (tri3 p₁ p₂ (rframe p₁ p₂ q))) := by
  rw [triP, ← coe_rframeAff, AffineMap.image_convexHull, coe_rframeAff, range_tri3,
    image_insert_eq, image_insert_eq, image_singleton, rframe_zero, rframe_ell h]

theorem hullAreaIn_tri3_rframe (h : p₁ ≠ p₂) (K : Set (ℝ × ℝ)) (q : ℝ × ℝ) :
    hullAreaIn K (tri3 p₁ p₂ (rframe p₁ p₂ q)) = aP (framePre K p₁ p₂) (eucDist p₁ p₂) q := by
  rw [hullAreaIn, aP, framePre, ← image_rframe_triP h, ← image_inter_preimage,
    volume_image_rframe h]

/-- `ℓ⁻¹ q` lies in the unit lens iff `q` lies in the lens of width `ℓ`. -/
lemma smul_mem_lens_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (q : ℝ × ℝ) : ℓ⁻¹ • q ∈ lens ↔ q ∈ lensP ℓ := by
  have e0 : sqDist 1 (ℓ⁻¹ • q) (0, 0) = ℓ⁻¹ ^ 2 * sqDist 1 q (0, 0) := by
    rw [← sqDist_smul]
    congr 1
    ext <;> simp
  have e1 : sqDist 1 (ℓ⁻¹ • q) (1, 0) = ℓ⁻¹ ^ 2 * sqDist 1 q (ℓ, 0) := by
    rw [← sqDist_smul]
    congr 1
    ext <;> simp [hℓ.ne']
  have key : ∀ x : ℝ, ℓ⁻¹ ^ 2 * x < 1 ↔ x < ℓ ^ 2 := fun x => by
    rw [inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one]
  rw [mem_lens, mem_lensP, e0, e1, key, key]

theorem isDiamLT_tri3_rframe_iff (h : p₁ ≠ p₂) (q : ℝ × ℝ) :
    IsDiamLT 1 (tri3 p₁ p₂ (rframe p₁ p₂ q)) 0 1 ↔ q ∈ lensP (eucDist p₁ p₂) := by
  rw [rframe, isDiamLT_tri3_pairMap_iff h, smul_mem_lens_iff (eucDist_pos h)]

/-! ### Sets in the frame -/

theorem convex_framePre {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (p₁ p₂ : ℝ × ℝ) :
    Convex ℝ (framePre C p₁ p₂) := by
  have := hC.affine_preimage (rframeAff p₁ p₂)
  rwa [coe_rframeAff] at this

theorem framePre_diff (A B : Set (ℝ × ℝ)) (p₁ p₂ : ℝ × ℝ) :
    framePre (A \ B) p₁ p₂ = framePre A p₁ p₂ \ framePre B p₁ p₂ :=
  preimage_sdiff _ _ _

theorem exists_framePre_eucBall (h : p₁ ≠ p₂) (z : ℝ × ℝ) (r : ℝ) :
    ∃ c, framePre (eucBall z r) p₁ p₂ = eucBall c r ∧ sqDist 1 c (0, 0) = sqDist 1 z p₁ ∧
      sqDist 1 c (eucDist p₁ p₂, 0) = sqDist 1 z p₂ := by
  set c := (rframeEquiv h).symm z
  have hc : rframe p₁ p₂ c = z := rframe_rframeEquiv_symm h z
  refine ⟨c, ?_, ?_, ?_⟩
  · ext q
    rw [mem_framePre, mem_eucBall, mem_eucBall, ← hc, sqDist_rframe h]
  · rw [← hc, ← sqDist_rframe h c (0, 0), rframe_zero]
  · rw [← hc, ← sqDist_rframe h c (eucDist p₁ p₂, 0), rframe_ell h]

theorem inrad_framePre (h : p₁ ≠ p₂) (K : Set (ℝ × ℝ)) (q : ℝ × ℝ) :
    inrad (framePre K p₁ p₂) q = inrad K (rframe p₁ p₂ q) := by
  refine le_antisymm (le_iInf₂ fun y hy => ?_) (le_iInf₂ fun x hx => ?_)
  · have hx : (rframeEquiv h).symm y ∈ (framePre K p₁ p₂)ᶜ := by
      rw [mem_compl_iff, mem_framePre, rframe_rframeEquiv_symm h]
      exact hy
    refine (iInf₂_le _ hx).trans (le_of_eq ?_)
    rw [← eucDist_rframe h, rframe_rframeEquiv_symm h]
  · refine (iInf₂_le (rframe p₁ p₂ x) hx).trans (le_of_eq ?_)
    rw [eucDist_rframe h]

theorem frontier_framePre (h : p₁ ≠ p₂) (K : Set (ℝ × ℝ)) :
    frontier (framePre K p₁ p₂) = framePre (frontier K) p₁ p₂ := by
  rw [framePre, framePre, ← coe_rframeHomeo h, (rframeHomeo h).preimage_frontier]

theorem interior_framePre (h : p₁ ≠ p₂) (K : Set (ℝ × ℝ)) :
    interior (framePre K p₁ p₂) = framePre (interior K) p₁ p₂ := by
  rw [framePre, framePre, ← coe_rframeHomeo h, (rframeHomeo h).preimage_interior]

theorem closure_framePre (h : p₁ ≠ p₂) (K : Set (ℝ × ℝ)) :
    closure (framePre K p₁ p₂) = framePre (closure K) p₁ p₂ := by
  rw [framePre, framePre, ← coe_rframeHomeo h, (rframeHomeo h).preimage_closure]

theorem segSet_eq_frame (h : p₁ ≠ p₂) (K : Set (ℝ × ℝ)) :
    segSet K p₁ p₂ = {s | s ∈ Icc (0 : ℝ) 1 ∧ (eucDist p₁ p₂ * s, 0) ∈ framePre K p₁ p₂} := by
  ext s
  rw [mem_segSet, mem_ofPred_eq, mem_framePre, rframe_axis,
    mul_div_cancel_left₀ s (eucDist_ne_zero h)]

end KHoles
