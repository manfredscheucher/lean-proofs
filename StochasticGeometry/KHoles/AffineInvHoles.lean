/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ErrDefs
import KHoles.ConvexInvariance
import KHoles.PiLinear

/-!
# Affine invariance of the expected number of holes

Used for the error-term theorem of the follow-up paper on holes in random point sets (in
preparation). For a linear map `L` of `ℝ × ℝ` with
`|det L| = 1` and `c : ℝ × ℝ`, the affine map `x ↦ c + L x` preserves Lebesgue measure and maps
`k`-holes to `k`-holes, so

* `holeCount_affine`: `holeCount k (c + L ∘ p) = holeCount k p` (`L` injective),
* `volume_restrict_affine`: the uniform law on `(c + L ·) '' K` is the image of the one on `K`,
* `EH_affine`: `EH ((c + L ·) '' K) n k = EH K n k`,
* `volume_affine_image`: `volume ((c + L ·) '' K) = volume K`,
* `EH_linear`, `volume_linear_image`: the same for `L '' K` (`c = 0`).

No measurability of `K` is needed.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-- The affine map `x ↦ c + L x` as an affine map. -/
private noncomputable def affMap (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (c : ℝ × ℝ) :
    (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
  (AffineEquiv.constVAdd ℝ (ℝ × ℝ) c).toAffineMap.comp L.toAffineMap

/-! ### Holes -/

theorem isHole_affine_iff {n : ℕ} (k : ℕ) (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    (hL : Function.Injective L) (c : ℝ × ℝ) (p : Fin n → ℝ × ℝ) (T : Finset (Fin n)) :
    IsHole k (fun i => c + L (p i)) T ↔ IsHole k p T := by
  have hinj : Function.Injective (affMap L c) := fun x y hxy => hL (add_left_cancel hxy)
  have hhull : convexHull ℝ ((fun i => c + L (p i)) '' (T : Set (Fin n))) =
      affMap L c '' convexHull ℝ (p '' (T : Set (Fin n))) := by
    rw [AffineMap.image_convexHull, image_image]
    rfl
  unfold IsHole
  rw [convexIndependent_affine_iff L hL c (fun i : T => p i), hhull]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun j => imp_congr Iff.rfl ?_))
  change affMap L c (p j) ∉ _ ↔ _
  rw [hinj.mem_set_image]

theorem holeCount_affine {n : ℕ} (k : ℕ) (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    (hL : Function.Injective L) (c : ℝ × ℝ) (p : Fin n → ℝ × ℝ) :
    holeCount k (fun i => c + L (p i)) = holeCount k p := by
  classical
  unfold holeCount
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact isHole_affine_iff k L hL c p T

/-! ### The uniform law -/

/-- `x ↦ c + L x` as a measurable equivalence (`det L ≠ 0`). -/
private noncomputable def affEquiv (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (hL : LinearMap.det L ≠ 0)
    (c : ℝ × ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (((L.equivOfDetNeZero hL).toContinuousLinearEquiv.toHomeomorph.trans
    (Homeomorph.addLeft c))).toMeasurableEquiv

private lemma det_ne_zero_of_abs {L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)} (hL : |LinearMap.det L| = 1) :
    LinearMap.det L ≠ 0 := by
  rw [← abs_ne_zero, hL]
  exact one_ne_zero

/-- `x ↦ c + L x` preserves Lebesgue measure when `|det L| = 1`. -/
theorem map_affine_volume (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (hL : |LinearMap.det L| = 1)
    (c : ℝ × ℝ) :
    Measure.map (fun x => c + L x) (volume : Measure (ℝ × ℝ)) = volume := by
  have hL0 := det_ne_zero_of_abs hL
  have hcomp : (fun x : ℝ × ℝ => c + L x) = (fun x => c + x) ∘ L := rfl
  have hLm : Measurable L := L.continuous_of_finiteDimensional.measurable
  rw [hcomp, ← Measure.map_map (measurable_const_add c) hLm,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL0, abs_inv, hL, inv_one,
    ENNReal.ofReal_one, one_smul, map_add_left_eq_self]

/-- The uniform law on the affine image is the image of the uniform law on `K`. -/
theorem volume_restrict_affine (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (hL : |LinearMap.det L| = 1)
    (c : ℝ × ℝ) (K : Set (ℝ × ℝ)) :
    volume.restrict ((fun x => c + L x) '' K) =
      Measure.map (fun x => c + L x) (volume.restrict K) := by
  have hL0 := det_ne_zero_of_abs hL
  set e := affEquiv L hL0 c
  have he : (fun x : ℝ × ℝ => c + L x) = e := rfl
  conv_lhs => rw [← map_affine_volume L hL c]
  rw [he, e.measurableEmbedding.restrict_map, e.preimage_image]

theorem volume_affine_image (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (hL : |LinearMap.det L| = 1)
    (c : ℝ × ℝ) (K : Set (ℝ × ℝ)) :
    volume ((fun x => c + L x) '' K) = volume K := by
  set e := affEquiv L (det_ne_zero_of_abs hL) c
  conv_lhs => rw [← map_affine_volume L hL c]
  change Measure.map e volume (e '' K) = _
  rw [e.map_apply, e.preimage_image]

/-- The law of `n` uniform points on the affine image. -/
theorem ptLaw_affine (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (hL : |LinearMap.det L| = 1) (c : ℝ × ℝ)
    (K : Set (ℝ × ℝ)) (n : ℕ) :
    ptLaw ((fun x => c + L x) '' K) n =
      Measure.map (fun p : Fin n → ℝ × ℝ => fun i => c + L (p i)) (ptLaw K n) := by
  have hL0 := det_ne_zero_of_abs hL
  have hm : Measurable (fun x : ℝ × ℝ => c + L x) := (affEquiv L hL0 c).measurable
  unfold ptLaw
  simp_rw [volume_restrict_affine L hL c K]
  have : SigmaFinite (Measure.map (fun x : ℝ × ℝ => c + L x) (volume.restrict K)) := by
    rw [← volume_restrict_affine L hL c K]
    infer_instance
  exact (Measure.pi_map_pi (μ := fun _ : Fin n => volume.restrict K)
    (f := fun _ => fun x : ℝ × ℝ => c + L x) fun _ => hm.aemeasurable).symm

theorem EH_affine {K : Set (ℝ × ℝ)} (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (hL : |LinearMap.det L| = 1)
    (c : ℝ × ℝ) (n k : ℕ) : EH ((fun x => c + L x) '' K) n k = EH K n k := by
  have hL0 := det_ne_zero_of_abs hL
  have hinj : Function.Injective L := injective_of_det_ne_zero hL0
  let E : (Fin n → ℝ × ℝ) ≃ᵐ (Fin n → ℝ × ℝ) :=
    MeasurableEquiv.piCongrRight fun _ => affEquiv L hL0 c
  have hE : (fun p : Fin n → ℝ × ℝ => fun i => c + L (p i)) = E := rfl
  rw [EH, ptLaw_affine L hL c K n, hE, lintegral_map_equiv, EH]
  refine lintegral_congr fun p => ?_
  rw [← hE]
  simp only [holeCount_affine k L hinj c p]

/-! ### Linear maps (`c = 0`) -/

private lemma image_linear_eq (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (K : Set (ℝ × ℝ)) :
    L '' K = (fun x => (0 : ℝ × ℝ) + L x) '' K := by
  simp only [zero_add]

theorem EH_linear {K : Set (ℝ × ℝ)} (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (hL : |LinearMap.det L| = 1)
    (n k : ℕ) : EH (L '' K) n k = EH K n k := by
  rw [image_linear_eq, EH_affine L hL 0 n k]

theorem volume_linear_image (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (hL : |LinearMap.det L| = 1)
    (K : Set (ℝ × ℝ)) : volume (L '' K) = volume K := by
  rw [image_linear_eq, volume_affine_image L hL 0 K]

end KHoles
