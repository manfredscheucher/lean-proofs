/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.NcDefs
import KHoles.ExactRep
import KHoles.ThreeTies

/-!
# Almost every pair: segments, interior points, circles

Almost-sure properties of a pair `p = (p₁, p₂) ∼ pairLaw K` used in the proofs of the theorem on
non-convex regions and the proposition on k-holes near a hole of the follow-up paper on holes in
random point sets (in preparation).

* `pairLaw_absolutelyContinuous`: `pairLaw K ≪ volume ⊗ volume`; `ae_pairLaw_of_ae`: a
  `volume`-a.e. property holds for both points of an a.e. pair.
* `volume_affine_preimage_null`: for `s ≠ 1` and a null set `Z`, `{a | a + s (b - a) ∈ Z}` is
  null (it is the preimage of `Z` under `a ↦ (1 - s) a + s b`).
* `ae_segment_null`: for a null set `Z`, a.e. pair has a segment meeting `Z` in a null set of
  parameters `s ∈ [0, 1]`. Proof: Tonelli on `(p, s)`; replace `Z` by a measurable null superset;
  for fixed `s ≠ 1` and `p₂` the `p₁`-section is null by `volume_affine_preimage_null`.
* `ae_segment_frontier`: the case `Z = frontier K`, stated with `segSet`-style parameters.
* `ae_pairLaw_interior`: if `frontier K` is null, a.e. both points lie in `interior K`
  (`K \ interior K ⊆ frontier K`).
* `ae_pairLaw_not_sphere`: a.e. neither point lies on a given Euclidean circle
  (`volume_quad_eq_zero`).
* `ae_pairLaw_ne` (the two points differ) is in `ExactRep.lean`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace KHoles

/-! ### Transfer from Lebesgue measure -/

lemma pairLaw_absolutelyContinuous (K : Set (ℝ × ℝ)) :
    pairLaw K ≪ (volume : Measure (ℝ × ℝ)).prod volume := by
  rw [pairLaw_def]
  exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).prod
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- A `volume`-a.e. property of points holds for both points of a `pairLaw K`-a.e. pair. -/
lemma ae_pairLaw_of_ae {K : Set (ℝ × ℝ)} {P : ℝ × ℝ → Prop}
    (h : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), P x) : ∀ᵐ p ∂pairLaw K, P p.1 ∧ P p.2 := by
  have h' : ∀ᵐ x ∂volume.restrict K, P x := ae_restrict_of_ae h
  rw [pairLaw_def]
  exact (Measure.quasiMeasurePreserving_fst.ae h').and (Measure.quasiMeasurePreserving_snd.ae h')

/-! ### Segments meet null sets in null sets -/

/-- For `s ≠ 1`, `a ↦ a + s (b - a) = (1 - s) a + s b` pulls null sets back to null sets. -/
lemma volume_affine_preimage_null {Z : Set (ℝ × ℝ)} (hZ : volume Z = 0) {s : ℝ} (hs : s ≠ 1)
    (b : ℝ × ℝ) : volume {a : ℝ × ℝ | a + s • (b - a) ∈ Z} = 0 := by
  have hr : (1 - s) ≠ 0 := sub_ne_zero.mpr hs.symm
  have heq : {a : ℝ × ℝ | a + s • (b - a) ∈ Z} = ((1 - s) • ·) ⁻¹' ((· + s • b) ⁻¹' Z) := by
    ext a
    simp only [mem_ofPred_eq, mem_preimage]
    rw [show a + s • (b - a) = (1 - s) • a + s • b by module]
  rw [heq, Measure.addHaar_preimage_smul volume hr, measure_preimage_add_right, hZ, mul_zero]

theorem ae_segment_null {Z : Set (ℝ × ℝ)} (hZ : volume Z = 0) (K : Set (ℝ × ℝ)) :
    ∀ᵐ p ∂pairLaw K, volume {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p.1 + s • (p.2 - p.1) ∈ Z} = 0 := by
  set Z' := toMeasurable volume Z
  have hZ' : volume Z' = 0 := by rw [measure_toMeasurable]; exact hZ
  set S : Set (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) :=
    {q | q.2 ∈ Icc (0 : ℝ) 1 ∧ q.1.1 + q.2 • (q.1.2 - q.1.1) ∈ Z'}
  have hSm : MeasurableSet S :=
    (measurableSet_Icc.preimage measurable_snd).inter
      ((measurableSet_toMeasurable _ _).preimage (by fun_prop))
  -- For `s ≠ 1`, the `s`-slice of `S` is null (slice again in `p₂`, then use the affine map).
  have hslice : ∀ s : ℝ, s ≠ 1 →
      ((volume : Measure (ℝ × ℝ)).prod volume) ((fun p => (p, s)) ⁻¹' S) = 0 := by
    intro s hs
    rw [Measure.prod_apply_symm (hSm.preimage (by fun_prop))]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun b => ?_)
    exact measure_mono_null (fun a ha => ha.2) (volume_affine_preimage_null hZ' hs b)
  have h1 : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by
    rw [ae_iff]
    simp
  have hS0 : (((volume : Measure (ℝ × ℝ)).prod volume).prod volume) S = 0 := by
    rw [Measure.prod_apply_symm hSm]
    exact lintegral_eq_zero_of_ae_eq_zero (h1.mono fun s hs => hslice s hs)
  filter_upwards [(pairLaw_absolutelyContinuous K).ae_le ((Measure.measure_prod_null hSm).mp hS0)]
    with p hp
  refine measure_mono_null (t := Prod.mk p ⁻¹' S) (fun s hs => ?_) hp
  exact ⟨hs.1, subset_toMeasurable _ _ hs.2⟩

/-- The segment of an a.e. pair meets `frontier K` in a null set of parameters. -/
theorem ae_segment_frontier {K : Set (ℝ × ℝ)} (hfr : volume (frontier K) = 0) :
    ∀ᵐ p ∂pairLaw K,
      volume {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p.1 + s • (p.2 - p.1) ∈ frontier K} = 0 :=
  ae_segment_null hfr K

/-! ### Interior points and circles -/

theorem ae_pairLaw_interior {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K)
    (hfr : volume (frontier K) = 0) :
    ∀ᵐ p ∂pairLaw K, p.1 ∈ interior K ∧ p.2 ∈ interior K := by
  have hnf : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∉ frontier K :=
    measure_eq_zero_iff_ae_notMem.mp hfr
  filter_upwards [ae_pairLaw_mem hKm, ae_pairLaw_of_ae hnf] with p hK hf
  have key : ∀ x ∈ K, x ∉ frontier K → x ∈ interior K := fun x hx hxf => by
    by_contra hi
    exact hxf ⟨subset_closure hx, hi⟩
  exact ⟨key _ hK.1 hf.1, key _ hK.2 hf.2⟩

theorem ae_pairLaw_not_sphere (K : Set (ℝ × ℝ)) (z : ℝ × ℝ) (r : ℝ) :
    ∀ᵐ p ∂pairLaw K, sqDist 1 p.1 z ≠ r ^ 2 ∧ sqDist 1 p.2 z ≠ r ^ 2 := by
  have hc : volume {x : ℝ × ℝ | sqDist 1 x z = r ^ 2} = 0 := by
    refine measure_mono_null (fun x hx => ?_) (volume_quad_eq_zero (A := 1) (B := -2 * z.1)
      (C := -2 * z.2) (D := z.1 ^ 2 + z.2 ^ 2 - r ^ 2) (Or.inl one_ne_zero))
    simp only [mem_ofPred_eq, sqDist] at hx ⊢
    linear_combination hx
  exact ae_pairLaw_of_ae (P := fun x => sqDist 1 x z ≠ r ^ 2) (measure_eq_zero_iff_ae_notMem.mp hc)

end KHoles
