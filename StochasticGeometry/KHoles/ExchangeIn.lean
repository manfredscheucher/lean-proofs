/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.NcDefs
import KHoles.Exchange

/-!
# Exchange step for non-convex regions: `EH = choose n k * emptyProbIn`

Non-convex version of `KHoles.Exchange`. For `n`
i.i.d. uniform points in a measurable set `K` with `volume K = 1` (law `ptLaw K n`):

* `measurable_hullAreaIn`: `q ↦ area (conv q ∩ K)` is measurable;
* `hullAreaIn_comp_equiv`: `hullAreaIn` is invariant under reindexing;
* `restrict_compl_convexHull_in`: `μ_K((conv a)ᶜ) = 1 - hullAreaIn K a` (no convexity needed);
* `ptLaw_isHole_in`: for `#T = k`, `P(T is a k-hole) = emptyProbIn K k (n - k)`;
* `EH_eq_choose_mul_in`: `EH K n k = n.choose k * emptyProbIn K k (n - k)`.

The proofs follow `Exchange.lean`; the only change is that `μ_K(conv(a)ᶜ) = volume K -
volume (conv a ∩ K)` holds for every `a`, so no a.e. argument is needed.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

theorem measurable_hullAreaIn {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) (ι : Type*)
    [Fintype ι] : Measurable (fun q : ι → ℝ × ℝ => hullAreaIn K q) := by
  have hS : MeasurableSet ({p : (ι → ℝ × ℝ) × (ℝ × ℝ) | p.2 ∈ convexHull ℝ (range p.1)} ∩
      Prod.snd ⁻¹' K) :=
    (measurableSet_mem_convexHull_range ι).inter (measurable_snd hKm)
  exact measurable_measure_prodMk_left (ν := volume) hS

theorem hullAreaIn_comp_equiv (K : Set (ℝ × ℝ)) {ι ι' : Type*} (e : ι' ≃ ι)
    (q : ι → ℝ × ℝ) : hullAreaIn K (q ∘ e) = hullAreaIn K q := by
  simp only [hullAreaIn, EquivLike.range_comp]

/-- For any measurable `K` with `volume K = 1`, the uniform measure of the complement of the
hull is `1 - hullAreaIn K a`. -/
lemma restrict_compl_convexHull_in {K : Set (ℝ × ℝ)} (hK1 : volume K = 1)
    {ι : Type*} [Finite ι] (a : ι → ℝ × ℝ) :
    volume.restrict K (convexHull ℝ (range a))ᶜ = 1 - hullAreaIn K a := by
  have hc := (isCompact_convexHull_range a).isClosed.measurableSet
  have hfin : volume (convexHull ℝ (range a) ∩ K) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [hK1]; exact ENNReal.one_ne_top)
      (measure_mono inter_subset_right)
  rw [Measure.restrict_apply hc.compl, hullAreaIn, ← hK1]
  refine ENNReal.eq_sub_of_add_eq hfin ?_
  rw [inter_comm (convexHull ℝ (range a)), add_comm, inter_comm _ K, ← sdiff_eq]
  exact measure_inter_add_sdiff K hc

theorem ptLaw_isHole_in {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K)
    (hK1 : volume K = 1) {n k : ℕ} (T : Finset (Fin n)) (hT : T.card = k) :
    ptLaw K n {p | IsHole k p T} = emptyProbIn K k (n - k) := by
  classical
  set μ : Measure (ℝ × ℝ) := volume.restrict K with hμ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_restrict_of_volume_eq_one hK1
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ × ℝ) (· ∈ T)
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) (· ∈ T)
  let S : Set ((T → ℝ × ℝ) × ({j // j ∉ T} → ℝ × ℝ)) :=
    {x | ConvexIndependent ℝ x.1 ∧ ∀ j, x.2 j ∉ convexHull ℝ (range x.1)}
  have hS : {p | IsHole k p T} = e ⁻¹' S := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, IsHole, hT, true_and, S, e,
      MeasurableEquiv.piEquivPiSubtypeProd_apply, image_eq_range, Subtype.forall]
    exact Iff.rfl
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet
        {x : (T → ℝ × ℝ) × ({j // j ∉ T} → ℝ × ℝ) | ConvexIndependent ℝ x.1} :=
      (measurableSet_ciSet T).preimage measurable_fst
    have h2 : ∀ j : {j // j ∉ T}, MeasurableSet
        {x : (T → ℝ × ℝ) × ({j // j ∉ T} → ℝ × ℝ) | x.2 j ∉ convexHull ℝ (range x.1)} :=
      fun j => ((measurableSet_mem_convexHull_range T).preimage
        (by fun_prop : Measurable fun x : (T → ℝ × ℝ) × ({j // j ∉ T} → ℝ × ℝ) =>
          (x.1, x.2 j))).compl
    have : S = {x | ConvexIndependent ℝ x.1} ∩
        ⋂ j, {x | x.2 j ∉ convexHull ℝ (range x.1)} := by
      ext x
      simp [S]
    rw [this]
    exact h1.inter (MeasurableSet.iInter h2)
  have hsec : ∀ a : T → ℝ × ℝ, (Measure.pi fun _ : {j // j ∉ T} => μ) (Prod.mk a ⁻¹' S) =
      (ciSet T).indicator (fun a => (1 - hullAreaIn K a) ^ (n - k)) a := by
    intro a
    by_cases ha : ConvexIndependent ℝ a
    · have : Prod.mk a ⁻¹' S = univ.pi fun _ => (convexHull ℝ (range a))ᶜ := by
        ext b
        simp [S, ha]
      rw [this, Measure.pi_pi, Finset.prod_const, Finset.card_univ, indicator_of_mem ha, hμ,
        restrict_compl_convexHull_in hK1]
      congr 1
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp [hT]
    · have : Prod.mk a ⁻¹' S = ∅ := by
        ext b
        simp [S, ha]
      rw [this, measure_empty, indicator_of_notMem ha]
  rw [ptLaw_def, hS, he.measure_preimage_equiv, Measure.prod_apply hSm]
  simp_rw [hsec]
  have h2 : ∫⁻ a, (ciSet T).indicator (fun a => (1 - hullAreaIn K a) ^ (n - k)) a
      ∂(Measure.pi fun _ : T => μ) = emptyProbIn K k (n - k) := by
    -- reindex `Fin k ≃ T`
    let f : Fin k ≃ T := (T.equivFinOfCardEq hT).symm
    let E := MeasurableEquiv.piCongrLeft (fun _ : T => ℝ × ℝ) f
    have hf : MeasurePreserving E (Measure.pi fun _ : Fin k => μ)
        (Measure.pi fun _ : T => μ) :=
      measurePreserving_piCongrLeft (fun _ : T => μ) f
    have hE : ∀ q : Fin k → ℝ × ℝ, E q = q ∘ f.symm := by
      intro q
      funext i
      obtain ⟨i', rfl⟩ := f.surjective i
      simp [E, MeasurableEquiv.piCongrLeft_apply_apply]
    rw [← hf.lintegral_comp_emb E.measurableEmbedding, emptyProbIn, ptLaw_def]
    congr 1
    funext q
    simp only [hE, indicator, mem_ciSet, convexIndependent_comp_equiv_iff, hullAreaIn_comp_equiv]
  convert h2 using 3

theorem EH_eq_choose_mul_in {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) (hK1 : volume K = 1)
    (n k : ℕ) : EH K n k = n.choose k * emptyProbIn K k (n - k) := by
  classical
  have hcount : ∀ p : Fin n → ℝ × ℝ, (holeCount k p : ℝ≥0∞) =
      ∑ T : Finset (Fin n), {p | IsHole k p T}.indicator 1 p := by
    intro p
    rw [holeCount, Finset.card_filter]
    push_cast
    simp [indicator]
  have hT : ∀ T : Finset (Fin n), ptLaw K n {p | IsHole k p T} =
      if T.card = k then emptyProbIn K k (n - k) else 0 := by
    intro T
    split_ifs with h
    · exact ptLaw_isHole_in hKm hK1 T h
    · have : {p : Fin n → ℝ × ℝ | IsHole k p T} = ∅ := by
        ext p
        simp [IsHole, h]
      rw [this, measure_empty]
  rw [EH]
  simp_rw [hcount]
  rw [lintegral_finsetSum _ fun T _ => measurable_one.indicator (measurableSet_isHole k T)]
  simp_rw [lintegral_indicator_one (measurableSet_isHole k _), hT]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (Finset.univ.filter fun T : Finset (Fin n) => T.card = k) =
      Finset.powersetCard k Finset.univ := by
    ext T
    simp
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end KHoles
