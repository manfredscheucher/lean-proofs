/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.FrameGeom
import KHoles.Inradius
import KHoles.DistLaw
import KHoles.ThreeTies
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Layer bounds for `C \ (U₁ ∪ … ∪ U_J)`

The "two crude bounds" before the proof of part (b) of the theorem on non-convex regions in the
follow-up paper on holes in random point sets (in preparation): the area bound for
`{q ∈ K : d(q) < t}` and the resulting layer bound.

* `LayerBound K CK`: `|{q ∈ K : d(q) < t}| ≤ CK t` for all `t > 0`, where `d = inrad K`.
* `exists_layerBound_diff_iUnion`: for a compact convex `C` and finitely many open Euclidean
  disks, `C \ ⋃ᵢ Uᵢ` has a layer bound; `exists_layerBound_diff_ball` is the one-disk case.
  A point `q ∈ K` with `d(q) < t` is close to `Cᶜ` (then it lies in the inner layer of the open
  convex set `interior C`, area `≤ 4√2 Δ t`, or on the null set `frontier C`) or close to a disk
  `Uᵢ` (then it lies in the annulus `rᵢ ≤ |q - zᵢ| ≤ rᵢ + t`, area `π (2 rᵢ t + t²)`).
  For `t ≥ 1` the trivial bound `|K| ≤ |C|` is used.
* `LayerBound.framePre`, `LayerBound.reflY`, `LayerBound.reflX`: invariance under the frame of a
  pair and under the reflections `q ↦ (q.1, -q.2)`, `q ↦ (ℓ - q.1, q.2)` (all via
  `LayerBound.preimage_equiv` for measure-preserving isometries).
* `lintegral_layer_le`: `N ∫_K e^{-m max(α, d²/4)} ≤ 8 (CK + 1) / √α` (`N = n - 2`, `m = n - 3`,
  `n ≥ 4`), via `N e^{-mX} ≤ 2/X`, the layer cake formula and
  `∫_0^∞ 2 / max(α, r²/4) dr ≤ 8/√α`. This needs `Kᶜ ≠ ∅` (so that `d < ∞` on `K`; for `K = univ`
  the statement is false).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KHoles

/-! ### Definition -/

/-- `K` has layer constant `CK`: `|{q ∈ K : d(q) < t}| ≤ CK t` for all `t > 0`. -/
def LayerBound (K : Set (ℝ × ℝ)) (CK : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → volume {q | q ∈ K ∧ inrad K q < ENNReal.ofReal t} ≤ ENNReal.ofReal (CK * t)

theorem LayerBound.mono {K : Set (ℝ × ℝ)} {CK CK' : ℝ} (h : LayerBound K CK) (hle : CK ≤ CK') :
    LayerBound K CK' := fun t ht =>
  (h t ht).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle ht.le))

/-! ### Euclidean geometry helpers -/

/-- Triangle inequality for `eucDist`. -/
lemma eucDist_triangle (a b c : ℝ × ℝ) : eucDist a c ≤ eucDist a b + eucDist b c := by
  have h1 : 0 ≤ sqDist 1 a b := by unfold sqDist; positivity
  have h2 : 0 ≤ sqDist 1 b c := by unfold sqDist; positivity
  have hcs : (a.1 - b.1) * (b.1 - c.1) + (a.2 - b.2) * (b.2 - c.2) ≤
      Real.sqrt (sqDist 1 a b) * Real.sqrt (sqDist 1 b c) := by
    rw [← Real.sqrt_mul h1]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    unfold sqDist
    nlinarith [sq_nonneg ((a.1 - b.1) * (b.2 - c.2) - (a.2 - b.2) * (b.1 - c.1))]
  unfold eucDist
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg (sqDist 1 a b))
    (Real.sqrt_nonneg (sqDist 1 b c)))]
  apply Real.sqrt_le_sqrt
  have e1 := Real.sq_sqrt h1
  have e2 := Real.sq_sqrt h2
  have : sqDist 1 a c = sqDist 1 a b + sqDist 1 b c +
      2 * ((a.1 - b.1) * (b.1 - c.1) + (a.2 - b.2) * (b.2 - c.2)) := by
    unfold sqDist; ring
  nlinarith

/-- A compact set has a finite Euclidean diameter bound. -/
lemma exists_diamLE_of_isCompact {C : Set (ℝ × ℝ)} (hC : IsCompact C) :
    ∃ Δ, 0 ≤ Δ ∧ DiamLE C Δ := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hC.isBounded
  set M := max R 0
  have hM : 0 ≤ M := le_max_right R 0
  refine ⟨4 * M, by positivity, fun a ha b hb => ?_⟩
  have hc : ∀ x ∈ C, |x.1| ≤ M ∧ |x.2| ≤ M := fun x hx => by
    have hx' := (hR x hx).trans (le_max_left R 0)
    exact ⟨(Real.norm_eq_abs x.1 ▸ norm_fst_le x).trans hx',
      (Real.norm_eq_abs x.2 ▸ norm_snd_le x).trans hx'⟩
  obtain ⟨ha1, ha2⟩ := hc a ha
  obtain ⟨hb1, hb2⟩ := hc b hb
  obtain ⟨ha1l, ha1u⟩ := abs_le.mp ha1
  obtain ⟨ha2l, ha2u⟩ := abs_le.mp ha2
  obtain ⟨hb1l, hb1u⟩ := abs_le.mp hb1
  obtain ⟨hb2l, hb2u⟩ := abs_le.mp hb2
  have k1 : (a.1 - b.1) ^ 2 ≤ (2 * M) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have k2 : (a.2 - b.2) ^ 2 ≤ (2 * M) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  unfold sqDist
  nlinarith

/-- The closed annulus `r ≤ |q - z| ≤ R` has area `≤ π (R² - r²)`. -/
lemma volume_annulus_le (z : ℝ × ℝ) {r R : ℝ} (hrR : r ^ 2 ≤ R ^ 2) :
    volume (annulus z r R) ≤ ENNReal.ofReal (Real.pi * (R ^ 2 - r ^ 2)) := by
  have hmr : MeasurableSet {p : ℝ × ℝ | sqDist 1 z p ≤ r ^ 2} :=
    (isClosed_le (by unfold sqDist; fun_prop) continuous_const).measurableSet
  have hsub : annulus z r R ⊆ ({p | sqDist 1 z p ≤ R ^ 2} \ {p | sqDist 1 z p ≤ r ^ 2}) ∪
      {c | 1 * (c.1 ^ 2 + c.2 ^ 2) + (-2 * z.1) * c.1 + (-2 * z.2) * c.2 +
        (z.1 ^ 2 + z.2 ^ 2 - r ^ 2) = 0} := by
    intro p hp
    rw [mem_annulus, sqDist_comm] at hp
    by_cases h : sqDist 1 z p = r ^ 2
    · refine Or.inr ?_
      simp only [mem_ofPred_eq]
      unfold sqDist at h
      linear_combination h
    · exact Or.inl ⟨hp.2, fun h' => h (le_antisymm h' hp.1)⟩
  have hnull := volume_quad_eq_zero (A := 1) (B := -2 * z.1) (C := -2 * z.2)
    (D := z.1 ^ 2 + z.2 ^ 2 - r ^ 2) (Or.inl one_ne_zero)
  calc volume (annulus z r R)
      ≤ volume ({p | sqDist 1 z p ≤ R ^ 2} \ {p | sqDist 1 z p ≤ r ^ 2}) + 0 :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hnull.le))
    _ = ENNReal.ofReal (Real.pi * R ^ 2) - ENNReal.ofReal (Real.pi * r ^ 2) := by
        have hDD : {p : ℝ × ℝ | sqDist 1 z p ≤ r ^ 2} ⊆ {p | sqDist 1 z p ≤ R ^ 2} :=
          fun p hp => (show sqDist 1 z p ≤ r ^ 2 from hp).trans hrR
        rw [add_zero, measure_sdiff hDD hmr.nullMeasurableSet (by rw [volume_sqDist_le]; exact ENNReal.ofReal_ne_top),
          volume_sqDist_le, volume_sqDist_le]
    _ = ENNReal.ofReal (Real.pi * (R ^ 2 - r ^ 2)) := by
        rw [← ENNReal.ofReal_sub _ (by positivity), mul_sub]

/-! ### Layer bound of `C \ (U₁ ∪ … ∪ U_J)` -/

/-- A point of `C \ ⋃ᵢ Uᵢ` at distance `< t` from the complement is in the inner layer of
`interior C`, on `frontier C`, or in one of the annuli `rᵢ ≤ |q - zᵢ| ≤ rᵢ + t`. -/
lemma layer_subset {C : Set (ℝ × ℝ)} {ι : Type*} (z : ι → ℝ × ℝ) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    {t : ℝ} (ht : 0 < t) :
    {q | q ∈ C \ ⋃ i, eucBall (z i) (r i) ∧
        inrad (C \ ⋃ i, eucBall (z i) (r i)) q < ENNReal.ofReal t} ⊆
      {q | q ∈ interior C ∧ inrad (interior C) q < ENNReal.ofReal t} ∪ frontier C ∪
        ⋃ i, annulus (z i) (r i) (r i + t) := by
  rintro q ⟨⟨hqC, hqU⟩, hq⟩
  obtain ⟨x, hxK, hxq⟩ := inrad_lt_iff.mp hq
  have hxt : eucDist q x < t := (ENNReal.ofReal_lt_ofReal_iff ht).mp hxq
  by_cases hxC : x ∈ C
  · have hxU : x ∈ ⋃ i, eucBall (z i) (r i) := by
      by_contra h
      exact hxK ⟨hxC, h⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
    refine Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)
    have hqi : q ∉ eucBall (z i) (r i) := fun h => hqU (mem_iUnion.mpr ⟨i, h⟩)
    rw [mem_eucBall, not_lt] at hqi
    rw [mem_eucBall] at hi
    have hxz : eucDist x (z i) < r i := (Real.sqrt_lt' (hr i)).mpr hi
    have hqz : eucDist q (z i) < r i + t := by
      linarith [eucDist_triangle q x (z i)]
    exact ⟨hqi, ((Real.sqrt_lt' (by linarith [hr i])).mp hqz).le⟩
  · refine Or.inl ?_
    by_cases hqi : q ∈ interior C
    · exact Or.inl ⟨hqi, inrad_lt_iff.mpr ⟨x, fun h => hxC (interior_subset h), hxq⟩⟩
    · exact Or.inr ⟨subset_closure hqC, hqi⟩

/-- Layer bound of a compact convex set with finitely many open disks removed. -/
theorem exists_layerBound_diff_iUnion {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (hCc : IsCompact C)
    {ι : Type*} [Fintype ι] (z : ι → ℝ × ℝ) (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ CK, 0 ≤ CK ∧ LayerBound (C \ ⋃ i, eucBall (z i) (r i)) CK := by
  obtain ⟨Δ, hΔ0, hΔ⟩ := exists_diamLE_of_isCompact hCc
  have hΔi : DiamLE (interior C) Δ := fun a ha b hb =>
    hΔ a (interior_subset ha) b (interior_subset hb)
  set V := (volume C).toReal
  set A := ∑ i, Real.pi * (2 * r i + 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => by have := hr i; positivity
  have hCK : 0 ≤ 4 * Real.sqrt 2 * Δ + A + V := by positivity
  refine ⟨4 * Real.sqrt 2 * Δ + A + V, hCK, fun t ht => ?_⟩
  rcases le_or_gt 1 t with ht1 | ht1
  · calc volume {q | q ∈ C \ ⋃ i, eucBall (z i) (r i) ∧
          inrad (C \ ⋃ i, eucBall (z i) (r i)) q < ENNReal.ofReal t}
        ≤ volume C := measure_mono fun q hq => hq.1.1
      _ = ENNReal.ofReal V := (ENNReal.ofReal_toReal hCc.measure_lt_top.ne).symm
      _ ≤ ENNReal.ofReal ((4 * Real.sqrt 2 * Δ + A + V) * t) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [mul_nonneg hCK (sub_nonneg.mpr ht1), Real.sqrt_nonneg 2]
  · have hann : ∀ i, volume (annulus (z i) (r i) (r i + t)) ≤
        ENNReal.ofReal (Real.pi * (2 * r i + 1) * t) := fun i => by
      have hri := hr i
      refine (volume_annulus_le (z i) (by nlinarith)).trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sub_nonneg.mpr ht1.le)]
    have hsum : ∑ i, Real.pi * (2 * r i + 1) * t = A * t := by rw [Finset.sum_mul]
    calc volume {q | q ∈ C \ ⋃ i, eucBall (z i) (r i) ∧
          inrad (C \ ⋃ i, eucBall (z i) (r i)) q < ENNReal.ofReal t}
        ≤ volume ({q | q ∈ interior C ∧ inrad (interior C) q < ENNReal.ofReal t} ∪ frontier C ∪
            ⋃ i, annulus (z i) (r i) (r i + t)) := measure_mono (layer_subset z r hr ht)
      _ ≤ volume {q | q ∈ interior C ∧ inrad (interior C) q < ENNReal.ofReal t} +
            volume (frontier C) + volume (⋃ i, annulus (z i) (r i) (r i + t)) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ ENNReal.ofReal (4 * Real.sqrt 2 * Δ * t) + 0 +
            ∑ i, ENNReal.ofReal (Real.pi * (2 * r i + 1) * t) :=
          add_le_add (add_le_add
            (volume_inrad_lt_le hC.interior isOpen_interior hΔ0 hΔi ht.le)
            (hC.addHaar_frontier volume).le)
            ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => hann i))
      _ = ENNReal.ofReal (4 * Real.sqrt 2 * Δ * t + A * t) := by
          rw [add_zero, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
            have := hr i; positivity), hsum, ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
      _ ≤ ENNReal.ofReal ((4 * Real.sqrt 2 * Δ + A + V) * t) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hV ht.le])

/-- Layer bound of a compact convex set minus one open disk. -/
theorem exists_layerBound_diff_ball {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (hCc : IsCompact C)
    {z : ℝ × ℝ} {r : ℝ} (hr : 0 < r) : ∃ CK, 0 ≤ CK ∧ LayerBound (C \ eucBall z r) CK := by
  have := exists_layerBound_diff_iUnion hC hCc (fun _ : Unit => z) (fun _ => r) (fun _ => hr)
  simpa only [iUnion_const] using this

/-! ### Invariance under isometries -/

/-- `inrad` is invariant under a bijective isometry. -/
lemma inrad_preimage_equiv (e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ))
    (hd : ∀ a b, eucDist (e a) (e b) = eucDist a b) (K : Set (ℝ × ℝ)) (q : ℝ × ℝ) :
    inrad (e ⁻¹' K) q = inrad K (e q) := by
  refine le_antisymm (le_iInf₂ fun y hy => ?_) (le_iInf₂ fun x hx => ?_)
  · have hx : e.symm y ∈ (e ⁻¹' K)ᶜ := by
      rw [mem_compl_iff, mem_preimage, e.apply_symm_apply]
      exact hy
    refine (iInf₂_le _ hx).trans (le_of_eq ?_)
    rw [← hd, e.apply_symm_apply]
  · exact (iInf₂_le (e x) hx).trans (le_of_eq (by rw [hd]))

/-- Layer bounds transfer along measure-preserving isometries. -/
theorem LayerBound.preimage_equiv {K : Set (ℝ × ℝ)} {CK : ℝ} (hLB : LayerBound K CK)
    (e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) (he : MeasurePreserving e volume volume)
    (hd : ∀ a b, eucDist (e a) (e b) = eucDist a b) : LayerBound (e ⁻¹' K) CK := by
  intro t ht
  have hset : {q | q ∈ e ⁻¹' K ∧ inrad (e ⁻¹' K) q < ENNReal.ofReal t} =
      e ⁻¹' {p | p ∈ K ∧ inrad K p < ENNReal.ofReal t} := by
    ext q
    simp only [mem_ofPred_eq, mem_preimage]
    rw [inrad_preimage_equiv e hd K q]
  rw [hset, he.measure_preimage_equiv]
  exact hLB t ht

theorem LayerBound.framePre {K : Set (ℝ × ℝ)} {CK : ℝ} {p₁ p₂ : ℝ × ℝ} (h : p₁ ≠ p₂)
    (hLB : LayerBound K CK) : LayerBound (framePre K p₁ p₂) CK := by
  intro t ht
  have hset : {q | q ∈ KHoles.framePre K p₁ p₂ ∧
      inrad (KHoles.framePre K p₁ p₂) q < ENNReal.ofReal t} =
      KHoles.framePre {p | p ∈ K ∧ inrad K p < ENNReal.ofReal t} p₁ p₂ := by
    ext q
    simp only [mem_ofPred_eq, mem_framePre, inrad_framePre h]
  rw [hset, volume_framePre h]
  exact hLB t ht

/-- The reflection `q ↦ (q.1, -q.2)` as a measurable equivalence. -/
def reflYEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.neg ℝ)

/-- The reflection `q ↦ (ℓ - q.1, q.2)` as a measurable equivalence. -/
def reflXEquiv (ℓ : ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.subLeft ℓ) (MeasurableEquiv.refl ℝ)

@[simp] lemma reflYEquiv_apply (q : ℝ × ℝ) : reflYEquiv q = (q.1, -q.2) := rfl

@[simp] lemma reflXEquiv_apply (ℓ : ℝ) (q : ℝ × ℝ) : reflXEquiv ℓ q = (ℓ - q.1, q.2) := rfl

theorem LayerBound.reflY {K : Set (ℝ × ℝ)} {CK : ℝ} (hLB : LayerBound K CK) :
    LayerBound ((fun q : ℝ × ℝ => (q.1, -q.2)) ⁻¹' K) CK := by
  have he : MeasurePreserving reflYEquiv volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  exact hLB.preimage_equiv reflYEquiv he fun a b => by
    rw [reflYEquiv_apply, reflYEquiv_apply]
    unfold eucDist sqDist
    ring_nf

theorem LayerBound.reflX {K : Set (ℝ × ℝ)} {CK : ℝ} (ℓ : ℝ) (hLB : LayerBound K CK) :
    LayerBound ((fun q : ℝ × ℝ => (ℓ - q.1, q.2)) ⁻¹' K) CK := by
  have he : MeasurePreserving (reflXEquiv ℓ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (volume.measurePreserving_sub_left ℓ).prod (MeasurePreserving.id volume)
  exact hLB.preimage_equiv (reflXEquiv ℓ) he fun a b => by
    rw [reflXEquiv_apply, reflXEquiv_apply]
    unfold eucDist sqDist
    ring_nf

/-! ### The layer integral -/

/-- Non-strict version of a layer bound, for `c : ℝ≥0∞` (needs `CK > 0` for `c = ⊤`). -/
lemma LayerBound.volume_le_le {K : Set (ℝ × ℝ)} {CK : ℝ} (hLB : LayerBound K CK) (hCK : 0 < CK)
    (c : ℝ≥0∞) : volume {q | q ∈ K ∧ inrad K q ≤ c} ≤ ENNReal.ofReal CK * c := by
  by_cases hc : c = ⊤
  · rw [hc, ENNReal.mul_top (by simpa using hCK)]
    exact le_top
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (CK * (c.toReal + ε)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (CK * (c.toReal + 0)))) :=
    ((ENNReal.continuous_ofReal.comp
      (by fun_prop : Continuous fun ε : ℝ => CK * (c.toReal + ε))).tendsto 0).mono_left
        nhdsWithin_le_nhds
  calc volume {q | q ∈ K ∧ inrad K q ≤ c}
      ≤ ENNReal.ofReal (CK * (c.toReal + 0)) := by
        refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
        have hsub : {q | q ∈ K ∧ inrad K q ≤ c} ⊆
            {q | q ∈ K ∧ inrad K q < ENNReal.ofReal (c.toReal + ε)} := fun q hq => ⟨hq.1, by
          calc inrad K q ≤ c := hq.2
            _ = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc).symm
            _ < ENNReal.ofReal (c.toReal + ε) :=
              (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)⟩
        exact (measure_mono hsub).trans (hLB _ (by positivity))
    _ = ENNReal.ofReal CK * c := by
        rw [add_zero, ENNReal.ofReal_mul hCK.le, ENNReal.ofReal_toReal hc]

/-- Layer cake: `∫_K φ(d(q)) dq ≤ CK ∫_0^∞ φ(r) dr` for `φ` antitone on `[0, ∞)`. -/
theorem LayerBound.lintegral_le {K : Set (ℝ × ℝ)} {CK : ℝ} (hLB : LayerBound K CK)
    (hCK : 0 < CK) (hKm : MeasurableSet K) (hKc : Kᶜ.Nonempty) {φ : ℝ → ℝ≥0∞}
    (hφm : Measurable φ) (hφ : AntitoneOn φ (Ici 0)) :
    ∫⁻ q in K, φ (inrad K q).toReal ≤
      ENNReal.ofReal CK * ∫⁻ r in Ioi (0 : ℝ), φ r := by
  obtain ⟨x₀, hx₀⟩ := hKc
  have e1 : ∫⁻ q in K, φ (inrad K q).toReal =
      ∫⁻ y in Ioi (0 : ℝ), volume.restrict K {q | ENNReal.ofReal y < φ (inrad K q).toReal} :=
    lintegral_eq_lintegral_meas_lt_ennreal _ (hφm.comp (measurable_inrad K).ennreal_toReal)
  have e2 : ∫⁻ r in Ioi (0 : ℝ), φ r =
      ∫⁻ y in Ioi (0 : ℝ), volume.restrict (Ioi (0 : ℝ)) {r | ENNReal.ofReal y < φ r} :=
    lintegral_eq_lintegral_meas_lt_ennreal _ hφm
  rw [e1, e2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [Measure.restrict_apply' hKm, Measure.restrict_apply' measurableSet_Ioi]
  set L := volume ({r | ENNReal.ofReal y < φ r} ∩ Ioi (0 : ℝ))
  have hsub : {q | ENNReal.ofReal y < φ (inrad K q).toReal} ∩ K ⊆
      {q | q ∈ K ∧ inrad K q ≤ L} := by
    intro q hq
    refine ⟨hq.2, ?_⟩
    have htop : inrad K q ≠ ⊤ :=
      (inrad_lt_iff.mpr ⟨x₀, hx₀, ENNReal.ofReal_lt_top⟩).ne
    calc inrad K q = ENNReal.ofReal (inrad K q).toReal := (ENNReal.ofReal_toReal htop).symm
      _ = volume (Ioo 0 (inrad K q).toReal) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ L := measure_mono fun r hr =>
          ⟨hq.1.trans_le (hφ (mem_Ici.mpr hr.1.le) (mem_Ici.mpr ENNReal.toReal_nonneg) hr.2.le),
            hr.1⟩
  exact (measure_mono hsub).trans (hLB.volume_le_le hCK L)

/-- `N e^{-mX} ≤ 2/X` for `N = n - 2`, `m = n - 3`, `n ≥ 4`, `X > 0`. -/
lemma layer_N_exp_le {n : ℕ} (hn : 4 ≤ n) {X : ℝ} (hX : 0 < X) :
    ((n - 2 : ℕ) : ℝ) * Real.exp (-((n - 3 : ℕ) : ℝ) * X) ≤ 2 / X := by
  have hN : ((n - 2 : ℕ) : ℝ) ≤ 2 * ((n - 3 : ℕ) : ℝ) := by
    have : n - 2 ≤ 2 * (n - 3) := by omega
    exact_mod_cast this
  set y := ((n - 3 : ℕ) : ℝ) * X
  -- `y e^{-y} ≤ 1` from `1 + y ≤ e^y`
  have key : y * Real.exp (-y) ≤ 1 := by
    have h1 := Real.add_one_le_exp y
    have h2 : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-y)]
  rw [← neg_mul] at key
  have he := (Real.exp_pos (-((n - 3 : ℕ) : ℝ) * X)).le
  rw [le_div_iff₀ hX]
  nlinarith [mul_le_mul_of_nonneg_right hN he]

/-- `∫_0^∞ 2 / max(α, r²/4) dr ≤ 8/√α`. -/
lemma lintegral_layer_weight_le {α : ℝ} (hα : 0 < α) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 / max α (r ^ 2 / 4)) ≤
      ENNReal.ofReal (8 / Real.sqrt α) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ α = s ^ 2 :=
    ⟨Real.sqrt α, Real.sqrt_pos.mpr hα, (Real.sq_sqrt hα.le).symm⟩
  rw [Real.sqrt_sq hs.le]
  have ha : 0 < 2 * s := by positivity
  -- near part: the integrand is at most `2/s²`
  have h1 : ∫⁻ r in Ioc 0 (2 * s), ENNReal.ofReal (2 / max (s ^ 2) (r ^ 2 / 4)) ≤
      ENNReal.ofReal (2 / s ^ 2 * (2 * s)) := by
    calc ∫⁻ r in Ioc 0 (2 * s), ENNReal.ofReal (2 / max (s ^ 2) (r ^ 2 / 4))
        ≤ ∫⁻ _ in Ioc 0 (2 * s), ENNReal.ofReal (2 / s ^ 2) :=
          lintegral_mono fun r => ENNReal.ofReal_le_ofReal
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_max_left _ _))
      _ = ENNReal.ofReal (2 / s ^ 2 * (2 * s)) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
            ← ENNReal.ofReal_mul (by positivity)]
  -- far part: the integrand is at most `8/r²`
  have h2 : ∫⁻ r in Ioi (2 * s), ENNReal.ofReal (2 / max (s ^ 2) (r ^ 2 / 4)) ≤
      ENNReal.ofReal (8 / (2 * s)) := by
    calc ∫⁻ r in Ioi (2 * s), ENNReal.ofReal (2 / max (s ^ 2) (r ^ 2 / 4))
        ≤ ∫⁻ r in Ioi (2 * s), ENNReal.ofReal (8 * r ^ (-2 : ℝ)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 2 * s < r) => ?_
          have hr0 : 0 < r := ha.trans hr
          apply ENNReal.ofReal_le_ofReal
          rw [Real.rpow_neg hr0.le, Real.rpow_two]
          calc 2 / max (s ^ 2) (r ^ 2 / 4) ≤ 2 / (r ^ 2 / 4) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_max_right _ _)
            _ = 8 * (r ^ 2)⁻¹ := by field_simp; ring
      _ = ENNReal.ofReal (8 / (2 * s)) := by
          have hint : IntegrableOn (fun r : ℝ => 8 * r ^ (-2 : ℝ)) (Ioi (2 * s)) :=
            (integrableOn_Ioi_rpow_of_lt (by norm_num) ha).const_mul 8
          rw [← ofReal_integral_eq_lintegral_ofReal hint, integral_const_mul,
            integral_Ioi_rpow_of_lt (by norm_num) ha]
          · congr 1
            rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
            field_simp
          · refine ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 2 * s < r) => ?_
            have hr0 : 0 < r := ha.trans hr
            positivity
  calc ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 / max (s ^ 2) (r ^ 2 / 4))
      = ∫⁻ r in Ioc 0 (2 * s) ∪ Ioi (2 * s), ENNReal.ofReal (2 / max (s ^ 2) (r ^ 2 / 4)) := by
        rw [Ioc_union_Ioi_eq_Ioi ha.le]
    _ ≤ ENNReal.ofReal (2 / s ^ 2 * (2 * s)) + ENNReal.ofReal (8 / (2 * s)) :=
        (lintegral_union_le _ _ _).trans (add_le_add h1 h2)
    _ = ENNReal.ofReal (8 / s) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp
        ring

/-- The layer integral: `N ∫_K e^{-m max(α, d(q)²/4)} dq ≤ 8 (CK + 1) / √α`
(`N = n - 2`, `m = n - 3`). The hypothesis `Kᶜ ≠ ∅` makes `d` finite on `K`. -/
theorem lintegral_layer_le {K : Set (ℝ × ℝ)} {CK : ℝ} (hLB : LayerBound K CK) (hCK : 0 ≤ CK)
    (hKm : MeasurableSet K) (hKc : Kᶜ.Nonempty) {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 4 ≤ n) :
    ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in K, ENNReal.ofReal
        (Real.exp (-((n - 3 : ℕ) : ℝ) * max α ((inrad K q).toReal ^ 2 / 4))) ≤
      ENNReal.ofReal (8 * (CK + 1) / Real.sqrt α) := by
  set φ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (2 / max α (r ^ 2 / 4)) with hφdef
  have hφm : Measurable φ := by fun_prop
  have hφ : AntitoneOn φ (Ici 0) := fun a ha b hb hab => by
    refine ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left (by norm_num) (lt_max_of_lt_left hα) (max_le_max le_rfl ?_))
    have := pow_le_pow_left₀ (mem_Ici.mp ha) hab 2
    linarith
  calc ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in K, ENNReal.ofReal
        (Real.exp (-((n - 3 : ℕ) : ℝ) * max α ((inrad K q).toReal ^ 2 / 4)))
      = ∫⁻ q in K, ((n - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal
        (Real.exp (-((n - 3 : ℕ) : ℝ) * max α ((inrad K q).toReal ^ 2 / 4))) :=
        (lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)).symm
    _ ≤ ∫⁻ q in K, φ (inrad K q).toReal := lintegral_mono fun q => by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (layer_N_exp_le hn (lt_max_of_lt_left hα))
    _ ≤ ENNReal.ofReal (CK + 1) * ∫⁻ r in Ioi (0 : ℝ), φ r :=
        (hLB.mono (by linarith)).lintegral_le (by linarith) hKm hKc hφm hφ
    _ ≤ ENNReal.ofReal (CK + 1) * ENNReal.ofReal (8 / Real.sqrt α) :=
        by gcongr; exact lintegral_layer_weight_le hα
    _ = ENNReal.ofReal (8 * (CK + 1) / Real.sqrt α) := by
        rw [← ENNReal.ofReal_mul (by linarith)]
        congr 1
        ring

end KHoles
