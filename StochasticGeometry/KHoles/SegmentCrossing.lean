/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ExactRep
import KHoles.MathlibCandidates.SegmentBall

/-!
# Finitely many expected crossings of the random segment with a Lipschitz curve

For `p = (p₁, p₂) ∼ pairLaw K` with `K` bounded and a curve `γ` that is `L`-Lipschitz on `[0, 1]`,
the number of parameters `s ∈ [0, 1]` with `p₁ + s (p₂ - p₁) ∈ γ([0, 1])` has finite expectation.
This replaces the Crofton / Blaschke–Petkantschin argument in the proof of `c(K) < ∞` in the
follow-up paper on holes in random point sets (in preparation). Everything is in the sup metric of
`ℝ × ℝ`; `K` need not be measurable.

* `lintegral_volume_segPar_le` (density lemma): for measurable `A`, the expected parameter length
  `vol {s ∈ [0, 1] | p₁ + s (p₂ - p₁) ∈ A}` is at most `4 vol(A) vol(K)`. Proof: Tonelli in
  `(p, s)`; for `s ≤ 1/2` integrate over `p₁` first (`a ↦ (1 - s) a + s b` scales volume by
  `(1 - s)⁻² ≤ 4`), for `s ≥ 1/2` over `p₂` (factor `s⁻² ≤ 4`).
* `one_le_thicken`: if the segment meets `closedBall c ρ`, then
  `1 ≤ (ℓ/ρ + 1) · vol {s ∈ [0, 1] | p₁ + s (p₂ - p₁) ∈ closedBall c (2ρ)}`, `ℓ = dist p₁ p₂`
  (an interval of parameters of length `ρ / (ℓ + ρ)` stays in the larger ball).
* `segMaj γ L' M`: the measurable majorant
  `h_M(p) = ∑_{j ≤ M} (ℓ/ρ + 1) · vol {s | p₁ + s (p₂ - p₁) ∈ closedBall (γ (j/M)) (2ρ)}`,
  `ρ = L'/M`; `card_le_eventually_segMaj`: for `p₁ ≠ p₂` every finite set of crossing parameters
  has eventually at most `h_M(p)` elements (distinct crossings have distinct curve parameters,
  which for large `M` fall into distinct grid cells `[j/M, (j+1)/M)`).
* `lintegral_segMaj_le`: `∫ h_M ≤ 128 (diam K · L' + L'²) vol(K)` for `M ≥ 1`.
* `exists_measurable_encard_segment_lipschitz_le_bound`: the crossing number is a.e. bounded by
  the measurable `g = liminf_M h_M` (`L' = L + 1`), and `∫ g ≤ 128 (diam K · L' + L'²) vol(K)`
  (Fatou). `exists_measurable_encard_segment_lipschitz_le`: the same with `∫ g < ⊤`.
* `lintegral_encard_segment_lipschitz_lt_top`: the expected number of crossings is finite.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

namespace KHoles

/-- Pulling back along `a ↦ r • a + v` multiplies volume by `r⁻²`, which is at most `4` for
`|r| ≥ 1/2`. -/
lemma volume_affine_preimage_le {A : Set (ℝ × ℝ)} {r : ℝ} (hr : 1 / 2 ≤ |r|) (v : ℝ × ℝ) :
    volume {a : ℝ × ℝ | r • a + v ∈ A} ≤ 4 * volume A := by
  have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
  have heq : {a : ℝ × ℝ | r • a + v ∈ A} = (r • ·) ⁻¹' ((· + v) ⁻¹' A) := rfl
  rw [heq, Measure.addHaar_preimage_smul volume hr0, measure_preimage_add_right]
  gcongr
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
  apply ENNReal.ofReal_le_ofReal
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hfin, abs_inv, abs_pow, inv_le_comm₀ (by positivity) (by norm_num)]
  nlinarith [abs_nonneg r]

/-- The set of `(p, s)` such that the segment point `p₁ + s (p₂ - p₁)`, `s ∈ [0, 1]`, is in `A`. -/
lemma measurableSet_segPar {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    MeasurableSet {q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ |
      q.2 ∈ Icc (0 : ℝ) 1 ∧ q.1.1 + q.2 • (q.1.2 - q.1.1) ∈ A} :=
  (measurableSet_Icc.preimage measurable_snd).inter (hA.preimage (by fun_prop))

lemma measurable_volume_segPar {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      volume {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p.1 + s • (p.2 - p.1) ∈ A} :=
  measurable_measure_prodMk_left (measurableSet_segPar hA)

/-- Density lemma: the expected parameter length of the random segment inside `A` is at most
`4 vol(A) vol(K)`. -/
theorem lintegral_volume_segPar_le (K : Set (ℝ × ℝ)) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    ∫⁻ p, volume {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p.1 + s • (p.2 - p.1) ∈ A} ∂pairLaw K ≤
      4 * volume A * volume K := by
  set S := {q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ |
      q.2 ∈ Icc (0 : ℝ) 1 ∧ q.1.1 + q.2 • (q.1.2 - q.1.1) ∈ A}
  have hS : MeasurableSet S := measurableSet_segPar hA
  set μ := (volume : Measure (ℝ × ℝ)).restrict K
  have key : ∀ s ∈ Icc (0 : ℝ) 1,
      μ.prod μ {p | p.1 + s • (p.2 - p.1) ∈ A} ≤ 4 * volume A * volume K := by
    intro s hs
    have hm : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 + s • (p.2 - p.1) ∈ A} :=
      hA.preimage (by fun_prop)
    rcases le_total s (1 / 2) with h | h
    · rw [Measure.prod_apply_symm hm]
      calc ∫⁻ b, μ ((fun a => (a, b)) ⁻¹' {p | p.1 + s • (p.2 - p.1) ∈ A}) ∂μ
          ≤ ∫⁻ _, 4 * volume A ∂μ := by
            refine lintegral_mono fun b => (Measure.restrict_apply_le _ _).trans ?_
            have := volume_affine_preimage_le (A := A) (r := 1 - s)
              (by rw [abs_of_nonneg (by linarith)]; linarith) (s • b)
            refine le_trans (le_of_eq (congrArg volume (Set.ext fun a => ?_))) this
            simp only [mem_preimage, mem_ofPred_eq]
            rw [show a + s • (b - a) = (1 - s) • a + s • b by module]
        _ = 4 * volume A * volume K := by
            rw [lintegral_const, Measure.restrict_apply_univ]
    · rw [Measure.prod_apply hm]
      calc ∫⁻ a, μ (Prod.mk a ⁻¹' {p | p.1 + s • (p.2 - p.1) ∈ A}) ∂μ
          ≤ ∫⁻ _, 4 * volume A ∂μ := by
            refine lintegral_mono fun a => (Measure.restrict_apply_le _ _).trans ?_
            have := volume_affine_preimage_le (A := A) (r := s)
              (by rw [abs_of_nonneg (by linarith)]; linarith) ((1 - s) • a)
            refine le_trans (le_of_eq (congrArg volume (Set.ext fun b => ?_))) this
            simp only [mem_preimage, mem_ofPred_eq]
            rw [show a + s • (b - a) = s • b + (1 - s) • a by module]
        _ = 4 * volume A * volume K := by
            rw [lintegral_const, Measure.restrict_apply_univ]
  rw [pairLaw_def]
  calc ∫⁻ p, volume (Prod.mk p ⁻¹' S) ∂μ.prod μ
      = (μ.prod μ).prod volume S := (Measure.prod_apply hS).symm
    _ = ∫⁻ s, μ.prod μ ((fun p => (p, s)) ⁻¹' S) ∂volume := Measure.prod_apply_symm hS
    _ ≤ ∫⁻ s, (Icc (0 : ℝ) 1).indicator (fun _ => 4 * volume A * volume K) s := by
        refine lintegral_mono fun s => ?_
        by_cases hs : s ∈ Icc (0 : ℝ) 1
        · rw [indicator_of_mem hs]
          refine le_trans (measure_mono fun p hp => hp.2) (key s hs)
        · rw [indicator_of_notMem hs]
          exact (measure_mono_null (fun p hp => absurd hp.1 hs) measure_empty).le
    _ = 4 * volume A * volume K := by
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
        simp

/-- Thickening: a segment meeting `closedBall c ρ` spends parameter length `≥ ρ / (ℓ + ρ)` in
`closedBall c (2ρ)`. -/
theorem one_le_thicken {p : (ℝ × ℝ) × (ℝ × ℝ)} {c : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∃ s ∈ Icc (0 : ℝ) 1, p.1 + s • (p.2 - p.1) ∈ closedBall c ρ) :
    1 ≤ ENNReal.ofReal (dist p.1 p.2 / ρ + 1) *
      volume {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p.1 + s • (p.2 - p.1) ∈ closedBall c (2 * ρ)} := by
  obtain ⟨s₀, hs₀, hb⟩ := h
  set ℓ := dist p.1 p.2 with hℓdef
  have hℓ : 0 ≤ ℓ := dist_nonneg
  set δ := ρ / (ℓ + ρ) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hδℓ : δ * ℓ ≤ ρ := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  set u := min s₀ (1 - δ)
  have hu0 : 0 ≤ u := le_min hs₀.1 (by linarith)
  have hu1 : u + δ ≤ 1 := by have := min_le_right s₀ (1 - δ); linarith
  have hus : u ≤ s₀ := min_le_left _ _
  have hsu : s₀ ≤ u + δ := by
    rcases le_total s₀ (1 - δ) with h | h
    · have : u = s₀ := min_eq_left h
      linarith
    · have : u = 1 - δ := min_eq_right h
      linarith [hs₀.2]
  have hsub : Icc u (u + δ) ⊆
      {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p.1 + s • (p.2 - p.1) ∈ closedBall c (2 * ρ)} := by
    intro s hs
    refine ⟨⟨hu0.trans hs.1, hs.2.trans hu1⟩, ?_⟩
    rw [mem_closedBall] at hb ⊢
    have hd : dist (p.1 + s • (p.2 - p.1)) (p.1 + s₀ • (p.2 - p.1)) = |s - s₀| * ℓ := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
        hℓdef, dist_eq_norm, norm_sub_rev]
    have habs : |s - s₀| ≤ δ := abs_sub_le_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
    calc dist (p.1 + s • (p.2 - p.1)) c
        ≤ dist (p.1 + s • (p.2 - p.1)) (p.1 + s₀ • (p.2 - p.1)) +
          dist (p.1 + s₀ • (p.2 - p.1)) c := dist_triangle _ _ _
      _ ≤ δ * ℓ + ρ := by rw [hd]; gcongr
      _ ≤ 2 * ρ := by linarith
  calc (1 : ℝ≥0∞) = ENNReal.ofReal ((ℓ / ρ + 1) * δ) := by
        rw [hδdef]; field_simp; simp
    _ = ENNReal.ofReal (ℓ / ρ + 1) * volume (Icc u (u + δ)) := by
        rw [Real.volume_Icc, ENNReal.ofReal_mul (by positivity)]; ring_nf
    _ ≤ _ := by gcongr

/-- The measurable majorant `h_M` of the crossing number. -/
noncomputable def segMaj (γ : ℝ → ℝ × ℝ) (L' : ℝ) (M : ℕ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal (dist p.1 p.2 / (L' / M) + 1) *
    volume {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧
      p.1 + s • (p.2 - p.1) ∈ closedBall (γ (j / M)) (2 * (L' / M))}

lemma measurable_segMaj (γ : ℝ → ℝ × ℝ) (L' : ℝ) (M : ℕ) : Measurable (segMaj γ L' M) :=
  Finset.measurable_sum _ fun _ _ =>
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (measurable_volume_segPar measurableSet_closedBall)

/-- Counting: for `p₁ ≠ p₂`, a finite set of crossing parameters has eventually at most
`segMaj γ (L + 1) M p` elements. -/
theorem card_le_eventually_segMaj {γ : ℝ → ℝ × ℝ} {L : ℝ≥0} (hγ : LipschitzOnWith L γ (Icc 0 1))
    {p : (ℝ × ℝ) × (ℝ × ℝ)} (hp : p.1 ≠ p.2) (F : Finset ℝ)
    (hF : ↑F ⊆ {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p.1 + s • (p.2 - p.1) ∈ γ '' Icc 0 1}) :
    ∀ᶠ M : ℕ in atTop, (F.card : ℝ≥0∞) ≤ segMaj γ ((L : ℝ) + 1) M p := by
  classical
  set b : ℝ → ℝ × ℝ := fun s => p.1 + s • (p.2 - p.1) with hbdef
  have hex : ∀ s, ∃ t : ℝ, s ∈ F → t ∈ Icc (0 : ℝ) 1 ∧ γ t = b s := by
    intro s
    by_cases hs : s ∈ F
    · obtain ⟨t, ht, hγt⟩ := (hF hs).2
      exact ⟨t, fun _ => ⟨ht, hγt⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose t ht using hex
  have hb : Function.Injective b := by
    intro s s' h
    have h' : s • (p.2 - p.1) = s' • (p.2 - p.1) := add_left_cancel h
    exact smul_left_injective ℝ (sub_ne_zero.2 hp.symm) h'
  have tinj : ∀ s ∈ F, ∀ s' ∈ F, s ≠ s' → t s ≠ t s' := by
    intro s hs s' hs' hne heq
    exact hne (hb (by rw [← (ht s hs).2, ← (ht s' hs').2, heq]))
  have hev : ∀ᶠ M : ℕ in atTop, ∀ s ∈ F, ∀ s' ∈ F, s ≠ s' → ⌊t s * M⌋₊ ≠ ⌊t s' * M⌋₊ := by
    rw [eventually_all_finset]
    intro s hs
    rw [eventually_all_finset]
    intro s' hs'
    by_cases hss : s = s'
    · exact Eventually.of_forall fun _ h => absurd hss h
    · exact (Nat.eventually_floor_mul_ne (ht s hs).1.1 (ht s' hs').1.1 (tinj s hs s' hs' hss)).mono
        fun _ h _ => h
  filter_upwards [hev, eventually_ge_atTop 1] with M hM hM1
  set ρ : ℝ := ((L : ℝ) + 1) / M with hρdef
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hρ : 0 < ρ := by positivity
  set J := (Finset.range (M + 1)).filter
    (fun j : ℕ => ∃ s ∈ Icc (0 : ℝ) 1, b s ∈ closedBall (γ (j / M)) ρ)
  have hFJ : F.card ≤ J.card := by
    refine Finset.card_le_card_of_injOn (fun s => ⌊t s * M⌋₊) (fun s hs => ?_)
      (fun s hs s' hs' h => ?_)
    · have hts := (ht s hs).1
      have hj1 : (⌊t s * M⌋₊ : ℝ) ≤ t s * M := Nat.floor_le (mul_nonneg hts.1 hMpos.le)
      have hj2 : t s * M < ⌊t s * M⌋₊ + 1 := Nat.lt_floor_add_one _
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le
        (Nat.floor_le_of_le (by nlinarith [hts.2]))), s, (hF hs).1, ?_⟩
      have hjM : (⌊t s * M⌋₊ : ℝ) / M ≤ t s := by rw [div_le_iff₀ hMpos]; exact hj1
      have hjM' : t s - (⌊t s * M⌋₊ : ℝ) / M ≤ 1 / M := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hMpos]; linarith
      have hmem : (⌊t s * M⌋₊ : ℝ) / M ∈ Icc (0 : ℝ) 1 := ⟨by positivity, hjM.trans hts.2⟩
      rw [← (ht s hs).2, mem_closedBall]
      calc dist (γ (t s)) (γ ((⌊t s * M⌋₊ : ℝ) / M))
          ≤ L * dist (t s) ((⌊t s * M⌋₊ : ℝ) / M) := hγ.dist_le_mul _ hts _ hmem
        _ ≤ L * (1 / M) := by
            gcongr
            rw [Real.dist_eq, abs_of_nonneg (by linarith)]
            exact hjM'
        _ ≤ ρ := by
            rw [hρdef, mul_one_div]
            gcongr
            linarith
    · by_contra hne
      exact hM s hs s' hs' hne h
  calc (F.card : ℝ≥0∞) ≤ J.card := by exact_mod_cast hFJ
    _ = ∑ j ∈ J, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ j ∈ J, ENNReal.ofReal (dist p.1 p.2 / ρ + 1) *
          volume {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧
            p.1 + s • (p.2 - p.1) ∈ closedBall (γ (j / M)) (2 * ρ)} :=
        Finset.sum_le_sum fun j hj => one_le_thicken hρ (Finset.mem_filter.1 hj).2
    _ ≤ segMaj γ ((L : ℝ) + 1) M p :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- A.e. pair has `dist p₁ p₂ ≤ diam K` (also for non-measurable `K`, via `closure K`). -/
lemma ae_pairLaw_dist_le_diam {K : Set (ℝ × ℝ)} (hK : Bornology.IsBounded K) :
    ∀ᵐ p ∂pairLaw K, dist p.1 p.2 ≤ diam K := by
  have hcl : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict K, x ∈ closure K := by
    rw [ae_iff]
    have hm : MeasurableSet (closure K)ᶜ := isClosed_closure.measurableSet.compl
    have h0 : (volume.restrict K) (closure K)ᶜ = 0 := by
      have he : (closure K)ᶜ ∩ K = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => hx.1 (subset_closure hx.2)
      rw [Measure.restrict_apply hm, he, measure_empty]
    exact h0
  rw [pairLaw_def]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcl,
    Measure.quasiMeasurePreserving_snd.ae hcl] with p h1 h2
  rw [← Metric.diam_closure]
  exact dist_le_diam_of_mem hK.closure h1 h2

/-- `∫ h_M ≤ 128 (diam K · L' + L'²) vol(K)` for `M ≥ 1`. -/
theorem lintegral_segMaj_le {K : Set (ℝ × ℝ)} (hK : Bornology.IsBounded K) (γ : ℝ → ℝ × ℝ)
    {L' : ℝ} (hL' : 0 < L') {M : ℕ} (hM : 1 ≤ M) :
    ∫⁻ p, segMaj γ L' M p ∂pairLaw K ≤
      ENNReal.ofReal (128 * (diam K * L' + L' ^ 2)) * volume K := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hD : 0 ≤ diam K := diam_nonneg
  set ρ : ℝ := L' / M with hρdef
  have hρ : 0 < ρ := by positivity
  have hm : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
  have hc : 0 ≤ diam K / ρ + 1 := by positivity
  have ha : 0 ≤ 2 * (2 * ρ) := by positivity
  calc ∫⁻ p, segMaj γ L' M p ∂pairLaw K
      ≤ ∫⁻ p, ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal (diam K / ρ + 1) *
          volume {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧
            p.1 + s • (p.2 - p.1) ∈ closedBall (γ (j / M)) (2 * ρ)} ∂pairLaw K := by
        refine lintegral_mono_ae ((ae_pairLaw_dist_le_diam hK).mono fun p hp => ?_)
        refine Finset.sum_le_sum fun j _ => ?_
        gcongr
    _ = ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal (diam K / ρ + 1) *
          ∫⁻ p, volume {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧
            p.1 + s • (p.2 - p.1) ∈ closedBall (γ (j / M)) (2 * ρ)} ∂pairLaw K := by
        rw [lintegral_finsetSum _ fun j _ =>
          (measurable_volume_segPar measurableSet_closedBall).const_mul _]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_const_mul _ (measurable_volume_segPar measurableSet_closedBall)]
    _ ≤ ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal (diam K / ρ + 1) *
          (4 * (ENNReal.ofReal (2 * (2 * ρ)) * ENNReal.ofReal (2 * (2 * ρ))) * volume K) := by
        refine Finset.sum_le_sum fun j _ => ?_
        gcongr
        refine (lintegral_volume_segPar_le K measurableSet_closedBall).trans_eq ?_
        rw [Real.volume_closedBall_prod]
    _ = ENNReal.ofReal (((M : ℝ) + 1) * (diam K / ρ + 1) * 4 * (2 * (2 * ρ)) * (2 * (2 * ρ))) *
          volume K := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hm hc) (by norm_num)) ha),
          ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hm hc) (by norm_num)),
          ENNReal.ofReal_mul (mul_nonneg hm hc), ENNReal.ofReal_mul hm,
          ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        push_cast
        ring
    _ ≤ _ := by
        gcongr ENNReal.ofReal ?_ * _
        have e : ((M : ℝ) + 1) * (diam K / ρ + 1) * 4 * (2 * (2 * ρ)) * (2 * (2 * ρ)) =
            64 * ((M : ℝ) + 1) * (diam K * L' * M + L' ^ 2) / (M : ℝ) ^ 2 := by
          rw [hρdef]
          field_simp
          ring
        rw [e, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg hD hL'.le) (mul_nonneg hMpos.le (sub_nonneg.2 hM1)),
          mul_nonneg (sq_nonneg L') (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * M + 1)
            (sub_nonneg.2 hM1))]

/-- The crossing number is a.e. bounded by the measurable `liminf_M h_M`, with explicit integral
bound. -/
theorem exists_measurable_encard_segment_lipschitz_le_bound {K : Set (ℝ × ℝ)}
    (hK : Bornology.IsBounded K) {γ : ℝ → ℝ × ℝ} {L : ℝ≥0} (hγ : LipschitzOnWith L γ (Icc 0 1)) :
    ∃ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞, Measurable g ∧
      (∀ᵐ p ∂pairLaw K,
        (({s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p.1 + s • (p.2 - p.1) ∈ γ '' Icc 0 1}.encard : ℕ∞) :
          ℝ≥0∞) ≤ g p) ∧
      ∫⁻ p, g p ∂pairLaw K ≤
        ENNReal.ofReal (128 * (diam K * ((L : ℝ) + 1) + ((L : ℝ) + 1) ^ 2)) * volume K := by
  refine ⟨fun p => liminf (fun M => segMaj γ ((L : ℝ) + 1) M p) atTop,
    Measurable.liminf fun M => measurable_segMaj _ _ M, ?_, ?_⟩
  · filter_upwards [ae_pairLaw_ne K] with p hp
    exact Set.toENNReal_encard_le_of_forall_finset fun F hF =>
      le_liminf_of_le (h := card_le_eventually_segMaj hγ hp F hF)
  · refine (lintegral_liminf_le' fun M => (measurable_segMaj _ _ M).aemeasurable).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop 1] with M hM
    exact lintegral_segMaj_le hK γ (by positivity) hM

/-- Measurable majorant of the crossing number with finite integral (for summing over curves). -/
theorem exists_measurable_encard_segment_lipschitz_le {K : Set (ℝ × ℝ)}
    (hK : Bornology.IsBounded K) {γ : ℝ → ℝ × ℝ} {L : ℝ≥0} (hγ : LipschitzOnWith L γ (Icc 0 1)) :
    ∃ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞, Measurable g ∧
      (∀ᵐ p ∂pairLaw K,
        (({s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p.1 + s • (p.2 - p.1) ∈ γ '' Icc 0 1}.encard : ℕ∞) :
          ℝ≥0∞) ≤ g p) ∧
      ∫⁻ p, g p ∂pairLaw K < ⊤ := by
  obtain ⟨g, hg, hle, hint⟩ := exists_measurable_encard_segment_lipschitz_le_bound hK hγ
  exact ⟨g, hg, hle,
    hint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)⟩

/-- Explicit bound on the expected number of crossings. -/
theorem lintegral_encard_segment_lipschitz_le {K : Set (ℝ × ℝ)} (hK : Bornology.IsBounded K)
    {γ : ℝ → ℝ × ℝ} {L : ℝ≥0} (hγ : LipschitzOnWith L γ (Icc 0 1)) :
    ∫⁻ p, (({s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p.1 + s • (p.2 - p.1) ∈ γ '' Icc 0 1}.encard : ℕ∞) :
      ℝ≥0∞) ∂pairLaw K ≤
        ENNReal.ofReal (128 * (diam K * ((L : ℝ) + 1) + ((L : ℝ) + 1) ^ 2)) * volume K := by
  obtain ⟨g, -, hle, hint⟩ := exists_measurable_encard_segment_lipschitz_le_bound hK hγ
  exact (lintegral_mono_ae hle).trans hint

/-- The expected number of crossings of the random segment with a Lipschitz curve is finite. -/
theorem lintegral_encard_segment_lipschitz_lt_top {K : Set (ℝ × ℝ)} (hK : Bornology.IsBounded K)
    {γ : ℝ → ℝ × ℝ} {L : ℝ≥0} (hγ : LipschitzOnWith L γ (Icc 0 1)) :
    ∫⁻ p, (({s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p.1 + s • (p.2 - p.1) ∈ γ '' Icc 0 1}.encard : ℕ∞) :
      ℝ≥0∞) ∂pairLaw K < ⊤ := by
  obtain ⟨g, -, hle, hint⟩ := exists_measurable_encard_segment_lipschitz_le_bound hK hγ
  exact (lintegral_mono_ae hle).trans_lt
    (hint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top))

end KHoles
