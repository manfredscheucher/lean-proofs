/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.TheoremB
import KHoles.MultiLocal
import KHoles.MultiFat

/-!
# Non-convex regions (b) for several disks

Part (b) of the theorem on non-convex regions in the follow-up paper on holes in random point sets
(in preparation), subsection "Several disks": for a convex body `C` and open disks
`Uᵢ = eucBall (z i) (r i)` with pairwise disjoint closures (`(r i + r j)² < |z i - z j|²`) and
`area(C \ ⋃ᵢ Uᵢ) = 1`, `EH₃(n)/n² → c(C \ ⋃ᵢ Uᵢ) < ∞`.
Proof by dominated convergence as for one disk (unlike the paper, see `TheoremB.lean`):

* `volume_frontier_diff_iUnion_ball`: the frontier of `C \ ⋃ᵢ Uᵢ` is a null set;
* `exists_sep_delta`: `δ > 0` with `δ ≤ r i` and `(r i + r j + 4δ)² ≤ |z i - z j|²`
  (`δ ≤ δ* = min(d*/4, min r)`);
* frame of a pair: `framePre_eucBall_eq`, `sqDist_rframeEquiv_symm`, ...;
* `ae_fN_le_multi`: for a.e. pair and `n ≥ 4`,
  `f_n ≤ G = Σᵢ Bᵢ (1 + ℓ^{-3/2} + (δᵢ(p₁)δᵢ(p₂))^{-3/4}) + 2 Bfat`, from `thin_or_fat`:
  thin pairs by `canon_bound_le` for the disk `i` (with `U₀ = ⋃ⱼ Uⱼ`, `H = δ`), fat pairs by
  `fat_bound_le`;
* `lintegral_domMulti_lt_top`: `∫ G < ∞` (`lintegral_dom_lt_top` for each disk);
* `tendsto_EH_three_diff_iUnion_ball`: the theorem.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KHoles

/-! ### The frontier -/

/-- The frontier of `C \ ⋃ᵢ eucBall (z i) (r i)` (`C` convex, finitely many disks) is null. -/
lemma volume_frontier_diff_iUnion_ball {ι : Type*} [Finite ι] {C : Set (ℝ × ℝ)}
    (hC : Convex ℝ C) (z : ι → ℝ × ℝ) (r : ι → ℝ) :
    volume (frontier (C \ ⋃ i, eucBall (z i) (r i))) = 0 := by
  have hsph : ∀ i, volume {x : ℝ × ℝ | sqDist 1 x (z i) = r i ^ 2} = 0 := fun i => by
    refine measure_mono_null (fun x hx => ?_) (volume_quad_eq_zero (A := 1) (B := -2 * (z i).1)
      (C := -2 * (z i).2) (D := (z i).1 ^ 2 + (z i).2 ^ 2 - r i ^ 2) (Or.inl one_ne_zero))
    simp only [mem_ofPred_eq, sqDist] at hx ⊢
    linear_combination hx
  have hU : frontier (⋃ i, eucBall (z i) (r i)) ⊆ ⋃ i, {x | sqDist 1 x (z i) = r i ^ 2} := by
    intro x hx
    rw [(isOpen_iUnion fun i => isOpen_eucBall (z i) (r i)).frontier_eq,
      closure_iUnion_of_finite] at hx
    obtain ⟨hxc, hxU⟩ := hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxc
    have hle : sqDist 1 x (z i) ≤ r i ^ 2 :=
      closure_lt_subset_le (by unfold sqDist; fun_prop) continuous_const hi
    have hnlt : ¬ sqDist 1 x (z i) < r i ^ 2 := fun h => hxU (mem_iUnion.2 ⟨i, h⟩)
    exact mem_iUnion.2 ⟨i, le_antisymm hle (not_lt.1 hnlt)⟩
  rw [sdiff_eq]
  refine measure_mono_null ((frontier_inter_subset _ _).trans ?_)
    (measure_union_null (hC.addHaar_frontier volume) (measure_iUnion_null hsph))
  rintro x (⟨hx, -⟩ | ⟨-, hx⟩)
  · exact Or.inl hx
  · rw [frontier_compl] at hx
    exact Or.inr (hU hx)

/-! ### The separation parameter -/

/-- For finitely many disks with pairwise disjoint closures there is `δ > 0` with `δ ≤ r i` and
`(r i + r j + 4δ)² ≤ |z i - z j|²` for `i ≠ j`. -/
lemma exists_sep_delta {ι : Type*} [Finite ι] (z : ι → ℝ × ℝ) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hdisj : ∀ i j, i ≠ j → (r i + r j) ^ 2 < sqDist 1 (z i) (z j)) :
    ∃ δ, 0 < δ ∧ (∀ i, δ ≤ r i) ∧
      ∀ i j, i ≠ j → (r i + r j + 4 * δ) ^ 2 ≤ sqDist 1 (z i) (z j) := by
  have h1 : ∀ i, ∀ᶠ δ in 𝓝 (0 : ℝ), δ ≤ r i := fun i => eventually_le_nhds (hr i)
  have h2 : ∀ i j, ∀ᶠ δ in 𝓝 (0 : ℝ), i ≠ j →
      (r i + r j + 4 * δ) ^ 2 ≤ sqDist 1 (z i) (z j) := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · have hc : ContinuousAt (fun δ : ℝ => (r i + r j + 4 * δ) ^ 2) 0 := by fun_prop
      filter_upwards [hc.eventually_lt continuousAt_const (by simpa using hdisj i j hij)]
        with δ hδ _ using hδ.le
  have h := (eventually_all.2 h1).and (eventually_all.2 fun i => eventually_all.2 (h2 i))
  obtain ⟨δ, ⟨hδr, hsep⟩, hδ⟩ :=
    ((h.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioi 0))).exists
  exact ⟨δ, hδ, hδr, hsep⟩

/-! ### Disks in the frame of a pair -/

section Frame

variable {p₁ p₂ : ℝ × ℝ}

lemma framePre_eucBall_eq (h : p₁ ≠ p₂) (z : ℝ × ℝ) (r : ℝ) :
    framePre (eucBall z r) p₁ p₂ = eucBall ((rframeEquiv h).symm z) r := by
  set c := (rframeEquiv h).symm z
  have hc : rframe p₁ p₂ c = z := rframe_rframeEquiv_symm h z
  ext q
  rw [mem_framePre, mem_eucBall, mem_eucBall, ← hc, sqDist_rframe h]

lemma sqDist_rframeEquiv_symm (h : p₁ ≠ p₂) (a b : ℝ × ℝ) :
    sqDist 1 ((rframeEquiv h).symm a) ((rframeEquiv h).symm b) = sqDist 1 a b := by
  rw [← sqDist_rframe h, rframe_rframeEquiv_symm, rframe_rframeEquiv_symm]

lemma sqDist_zero_rframeEquiv_symm (h : p₁ ≠ p₂) (z : ℝ × ℝ) :
    sqDist 1 (0, 0) ((rframeEquiv h).symm z) = sqDist 1 p₁ z := by
  rw [← sqDist_rframe h, rframe_zero, rframe_rframeEquiv_symm]

lemma sqDist_ell_rframeEquiv_symm (h : p₁ ≠ p₂) (z : ℝ × ℝ) :
    sqDist 1 (eucDist p₁ p₂, 0) ((rframeEquiv h).symm z) = sqDist 1 p₂ z := by
  rw [← sqDist_rframe h, rframe_ell h, rframe_rframeEquiv_symm]

lemma framePre_diff_iUnion_ball (h : p₁ ≠ p₂) {ι : Type*} (C : Set (ℝ × ℝ))
    (z : ι → ℝ × ℝ) (r : ι → ℝ) :
    framePre (C \ ⋃ i, eucBall (z i) (r i)) p₁ p₂ =
      framePre C p₁ p₂ \ ⋃ i, eucBall ((rframeEquiv h).symm (z i)) (r i) := by
  rw [framePre_diff]
  congr 1
  ext q
  simp only [mem_framePre, mem_iUnion]
  exact exists_congr fun i => by rw [← mem_framePre, framePre_eucBall_eq h]

end Frame

/-! ### Domination -/

section Dom

variable {ι : Type*} [Fintype ι]

/-- The per-disk part `1 + ℓ^{-3/2} + (δᵢ(p₁) δᵢ(p₂))^{-3/4}` of the dominating function. -/
noncomputable def domTerm (z : ℝ × ℝ) (r : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + eucDist p.1 p.2 ^ (-(3 / 2 : ℝ)) +
    ((Real.sqrt (sqDist 1 p.1 z) - r) * (Real.sqrt (sqDist 1 p.2 z) - r)) ^ (-(3 / 4 : ℝ)))

/-- The dominating function for several disks. -/
noncomputable def domMulti (z : ι → ℝ × ℝ) (r : ι → ℝ) (Δ CK δ R : ℝ)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal (Bcanon (r i) Δ CK) * domTerm (z i) (r i) p +
    ENNReal.ofReal (2 * Bfat δ R ((Fintype.card ι : ℝ) + 1) Δ CK)

lemma measurable_domTerm (z : ℝ × ℝ) (r : ℝ) : Measurable (domTerm z r) := by
  unfold domTerm eucDist sqDist
  fun_prop

/-- **Domination**: for a.e. pair of `K = C \ ⋃ᵢ Uᵢ` and `n ≥ 4`, `f_n ≤ domMulti`. -/
theorem ae_fN_le_multi [Nonempty ι] {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    (hCm : MeasurableSet C) (z : ι → ℝ × ℝ) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    {Δ CK δ R : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : DiamLE C Δ)
    (hLB : LayerBound (C \ ⋃ i, eucBall (z i) (r i)) CK) (hCK : 0 ≤ CK) (hδ : 0 < δ)
    (hδr : ∀ i, δ ≤ r i)
    (hsep : ∀ i j, i ≠ j → (r i + r j + 4 * δ) ^ 2 ≤ sqDist 1 (z i) (z j))
    (hrR : ∀ i, r i ≤ R) :
    ∀ᵐ p ∂pairLaw (C \ ⋃ i, eucBall (z i) (r i)), ∀ n, 4 ≤ n →
      fN (C \ ⋃ i, eucBall (z i) (r i)) n p ≤ domMulti z r Δ CK δ R p := by
  set K := C \ ⋃ i, eucBall (z i) (r i) with hK
  have hKm : MeasurableSet K :=
    hCm.diff (MeasurableSet.iUnion fun i => measurableSet_eucBall _ _)
  filter_upwards [ae_pairLaw_ne K, ae_pairLaw_mem hKm,
    ae_all_iff.2 fun i => ae_pairLaw_not_sphere K (z i) (r i)] with p hne hmem hsph n hn
  set ℓ := eucDist p.1 p.2 with hℓdef
  have hℓ : 0 < ℓ := eucDist_pos hne
  set c : ι → ℝ × ℝ := fun i => (rframeEquiv hne).symm (z i) with hc
  have hK₀ : framePre K p.1 p.2 = framePre C p.1 p.2 \ ⋃ i, eucBall (c i) (r i) :=
    framePre_diff_iUnion_ball hne C z r
  -- the base points lie outside the closed disks
  have hout : ∀ x ∈ K, ∀ i, sqDist 1 x (z i) ≠ r i ^ 2 → r i ^ 2 < sqDist 1 x (z i) :=
    fun x hx i hx' => lt_of_le_of_ne (not_lt.1 fun h => hx.2 (mem_iUnion.2 ⟨i, h⟩)) hx'.symm
  have hd0 : ∀ i, r i ^ 2 < sqDist 1 (0, 0) (c i) := fun i => by
    rw [hc, sqDist_zero_rframeEquiv_symm]; exact hout _ hmem.1 i (hsph i).1
  have hdℓ : ∀ i, r i ^ 2 < sqDist 1 (ℓ, 0) (c i) := fun i => by
    rw [hc, sqDist_ell_rframeEquiv_symm]; exact hout _ hmem.2 i (hsph i).2
  have hsepF : ∀ i j, i ≠ j → (r i + r j + 4 * δ) ^ 2 ≤ sqDist 1 (c i) (c j) :=
    fun i j hij => by rw [hc, sqDist_rframeEquiv_symm]; exact hsep i j hij
  have hΔK : DiamLE K Δ := fun a ha b hb => hΔ a ha.1 b hb.1
  have hΔF : DiamLE (framePre C p.1 p.2 \ ⋃ i, eucBall (c i) (r i)) Δ :=
    hK₀ ▸ diamLE_framePre hne hΔK
  have hLBF : LayerBound (framePre C p.1 p.2 \ ⋃ i, eucBall (c i) (r i)) CK :=
    hK₀ ▸ hLB.framePre hne
  have h0C : ((0 : ℝ), (0 : ℝ)) ∈ framePre C p.1 p.2 := by
    rw [mem_framePre, rframe_zero]; exact hmem.1.1
  have hℓC : (ℓ, (0 : ℝ)) ∈ framePre C p.1 p.2 := by
    rw [mem_framePre, rframe_ell hne]; exact hmem.2.1
  have hℓΔ : ℓ ≤ Δ := by
    have := Real.sqrt_le_sqrt (hΔ _ hmem.1.1 _ hmem.2.1)
    rwa [Real.sqrt_sq hΔ0] at this
  rw [fN_def, hK₀]
  rcases thin_or_fat (c := c) hr hℓ hδ hδr hsepF hd0 hdℓ with ⟨i, hthr, hloc⟩ |
      ⟨u, hu, huℓ, hfree⟩
  · -- thin pair: the bound for the disk `i`
    have h := canon_bound_le (C₀ := framePre C p.1 p.2) (c := c i) (H := δ) hℓ
      (convex_framePre hC _ _) (measurableSet_framePre hCm _ _) h0C hℓC
      (isOpen_iUnion fun j => isOpen_eucBall _ _) (subset_iUnion (fun j => eucBall (c j) (r j)) i)
      (hr i) (hd0 i) (hdℓ i) hloc hthr hΔF hLBF hCK hn
    rw [hc, sqDist_zero_rframeEquiv_symm, sqDist_ell_rframeEquiv_symm] at h
    have hB : 0 ≤ Bcanon (r i) Δ CK :=
      mul_nonneg zero_le_two (add_nonneg (Bmiss_nonneg (hr i).le hCK) (Bcross_nonneg (hr i).le hCK))
    refine (h.trans_eq (ENNReal.ofReal_mul hB)).trans ?_
    refine le_trans ?_ le_self_add
    exact Finset.single_le_sum (f := fun j => ENNReal.ofReal (Bcanon (r j) Δ CK) *
      domTerm (z j) (r j) p) (fun _ _ => bot_le) (Finset.mem_univ i)
  · -- fat pair
    exact (fat_bound_le hℓ (convex_framePre hC _ _) (measurableSet_framePre hCm _ _) h0C hℓC hr
      hrR hδ hu huℓ hfree hℓΔ hLBF hCK hn).trans le_add_self

/-- **Integrability** of the dominating function. -/
theorem lintegral_domMulti_lt_top {C : Set (ℝ × ℝ)} (hCc : IsCompact C) (z : ι → ℝ × ℝ)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (Δ CK δ R : ℝ) :
    ∫⁻ p, domMulti z r Δ CK δ R p ∂pairLaw (C \ ⋃ i, eucBall (z i) (r i)) < ⊤ := by
  set K := C \ ⋃ i, eucBall (z i) (r i) with hK
  unfold domMulti
  rw [lintegral_add_right _ measurable_const, lintegral_finsetSum _ fun i _ =>
    (measurable_domTerm (z i) (r i)).const_mul _, lintegral_const]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.sum_lt_top.2 fun i _ => ?_, ?_⟩
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt ?_ (lintegral_dom_lt_top hCc
      (z := z i) (hr i)))
    exact lintegral_mono' (pairLaw_mono (sdiff_subset_sdiff_right (subset_iUnion
      (fun j => eucBall (z j) (r j)) i))) le_rfl
  · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [pairLaw, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
    have hK : volume K < ⊤ := (measure_mono sdiff_subset).trans_lt hCc.measure_lt_top
    exact ENNReal.mul_lt_top hK hK

end Dom

/-! ### The theorem -/

/-- **The theorem on non-convex regions, part (b), several disks**: for a convex body `C` and open
disks `Uᵢ = eucBall (z i) (r i)` with pairwise disjoint closures and `area(C \ ⋃ᵢ Uᵢ) = 1`,
`EH₃(n)/n² → c(C \ ⋃ᵢ Uᵢ)`, and `c(C \ ⋃ᵢ Uᵢ) < ∞`. -/
theorem tendsto_EH_three_diff_iUnion_ball {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    (hCc : IsCompact C) {J : ℕ} [NeZero J] (z : Fin J → ℝ × ℝ) (r : Fin J → ℝ)
    (hr : ∀ i, 0 < r i) (hdisj : ∀ i j, i ≠ j → (r i + r j) ^ 2 < sqDist 1 (z i) (z j))
    (hK1 : volume (C \ ⋃ i, eucBall (z i) (r i)) = 1) :
    Tendsto (fun n : ℕ => EH (C \ ⋃ i, eucBall (z i) (r i)) n 3 / (n : ℝ≥0∞) ^ 2) atTop
      (𝓝 (cK (C \ ⋃ i, eucBall (z i) (r i)))) ∧ cK (C \ ⋃ i, eucBall (z i) (r i)) < ⊤ := by
  set K := C \ ⋃ i, eucBall (z i) (r i) with hK
  have hCm : MeasurableSet C := hCc.isClosed.measurableSet
  have hKm : MeasurableSet K :=
    hCm.diff (MeasurableSet.iUnion fun i => measurableSet_eucBall _ _)
  have hfr : volume (frontier K) = 0 := volume_frontier_diff_iUnion_ball hC z r
  obtain ⟨Δ, hΔ0, hΔ⟩ := exists_diamLE_of_isCompact hCc
  obtain ⟨CK, hCK, hLB⟩ := exists_layerBound_diff_iUnion hC hCc z r hr
  obtain ⟨δ, hδ, hδr, hsep⟩ := exists_sep_delta z r hr hdisj
  set G := domMulti z r Δ CK δ (∑ i, r i) with hG
  have hGfin : ∫⁻ p, G p ∂pairLaw K < ⊤ := lintegral_domMulti_lt_top hCc z r hr _ _ _ _
  have hdom := ae_fN_le_multi hC hCm z r hr hΔ0 hΔ hLB hCK hδ hδr hsep
    (R := ∑ i, r i) fun i => Finset.single_le_sum (fun j _ => (hr j).le) (Finset.mem_univ i)
  -- dominated convergence for `∫ f_n`
  have hint : Tendsto (fun n => ∫⁻ p, fN K n p ∂pairLaw K) atTop
      (𝓝 (∫⁻ p, 2 * Ffun (segSet K p.1 p.2) ∂pairLaw K)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence G
      (Eventually.of_forall fun n => measurable_fN hKm n) ?_ hGfin.ne (ae_tendsto_fN hKm hfr)
    filter_upwards [eventually_ge_atTop 4] with n hn
    filter_upwards [hdom] with p hp
    exact hp n hn
  -- `c(K) < ∞`: `2 F ≤ G` a.e.
  have hcK : cK K < ⊤ := by
    have h2F : ∀ᵐ p ∂pairLaw K, 2 * Ffun (segSet K p.1 p.2) ≤ G p := by
      filter_upwards [ae_tendsto_fN hKm hfr, hdom] with p hp hpG
      exact le_of_tendsto hp (eventually_atTop.2 ⟨4, fun n hn => hpG n hn⟩)
    calc cK K = ∫⁻ p, Ffun (segSet K p.1 p.2) ∂pairLaw K := rfl
      _ ≤ ∫⁻ p, 2 * Ffun (segSet K p.1 p.2) ∂pairLaw K :=
          lintegral_mono fun p => by rw [two_mul]; exact le_self_add
      _ ≤ ∫⁻ p, G p ∂pairLaw K := lintegral_mono_ae h2F
      _ < ⊤ := hGfin
  refine ⟨?_, hcK⟩
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top] at hint
  have hlim := ENNReal.Tendsto.mul tendsto_choose_two_div_sq
    (Or.inl (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)) hint
    (Or.inr (ENNReal.inv_ne_top.2 two_ne_zero))
  rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [EH_three_eq_in hKm hK1 hn, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

end KHoles
