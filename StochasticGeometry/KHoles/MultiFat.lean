/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.CanonBound

/-!
# Several disks: the per-pair bound for fat pairs

Proof of part (b) of the theorem on non-convex regions for several disks in the follow-up paper on
holes in random point sets (in preparation) (subsection "Several disks", paragraph "Fat pairs"), in
the frame of a pair: base `(0,0)`, `(ℓ,0)`, `K₀ = C₀ \ ⋃ᵢ eucBall (c i) (r i)`, and a *free piece*
`[u, u + δ] ⊆ [0, ℓ]` of the base segment that misses all disks. With `J = #ι + 1` and `r i ≤ R`:

* `fat_shadow`: for one disk, the abscissae `s ∈ [u, u+δ]` of disk points at heights `[0, h]`
  lie in an interval of length `2√(2rh)` (the shadow lemma, part (a));
* `card_mul_sqrt_le`: below `h_f = hfat δ R J = δ²/(32 J² R)` the shadows of all disks on the
  free piece have total length `≤ δ/2`;
* `fat_aP_ge`: for `h ≤ h_f`, `a(x,h) ≥ h δ²/(32 ℓ)` (`aP_ge_of_free` on the free piece without
  the shadows and without the ends `[0, δ/8)`, `(ℓ - δ/8, ℓ]`, where `τ_x ≥ δ/(8ℓ)`);
* `fat_half_le`: the upper half `(n-2) ∫_{lens ∩ K₀ ∩ {q₂ > 0}} (1 - a)^(n-3) ≤ Bfat δ R J Δ CK`
  (`ℓ ≤ Δ`), from `region_strip_le` below `h_f` and `region_high_le` above;
* `gP_le_two_mul_of_halves`: both halves by the reflection `(x,y) ↦ (x,-y)`;
* `fat_bound_le`: `(n-2) gP K₀ ℓ (n-3) ≤ 2 Bfat δ R J Δ CK`.

The constants differ from the paper (`c₁ = δ²/(32Δ)` instead of `δ²/(16Δ)`, `h_f` with `J + 1`
in place of `J`); only their independence of the pair and of `n` matters.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-- The constant `c₁` of the fat-pair bound `a ≥ c₁ h`. -/
noncomputable def cfat (δ Δ : ℝ) : ℝ := δ ^ 2 / (32 * Δ)

/-- The height `h_f` below which the shadows on the free piece are short. -/
noncomputable def hfat (δ R J : ℝ) : ℝ := δ ^ 2 / (32 * J ^ 2 * R)

/-- The constant of the fat-pair bound (upper half). -/
noncomputable def Bfat (δ R J Δ CK : ℝ) : ℝ :=
  Δ * (2 / cfat δ Δ) + Δ * (8 / hfat δ R J) +
    8 * (CK + 1) / Real.sqrt (cfat δ Δ * hfat δ R J)

/-- Shadow of one disk on a free piece `[u, u + δ]` of the axis: the abscissae of the disk
points at heights `t ∈ [0, h]` over the piece lie in an interval of length `2√(2rh)`. -/
lemma fat_shadow {c : ℝ × ℝ} {r u δ h : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hfree : ∀ s ∈ Icc u (u + δ), ((s, 0) : ℝ × ℝ) ∉ eucBall c r) :
    ∃ a, ∀ s ∈ Icc u (u + δ), ∀ t ∈ Icc 0 h, ((s, t) : ℝ × ℝ) ∈ eucBall c r →
      s ∈ Icc a (a + 2 * Real.sqrt (2 * r * h)) := by
  set w := Real.sqrt (2 * r * h)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hfree' : ∀ s ∈ Icc u (u + δ), r ^ 2 ≤ (s - c.1) ^ 2 + c.2 ^ 2 := fun s hs => by
    have := hfree s hs
    simp only [eucBall, sqDist, one_mul, mem_ofPred_eq, not_lt, zero_sub, even_two,
      Even.neg_pow] at this
    exact this
  rcases le_or_gt (r ^ 2) (c.2 ^ 2) with hy | hy
  · -- the disk does not cross the axis
    have hy' : r ≤ |c.2| := by
      rw [← abs_of_pos hr]
      exact sq_le_sq.mp hy
    refine ⟨c.1 - w, fun s _ t ht hst => ?_⟩
    simp only [eucBall, sqDist, one_mul, mem_ofPred_eq] at hst
    have := abs_lt.mp (shadow_miss hr hy' ht.1 ht.2 hst)
    exact ⟨by linarith, by linarith⟩
  · set ρ := Real.sqrt (r ^ 2 - c.2 ^ 2)
    have hρ : 0 < ρ := Real.sqrt_pos.2 (by linarith)
    have hρ2 : ρ ^ 2 = r ^ 2 - c.2 ^ 2 := Real.sq_sqrt (by linarith)
    have hshadow : ∀ s t, t ∈ Icc 0 h → ((s, t) : ℝ × ℝ) ∈ eucBall c r → |s - c.1| < ρ + w := by
      intro s t ht hst
      simp only [eucBall, sqDist, one_mul, mem_ofPred_eq] at hst
      exact (shadow_cross hr hρ hρ2 ht.1 ht.2 hst).trans_le (by gcongr; exact epsH_le_sqrt _ _ _)
    have hu : u ∈ Icc u (u + δ) := ⟨le_rfl, by linarith⟩
    have huδ : u + δ ∈ Icc u (u + δ) := ⟨by linarith, le_rfl⟩
    rcases le_or_gt c.1 u with hcu | hcu
    · -- the piece lies to the right of the chord
      have hρu : c.1 + ρ ≤ u := by nlinarith [hfree' u hu]
      refine ⟨c.1 + ρ, fun s hs t ht hst => ?_⟩
      have := abs_lt.mp (hshadow s t ht hst)
      exact ⟨by linarith [hs.1], by linarith⟩
    rcases le_or_gt (u + δ) c.1 with hcu' | hcu'
    · -- the piece lies to the left of the chord
      have hρu : u + δ ≤ c.1 - ρ := by nlinarith [hfree' (u + δ) huδ]
      refine ⟨c.1 - ρ - w, fun s hs t ht hst => ?_⟩
      have := abs_lt.mp (hshadow s t ht hst)
      exact ⟨by linarith, by linarith [hs.2]⟩
    · -- the centre projects into the piece: impossible
      have := hfree' c.1 ⟨hcu.le, hcu'.le⟩
      nlinarith

/-- Below `h_f = δ²/(32 J² R)` the shadows of `#ι ≤ J` disks of radius `≤ R` on the free piece
have total length `≤ δ/2`. -/
lemma card_mul_sqrt_le {k : ℕ} {δ R h : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hhf : h ≤ hfat δ R ((k : ℝ) + 1)) :
    (k : ℝ) * (2 * Real.sqrt (2 * R * h)) ≤ δ / 2 := by
  set J : ℝ := (k : ℝ) + 1 with hJ
  have hJ0 : 0 < J := by positivity
  have hs : Real.sqrt (2 * R * h) ≤ δ / (4 * J) := by
    rw [show δ / (4 * J) = Real.sqrt ((δ / (4 * J)) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    unfold hfat at hhf
    rw [le_div_iff₀ (by positivity)] at hhf
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith
  have hk : (k : ℝ) ≤ J := by linarith
  calc (k : ℝ) * (2 * Real.sqrt (2 * R * h)) ≤ J * (2 * (δ / (4 * J))) := by
        gcongr
    _ = δ / 2 := by field_simp; ring

section Fat

variable {ι : Type*} [Fintype ι] {c : ι → ℝ × ℝ} {r : ι → ℝ}

/-- **Fat pairs, low apex.** If `[u, u + δ] ⊆ [0, ℓ]` misses all disks and the shadows on it
have total length `≤ δ/2`, then `a(x,h) ≥ h δ²/(32 ℓ)`. -/
theorem fat_aP_ge {C₀ : Set (ℝ × ℝ)} (hC₀ : MeasurableSet C₀) (hr : ∀ i, 0 < r i)
    {R ℓ δ u x h : ℝ} (hrR : ∀ i, r i ≤ R) (hδ : 0 < δ) (hu : 0 ≤ u) (huℓ : u + δ ≤ ℓ)
    (hfree : ∀ s ∈ Icc u (u + δ), ∀ i, ((s, 0) : ℝ × ℝ) ∉ eucBall (c i) (r i))
    (hx : 0 < x) (hxℓ : x < ℓ) (hh : 0 < h)
    (hw : (Fintype.card ι : ℝ) * (2 * Real.sqrt (2 * R * h)) ≤ δ / 2)
    (hT : triP ℓ (x, h) ⊆ C₀) :
    ENNReal.ofReal (h * (δ ^ 2 / (32 * ℓ))) ≤ aP (C₀ \ ⋃ i, eucBall (c i) (r i)) ℓ (x, h) := by
  have hℓ : 0 < ℓ := hx.trans hxℓ
  set U₀ := ⋃ i, eucBall (c i) (r i) with hU₀def
  have hU₀ : MeasurableSet U₀ := MeasurableSet.iUnion fun i => measurableSet_eucBall _ _
  set S := {s : ℝ | ∃ t ∈ Icc 0 h, ((s, t) : ℝ × ℝ) ∈ U₀} with hSdef
  have hS : ∀ s ∈ Icc 0 ℓ, s ∉ S → ∀ t ∈ Icc 0 h, ((s, t) : ℝ × ℝ) ∉ U₀ :=
    fun s _ hsS t ht htU => hsS ⟨t, ht, htU⟩
  refine le_trans ?_ (aP_ge_of_free hC₀ hU₀ hx hxℓ hh hT hS)
  rw [ENNReal.ofReal_mul hh.le]
  gcongr
  -- the shadow of each disk on the free piece
  have hsh : ∀ i, ∃ a, ∀ s ∈ Icc u (u + δ), ∀ t ∈ Icc 0 h,
      ((s, t) : ℝ × ℝ) ∈ eucBall (c i) (r i) → s ∈ Icc a (a + 2 * Real.sqrt (2 * r i * h)) :=
    fun i => fat_shadow (hr i) hδ.le fun s hs => hfree s hs i
  choose a ha using hsh
  -- the free piece without its ends
  set B := Icc (max u (δ / 8)) (min (u + δ) (ℓ - δ / 8)) with hBdef
  have hBsub : B ⊆ Icc u (u + δ) := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hBS : volume (B ∩ S) ≤ ENNReal.ofReal (δ / 2) := by
    calc volume (B ∩ S)
        ≤ volume (⋃ i, Icc (a i) (a i + 2 * Real.sqrt (2 * r i * h))) := by
          refine measure_mono fun s hs => ?_
          obtain ⟨t, ht, htU⟩ := hs.2
          obtain ⟨i, hi⟩ := mem_iUnion.1 htU
          exact mem_iUnion.2 ⟨i, ha i s (hBsub hs.1) t ht hi⟩
      _ ≤ ∑ i, volume (Icc (a i) (a i + 2 * Real.sqrt (2 * r i * h))) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : ι, ENNReal.ofReal (2 * Real.sqrt (2 * R * h)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.volume_Icc, add_sub_cancel_left]
          refine ENNReal.ofReal_le_ofReal ?_
          have := hrR i
          have := hr i
          gcongr
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * Real.sqrt (2 * R * h))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal hw
  have hB : ENNReal.ofReal (3 * δ / 4) ≤ volume B := by
    rw [hBdef, Real.volume_Icc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm : max u (δ / 8) ≤ u + δ / 8 := max_le (by linarith) (by linarith)
    have h1 : 3 * δ / 4 + (u + δ / 8) ≤ min (u + δ) (ℓ - δ / 8) :=
      le_min (by linarith) (by linarith)
    linarith
  have hBd : ENNReal.ofReal (δ / 4) ≤ volume (B \ S) := by
    have h1 := (hB.trans (measure_le_inter_add_sdiff volume B S)).trans
      (add_le_add hBS le_rfl)
    rw [show δ / 4 = 3 * δ / 4 - δ / 2 by ring, ENNReal.ofReal_sub _ (by positivity)]
    exact tsub_le_iff_left.2 h1
  have htent : ∀ s ∈ B \ S, ENNReal.ofReal (δ / (8 * ℓ)) ≤ ENNReal.ofReal (tentP ℓ x s) := by
    intro s hs
    have hs1 : δ / 8 ≤ s := (le_max_right _ _).trans hs.1.1
    have hs2 : s ≤ ℓ - δ / 8 := hs.1.2.trans (min_le_right _ _)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [tentP_eq_min hx hxℓ]
    refine le_min ?_ ?_
    · rw [div_le_div_iff₀ (by positivity) hx]
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
  calc ENNReal.ofReal (δ ^ 2 / (32 * ℓ))
      = ENNReal.ofReal (δ / (8 * ℓ)) * ENNReal.ofReal (δ / 4) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ ≤ ENNReal.ofReal (δ / (8 * ℓ)) * volume (B \ S) := by gcongr
    _ = ∫⁻ _ in B \ S, ENNReal.ofReal (δ / (8 * ℓ)) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ s in B \ S, ENNReal.ofReal (tentP ℓ x s) :=
        setLIntegral_mono (measurable_tentP ℓ x).ennreal_ofReal htent
    _ ≤ ∫⁻ s in Icc 0 ℓ \ S, ENNReal.ofReal (tentP ℓ x s) :=
        lintegral_mono_set (sdiff_subset_sdiff_left (hBsub.trans (Icc_subset_Icc hu huℓ)))

/-- `ℓ (2/c₁) + ℓ (8/h_f) + 8 (CK + 1)/√(c₁ h_f) ≤ Bfat` for `ℓ ≤ Δ`. -/
lemma fat_total_le {δ R J Δ CK ℓ : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hJ : 0 < J) (hℓ : 0 < ℓ)
    (hℓΔ : ℓ ≤ Δ) (hCK : 0 ≤ CK) :
    ENNReal.ofReal ℓ * ENNReal.ofReal (2 / cfat δ Δ) +
        (ENNReal.ofReal ℓ * ENNReal.ofReal (8 / hfat δ R J) +
          ENNReal.ofReal (8 * (CK + 1) / Real.sqrt (cfat δ Δ * hfat δ R J))) ≤
      ENNReal.ofReal (Bfat δ R J Δ CK) := by
  have hΔ : 0 < Δ := hℓ.trans_le hℓΔ
  have hc : 0 < cfat δ Δ := by unfold cfat; positivity
  have hf : 0 < hfat δ R J := by unfold hfat; positivity
  have hT : 0 ≤ 8 * (CK + 1) / Real.sqrt (cfat δ Δ * hfat δ R J) :=
    div_nonneg (by linarith) (Real.sqrt_nonneg _)
  rw [← ENNReal.ofReal_mul hℓ.le, ← ENNReal.ofReal_mul hℓ.le,
    ← ENNReal.ofReal_add (by positivity) hT, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ℓ * (2 / cfat δ Δ) ≤ Δ * (2 / cfat δ Δ) :=
    mul_le_mul_of_nonneg_right hℓΔ (by positivity)
  have h2 : ℓ * (8 / hfat δ R J) ≤ Δ * (8 / hfat δ R J) :=
    mul_le_mul_of_nonneg_right hℓΔ (by positivity)
  unfold Bfat
  linarith

/-- **Fat pairs, upper half.** If the piece `[u, u + δ] ⊆ [0, ℓ]` of the base segment misses all
disks, then `(n-2) ∫_{lens ∩ K₀ ∩ {q₂ > 0}} (1 - a)^(n-3) ≤ Bfat δ R J Δ CK`, `J = #ι + 1`. -/
theorem fat_half_le [Nonempty ι] {C₀ : Set (ℝ × ℝ)} {ℓ R δ u Δ CK : ℝ} {n : ℕ} (hℓ : 0 < ℓ)
    (hC : Convex ℝ C₀) (hC₀ : MeasurableSet C₀) (h00 : ((0 : ℝ), (0 : ℝ)) ∈ C₀)
    (hℓ0 : (ℓ, (0 : ℝ)) ∈ C₀) (hr : ∀ i, 0 < r i) (hrR : ∀ i, r i ≤ R) (hδ : 0 < δ)
    (hu : 0 ≤ u) (huℓ : u + δ ≤ ℓ)
    (hfree : ∀ s ∈ Icc u (u + δ), ∀ i, ((s, 0) : ℝ × ℝ) ∉ eucBall (c i) (r i))
    (hℓΔ : ℓ ≤ Δ) (hLB : LayerBound (C₀ \ ⋃ i, eucBall (c i) (r i)) CK) (hCK : 0 ≤ CK)
    (hn : 4 ≤ n) :
    ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in lensP ℓ ∩ (C₀ \ ⋃ i, eucBall (c i) (r i)) ∩ {q | 0 < q.2},
        (1 - aP (C₀ \ ⋃ i, eucBall (c i) (r i)) ℓ q) ^ (n - 3) ≤
      ENNReal.ofReal (Bfat δ R ((Fintype.card ι : ℝ) + 1) Δ CK) := by
  set K₀ := C₀ \ ⋃ i, eucBall (c i) (r i) with hK₀
  set J : ℝ := (Fintype.card ι : ℝ) + 1 with hJ
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hR : 0 < R := (hr i₀).trans_le (hrR i₀)
  have hJ0 : 0 < J := by positivity
  have hΔ : 0 < Δ := hℓ.trans_le hℓΔ
  set h₀ := hfat δ R J with hh₀def
  set c₁ := cfat δ Δ with hc₁def
  have hh₀ : 0 < h₀ := by rw [hh₀def]; unfold hfat; positivity
  have hc₁ : 0 < c₁ := by rw [hc₁def]; unfold cfat; positivity
  have hα : 0 < c₁ * h₀ := mul_pos hc₁ hh₀
  have hKm : MeasurableSet K₀ :=
    hC₀.diff (MeasurableSet.iUnion fun i => measurableSet_eucBall _ _)
  have hKc : K₀ᶜ.Nonempty := ⟨c i₀, fun hc => hc.2 (mem_iUnion.2 ⟨i₀, by
    show sqDist 1 (c i₀) (c i₀) < r i₀ ^ 2
    rw [sqDist_self]
    exact pow_pos (hr i₀) 2⟩)⟩
  have hvol : volume (Ioo 0 ℓ) ≤ ENNReal.ofReal ℓ := by rw [Real.volume_Ioo, sub_zero]
  have hdom : ∀ q ∈ lensP ℓ ∩ K₀ ∩ {q | 0 < q.2},
      0 < q.1 ∧ q.1 < ℓ ∧ 0 < q.2 ∧ triP ℓ q ⊆ C₀ := fun q hq =>
    ⟨(lensP_bounds hℓ hq.1.1).1, (lensP_bounds hℓ hq.1.1).2.1, hq.2,
      triP_subset hC h00 hℓ0 hq.1.2.1⟩
  -- `a(x,h) ≥ c₁ h` for `0 < h ≤ h_f`
  have hlowx : ∀ x h, 0 < x → x < ℓ → 0 < h → h ≤ h₀ → triP ℓ (x, h) ⊆ C₀ →
      ENNReal.ofReal (h * c₁) ≤ aP K₀ ℓ (x, h) := by
    intro x h hx hxℓ hh hhh hT
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (fat_aP_ge hC₀ hr hrR hδ hu huℓ hfree hx hxℓ hh
      (card_mul_sqrt_le hδ hR hhh) hT)
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    rw [hc₁def, cfat]
    gcongr
  -- split at height `h_f`
  refine (mul_setLIntegral_le_union _ _ (R₁ := {q | q ∈ lensP ℓ ∩ K₀ ∩ {q | 0 < q.2} ∧ q.2 ≤ h₀})
    (R₂ := {q | q ∈ lensP ℓ ∩ K₀ ∩ {q | 0 < q.2} ∧ h₀ < q.2}) fun q hq =>
      (le_or_gt q.2 h₀).imp (fun h => ⟨hq, h⟩) fun h => ⟨hq, h⟩).trans ?_
  have hA : ((n - 2 : ℕ) : ℝ≥0∞) *
      ∫⁻ q in {q | q ∈ lensP ℓ ∩ K₀ ∩ {q | 0 < q.2} ∧ q.2 ≤ h₀}, (1 - aP K₀ ℓ q) ^ (n - 3) ≤
      ENNReal.ofReal ℓ * ENNReal.ofReal (2 / c₁) :=
    region_strip_le hn (a := aP K₀ ℓ) hc₁ hvol
      (fun q hq => ⟨⟨(hdom q hq.1).1, (hdom q hq.1).2.1⟩, (hdom q hq.1).2.2.1⟩)
      fun q hq => by
        obtain ⟨hx, hxℓ, hh, hT⟩ := hdom q hq.1
        exact hlowx q.1 q.2 hx hxℓ hh hq.2 hT
  have hB : ((n - 2 : ℕ) : ℝ≥0∞) *
      ∫⁻ q in {q | q ∈ lensP ℓ ∩ K₀ ∩ {q | 0 < q.2} ∧ h₀ < q.2}, (1 - aP K₀ ℓ q) ^ (n - 3) ≤
      ENNReal.ofReal ℓ * ENNReal.ofReal (8 / h₀) +
        ENNReal.ofReal (8 * (CK + 1) / Real.sqrt (c₁ * h₀)) := by
    refine region_high_le hLB hCK hKm hKc hα hh₀ hn hvol (a := aP K₀ ℓ)
      (fun q hq => hq.1.1.2) (fun q hq => hq.2)
      (fun q hq _ => ⟨(hdom q hq.1).1, (hdom q hq.1).2.1⟩) ?_
    rintro ⟨x, h⟩ ⟨hq, hqh⟩
    obtain ⟨hx, hxℓ, hh, hT⟩ := hdom _ hq
    refine ⟨?_, aP_ge_sector hℓ hq.1.1 hh⟩
    have hT₀ : triP ℓ (x, h₀) ⊆ C₀ := (triP_mono hx hxℓ hh₀ hqh.le).trans hT
    calc ENNReal.ofReal (c₁ * h₀) = ENNReal.ofReal (h₀ * c₁) := by rw [mul_comm]
      _ ≤ aP K₀ ℓ (x, h₀) := hlowx x h₀ hx hxℓ hh₀ le_rfl hT₀
      _ ≤ aP K₀ ℓ (x, h) := aP_mono hx hxℓ hh₀ hqh.le
  exact (add_le_add hA hB).trans (fat_total_le hδ hR hJ0 hℓ hℓΔ hCK)

end Fat

/-- Both halves of the lens: if the upper half of `(n-2) gP` is at most `B` for `K₀` and for its
reflection in the base line, then `(n-2) gP K₀ ℓ (n-3) ≤ 2 B`. -/
theorem gP_le_two_mul_of_halves {K₀ : Set (ℝ × ℝ)} {ℓ : ℝ} {n : ℕ} {B : ℝ≥0∞}
    (hup : ((n - 2 : ℕ) : ℝ≥0∞) *
      ∫⁻ q in lensP ℓ ∩ K₀ ∩ {q | 0 < q.2}, (1 - aP K₀ ℓ q) ^ (n - 3) ≤ B)
    (hlow : ((n - 2 : ℕ) : ℝ≥0∞) *
      ∫⁻ q in lensP ℓ ∩ (fun q : ℝ × ℝ => (q.1, -q.2)) ⁻¹' K₀ ∩ {q | 0 < q.2},
        (1 - aP ((fun q : ℝ × ℝ => (q.1, -q.2)) ⁻¹' K₀) ℓ q) ^ (n - 3) ≤ B) :
    ((n - 2 : ℕ) : ℝ≥0∞) * gP K₀ ℓ (n - 3) ≤ 2 * B := by
  set F : ℝ × ℝ → ℝ≥0∞ := fun q => (1 - aP K₀ ℓ q) ^ (n - 3) with hF
  have hrefl := setLIntegral_lens_reflect measurePreserving_reflYEquiv
    (K₀ := K₀) (lensP_reflect_y ℓ) (fun q => aP_reflect_y K₀ ℓ q.1 q.2) {q | q.2 < 0} (n - 3)
  have hlow' : ((n - 2 : ℕ) : ℝ≥0∞) *
      ∫⁻ q in lensP ℓ ∩ K₀ ∩ {q | q.2 < 0}, F q ≤ B := by
    have hS : reflYEquiv ⁻¹' {q : ℝ × ℝ | q.2 < 0} = {q | 0 < q.2} := by ext q; simp
    rw [hrefl, hS]
    exact hlow
  have hcov : lensP ℓ ∩ K₀ ⊆ (lensP ℓ ∩ K₀ ∩ {q | 0 < q.2}) ∪
      (lensP ℓ ∩ K₀ ∩ {q | q.2 < 0}) ∪ {q | q.2 = 0} := by
    intro q hq
    rcases lt_trichotomy q.2 0 with h | h | h
    · exact Or.inl (Or.inr ⟨hq, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inl ⟨hq, h⟩)
  have hsplit : gP K₀ ℓ (n - 3) ≤
      (∫⁻ q in lensP ℓ ∩ K₀ ∩ {q | 0 < q.2}, F q) +
        ∫⁻ q in lensP ℓ ∩ K₀ ∩ {q | q.2 < 0}, F q := by
    refine (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [setLIntegral_measure_zero _ _ volume_snd_eq_zero, add_zero]
    exact lintegral_union_le _ _ _
  calc ((n - 2 : ℕ) : ℝ≥0∞) * gP K₀ ℓ (n - 3)
      ≤ ((n - 2 : ℕ) : ℝ≥0∞) * (∫⁻ q in lensP ℓ ∩ K₀ ∩ {q | 0 < q.2}, F q) +
          ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in lensP ℓ ∩ K₀ ∩ {q | q.2 < 0}, F q := by
        rw [← mul_add]; exact mul_le_mul' le_rfl hsplit
    _ ≤ B + B := add_le_add hup hlow'
    _ = 2 * B := (two_mul B).symm

/-- The reflection `(x,y) ↦ (x,-y)` of `C₀ \ ⋃ᵢ eucBall (c i) (r i)`. -/
lemma preimage_reflY_diff_iUnion {ι : Type*} (C₀ : Set (ℝ × ℝ)) (c : ι → ℝ × ℝ) (r : ι → ℝ) :
    (fun q : ℝ × ℝ => (q.1, -q.2)) ⁻¹' (C₀ \ ⋃ i, eucBall (c i) (r i)) =
      (fun q : ℝ × ℝ => (q.1, -q.2)) ⁻¹' C₀ \ ⋃ i, eucBall ((c i).1, -(c i).2) (r i) := by
  have hb : ∀ i, (fun q : ℝ × ℝ => (q.1, -q.2)) ⁻¹' eucBall (c i) (r i) =
      eucBall ((c i).1, -(c i).2) (r i) := fun i => by
    ext q
    simp only [mem_preimage, mem_eucBall, sqDist]
    ring_nf
  rw [preimage_sdiff, preimage_iUnion]
  simp_rw [hb]

/-- **Fat pairs.** If the piece `[u, u + δ] ⊆ [0, ℓ]` of the base segment misses all disks, then
`(n-2) gP K₀ ℓ (n-3) ≤ 2 Bfat δ R J Δ CK`, `J = #ι + 1`. -/
theorem fat_bound_le {ι : Type*} [Fintype ι] [Nonempty ι] {c : ι → ℝ × ℝ} {r : ι → ℝ}
    {C₀ : Set (ℝ × ℝ)} {ℓ R δ u Δ CK : ℝ} {n : ℕ} (hℓ : 0 < ℓ)
    (hC : Convex ℝ C₀) (hC₀ : MeasurableSet C₀) (h00 : ((0 : ℝ), (0 : ℝ)) ∈ C₀)
    (hℓ0 : (ℓ, (0 : ℝ)) ∈ C₀) (hr : ∀ i, 0 < r i) (hrR : ∀ i, r i ≤ R) (hδ : 0 < δ)
    (hu : 0 ≤ u) (huℓ : u + δ ≤ ℓ)
    (hfree : ∀ s ∈ Icc u (u + δ), ∀ i, ((s, 0) : ℝ × ℝ) ∉ eucBall (c i) (r i))
    (hℓΔ : ℓ ≤ Δ) (hLB : LayerBound (C₀ \ ⋃ i, eucBall (c i) (r i)) CK) (hCK : 0 ≤ CK)
    (hn : 4 ≤ n) :
    ((n - 2 : ℕ) : ℝ≥0∞) * gP (C₀ \ ⋃ i, eucBall (c i) (r i)) ℓ (n - 3) ≤
      ENNReal.ofReal (2 * Bfat δ R ((Fintype.card ι : ℝ) + 1) Δ CK) := by
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  refine gP_le_two_mul_of_halves
    (fat_half_le hℓ hC hC₀ h00 hℓ0 hr hrR hδ hu huℓ hfree hℓΔ hLB hCK hn) ?_
  have hfree' : ∀ s ∈ Icc u (u + δ), ∀ i,
      ((s, 0) : ℝ × ℝ) ∉ eucBall ((c i).1, -(c i).2) (r i) := fun s hs i h => by
    refine hfree s hs i ?_
    have he : sqDist 1 (s, 0) ((c i).1, -(c i).2) = sqDist 1 (s, 0) (c i) := by
      simp only [sqDist]; ring
    rw [mem_eucBall, he] at h
    exact h
  have hLB' := hLB.reflY
  rw [preimage_reflY_diff_iUnion] at hLB' ⊢
  exact fat_half_le (c := fun i => ((c i).1, -(c i).2)) hℓ (convex_preimage_reflY hC)
    (hC₀.preimage (by fun_prop)) (by simpa using h00) (by simpa using hℓ0) hr hrR hδ hu huℓ
    hfree' hℓΔ hLB' hCK hn

end KHoles
