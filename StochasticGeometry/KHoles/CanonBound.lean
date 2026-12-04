/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.CanonMiss
import KHoles.CanonCross
import KHoles.AnnulusBasic
import KHoles.ExactRep

/-!
# The canonical per-pair bound (assembly)

The bound `f_n ≤ G` of the proof of part (b) of the theorem on non-convex regions of the follow-up
paper on holes in random point sets (in preparation), in the
frame of a pair (base `(0,0)`, `(ℓ,0)`), for `K₀ = C₀ \ U₀` with an open `U₀ ⊇ eucBall c r` that
agrees with the disk in the box `[0,ℓ] × [-H,H]`, `H ≥ thr r c ℓ`.

* `thr r c ℓ`: the height up to which `U₀` must agree with the disk: `h₂ = hgt r ρ (max ℓ₁ ℓ₂)`
  for crossing pairs, `h₀ = ℓ²/(128 r)` for missing pairs.
* `setLIntegral_lens_reflect`: change of variables in the half-lens integrals under a reflection.
* `canon_half_cross_le`: crossing pairs with `ℓ₁ ≤ ℓ₂` (from `canon_cross_le` and
  `ℓ₂ ≥ max(δ₁, δ₂)`), `canon_half_le`: the upper half for all pairs (`ℓ₁ > ℓ₂` by the
  reflection `(x,y) ↦ (ℓ-x,y)`, missing pairs by `canon_miss_le`).
* `canon_bound_le`: both halves (the lower one by the reflection `(x,y) ↦ (x,-y)`):
  `(n-2) gP K₀ ℓ (n-3) ≤ Bcanon r Δ CK (1 + ℓ^{-3/2} + (δ₁δ₂)^{-3/4})`,
  `δ₁ = √(sqDist 1 (0,0) c) - r`, `δ₂ = √(sqDist 1 (ℓ,0) c) - r`;
  `canon_bound_le_ball`: the one-disk case `U₀ = eucBall c r`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-- The height up to which the open set must agree with the disk `eucBall c r` in the frame of
the base `(0,0), (ℓ,0)`: `hgt r ρ (max ℓ₁ ℓ₂)` for crossing pairs (`ρ = √(r² - c.2²)`,
`ℓ₁ = c.1 - ρ`, `ℓ₂ = ℓ - c.1 - ρ`), `ℓ²/(128 r)` otherwise. -/
noncomputable def thr (r : ℝ) (c : ℝ × ℝ) (ℓ : ℝ) : ℝ :=
  if c.2 ^ 2 < r ^ 2 ∧ 0 < c.1 ∧ c.1 < ℓ then
    hgt r (Real.sqrt (r ^ 2 - c.2 ^ 2))
      (max (c.1 - Real.sqrt (r ^ 2 - c.2 ^ 2)) (ℓ - c.1 - Real.sqrt (r ^ 2 - c.2 ^ 2)))
  else ℓ ^ 2 / (128 * r)

/-- The constant of the canonical bound (two halves, missing or crossing). -/
noncomputable def Bcanon (r Δ CK : ℝ) : ℝ := 2 * (Bmiss r Δ CK + Bcross r Δ CK)

lemma Bmiss_nonneg {r Δ CK : ℝ} (hr : 0 ≤ r) (hCK : 0 ≤ CK) : 0 ≤ Bmiss r Δ CK := by
  unfold Bmiss; positivity

lemma Bcross_nonneg {r Δ CK : ℝ} (hr : 0 ≤ r) (hCK : 0 ≤ CK) : 0 ≤ Bcross r Δ CK := by
  unfold Bcross; positivity

/-! ### Reflections -/

/-- Change of variables in the half-lens integrals under a measure-preserving reflection `e`
that fixes the lens and transforms `aP` accordingly. -/
lemma setLIntegral_lens_reflect {e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)} (he : MeasurePreserving e volume volume)
    {K₀ : Set (ℝ × ℝ)} {ℓ : ℝ} (hL : e ⁻¹' lensP ℓ = lensP ℓ)
    (ha : ∀ q, aP K₀ ℓ (e q) = aP (e ⁻¹' K₀) ℓ q) (S : Set (ℝ × ℝ)) (m : ℕ) :
    ∫⁻ q in lensP ℓ ∩ K₀ ∩ S, (1 - aP K₀ ℓ q) ^ m =
      ∫⁻ q in lensP ℓ ∩ e ⁻¹' K₀ ∩ e ⁻¹' S, (1 - aP (e ⁻¹' K₀) ℓ q) ^ m := by
  rw [← he.setLIntegral_comp_preimage_emb e.measurableEmbedding, preimage_inter, preimage_inter,
    hL]
  simp_rw [ha]

lemma measurePreserving_reflYEquiv : MeasurePreserving reflYEquiv volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

lemma measurePreserving_reflXEquiv (ℓ : ℝ) : MeasurePreserving (reflXEquiv ℓ) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (volume.measurePreserving_sub_left ℓ).prod (MeasurePreserving.id volume)

lemma convex_preimage_reflY {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) :
    Convex ℝ ((fun q : ℝ × ℝ => (q.1, -q.2)) ⁻¹' C) := by
  intro x hx y hy a b ha hb hab
  have h := hC hx hy ha hb hab
  simp only [mem_preimage] at h ⊢
  convert h using 1
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring

lemma convex_preimage_reflX {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (ℓ : ℝ) :
    Convex ℝ ((fun q : ℝ × ℝ => (ℓ - q.1, q.2)) ⁻¹' C) := by
  intro x hx y hy a b ha hb hab
  have h := hC hx hy ha hb hab
  simp only [mem_preimage] at h ⊢
  convert h using 1
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination (-ℓ) * hab
  · simp

lemma diamLE_preimage {K : Set (ℝ × ℝ)} {Δ : ℝ} (hK : DiamLE K Δ) (f : ℝ × ℝ → ℝ × ℝ)
    (hf : ∀ a b, sqDist 1 (f a) (f b) = sqDist 1 a b) : DiamLE (f ⁻¹' K) Δ :=
  fun a ha b hb => (hf a b) ▸ hK _ ha _ hb

/-! ### Distances to the circle -/

/-- If the base point `(x, 0)` is at horizontal distance `L + ρ` from the centre and
`ρ² = r² - c.2²`, `0 ≤ ρ ≤ r`, then its distance to the circle is at most `L`. -/
lemma sqrt_sqDist_sub_le {x L r ρ : ℝ} {c : ℝ × ℝ} (hρ : 0 ≤ ρ) (hρr : ρ ≤ r)
    (hρ2 : ρ ^ 2 = r ^ 2 - c.2 ^ 2) (hL : 0 ≤ L) (hx : (x - c.1) ^ 2 = (L + ρ) ^ 2) :
    Real.sqrt (sqDist 1 (x, 0) c) - r ≤ L := by
  have : Real.sqrt (sqDist 1 (x, 0) c) ≤ L + r := by
    rw [Real.sqrt_le_left (by linarith)]
    simp only [sqDist, one_mul]
    nlinarith
  linarith

lemma sqrt_sqDist_sub_pos {x r : ℝ} {c : ℝ × ℝ} (hr : 0 < r) (h : r ^ 2 < sqDist 1 (x, 0) c) :
    0 < Real.sqrt (sqDist 1 (x, 0) c) - r :=
  sub_pos.2 ((Real.lt_sqrt hr.le).2 h)

/-- `B (1 + y) ≤ (A + B)(1 + x + y)` and `A (1 + x) ≤ (A + B)(1 + x + y)` for nonnegative data. -/
lemma canon_combine {A B x y : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    B * (1 + y) ≤ (A + B) * (1 + x + y) ∧ A * (1 + x) ≤ (A + B) * (1 + x + y) :=
  ⟨by nlinarith [mul_nonneg hA hx, mul_nonneg hA hy, mul_nonneg hB hx],
    by nlinarith [mul_nonneg hB hx, mul_nonneg hB hy, mul_nonneg hA hy]⟩

/-! ### The upper half -/

section Half

variable {C₀ U₀ : Set (ℝ × ℝ)} {c : ℝ × ℝ} {ℓ r H Δ CK : ℝ} {n : ℕ}

/-- Crossing pairs with `ℓ₁ ≤ ℓ₂`: `canon_cross_le` and `ℓ₂^{-3/2} ≤ (δ₁δ₂)^{-3/4}`. -/
theorem canon_half_cross_le
    (hℓ : 0 < ℓ) (hCvx : Convex ℝ C₀) (hC₀ : MeasurableSet C₀)
    (h0 : ((0 : ℝ), (0 : ℝ)) ∈ C₀) (hℓC : (ℓ, (0 : ℝ)) ∈ C₀) (hU₀ : IsOpen U₀)
    (hball : eucBall c r ⊆ U₀) (hr : 0 < r) (hd0 : r ^ 2 < sqDist 1 (0, 0) c)
    (hdℓ : r ^ 2 < sqDist 1 (ℓ, 0) c)
    (hloc : ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ ℓ → 0 ≤ q.2 → q.2 ≤ H → (q ∈ U₀ ↔ q ∈ eucBall c r))
    (hΔ : DiamLE (C₀ \ U₀) Δ) (hLB : LayerBound (C₀ \ U₀) CK) (hCK : 0 ≤ CK) (hn : 4 ≤ n)
    (hcross : c.2 ^ 2 < r ^ 2 ∧ 0 < c.1 ∧ c.1 < ℓ) (hhalf : c.1 ≤ ℓ / 2)
    (hH : hgt r (Real.sqrt (r ^ 2 - c.2 ^ 2)) (ℓ - c.1 - Real.sqrt (r ^ 2 - c.2 ^ 2)) ≤ H) :
    ((n - 2 : ℕ) : ℝ≥0∞) *
        ∫⁻ q in lensP ℓ ∩ (C₀ \ U₀) ∩ {q | 0 < q.2}, (1 - aP (C₀ \ U₀) ℓ q) ^ (n - 3) ≤
      ENNReal.ofReal (Bcross r Δ CK * (1 + ((Real.sqrt (sqDist 1 (0, 0) c) - r) *
        (Real.sqrt (sqDist 1 (ℓ, 0) c) - r)) ^ (-(3 / 4 : ℝ)))) := by
  refine (canon_cross_le hℓ hCvx hC₀ h0 hℓC hU₀ hball hr hd0 hdℓ hloc hΔ hLB hCK hn hcross
    hhalf hH).trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨hc2, hc1, hc1ℓ⟩ := hcross
  set ρ := Real.sqrt (r ^ 2 - c.2 ^ 2) with hρdef
  have hρ2 : ρ ^ 2 = r ^ 2 - c.2 ^ 2 := Real.sq_sqrt (by linarith)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρr : ρ ≤ r := by nlinarith
  have hd0' : r ^ 2 < c.1 ^ 2 + c.2 ^ 2 := by simp only [sqDist] at hd0; nlinarith
  have hρc : ρ < c.1 := lt_of_pow_lt_pow_left₀ 2 hc1.le (by linarith)
  have h₁ := sqrt_sqDist_sub_le (x := 0) (L := c.1 - ρ) hρ0 hρr hρ2 (by linarith) (by ring)
  have h₂ := sqrt_sqDist_sub_le (x := ℓ) (L := ℓ - c.1 - ρ) hρ0 hρr hρ2 (by linarith) (by ring)
  have hp := rpow_neg_three_halves_le (sqrt_sqDist_sub_pos hr hd0) (by linarith)
    (sqrt_sqDist_sub_pos hr hdℓ) h₂
  exact mul_le_mul_of_nonneg_left (by linarith) (Bcross_nonneg hr.le hCK)

/-- **The upper half, all pairs.** -/
theorem canon_half_le
    (hℓ : 0 < ℓ) (hCvx : Convex ℝ C₀) (hC₀ : MeasurableSet C₀)
    (h0 : ((0 : ℝ), (0 : ℝ)) ∈ C₀) (hℓC : (ℓ, (0 : ℝ)) ∈ C₀) (hU₀ : IsOpen U₀)
    (hball : eucBall c r ⊆ U₀) (hr : 0 < r) (hd0 : r ^ 2 < sqDist 1 (0, 0) c)
    (hdℓ : r ^ 2 < sqDist 1 (ℓ, 0) c)
    (hloc : ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ ℓ → 0 ≤ q.2 → q.2 ≤ H → (q ∈ U₀ ↔ q ∈ eucBall c r))
    (hH : thr r c ℓ ≤ H)
    (hΔ : DiamLE (C₀ \ U₀) Δ) (hLB : LayerBound (C₀ \ U₀) CK) (hCK : 0 ≤ CK) (hn : 4 ≤ n) :
    ((n - 2 : ℕ) : ℝ≥0∞) *
        ∫⁻ q in lensP ℓ ∩ (C₀ \ U₀) ∩ {q | 0 < q.2}, (1 - aP (C₀ \ U₀) ℓ q) ^ (n - 3) ≤
      ENNReal.ofReal ((Bmiss r Δ CK + Bcross r Δ CK) * (1 + ℓ ^ (-(3 / 2 : ℝ)) +
        ((Real.sqrt (sqDist 1 (0, 0) c) - r) *
          (Real.sqrt (sqDist 1 (ℓ, 0) c) - r)) ^ (-(3 / 4 : ℝ)))) := by
  have hD : 0 ≤ ((Real.sqrt (sqDist 1 (0, 0) c) - r) *
      (Real.sqrt (sqDist 1 (ℓ, 0) c) - r)) ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_nonneg (mul_pos (sqrt_sqDist_sub_pos hr hd0) (sqrt_sqDist_sub_pos hr hdℓ)).le _
  have hcomb := canon_combine (Bmiss_nonneg hr.le hCK (Δ := Δ)) (Bcross_nonneg hr.le hCK (Δ := Δ))
    (Real.rpow_nonneg hℓ.le (-(3 / 2 : ℝ))) hD
  by_cases hcr : c.2 ^ 2 < r ^ 2 ∧ 0 < c.1 ∧ c.1 < ℓ
  · rw [thr, if_pos hcr] at hH
    set ρ := Real.sqrt (r ^ 2 - c.2 ^ 2) with hρdef
    rcases le_or_gt c.1 (ℓ / 2) with hhalf | hhalf
    · rw [max_eq_right (by linarith)] at hH
      exact (canon_half_cross_le hℓ hCvx hC₀ h0 hℓC hU₀ hball hr hd0 hdℓ hloc hΔ hLB hCK hn
        hcr hhalf hH).trans (ENNReal.ofReal_le_ofReal hcomb.1)
    · -- `ℓ₁ > ℓ₂`: reflect in the perpendicular bisector of the base
      rw [max_eq_left (by linarith)] at hH
      set f : ℝ × ℝ → ℝ × ℝ := fun q => (ℓ - q.1, q.2) with hf
      set c' : ℝ × ℝ := (ℓ - c.1, c.2) with hc'
      have hfd : ∀ a b, sqDist 1 (f a) (f b) = sqDist 1 a b := fun a b => by
        simp only [hf, sqDist]; ring
      have hfc : ∀ q, sqDist 1 (f q) c = sqDist 1 q c' := fun q => by
        simp only [hf, hc', sqDist]; ring
      have hfball : f ⁻¹' eucBall c r = eucBall c' r := by
        ext q; simp only [mem_preimage, mem_eucBall, hfc]
      have hsw0 : sqDist 1 (0, 0) c' = sqDist 1 (ℓ, 0) c := by simp only [hc', sqDist]; ring
      have hswℓ : sqDist 1 (ℓ, 0) c' = sqDist 1 (0, 0) c := by simp only [hc', sqDist]; ring
      have hrefl := setLIntegral_lens_reflect (measurePreserving_reflXEquiv ℓ)
        (K₀ := C₀ \ U₀) (lensP_reflect_x ℓ) (fun q => aP_reflect_x (C₀ \ U₀) ℓ q.1 q.2)
        {q | 0 < q.2} (n - 3)
      rw [hrefl]
      have h := canon_half_cross_le (C₀ := f ⁻¹' C₀) (U₀ := f ⁻¹' U₀) (c := c') (H := H) hℓ
        (convex_preimage_reflX hCvx ℓ) (hC₀.preimage (by fun_prop))
        (by simpa [hf] using hℓC) (by simpa [hf] using h0) (hU₀.preimage (by fun_prop))
        (hfball ▸ preimage_mono hball) hr (hsw0 ▸ hdℓ) (hswℓ ▸ hd0)
        (fun q h1 h2 h3 h4 => by
          rw [← hfball]
          exact hloc (f q) (by simp only [hf]; linarith) (by simp only [hf]; linarith) h3 h4)
        (diamLE_preimage hΔ f hfd) (hLB.reflX ℓ) hCK hn
        ⟨hcr.1, by linarith, by linarith⟩ (by simp only [hc']; linarith)
        (by
          simp only [hc']
          rw [show ℓ - (ℓ - c.1) - Real.sqrt (r ^ 2 - c.2 ^ 2) =
            c.1 - Real.sqrt (r ^ 2 - c.2 ^ 2) by ring]
          exact hH)
      rw [hsw0, hswℓ, mul_comm (Real.sqrt (sqDist 1 (ℓ, 0) c) - r)] at h
      exact h.trans (ENNReal.ofReal_le_ofReal hcomb.1)
  · rw [thr, if_neg hcr] at hH
    exact (canon_miss_le hℓ hCvx hC₀ h0 hℓC hU₀ hball hr hd0 hdℓ hloc hΔ hLB hCK hn hcr
      hH).trans (ENNReal.ofReal_le_ofReal hcomb.2)

end Half

/-! ### Both halves -/

/-- **Canonical per-pair bound**: for `K₀ = C₀ \ U₀`, `U₀` open and equal to the disk
`eucBall c r` in the box `[0,ℓ] × [-H,H]`, `H ≥ thr r c ℓ`, base points outside the closed disk:
`(n-2) gP K₀ ℓ (n-3) ≤ Bcanon r Δ CK (1 + ℓ^{-3/2} + (δ₁δ₂)^{-3/4})`. -/
theorem canon_bound_le {C₀ U₀ : Set (ℝ × ℝ)} {c : ℝ × ℝ} {ℓ r H Δ CK : ℝ} {n : ℕ}
    (hℓ : 0 < ℓ) (hCvx : Convex ℝ C₀) (hC₀ : MeasurableSet C₀)
    (h0 : ((0 : ℝ), (0 : ℝ)) ∈ C₀) (hℓC : (ℓ, (0 : ℝ)) ∈ C₀) (hU₀ : IsOpen U₀)
    (hball : eucBall c r ⊆ U₀) (hr : 0 < r) (hd0 : r ^ 2 < sqDist 1 (0, 0) c)
    (hdℓ : r ^ 2 < sqDist 1 (ℓ, 0) c)
    (hloc : ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ ℓ → |q.2| ≤ H → (q ∈ U₀ ↔ q ∈ eucBall c r))
    (hH : thr r c ℓ ≤ H)
    (hΔ : DiamLE (C₀ \ U₀) Δ) (hLB : LayerBound (C₀ \ U₀) CK) (hCK : 0 ≤ CK) (hn : 4 ≤ n) :
    ((n - 2 : ℕ) : ℝ≥0∞) * gP (C₀ \ U₀) ℓ (n - 3) ≤
      ENNReal.ofReal (Bcanon r Δ CK * (1 + ℓ ^ (-(3 / 2 : ℝ)) +
        ((Real.sqrt (sqDist 1 (0, 0) c) - r) *
          (Real.sqrt (sqDist 1 (ℓ, 0) c) - r)) ^ (-(3 / 4 : ℝ)))) := by
  set T := (Bmiss r Δ CK + Bcross r Δ CK) * (1 + ℓ ^ (-(3 / 2 : ℝ)) +
    ((Real.sqrt (sqDist 1 (0, 0) c) - r) * (Real.sqrt (sqDist 1 (ℓ, 0) c) - r)) ^ (-(3 / 4 : ℝ)))
    with hT
  set F : ℝ × ℝ → ℝ≥0∞ := fun q => (1 - aP (C₀ \ U₀) ℓ q) ^ (n - 3) with hF
  -- upper half
  have hup := canon_half_le hℓ hCvx hC₀ h0 hℓC hU₀ hball hr hd0 hdℓ
    (fun q h1 h2 h3 h4 => hloc q h1 h2 (by rwa [abs_of_nonneg h3])) hH hΔ hLB hCK hn
  -- lower half: reflect in the base line
  set f : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -q.2) with hf
  set c' : ℝ × ℝ := (c.1, -c.2) with hc'
  have hfd : ∀ a b, sqDist 1 (f a) (f b) = sqDist 1 a b := fun a b => by
    simp only [hf, sqDist]; ring
  have hfc : ∀ q, sqDist 1 (f q) c = sqDist 1 q c' := fun q => by
    simp only [hf, hc', sqDist]; ring
  have hfball : f ⁻¹' eucBall c r = eucBall c' r := by
    ext q; simp only [mem_preimage, mem_eucBall, hfc]
  have hs0 : sqDist 1 (0, 0) c' = sqDist 1 (0, 0) c := by simp only [hc', sqDist]; ring
  have hsℓ : sqDist 1 (ℓ, 0) c' = sqDist 1 (ℓ, 0) c := by simp only [hc', sqDist]; ring
  have hthr : thr r c' ℓ = thr r c ℓ := by simp only [thr, hc', neg_sq]
  have hlow := canon_half_le (C₀ := f ⁻¹' C₀) (U₀ := f ⁻¹' U₀) (c := c') (H := H) hℓ
    (convex_preimage_reflY hCvx) (hC₀.preimage (by fun_prop))
    (by simpa [hf] using h0) (by simpa [hf] using hℓC) (hU₀.preimage (by fun_prop))
    (hfball ▸ preimage_mono hball) hr (hs0 ▸ hd0) (hsℓ ▸ hdℓ)
    (fun q h1 h2 h3 h4 => by
      rw [← hfball]
      exact hloc (f q) h1 h2 (by simp only [hf, abs_neg]; rwa [abs_of_nonneg h3]))
    (hthr ▸ hH) (diamLE_preimage hΔ f hfd) hLB.reflY hCK hn (Δ := Δ)
  rw [hs0, hsℓ] at hlow
  have hrefl := setLIntegral_lens_reflect measurePreserving_reflYEquiv
    (K₀ := C₀ \ U₀) (lensP_reflect_y ℓ) (fun q => aP_reflect_y (C₀ \ U₀) ℓ q.1 q.2)
    {q | q.2 < 0} (n - 3)
  have hlow' : ((n - 2 : ℕ) : ℝ≥0∞) *
      ∫⁻ q in lensP ℓ ∩ (C₀ \ U₀) ∩ {q | q.2 < 0}, F q ≤ ENNReal.ofReal T := by
    have hS : reflYEquiv ⁻¹' {q : ℝ × ℝ | q.2 < 0} = {q | 0 < q.2} := by ext q; simp
    rw [hrefl, hS]
    exact hlow
  -- split the lens into the two halves and the null base line
  have hcov : lensP ℓ ∩ (C₀ \ U₀) ⊆ (lensP ℓ ∩ (C₀ \ U₀) ∩ {q | 0 < q.2}) ∪
      (lensP ℓ ∩ (C₀ \ U₀) ∩ {q | q.2 < 0}) ∪ {q | q.2 = 0} := by
    intro q hq
    rcases lt_trichotomy q.2 0 with h | h | h
    · exact Or.inl (Or.inr ⟨hq, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inl ⟨hq, h⟩)
  have hsplit : gP (C₀ \ U₀) ℓ (n - 3) ≤
      (∫⁻ q in lensP ℓ ∩ (C₀ \ U₀) ∩ {q | 0 < q.2}, F q) +
        ∫⁻ q in lensP ℓ ∩ (C₀ \ U₀) ∩ {q | q.2 < 0}, F q := by
    refine (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [setLIntegral_measure_zero _ _ volume_snd_eq_zero, add_zero]
    exact lintegral_union_le _ _ _
  have hT0 : 0 ≤ T :=
    mul_nonneg (add_nonneg (Bmiss_nonneg hr.le hCK) (Bcross_nonneg hr.le hCK))
      (add_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg hℓ.le _)) (Real.rpow_nonneg
        (mul_pos (sqrt_sqDist_sub_pos hr hd0) (sqrt_sqDist_sub_pos hr hdℓ)).le _))
  calc ((n - 2 : ℕ) : ℝ≥0∞) * gP (C₀ \ U₀) ℓ (n - 3)
      ≤ ((n - 2 : ℕ) : ℝ≥0∞) * (∫⁻ q in lensP ℓ ∩ (C₀ \ U₀) ∩ {q | 0 < q.2}, F q) +
          ((n - 2 : ℕ) : ℝ≥0∞) * ∫⁻ q in lensP ℓ ∩ (C₀ \ U₀) ∩ {q | q.2 < 0}, F q := by
        rw [← mul_add]; exact mul_le_mul' le_rfl hsplit
    _ ≤ ENNReal.ofReal T + ENNReal.ofReal T := add_le_add hup hlow'
    _ = _ := by
        rw [← ENNReal.ofReal_add hT0 hT0, Bcanon, hT]
        congr 1
        ring

/-- **Canonical per-pair bound, one disk** (`U₀ = eucBall c r`, no locality hypothesis). -/
theorem canon_bound_le_ball {C₀ : Set (ℝ × ℝ)} {c : ℝ × ℝ} {ℓ r Δ CK : ℝ} {n : ℕ}
    (hℓ : 0 < ℓ) (hCvx : Convex ℝ C₀) (hC₀ : MeasurableSet C₀)
    (h0 : ((0 : ℝ), (0 : ℝ)) ∈ C₀) (hℓC : (ℓ, (0 : ℝ)) ∈ C₀) (hr : 0 < r)
    (hd0 : r ^ 2 < sqDist 1 (0, 0) c) (hdℓ : r ^ 2 < sqDist 1 (ℓ, 0) c)
    (hΔ : DiamLE (C₀ \ eucBall c r) Δ) (hLB : LayerBound (C₀ \ eucBall c r) CK) (hCK : 0 ≤ CK)
    (hn : 4 ≤ n) :
    ((n - 2 : ℕ) : ℝ≥0∞) * gP (C₀ \ eucBall c r) ℓ (n - 3) ≤
      ENNReal.ofReal (Bcanon r Δ CK * (1 + ℓ ^ (-(3 / 2 : ℝ)) +
        ((Real.sqrt (sqDist 1 (0, 0) c) - r) *
          (Real.sqrt (sqDist 1 (ℓ, 0) c) - r)) ^ (-(3 / 4 : ℝ)))) :=
  canon_bound_le hℓ hCvx hC₀ h0 hℓC (isOpen_eucBall c r) subset_rfl hr hd0 hdℓ
    (fun _ _ _ _ => Iff.rfl) le_rfl hΔ hLB hCK hn

end KHoles
