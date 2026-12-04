/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.CanonRegions
import KHoles.Sandwich
import KHoles.DiskShadow

/-!
# Per-pair domination for pairs whose segment misses the disk

The case "Pairs missing U" of the proof of part (b) of the theorem on non-convex regions of the
follow-up paper on holes in random point sets (in preparation). Frame of a pair: base
points `(0,0)`, `(ℓ,0)`, apex `q = (x,h)`, `K₀ = C₀ \ U₀` with `C₀` convex and `U₀` open,
`U₀` containing the disk `eucBall c r` and agreeing with it in the box `[0,ℓ] × [0,H]` (`hloc`).
The pair "misses" the disk: the base points are outside the closed disk and the chord of the
disk on the axis (if any) does not meet `(0, ℓ)`.

* `miss_shadow`: disk points at height `t ∈ [0, h]` above `[0, ℓ]` have abscissa in an interval
  of length `2√(2rh)` (`shadow_miss`, or `shadow_cross` with the chord outside `[0, ℓ]`);
* `miss_aP_ge`: for `h ≤ h₀ = ℓ²/(128r)`, `a(x,h) ≥ hℓ/4` (`aP_ge_of_free_vol`);
* `canon_miss_le`: `(n-2) ∫_{lens ∩ K₀ ∩ {q₂ > 0}} (1 - a)^(n-3) ≤ Bmiss r Δ CK (1 + ℓ^{-3/2})`,
  from the regions `h ≤ h₀` (`region_strip_le`, bound `8`) and `h > h₀` (`region_high_le` with
  `a ≥ α₀ = ℓ³/(512r)`, bound `1024 r/ℓ + 8 (CK + 1) √(512r) ℓ^{-3/2}`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-- The constant of the missing case: `8 + 1024 r √|Δ| + 8 (CK + 1) √(512 r)`. -/
noncomputable def Bmiss (r Δ CK : ℝ) : ℝ :=
  8 + 1024 * r * Real.sqrt |Δ| + 8 * (CK + 1) * Real.sqrt (512 * r)

section Miss

variable {ℓ r H h : ℝ} {c : ℝ × ℝ}

/-- Shadow of a missing disk: the disk points `(s, t)` with `s ∈ [0, ℓ]`, `t ∈ [0, h]` have
`s` in an interval of length `2√(2rh)`. -/
theorem miss_shadow (hr : 0 < r) (h0 : r ^ 2 < sqDist 1 (0, 0) c)
    (hℓc : r ^ 2 < sqDist 1 (ℓ, 0) c) (hmiss : ¬ (c.2 ^ 2 < r ^ 2 ∧ 0 < c.1 ∧ c.1 < ℓ)) :
    ∃ a, ∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 h, (s, t) ∈ eucBall c r →
      s ∈ Icc a (a + 2 * Real.sqrt (2 * r * h)) := by
  simp only [sqDist, one_mul, zero_sub, even_two, Even.neg_pow] at h0 hℓc
  set w := Real.sqrt (2 * r * h)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  rcases le_or_gt (r ^ 2) (c.2 ^ 2) with hy | hy
  · -- the disk does not cross the axis
    have hy' : r ≤ |c.2| := by
      rw [← abs_of_pos hr]
      exact sq_le_sq.mp hy
    refine ⟨c.1 - w, fun s _ t ht hst => ?_⟩
    simp only [eucBall, sqDist, one_mul, mem_ofPred_eq] at hst
    have := abs_lt.mp (shadow_miss hr hy' ht.1 ht.2 hst)
    exact ⟨by linarith, by linarith⟩
  · -- the chord `[c.1 - ρ, c.1 + ρ]` lies outside `[0, ℓ]`
    set ρ := Real.sqrt (r ^ 2 - c.2 ^ 2)
    have hρ : 0 < ρ := Real.sqrt_pos.2 (by linarith)
    have hρ2 : ρ ^ 2 = r ^ 2 - c.2 ^ 2 := Real.sq_sqrt (by linarith)
    have hshadow : ∀ s t, t ∈ Icc 0 h → (s, t) ∈ eucBall c r → |s - c.1| < ρ + w := by
      intro s t ht hst
      simp only [eucBall, sqDist, one_mul, mem_ofPred_eq] at hst
      exact (shadow_cross hr hρ hρ2 ht.1 ht.2 hst).trans_le (by gcongr; exact epsH_le_sqrt _ _ _)
    rcases le_or_gt c.1 0 with hc | hc
    · have hcρ : c.1 + ρ < 0 := by nlinarith
      refine ⟨-w, fun s hs t ht hst => ?_⟩
      have := abs_lt.mp (hshadow s t ht hst)
      exact ⟨by linarith [hs.1], by linarith⟩
    · have hcℓ : ℓ ≤ c.1 := by
        by_contra hcℓ
        exact hmiss ⟨hy, hc, by linarith⟩
      have hcρ : ℓ < c.1 - ρ := by nlinarith
      refine ⟨ℓ - w, fun s hs t ht hst => ?_⟩
      have := abs_lt.mp (hshadow s t ht hst)
      exact ⟨by linarith, by linarith [hs.2]⟩

/-- Free slices below `h₀ = ℓ²/(128r)`: for `0 < x < ℓ`, `0 < h ≤ ℓ²/(128r) ≤ H` and a triangle
inside `C₀`, `a(x,h) ≥ hℓ/4`. -/
theorem miss_aP_ge {C₀ U₀ : Set (ℝ × ℝ)} (hC₀ : MeasurableSet C₀) (hU₀ : IsOpen U₀) (hr : 0 < r)
    (hloc : ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ ℓ → 0 ≤ q.2 → q.2 ≤ H →
      (q ∈ U₀ ↔ q ∈ eucBall c r))
    (h0 : r ^ 2 < sqDist 1 (0, 0) c) (hℓc : r ^ 2 < sqDist 1 (ℓ, 0) c)
    (hmiss : ¬ (c.2 ^ 2 < r ^ 2 ∧ 0 < c.1 ∧ c.1 < ℓ)) {x : ℝ} (hx : 0 < x) (hxℓ : x < ℓ)
    (hh : 0 < h) (hh₀ : h ≤ ℓ ^ 2 / (128 * r)) (hH : h ≤ H) (hT : triP ℓ (x, h) ⊆ C₀) :
    ENNReal.ofReal (h * (ℓ / 4)) ≤ aP (C₀ \ U₀) ℓ (x, h) := by
  have hℓ : 0 < ℓ := hx.trans hxℓ
  set w := Real.sqrt (2 * r * h)
  obtain ⟨a, ha⟩ := miss_shadow (h := h) hr h0 hℓc hmiss
  set S := {s : ℝ | ∃ t ∈ Icc 0 h, ((s, t) : ℝ × ℝ) ∈ eucBall c r}
  have hS : ∀ s ∈ Icc 0 ℓ, s ∉ S → ∀ t ∈ Icc 0 h, ((s, t) : ℝ × ℝ) ∉ U₀ := by
    intro s hs hsS t ht htU
    exact hsS ⟨t, ht, (hloc (s, t) hs.1 hs.2 ht.1 (ht.2.trans hH)).1 htU⟩
  have hSw : volume (Icc 0 ℓ ∩ S) ≤ ENNReal.ofReal (2 * w) := by
    calc volume (Icc 0 ℓ ∩ S) ≤ volume (Icc a (a + 2 * w)) := by
          refine measure_mono fun s hs => ?_
          obtain ⟨t, ht, hst⟩ := hs.2
          exact ha s hs.1 t ht hst
      _ = ENNReal.ofReal (2 * w) := by rw [Real.volume_Icc, add_sub_cancel_left]
  have hw : w ≤ ℓ / 8 := by
    rw [show ℓ / 8 = Real.sqrt ((ℓ / 8) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ (by positivity)] at hh₀
    nlinarith
  refine le_trans ?_ (aP_ge_of_free_vol hC₀ hU₀.measurableSet hx hxℓ hh hT hS
    (by positivity) hSw)
  rw [ENNReal.ofReal_mul hh.le]
  gcongr
  linarith

end Miss

/-- `8 + ℓ · 8/h₀ + 8 (CK + 1)/√α₀ ≤ Bmiss r Δ CK (1 + ℓ^{-3/2})` for `h₀ = ℓ²/(128r)`,
`α₀ = ℓ³/(512r)` and `ℓ ≤ |Δ|`. -/
lemma miss_total_le {ℓ r Δ CK : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) (hℓΔ : ℓ ≤ |Δ|) (hCK : 0 ≤ CK) :
    8 + ℓ * (8 / (ℓ ^ 2 / (128 * r))) + 8 * (CK + 1) / Real.sqrt (ℓ ^ 3 / (512 * r)) ≤
      Bmiss r Δ CK * (1 + ℓ ^ (-(3 / 2 : ℝ))) := by
  set L := ℓ ^ (-(3 / 2 : ℝ))
  have hL : 0 ≤ L := Real.rpow_nonneg hℓ.le _
  -- `1/ℓ ≤ √|Δ| ℓ^{-3/2}`
  have h1 : ℓ ^ (-(1 : ℝ)) ≤ Real.sqrt |Δ| * L := by
    have := rpow_neg_le_mul hℓ hℓΔ (a := 1) (by norm_num)
    rwa [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at this
  have h1' : ℓ * (8 / (ℓ ^ 2 / (128 * r))) = 1024 * r * ℓ ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]
    field_simp
    ring
  -- `1/√α₀ = √(512 r) ℓ^{-3/2}`
  have h2 : 1 / Real.sqrt (ℓ ^ 3 / (512 * r)) = Real.sqrt (512 * r) * L := by
    have hs3 : Real.sqrt (ℓ ^ 3) * L = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hℓ.le, ← Real.rpow_add hℓ]
      norm_num
    have hpos : 0 < Real.sqrt (ℓ ^ 3 / (512 * r)) := Real.sqrt_pos.2 (by positivity)
    rw [div_eq_iff hpos.ne']
    calc 1 = Real.sqrt (ℓ ^ 3) * L := hs3.symm
      _ = Real.sqrt (ℓ ^ 3 / (512 * r) * (512 * r)) * L := by
          rw [div_mul_cancel₀ _ (by positivity)]
      _ = _ := by rw [Real.sqrt_mul (by positivity)]; ring
  have h2' : 8 * (CK + 1) / Real.sqrt (ℓ ^ 3 / (512 * r)) =
      8 * (CK + 1) * (Real.sqrt (512 * r) * L) := by
    rw [← h2, mul_one_div]
  rw [h1', h2']
  have hΔ := Real.sqrt_nonneg |Δ|
  have h512 := Real.sqrt_nonneg (512 * r)
  unfold Bmiss
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1024 * r),
    mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1024 * r) hΔ) hL,
    mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * (CK + 1)) h512) hL]

/-- Per-pair domination for a pair missing the disk. -/
theorem canon_miss_le {ℓ r H Δ CK : ℝ} {c : ℝ × ℝ} {C₀ U₀ : Set (ℝ × ℝ)} {n : ℕ} (hℓ : 0 < ℓ)
    (hC : Convex ℝ C₀) (hC₀ : MeasurableSet C₀) (h00 : ((0 : ℝ), (0 : ℝ)) ∈ C₀)
    (hℓ0 : (ℓ, (0 : ℝ)) ∈ C₀) (hU₀ : IsOpen U₀) (hball : eucBall c r ⊆ U₀) (hr : 0 < r)
    (h0 : r ^ 2 < sqDist 1 (0, 0) c) (hℓc : r ^ 2 < sqDist 1 (ℓ, 0) c)
    (hloc : ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ ℓ → 0 ≤ q.2 → q.2 ≤ H →
      (q ∈ U₀ ↔ q ∈ eucBall c r))
    (hDiam : DiamLE (C₀ \ U₀) Δ) (hLB : LayerBound (C₀ \ U₀) CK) (hCK : 0 ≤ CK) (hn : 4 ≤ n)
    (hmiss : ¬ (c.2 ^ 2 < r ^ 2 ∧ 0 < c.1 ∧ c.1 < ℓ)) (hH : ℓ ^ 2 / (128 * r) ≤ H) :
    ((n - 2 : ℕ) : ℝ≥0∞) *
        ∫⁻ q in lensP ℓ ∩ (C₀ \ U₀) ∩ {q | 0 < q.2}, (1 - aP (C₀ \ U₀) ℓ q) ^ (n - 3) ≤
      ENNReal.ofReal (Bmiss r Δ CK * (1 + ℓ ^ (-(3 / 2 : ℝ)))) := by
  set K₀ := C₀ \ U₀ with hK₀
  set h₀ := ℓ ^ 2 / (128 * r) with hh₀def
  set α := ℓ ^ 3 / (512 * r) with hαdef
  have hh₀ : 0 < h₀ := by positivity
  have hα : 0 < α := by positivity
  have hKm : MeasurableSet K₀ := hC₀.diff hU₀.measurableSet
  have hKc : K₀ᶜ.Nonempty := ⟨c, fun hc => hc.2 (hball (by
    show sqDist 1 c c < r ^ 2
    rw [sqDist_self]
    positivity))⟩
  -- the base points lie in `K₀`, so `ℓ ≤ |Δ|`
  have h00K : ((0 : ℝ), (0 : ℝ)) ∈ K₀ := ⟨h00, fun hU =>
    (hloc _ le_rfl hℓ.le le_rfl (hh₀.le.trans hH)).1 hU |>.not_ge h0.le⟩
  have hℓ0K : (ℓ, (0 : ℝ)) ∈ K₀ := ⟨hℓ0, fun hU =>
    (hloc _ hℓ.le le_rfl le_rfl (hh₀.le.trans hH)).1 hU |>.not_ge hℓc.le⟩
  have hℓΔ : ℓ ≤ |Δ| := by
    have := hDiam _ h00K _ hℓ0K
    simp only [sqDist, one_mul, sub_self, zero_sub, even_two, Even.neg_pow] at this
    simpa [abs_of_pos hℓ] using sq_le_sq.mp (by linarith : ℓ ^ 2 ≤ Δ ^ 2)
  have hvol : volume (Ioo 0 ℓ) ≤ ENNReal.ofReal ℓ := by rw [Real.volume_Ioo, sub_zero]
  -- common facts on the domain
  have hdom : ∀ q ∈ lensP ℓ ∩ K₀ ∩ {q | 0 < q.2},
      0 < q.1 ∧ q.1 < ℓ ∧ 0 < q.2 ∧ triP ℓ q ⊆ C₀ := fun q hq =>
    ⟨(lensP_bounds hℓ hq.1.1).1, (lensP_bounds hℓ hq.1.1).2.1, hq.2,
      triP_subset hC h00 hℓ0 hq.1.2.1⟩
  have hlow : ∀ q ∈ lensP ℓ ∩ K₀ ∩ {q | 0 < q.2}, q.2 ≤ h₀ →
      ENNReal.ofReal (q.2 * (ℓ / 4)) ≤ aP K₀ ℓ q := by
    rintro ⟨x, h⟩ hq hqh
    obtain ⟨hx, hxℓ, hh, hT⟩ := hdom _ hq
    exact miss_aP_ge hC₀ hU₀ hr hloc h0 hℓc hmiss hx hxℓ hh hqh (hqh.trans hH) hT
  -- split at height `h₀`
  refine (mul_setLIntegral_le_union _ _ (R₁ := {q | q ∈ lensP ℓ ∩ K₀ ∩ {q | 0 < q.2} ∧ q.2 ≤ h₀})
    (R₂ := {q | q ∈ lensP ℓ ∩ K₀ ∩ {q | 0 < q.2} ∧ h₀ < q.2}) fun q hq =>
      (le_or_gt q.2 h₀).imp (fun h => ⟨hq, h⟩) fun h => ⟨hq, h⟩).trans ?_
  have hA : ((n - 2 : ℕ) : ℝ≥0∞) *
      ∫⁻ q in {q | q ∈ lensP ℓ ∩ K₀ ∩ {q | 0 < q.2} ∧ q.2 ≤ h₀}, (1 - aP K₀ ℓ q) ^ (n - 3) ≤
      ENNReal.ofReal ℓ * ENNReal.ofReal (2 / (ℓ / 4)) :=
    region_strip_le hn (a := aP K₀ ℓ) (by positivity) hvol
      (fun q hq => ⟨⟨(hdom q hq.1).1, (hdom q hq.1).2.1⟩, (hdom q hq.1).2.2.1⟩)
      fun q hq => hlow q hq.1 hq.2
  have hB : ((n - 2 : ℕ) : ℝ≥0∞) *
      ∫⁻ q in {q | q ∈ lensP ℓ ∩ K₀ ∩ {q | 0 < q.2} ∧ h₀ < q.2}, (1 - aP K₀ ℓ q) ^ (n - 3) ≤
      ENNReal.ofReal ℓ * ENNReal.ofReal (8 / h₀) +
        ENNReal.ofReal (8 * (CK + 1) / Real.sqrt α) := by
    refine region_high_le hLB hCK hKm hKc hα hh₀ hn hvol (a := aP K₀ ℓ)
      (fun q hq => hq.1.1.2) (fun q hq => hq.2)
      (fun q hq _ => ⟨(hdom q hq.1).1, (hdom q hq.1).2.1⟩) ?_
    rintro ⟨x, h⟩ ⟨hq, hqh⟩
    obtain ⟨hx, hxℓ, hh, hT⟩ := hdom _ hq
    refine ⟨?_, aP_ge_sector hℓ hq.1.1 hh⟩
    -- `a(x,h) ≥ a(x,h₀) ≥ h₀ ℓ/4 = α₀`
    have hT₀ : triP ℓ (x, h₀) ⊆ C₀ := (triP_mono hx hxℓ hh₀ hqh.le).trans hT
    calc ENNReal.ofReal α = ENNReal.ofReal (h₀ * (ℓ / 4)) := by
          congr 1; rw [hαdef, hh₀def]; field_simp; ring
      _ ≤ aP K₀ ℓ (x, h₀) :=
          miss_aP_ge hC₀ hU₀ hr hloc h0 hℓc hmiss hx hxℓ hh₀ le_rfl hH hT₀
      _ ≤ aP K₀ ℓ (x, h) := aP_mono hx hxℓ hh₀ hqh.le
  refine (add_le_add hA hB).trans (le_of_eq_of_le ?_
    (ENNReal.ofReal_le_ofReal (miss_total_le hℓ hr hℓΔ hCK)))
  rw [← ENNReal.ofReal_mul hℓ.le, ← ENNReal.ofReal_mul hℓ.le,
    show ℓ * (2 / (ℓ / 4)) = 8 by field_simp; ring, ← add_assoc,
    ← ENNReal.ofReal_add (by norm_num) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

end KHoles
