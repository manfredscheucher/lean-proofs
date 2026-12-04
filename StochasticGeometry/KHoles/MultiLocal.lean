/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.CanonBound

/-!
# Several disks: thin and fat pairs (locality)

Subsection "Several disks" of the follow-up paper on holes in random point sets (in preparation)
(the shadow lemma, part (d), and the classification into thin and fat pairs), in the frame of a
pair: base points `(0,0)`, `(ℓ,0)` outside the closed disks `eucCBall (c i) (r i)`, the disks
separated by `(r i + r j + 4δ)² ≤ |c i - c j|²` (`i ≠ j`) and `δ ≤ r i`, i.e.
`δ ≤ δ* = min(d*/4, min r)`.

* `sixteen_sq_le_sqDist_of_sep`: points of two separated closed disks are `4δ` apart;
* `not_mem_axis_of_not_cross`: a disk that does not cross the base segment (in the sense of
  `thr`) misses it;
* `mem_axis_iff_of_cross`: a crossing disk meets the axis in its chord `(c.1 - ρ, c.1 + ρ)`,
  which lies in `(0, ℓ)`;
* `chord_order`: chords of two crossing disks are `4δ` apart;
* `thin_or_fat`: either some disk `i` agrees with `⋃ⱼ Uⱼ` on the box `[0,ℓ] × [-δ,δ]` and
  `thr (r i) (c i) ℓ ≤ δ` (thin pairs, so `canon_bound_le` applies with `H = δ`), or there is a
  free piece `[u, u + δ] ⊆ [0, ℓ]` of the base segment outside all disks (fat pairs).
-/

open Set

namespace KHoles

/-- Points of two closed disks with `(ri + rj + 4δ)² ≤ |ci - cj|²` are at distance `≥ 4δ`. -/
lemma sixteen_sq_le_sqDist_of_sep {ci cj P Q : ℝ × ℝ} {ri rj δ : ℝ} (hri : 0 ≤ ri)
    (hrj : 0 ≤ rj) (hδ : 0 ≤ δ) (hsep : (ri + rj + 4 * δ) ^ 2 ≤ sqDist 1 ci cj)
    (hP : sqDist 1 P ci ≤ ri ^ 2) (hQ : sqDist 1 Q cj ≤ rj ^ 2) :
    16 * δ ^ 2 ≤ sqDist 1 P Q := by
  have h1 : ri + rj + 4 * δ ≤ eucDist ci cj := by
    have := Real.sqrt_le_sqrt hsep
    rwa [Real.sqrt_sq (by positivity)] at this
  have h2 : eucDist ci P ≤ ri := by
    have := Real.sqrt_le_sqrt hP
    rwa [Real.sqrt_sq hri, ← eucDist, eucDist_comm] at this
  have h3 : eucDist Q cj ≤ rj := by
    have := Real.sqrt_le_sqrt hQ
    rwa [Real.sqrt_sq hrj, ← eucDist] at this
  have h4 := eucDist_triangle ci P cj
  have h5 := eucDist_triangle P Q cj
  have h6 : 4 * δ ≤ eucDist P Q := by linarith
  rw [← eucDist_sq]
  nlinarith

section Axis

variable {c : ℝ × ℝ} {r ℓ : ℝ}

/-- A disk that does not cross the base segment (in the sense of `thr`) misses it, provided
both base points lie outside the closed disk. -/
lemma not_mem_axis_of_not_cross (h0 : r ^ 2 < sqDist 1 (0, 0) c)
    (hℓc : r ^ 2 < sqDist 1 (ℓ, 0) c) (hnc : ¬ (c.2 ^ 2 < r ^ 2 ∧ 0 < c.1 ∧ c.1 < ℓ))
    {s : ℝ} (hs : s ∈ Icc 0 ℓ) : ((s, 0) : ℝ × ℝ) ∉ eucBall c r := by
  rw [mem_eucBall, not_lt]
  simp only [sqDist, one_mul] at h0 hℓc ⊢
  rcases le_or_gt (r ^ 2) (c.2 ^ 2) with hy | hy
  · nlinarith [sq_nonneg (s - c.1)]
  · rcases le_or_gt c.1 0 with hc | hc
    · nlinarith [hs.1]
    · have hcℓ : ℓ ≤ c.1 := by
        by_contra h
        exact hnc ⟨hy, hc, by linarith⟩
      nlinarith [hs.2]

/-- A crossing disk: the half chord `ρ = √(r² - c.2²)` satisfies `0 < ρ ≤ r`, the chord
`(c.1 - ρ, c.1 + ρ)` lies in `(0, ℓ)`, and it is the trace of the disk on the axis. -/
lemma mem_axis_iff_of_cross (hr : 0 < r) (h0 : r ^ 2 < sqDist 1 (0, 0) c)
    (hℓc : r ^ 2 < sqDist 1 (ℓ, 0) c) (hcr : c.2 ^ 2 < r ^ 2 ∧ 0 < c.1 ∧ c.1 < ℓ) :
    0 < Real.sqrt (r ^ 2 - c.2 ^ 2) ∧ Real.sqrt (r ^ 2 - c.2 ^ 2) ≤ r ∧
      Real.sqrt (r ^ 2 - c.2 ^ 2) < c.1 ∧ c.1 + Real.sqrt (r ^ 2 - c.2 ^ 2) < ℓ ∧
      ∀ s : ℝ, ((s, 0) : ℝ × ℝ) ∈ eucBall c r ↔
        c.1 - Real.sqrt (r ^ 2 - c.2 ^ 2) < s ∧ s < c.1 + Real.sqrt (r ^ 2 - c.2 ^ 2) := by
  obtain ⟨hy, hc1, hcℓ⟩ := hcr
  set ρ := Real.sqrt (r ^ 2 - c.2 ^ 2) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  have hρ2 : ρ ^ 2 = r ^ 2 - c.2 ^ 2 := Real.sq_sqrt (by linarith)
  simp only [sqDist, one_mul] at h0 hℓc
  refine ⟨hρ, by nlinarith, by nlinarith, by nlinarith, fun s => ?_⟩
  rw [mem_eucBall]
  simp only [sqDist, one_mul]
  constructor
  · intro h
    have h' : (s - c.1) ^ 2 < ρ ^ 2 := by nlinarith
    have := abs_lt.1 (abs_lt_of_sq_lt_sq h' hρ.le)
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨h1, h2⟩
    nlinarith

end Axis

/-- Chords of two separated crossing disks: if the chord of `ci` starts first, the chord of
`cj` starts at least `4δ` after the end of the chord of `ci`. -/
lemma chord_order {ci cj : ℝ × ℝ} {ri rj ℓ δ : ℝ} (hri : 0 < ri) (hrj : 0 < rj) (hδ : 0 < δ)
    (hsep : (ri + rj + 4 * δ) ^ 2 ≤ sqDist 1 ci cj)
    (hi0 : ri ^ 2 < sqDist 1 (0, 0) ci) (hiℓ : ri ^ 2 < sqDist 1 (ℓ, 0) ci)
    (hj0 : rj ^ 2 < sqDist 1 (0, 0) cj) (hjℓ : rj ^ 2 < sqDist 1 (ℓ, 0) cj)
    (hci : ci.2 ^ 2 < ri ^ 2 ∧ 0 < ci.1 ∧ ci.1 < ℓ) (hcj : cj.2 ^ 2 < rj ^ 2 ∧ 0 < cj.1 ∧ cj.1 < ℓ)
    (hle : ci.1 - Real.sqrt (ri ^ 2 - ci.2 ^ 2) ≤ cj.1 - Real.sqrt (rj ^ 2 - cj.2 ^ 2)) :
    ci.1 + Real.sqrt (ri ^ 2 - ci.2 ^ 2) + 4 * δ ≤ cj.1 - Real.sqrt (rj ^ 2 - cj.2 ^ 2) := by
  obtain ⟨hρi, -, -, -, hmi⟩ := mem_axis_iff_of_cross hri hi0 hiℓ hci
  obtain ⟨hρj, -, -, -, hmj⟩ := mem_axis_iff_of_cross hrj hj0 hjℓ hcj
  set ρi := Real.sqrt (ri ^ 2 - ci.2 ^ 2) with hρidef
  set ρj := Real.sqrt (rj ^ 2 - cj.2 ^ 2) with hρjdef
  have hρi2 : ρi ^ 2 = ri ^ 2 - ci.2 ^ 2 := Real.sq_sqrt (by linarith [hci.1])
  have hρj2 : ρj ^ 2 = rj ^ 2 - cj.2 ^ 2 := Real.sq_sqrt (by linarith [hcj.1])
  by_contra hlt
  push Not at hlt
  rcases le_or_gt (ci.1 + ρi) (cj.1 - ρj) with hge | hlt'
  · -- the chord ends `(ci.1 + ρi, 0)`, `(cj.1 - ρj, 0)` are closer than `4δ`
    have h := sixteen_sq_le_sqDist_of_sep (P := (ci.1 + ρi, 0)) (Q := (cj.1 - ρj, 0)) hri.le
      hrj.le hδ.le hsep (by simp only [sqDist, one_mul]; nlinarith)
      (by simp only [sqDist, one_mul]; nlinarith)
    simp only [sqDist, one_mul] at h
    nlinarith
  · -- the chords overlap: a common point of both open disks
    set m := (cj.1 - ρj + min (ci.1 + ρi) (cj.1 + ρj)) / 2 with hm
    have hm1 : cj.1 - ρj < m := by
      have : cj.1 - ρj < min (ci.1 + ρi) (cj.1 + ρj) := lt_min hlt' (by linarith)
      linarith
    have hm2 : m < min (ci.1 + ρi) (cj.1 + ρj) := by
      have : cj.1 - ρj < min (ci.1 + ρi) (cj.1 + ρj) := lt_min hlt' (by linarith)
      linarith
    have hmi' := (hmi m).2 ⟨by linarith, hm2.trans_le (min_le_left _ _)⟩
    have hmj' := (hmj m).2 ⟨hm1, hm2.trans_le (min_le_right _ _)⟩
    have h := sixteen_sq_le_sqDist_of_sep hri.le hrj.le hδ.le hsep hmi'.le hmj'.le
    rw [sqDist_self] at h
    nlinarith

section Classify

variable {ι : Type*} {c : ι → ℝ × ℝ} {r : ι → ℝ} {ℓ δ : ℝ}

/-- **Thin or fat.** Either some disk `i` agrees with `⋃ⱼ Uⱼ` on the box `[0,ℓ] × [-δ,δ]` and
`thr (r i) (c i) ℓ ≤ δ` (thin pairs), or a piece `[u, u + δ] ⊆ [0, ℓ]` of the base segment
misses all disks (fat pairs). -/
theorem thin_or_fat [Fintype ι] [Nonempty ι] (hr : ∀ i, 0 < r i) (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hδr : ∀ i, δ ≤ r i)
    (hsep : ∀ i j, i ≠ j → (r i + r j + 4 * δ) ^ 2 ≤ sqDist 1 (c i) (c j))
    (h0 : ∀ i, r i ^ 2 < sqDist 1 (0, 0) (c i)) (hℓc : ∀ i, r i ^ 2 < sqDist 1 (ℓ, 0) (c i)) :
    (∃ i, thr (r i) (c i) ℓ ≤ δ ∧ ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ ℓ → |q.2| ≤ δ →
        (q ∈ ⋃ j, eucBall (c j) (r j) ↔ q ∈ eucBall (c i) (r i))) ∨
      ∃ u, 0 ≤ u ∧ u + δ ≤ ℓ ∧
        ∀ s ∈ Icc u (u + δ), ∀ j, ((s, 0) : ℝ × ℝ) ∉ eucBall (c j) (r j) := by
  classical
  set cr : ι → Prop := fun i => (c i).2 ^ 2 < r i ^ 2 ∧ 0 < (c i).1 ∧ (c i).1 < ℓ with hcr
  set ρ : ι → ℝ := fun i => Real.sqrt (r i ^ 2 - (c i).2 ^ 2) with hρ
  -- free pieces
  have hfree0 : (∀ j, cr j → δ ≤ (c j).1 - ρ j) → δ ≤ ℓ →
      ∃ u, 0 ≤ u ∧ u + δ ≤ ℓ ∧
        ∀ s ∈ Icc u (u + δ), ∀ j, ((s, 0) : ℝ × ℝ) ∉ eucBall (c j) (r j) := by
    intro hj hδℓ
    refine ⟨0, le_rfl, by linarith, fun s hs j => ?_⟩
    rw [zero_add] at hs
    by_cases hcj : cr j
    · rw [(mem_axis_iff_of_cross (hr j) (h0 j) (hℓc j) hcj).2.2.2.2]
      intro h
      linarith [hj j hcj, h.1, hs.2]
    · exact not_mem_axis_of_not_cross (h0 j) (hℓc j) hcj ⟨hs.1, hs.2.trans hδℓ⟩
  -- the box `[0,ℓ] × [-δ,δ]` as a hypothesis on `q`
  set box : ℝ × ℝ → Prop := fun q => 0 ≤ q.1 ∧ q.1 ≤ ℓ ∧ |q.2| ≤ δ with hbox
  by_cases hex : ∃ i, cr i
  · -- the crossing disk whose chord starts first
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter cr) (fun j => (c j).1 - ρ j)
      (by obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩)
    have hci : cr i := (Finset.mem_filter.1 hi).2
    have hmin' : ∀ j, cr j → (c i).1 - ρ i ≤ (c j).1 - ρ j := fun j hj =>
      hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
    obtain ⟨hρi, hρir, hρc, hcρ, hmi⟩ := mem_axis_iff_of_cross (hr i) (h0 i) (hℓc i) hci
    have hord : ∀ j, j ≠ i → cr j → (c i).1 + ρ i + 4 * δ ≤ (c j).1 - ρ j := fun j hji hj =>
      chord_order (hr i) (hr j) hδ (hsep i j hji.symm) (h0 i) (hℓc i) (h0 j) (hℓc j) hci hj
        (hmin' j hj)
    rcases le_or_gt δ ((c i).1 - ρ i) with h1 | h1
    · -- the first piece is long
      exact Or.inr (hfree0 (fun j hj => h1.trans (hmin' j hj)) (by linarith))
    by_cases h2 : δ ≤ ℓ - ((c i).1 + ρ i) ∨ ∃ j, j ≠ i ∧ cr j
    · -- the piece after the chord of `i` is long
      refine Or.inr ⟨(c i).1 + ρ i, by linarith, ?_, fun s hs j => ?_⟩
      · rcases h2 with h2 | ⟨j, hji, hj⟩
        · linarith
        · have := hord j hji hj
          have := (mem_axis_iff_of_cross (hr j) (h0 j) (hℓc j) hj).2.2.2.1
          have := (mem_axis_iff_of_cross (hr j) (h0 j) (hℓc j) hj).1
          linarith
      · by_cases hcj : cr j
        · rw [(mem_axis_iff_of_cross (hr j) (h0 j) (hℓc j) hcj).2.2.2.2]
          rintro ⟨hj1, hj2⟩
          by_cases hji : j = i
          · subst hji
            linarith [hs.1]
          · linarith [hord j hji hcj, hs.2]
        · refine not_mem_axis_of_not_cross (h0 j) (hℓc j) hcj ⟨by linarith [hs.1], ?_⟩
          rcases h2 with h2 | ⟨k, hki, hk⟩
          · linarith [hs.2]
          · linarith [hs.2, hord k hki hk,
              (mem_axis_iff_of_cross (hr k) (h0 k) (hℓc k) hk).2.2.2.1,
              (mem_axis_iff_of_cross (hr k) (h0 k) (hℓc k) hk).1]
    · -- thin crossing pair: both pieces shorter than `δ`
      push Not at h2
      obtain ⟨h2, -⟩ := h2
      refine Or.inl ⟨i, ?_, fun q hq1 hq2 hq3 => ⟨fun hq => ?_, fun hq => mem_iUnion.2 ⟨i, hq⟩⟩⟩
      · rw [thr, if_pos hci]
        have hL : 0 ≤ max ((c i).1 - ρ i) (ℓ - (c i).1 - ρ i) := le_max_of_le_left (by linarith)
        have hLδ : max ((c i).1 - ρ i) (ℓ - (c i).1 - ρ i) ≤ δ :=
          max_le (by linarith) (by linarith)
        have hri := hr i
        unfold hgt
        refine max_le ?_ ?_
        · rw [div_le_iff₀ (by positivity)]
          nlinarith [hδr i, mul_le_mul hLδ hLδ hL hδ.le]
        · rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul hρir hLδ hL hri.le, hδr i]
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
        by_cases hji : j = i
        · exact hji ▸ hj
        exfalso
        -- the point of the closed disk `i` on the axis nearest to `q`
        set P : ℝ × ℝ := (max ((c i).1 - ρ i) (min q.1 ((c i).1 + ρ i)), 0) with hP
        have hρ2 : ρ i ^ 2 = r i ^ 2 - (c i).2 ^ 2 := Real.sq_sqrt (by linarith [hci.1])
        have hPi : sqDist 1 P (c i) ≤ r i ^ 2 := by
          have hP1 : |P.1 - (c i).1| ≤ ρ i := by
            rw [abs_le]
            constructor
            · have := le_max_left ((c i).1 - ρ i) (min q.1 ((c i).1 + ρ i)); simp only [hP]
              linarith
            · simp only [hP]
              have := min_le_right q.1 ((c i).1 + ρ i)
              have : max ((c i).1 - ρ i) (min q.1 ((c i).1 + ρ i)) ≤ (c i).1 + ρ i :=
                max_le (by linarith) this
              linarith
          simp only [sqDist, one_mul, hP, zero_sub, even_two, Even.neg_pow] at hP1 ⊢
          have := sq_le_sq' (abs_le.1 hP1).1 (abs_le.1 hP1).2
          linarith
        have hqP : sqDist 1 P q < 16 * δ ^ 2 := by
          have hd : |P.1 - q.1| ≤ δ := by
            rw [abs_le]
            simp only [hP]
            constructor
            · have := le_max_right ((c i).1 - ρ i) (min q.1 ((c i).1 + ρ i))
              rcases le_total q.1 ((c i).1 + ρ i) with h | h
              · rw [min_eq_left h] at this ⊢; linarith
              · rw [min_eq_right h] at this ⊢; linarith
            · rcases le_total ((c i).1 - ρ i) (min q.1 ((c i).1 + ρ i)) with h | h
              · rw [max_eq_right h]; linarith [min_le_left q.1 ((c i).1 + ρ i)]
              · rw [max_eq_left h]; linarith
          have h1' := sq_le_sq' (abs_le.1 hd).1 (abs_le.1 hd).2
          have h2' := sq_le_sq' (abs_le.1 hq3).1 (abs_le.1 hq3).2
          simp only [sqDist, one_mul, hP]
          nlinarith
        have := sixteen_sq_le_sqDist_of_sep (hr i).le (hr j).le hδ.le (hsep i j (Ne.symm hji))
          hPi (le_of_lt hj)
        linarith
  · -- no disk crosses the base segment
    push Not at hex
    rcases le_or_gt δ ℓ with hδℓ | hδℓ
    · exact Or.inr (hfree0 (fun j hj => absurd hj (hex j)) hδℓ)
    · -- thin missing pair: at most one disk meets the box
      have hthr : ∀ i, thr (r i) (c i) ℓ ≤ δ := fun i => by
        rw [thr, if_neg (hex i)]
        have hri := hr i
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hδr i, mul_le_mul hδℓ.le hδℓ.le hℓ.le hδ.le]
      have huniq : ∀ i j (q q' : ℝ × ℝ), box q → box q' → q ∈ eucBall (c i) (r i) →
          q' ∈ eucBall (c j) (r j) → i = j := by
        intro i j q q' hq hq' hqi hqj
        by_contra hij
        have h := sixteen_sq_le_sqDist_of_sep (hr i).le (hr j).le hδ.le (hsep i j hij)
          (le_of_lt hqi) (le_of_lt hqj)
        have h1 : |q.1 - q'.1| ≤ δ := by
          rw [abs_le]; constructor <;> linarith [hq.1, hq.2.1, hq'.1, hq'.2.1]
        have h2 : |q.2 - q'.2| ≤ 2 * δ := by
          have := abs_sub q.2 q'.2
          linarith [hq.2.2, hq'.2.2]
        have h1' := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
        have h2' := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
        simp only [sqDist, one_mul] at h
        nlinarith
      by_cases hmeet : ∃ i, ∃ q, box q ∧ q ∈ eucBall (c i) (r i)
      · obtain ⟨i, q₀, hq₀, hq₀i⟩ := hmeet
        refine Or.inl ⟨i, hthr i, fun q hq1 hq2 hq3 =>
          ⟨fun hq => ?_, fun hq => mem_iUnion.2 ⟨i, hq⟩⟩⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 hq
        rwa [huniq i j q₀ q hq₀ ⟨hq1, hq2, hq3⟩ hq₀i hj]
      · push Not at hmeet
        obtain ⟨i⟩ := (inferInstance : Nonempty ι)
        refine Or.inl ⟨i, hthr i, fun q hq1 hq2 hq3 => ⟨fun hq => ?_, fun hq => ?_⟩⟩
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
          exact absurd hj (hmeet j q ⟨hq1, hq2, hq3⟩)
        · exact absurd hq (hmeet i q ⟨hq1, hq2, hq3⟩)

end Classify

end KHoles
