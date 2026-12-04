/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.NcDefs
import KHoles.DistLaw

/-!
# k-holes near a hole: the geometric claim

The geometric part of the proof of the proposition on k-holes near a hole in the follow-up paper on
holes in random point sets (in preparation). Let `U` be the open disk of radius `r` centered at `0`,
let `0 < δ ≤ r / 2`, and let `X` be a finite set of points in the annulus `r ≤ |x| ≤ r + δ` with
pairwise distances at least `d₀ > 0`. Put `τ = 6 r δ / d₀²`.

* `near_point_of_mem_convexHull`: every point `y` of `conv X` outside `U` lies within distance
  `3 r τ` of a point of `X`. Writing `y = ∑ λₓ x`, the identity
  `|y|² = ∑ λₓ |x|² - ½ ∑ₓ ∑ₓ' λₓ λₓ' |x - x'|²` gives `1 - ∑ λₓ² ≤ τ`, so the largest weight
  satisfies `λⱼ ≥ ∑ λₓ² ≥ 1 - τ`, and by Cauchy-Schwarz
  `|y - xⱼ|² ≤ (1 - λⱼ)² (2 (r + δ))² ≤ (3 r τ)²`.
* `convexIndependent_of_sep`: if moreover `3 r τ < d₀`, the points are in convex position.
* `exists_near_of_mem_convexHull_range`, `convexHull_diff_eucBall_subset` and
  `volume_convexHull_diff_ball_le`: `conv q \ U` is covered by the `k` disks of radius `3 r τ`
  around the points, so its area is at most `k π (3 r τ)²`.

All distances are Euclidean, expressed through the squared distance `sqDist 1`.
-/

open MeasureTheory Set Finset
open scoped ENNReal

namespace KHoles

/-! ### Elementary inequalities -/

/-- Weighted Cauchy-Schwarz: `(∑ w a)² ≤ (∑ w) (∑ w a²)` for nonnegative weights. -/
lemma sq_sum_mul_le {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (a : ι → ℝ) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * a i ^ 2 :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul s hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    (fun i _ => by ring_nf; rfl)

/-- `|a - b|² ≤ 2 |a|² + 2 |b|²`. -/
lemma sqDist_le_two_mul (a b : ℝ × ℝ) :
    sqDist 1 a b ≤ 2 * sqDist 1 a 0 + 2 * sqDist 1 b 0 := by
  simp only [sqDist, Prod.fst_zero, Prod.snd_zero]
  nlinarith [sq_nonneg (a.1 + b.1), sq_nonneg (a.2 + b.2)]

/-- The double-sum identity
`∑ₓ ∑ₓ' λₓ λₓ' |x - x'|² = 2 ∑ λₓ |x|² - 2 |∑ λₓ x|²` for weights of sum one. -/
lemma double_sum_sqDist (s : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) (hw1 : ∑ x ∈ s, w x = 1) :
    ∑ x ∈ s, ∑ x' ∈ s, w x * w x' * sqDist 1 x x' =
      2 * ∑ x ∈ s, w x * sqDist 1 x 0 - 2 * sqDist 1 (∑ x ∈ s, w x • x) 0 := by
  have h : ∀ x x' : ℝ × ℝ, w x * w x' * sqDist 1 x x' =
      w x * sqDist 1 x 0 * w x' + w x' * sqDist 1 x' 0 * w x
        - 2 * (w x * x.1) * (w x' * x'.1) - 2 * (w x * x.2) * (w x' * x'.2) := by
    intro x x'; simp only [sqDist, Prod.fst_zero, Prod.snd_zero]; ring
  simp_rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hw1]
  simp only [← mul_sum, hw1, sqDist, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero]
  ring

/-! ### The convex-combination claim -/

/-- The claim in the proof of the proposition on k-holes near a hole: a point of `conv X` outside
the open disk of radius `r` lies within distance `3 r τ` (`τ = 6 r δ / d₀²`) of a point of `X`. -/
theorem near_point_of_mem_convexHull {r δ d₀ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδr : δ ≤ r / 2)
    (hd₀ : 0 < d₀) {X : Finset (ℝ × ℝ)}
    (hX : ∀ x ∈ X, r ^ 2 ≤ sqDist 1 x 0 ∧ sqDist 1 x 0 ≤ (r + δ) ^ 2)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → d₀ ^ 2 ≤ sqDist 1 x y)
    {y : ℝ × ℝ} (hy : y ∈ convexHull ℝ (X : Set (ℝ × ℝ))) (hyr : r ^ 2 ≤ sqDist 1 y 0) :
    ∃ x ∈ X, sqDist 1 y x ≤ (3 * r * (6 * r * δ / d₀ ^ 2)) ^ 2 := by
  classical
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hy
  set τ := 6 * r * δ / d₀ ^ 2 with hτ
  have hτ0 : 0 ≤ τ := by positivity
  -- `1 - ∑ λₓ² ≤ τ` from the double-sum identity
  have hupper : ∑ x ∈ X, w x * sqDist 1 x 0 ≤ (r + δ) ^ 2 :=
    calc ∑ x ∈ X, w x * sqDist 1 x 0 ≤ ∑ x ∈ X, w x * (r + δ) ^ 2 :=
          sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hX x hx).2 (hw0 x hx)
      _ = (r + δ) ^ 2 := by rw [← sum_mul, hw1, one_mul]
  have hlower : d₀ ^ 2 * (1 - ∑ x ∈ X, w x ^ 2) ≤
      ∑ x ∈ X, ∑ x' ∈ X, w x * w x' * sqDist 1 x x' := by
    have hterm : ∀ x ∈ X, ∀ x' ∈ X, w x * w x' * d₀ ^ 2 - (if x = x' then w x * w x' * d₀ ^ 2
        else 0) ≤ w x * w x' * sqDist 1 x x' := by
      intro x hx x' hx'
      by_cases hxx : x = x'
      · subst hxx; simp
      · rw [if_neg hxx, sub_zero]
        exact mul_le_mul_of_nonneg_left (hsep x hx x' hx' hxx)
          (mul_nonneg (hw0 x hx) (hw0 x' hx'))
    refine le_trans (le_of_eq ?_) (sum_le_sum fun x hx => sum_le_sum fun x' hx' =>
      hterm x hx x' hx')
    have e1 : ∑ x ∈ X, ∑ x' ∈ X, (w x * w x' * d₀ ^ 2 -
        if x = x' then w x * w x' * d₀ ^ 2 else 0) =
        ∑ x ∈ X, (w x * d₀ ^ 2 - w x * w x * d₀ ^ 2) :=
      sum_congr rfl fun x hx => by
        rw [sum_sub_distrib, sum_ite_eq, if_pos hx, ← sum_mul, ← mul_sum, hw1, mul_one]
    rw [e1, sum_sub_distrib, ← sum_mul, hw1, mul_sub, mul_one, mul_sum, one_mul]
    exact congrArg _ (sum_congr rfl fun x _ => by ring)
  have hS : 1 - ∑ x ∈ X, w x ^ 2 ≤ τ := by
    rw [double_sum_sqDist X w hw1] at hlower
    rw [hτ, le_div_iff₀ (by positivity)]
    nlinarith
  -- the largest weight
  have hne : X.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hw1
  obtain ⟨j, hjX, hjmax⟩ := X.exists_max_image w hne
  have hS2 : ∑ x ∈ X, w x ^ 2 ≤ w j :=
    calc ∑ x ∈ X, w x ^ 2 ≤ ∑ x ∈ X, w x * w j :=
          sum_le_sum fun x hx => by rw [sq]; exact mul_le_mul_of_nonneg_left (hjmax x hx) (hw0 x hx)
      _ = w j := by rw [← sum_mul, hw1, one_mul]
  have hwj1 : w j ≤ 1 := hw1 ▸ single_le_sum hw0 hjX
  refine ⟨j, hjX, ?_⟩
  -- Cauchy-Schwarz over `X \ {j}`
  have hc1 : (∑ x ∈ X, w x • x).1 - j.1 = ∑ x ∈ X.erase j, w x * (x.1 - j.1) := by
    rw [sum_erase _ (by simp), Prod.fst_sum]
    simp only [Prod.smul_fst, smul_eq_mul, mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul]
  have hc2 : (∑ x ∈ X, w x • x).2 - j.2 = ∑ x ∈ X.erase j, w x * (x.2 - j.2) := by
    rw [sum_erase _ (by simp), Prod.snd_sum]
    simp only [Prod.smul_snd, smul_eq_mul, mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul]
  have hE : ∑ x ∈ X.erase j, w x = 1 - w j := by rw [sum_erase_eq_sub hjX, hw1]
  have hw0' : ∀ x ∈ X.erase j, 0 ≤ w x := fun x hx => hw0 x (mem_of_mem_erase hx)
  have hd : sqDist 1 (∑ x ∈ X, w x • x) j ≤
      (1 - w j) * ∑ x ∈ X.erase j, w x * sqDist 1 x j := by
    have h1 := sq_sum_mul_le _ hw0' (fun x => x.1 - j.1)
    have h2 := sq_sum_mul_le _ hw0' (fun x => x.2 - j.2)
    rw [← hc1, hE] at h1
    rw [← hc2, hE] at h2
    have hsplit : ∑ x ∈ X.erase j, w x * sqDist 1 x j =
        ∑ x ∈ X.erase j, w x * (x.1 - j.1) ^ 2 + ∑ x ∈ X.erase j, w x * (x.2 - j.2) ^ 2 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by simp only [sqDist]; ring
    rw [hsplit, mul_add]
    simp only [sqDist, one_mul]
    linarith
  have hd2 : ∑ x ∈ X.erase j, w x * sqDist 1 x j ≤ (1 - w j) * (4 * (r + δ) ^ 2) := by
    rw [← hE, sum_mul]
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hw0' x hx)
    have := sqDist_le_two_mul x j
    linarith [(hX x (mem_of_mem_erase hx)).2, (hX j hjX).2]
  have h1w : 0 ≤ 1 - w j := by linarith
  have h1wτ : 1 - w j ≤ τ := by linarith
  have hrδ : 4 * (r + δ) ^ 2 ≤ 9 * r ^ 2 := by nlinarith
  calc sqDist 1 (∑ x ∈ X, w x • x) j ≤ (1 - w j) * ((1 - w j) * (4 * (r + δ) ^ 2)) :=
        hd.trans (mul_le_mul_of_nonneg_left hd2 h1w)
    _ ≤ τ * (τ * (9 * r ^ 2)) := by gcongr
    _ = (3 * r * τ) ^ 2 := by ring

/-- The claim for an indexed family: a point of `conv (q '' t)` outside the open disk of radius
`r` lies within distance `3 r τ` of some `q i`, `i ∈ t`. -/
lemma exists_near_of_mem_convexHull_image {ι : Type*} [DecidableEq ι] {r δ d₀ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hδr : δ ≤ r / 2) (hd₀ : 0 < d₀) {q : ι → ℝ × ℝ}
    (hq : ∀ i, r ^ 2 ≤ sqDist 1 (q i) 0 ∧ sqDist 1 (q i) 0 ≤ (r + δ) ^ 2)
    (hsep : ∀ i j, i ≠ j → d₀ ^ 2 ≤ sqDist 1 (q i) (q j)) (t : Finset ι)
    {y : ℝ × ℝ} (hy : y ∈ convexHull ℝ (q '' t)) (hyr : r ^ 2 ≤ sqDist 1 y 0) :
    ∃ i ∈ t, sqDist 1 y (q i) ≤ (3 * r * (6 * r * δ / d₀ ^ 2)) ^ 2 := by
  classical
  rw [← coe_image] at hy
  have hX : ∀ x ∈ t.image q, r ^ 2 ≤ sqDist 1 x 0 ∧ sqDist 1 x 0 ≤ (r + δ) ^ 2 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact hq i
  have hsepX : ∀ x ∈ t.image q, ∀ x' ∈ t.image q, x ≠ x' → d₀ ^ 2 ≤ sqDist 1 x x' := by
    intro x hx x' hx' hxx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    obtain ⟨i', -, rfl⟩ := mem_image.1 hx'
    exact hsep i i' fun h => hxx (h ▸ rfl)
  obtain ⟨x, hx, hxy⟩ := near_point_of_mem_convexHull hr hδ hδr hd₀ hX hsepX hy hyr
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  exact ⟨i, hi, hxy⟩

/-! ### Convex position -/

/-- Points of the annulus `r ≤ |q i| ≤ r + δ` with pairwise distances at least `d₀` and
`3 r τ < d₀` are in convex position. -/
theorem convexIndependent_of_sep {k : ℕ} {r δ d₀ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hδr : δ ≤ r / 2) (hd₀ : 0 < d₀) {q : Fin k → ℝ × ℝ}
    (hq : ∀ i, r ^ 2 ≤ sqDist 1 (q i) 0 ∧ sqDist 1 (q i) 0 ≤ (r + δ) ^ 2)
    (hsep : ∀ i j, i ≠ j → d₀ ^ 2 ≤ sqDist 1 (q i) (q j))
    (hsmall : 3 * r * (6 * r * δ / d₀ ^ 2) < d₀) : ConvexIndependent ℝ q := by
  classical
  intro s j hj
  by_contra hjs
  have hs : q '' s = q '' ↑(univ.filter (· ∈ s)) := by simp
  rw [hs] at hj
  obtain ⟨i, hi, hij⟩ :=
    exists_near_of_mem_convexHull_image hr hδ hδr hd₀ hq hsep _ hj (hq j).1
  have hne : j ≠ i := fun h => hjs (h ▸ (mem_filter.1 hi).2)
  have hlt : (3 * r * (6 * r * δ / d₀ ^ 2)) ^ 2 < d₀ ^ 2 :=
    pow_lt_pow_left₀ hsmall (by positivity) two_ne_zero
  exact absurd (hsep j i hne) (not_le.2 (hij.trans_lt hlt))

/-! ### The part of the hull outside the disk -/

/-- A point of `conv q` outside the open disk of radius `r` lies within distance `3 r τ` of some
`q i`. -/
theorem exists_near_of_mem_convexHull_range {k : ℕ} {r δ d₀ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hδr : δ ≤ r / 2) (hd₀ : 0 < d₀) {q : Fin k → ℝ × ℝ}
    (hq : ∀ i, r ^ 2 ≤ sqDist 1 (q i) 0 ∧ sqDist 1 (q i) 0 ≤ (r + δ) ^ 2)
    (hsep : ∀ i j, i ≠ j → d₀ ^ 2 ≤ sqDist 1 (q i) (q j))
    {y : ℝ × ℝ} (hy : y ∈ convexHull ℝ (range q)) (hyr : r ^ 2 ≤ sqDist 1 y 0) :
    ∃ i, sqDist 1 y (q i) ≤ (3 * r * (6 * r * δ / d₀ ^ 2)) ^ 2 := by
  rw [← image_univ, ← coe_univ] at hy
  obtain ⟨i, -, hi⟩ := exists_near_of_mem_convexHull_image hr hδ hδr hd₀ hq hsep univ hy hyr
  exact ⟨i, hi⟩

/-- `conv q \ U` is covered by the closed disks of radius `3 r τ` around the points `q i`. -/
theorem convexHull_diff_eucBall_subset {k : ℕ} {r δ d₀ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hδr : δ ≤ r / 2) (hd₀ : 0 < d₀) {q : Fin k → ℝ × ℝ}
    (hq : ∀ i, r ^ 2 ≤ sqDist 1 (q i) 0 ∧ sqDist 1 (q i) 0 ≤ (r + δ) ^ 2)
    (hsep : ∀ i j, i ≠ j → d₀ ^ 2 ≤ sqDist 1 (q i) (q j)) :
    convexHull ℝ (range q) \ eucBall 0 r ⊆
      ⋃ i, eucCBall (q i) (3 * r * (6 * r * δ / d₀ ^ 2)) := by
  rintro y ⟨hy, hyU⟩
  rw [mem_eucBall, not_lt] at hyU
  obtain ⟨i, hi⟩ := exists_near_of_mem_convexHull_range hr hδ hδr hd₀ hq hsep hy hyU
  exact mem_iUnion.2 ⟨i, hi⟩

/-- The area of `conv q \ U` is at most `k π (3 r τ)²`. -/
theorem volume_convexHull_diff_ball_le {k : ℕ} {r δ d₀ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hδr : δ ≤ r / 2) (hd₀ : 0 < d₀) {q : Fin k → ℝ × ℝ}
    (hq : ∀ i, r ^ 2 ≤ sqDist 1 (q i) 0 ∧ sqDist 1 (q i) 0 ≤ (r + δ) ^ 2)
    (hsep : ∀ i j, i ≠ j → d₀ ^ 2 ≤ sqDist 1 (q i) (q j)) :
    volume (convexHull ℝ (range q) \ eucBall 0 r) ≤
      ENNReal.ofReal (k * Real.pi * (3 * r * (6 * r * δ / d₀ ^ 2)) ^ 2) := by
  set s := 3 * r * (6 * r * δ / d₀ ^ 2)
  have hdisk : ∀ i, volume (eucCBall (q i) s) = ENNReal.ofReal (Real.pi * s ^ 2) := by
    intro i
    have h : eucCBall (q i) s = {p | sqDist 1 (q i) p ≤ s ^ 2} := by
      ext p; simp only [eucCBall, mem_ofPred_eq, sqDist_comm 1 p]
    rw [h, volume_sqDist_le]
  calc volume (convexHull ℝ (range q) \ eucBall 0 r)
        ≤ volume (⋃ i, eucCBall (q i) s) :=
          measure_mono (convexHull_diff_eucBall_subset hr hδ hδr hd₀ hq hsep)
    _ ≤ ∑ i, volume (eucCBall (q i) s) := measure_iUnion_fintype_le _ _
    _ = ENNReal.ofReal (k * Real.pi * s ^ 2) := by
      simp only [hdisk, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]

end KHoles
