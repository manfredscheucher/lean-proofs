/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ErdosSzekeres.Points
import Mathlib.Analysis.Convex.Combination

/-!
# Points in convex position split into a cup and a cap

For a set `S` of points in general position with distinct `x`-coordinates and no point inside a
triangle spanned by three others (which holds for points in convex position,
`not_inTriangle_of_convexIndependent`), let `f` and `g` be its leftmost and rightmost points.
The points on or below the segment `fg` form a cup (all triples sorted by `x` positively
oriented) and the points on or above it form a cap (`lower_chain`, with `ε = 1` and `ε = -1`).

This is the standard decomposition used in the analysis of the construction of Erdős and
Szekeres (1961), `ErdosSzekeres.LowerBound`.
-/

namespace ErdosSzekeres

open OrderTypes

/-- `b` lies in the interior of the triangle `x y z` (orientations). -/
def InTriangle (x y z b : ℝ × ℝ) : Prop :=
  0 < det3 x y z * det3 x y b ∧ 0 < det3 x y z * det3 y z b ∧ 0 < det3 x y z * det3 z x b

/-- A point in a triangle is a convex combination of its corners (Cramer's rule). -/
theorem mem_convexHull_of_inTriangle {x y z b : ℝ × ℝ} (h : InTriangle x y z b) :
    b ∈ convexHull ℝ {x, y, z} := by
  obtain ⟨h1, h2, h3⟩ := h
  set D := det3 x y z with hD
  have hD0 : D ≠ 0 := by rintro hD0; rw [hD0, zero_mul] at h1; exact lt_irrefl _ h1
  have hDD : 0 < D * D := mul_self_pos.2 hD0
  have pos : ∀ e, 0 < D * e → 0 ≤ e / D := fun e he => by
    rw [div_eq_mul_inv]
    have : e / D = (D * e) / (D * D) := by field_simp
    rw [← div_eq_mul_inv, this]; exact (div_pos he hDD).le
  have hsum : det3 y z b + det3 z x b + det3 x y b = D := by
    simp only [hD, det3_eq]; ring
  have hmem := (convex_convexHull ℝ ({x, y, z} : Set (ℝ × ℝ))).sum_mem
    (t := Finset.univ) (w := ![det3 y z b / D, det3 z x b / D, det3 x y b / D])
    (z := ![x, y, z]) (fun i _ => by fin_cases i <;> simp [pos _ h1, pos _ h2, pos _ h3])
    (by simp [Fin.sum_univ_three]; field_simp; linarith)
    (fun i _ => by fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
  convert hmem using 1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp <;> simp only [hD, det3_eq] <;> ring

/-- In a convex independent family no member lies in a triangle of three others. -/
theorem not_inTriangle_of_convexIndependent {ι : Type*} {q : ι → ℝ × ℝ}
    (hq : ConvexIndependent ℝ q) {i j k m : ι} (hi : m ≠ i) (hj : m ≠ j) (hk : m ≠ k) :
    ¬ InTriangle (q i) (q j) (q k) (q m) := by
  intro h
  have := hq {i, j, k} m (by
    have e : q '' {i, j, k} = {q i, q j, q k} := by simp [Set.image_insert_eq]
    rw [e]; exact mem_convexHull_of_inTriangle h)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  tauto

/-- `InTriangle` does not change if all orientations are negated. -/
lemma inTriangle_iff_eps {x y z b : ℝ × ℝ} {ε : ℝ} (hε : ε * ε = 1) :
    InTriangle x y z b ↔ 0 < (ε * det3 x y z) * (ε * det3 x y b) ∧
      0 < (ε * det3 x y z) * (ε * det3 y z b) ∧ 0 < (ε * det3 x y z) * (ε * det3 z x b) := by
  have e : ∀ u v : ℝ, (ε * u) * (ε * v) = u * v := fun u v => by
    rw [show (ε * u) * (ε * v) = (ε * ε) * (u * v) by ring, hε, one_mul]
  simp only [InTriangle, e]

/-- Four points `f, b, c, g` sorted by `x`: `fcg, fbg > 0` and `fbc < 0` imply `bcg > 0`
(with orientation `ε`). -/
lemma four_point_F1 (ε : ℝ) {f b c g : ℝ × ℝ} (h1 : f.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < g.1)
    (hfbg : 0 < ε * det3 f b g) (hfbc : ε * det3 f b c < 0) : 0 < ε * det3 b c g := by
  have k : (b.1 - f.1) * (ε * det3 b c g) =
      (c.1 - b.1) * (ε * det3 f b g) - (g.1 - b.1) * (ε * det3 f b c) := by
    simp only [det3_eq]; ring
  have p1 := mul_pos (by linarith : (0 : ℝ) < c.1 - b.1) hfbg
  have p2 := mul_pos (by linarith : (0 : ℝ) < g.1 - b.1) (neg_pos.2 hfbc)
  have : 0 < (b.1 - f.1) * (ε * det3 b c g) := by rw [k]; linarith
  exact pos_of_mul_pos_right this (by linarith)

/-- Four points `f, a, b, c` sorted by `x`: `abc < 0` and `fbc > 0` imply `fab > 0` and `fac > 0`
(with orientation `ε`). -/
lemma four_point_F2 (ε : ℝ) {f a b c : ℝ × ℝ} (h1 : f.1 < a.1) (h2 : a.1 < b.1) (h3 : b.1 < c.1)
    (habc : ε * det3 a b c < 0) (hfbc : 0 < ε * det3 f b c) :
    0 < ε * det3 f a b ∧ 0 < ε * det3 f a c := by
  have k1 : (c.1 - b.1) * (ε * det3 f a b) =
      (b.1 - a.1) * (ε * det3 f b c) - (b.1 - f.1) * (ε * det3 a b c) := by
    simp only [det3_eq]; ring
  have k2 : (c.1 - b.1) * (ε * det3 f a c) =
      (c.1 - a.1) * (ε * det3 f b c) - (c.1 - f.1) * (ε * det3 a b c) := by
    simp only [det3_eq]; ring
  have p1 := mul_pos (by linarith : (0 : ℝ) < b.1 - a.1) hfbc
  have p2 := mul_pos (by linarith : (0 : ℝ) < b.1 - f.1) (neg_pos.2 habc)
  have p3 := mul_pos (by linarith : (0 : ℝ) < c.1 - a.1) hfbc
  have p4 := mul_pos (by linarith : (0 : ℝ) < c.1 - f.1) (neg_pos.2 habc)
  have q1 : 0 < (c.1 - b.1) * (ε * det3 f a b) := by rw [k1]; linarith
  have q2 : 0 < (c.1 - b.1) * (ε * det3 f a c) := by rw [k2]; linarith
  exact ⟨pos_of_mul_pos_right q1 (by linarith), pos_of_mul_pos_right q2 (by linarith)⟩

/-- **Lower chain**: let `S` be a set of points in general position with distinct `x`-coordinates
and no point in a triangle of three others, `f` its leftmost and `g` its rightmost point. Three
points `a, b, c` of `S` sorted by `x` with `ε fag, ε fcg ≥ 0` and `ε fbg > 0` satisfy
`ε abc > 0`. For `ε = 1`: the points on or below `fg` form a cup; for `ε = -1`: the points on or
above `fg` form a cap. -/
theorem lower_chain (S : Set (ℝ × ℝ)) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hgp : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x.1 < y.1 → y.1 < z.1 → det3 x y z ≠ 0)
    (hnt : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, w ≠ x → w ≠ y → w ≠ z → ¬ InTriangle x y z w)
    {f g a b c : ℝ × ℝ} (hf : f ∈ S) (hg : g ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hfa : f.1 ≤ a.1) (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcg : c.1 ≤ g.1)
    (hfa' : f.1 = a.1 → f = a) (hcg' : c.1 = g.1 → c = g)
    (hA : 0 ≤ ε * det3 f a g) (hB : 0 < ε * det3 f b g) (hC : 0 ≤ ε * det3 f c g) :
    0 < ε * det3 a b c := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have nz : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x.1 < y.1 → y.1 < z.1 → ε * det3 x y z ≠ 0 :=
    fun x hx y hy z hz h1 h2 => mul_ne_zero hε0 (hgp x hx y hy z hz h1 h2)
  have hne : ∀ x y : ℝ × ℝ, x.1 ≠ y.1 → x ≠ y := fun x y h e => h (by rw [e])
  by_contra hneg
  have habc : ε * det3 a b c < 0 :=
    lt_of_le_of_ne (not_lt.1 hneg) (nz a ha b hb c hc hab hbc)
  have hfb : f.1 < b.1 := by linarith
  rcases lt_or_gt_of_ne (nz f hf b hb c hc hfb hbc) with hfbc | hfbc
  · -- `b` lies in the triangle `f c g`
    rcases hcg.lt_or_eq with hcg2 | hcg2
    · have hfcg : 0 < ε * det3 f c g :=
        lt_of_le_of_ne hC (nz f hf c hc g hg (by linarith) hcg2).symm
      have hbcg := four_point_F1 ε hfb hbc hcg2 hB hfbc
      refine hnt f hf c hc g hg b hb (hne _ _ (by linarith)) (hne _ _ (by linarith))
        (hne _ _ (by linarith)) ((inTriangle_iff_eps hεε).2 ⟨?_, ?_, ?_⟩)
      · have e : det3 f c b = - det3 f b c := by simp only [det3_eq]; ring
        rw [e]; nlinarith
      · have e : det3 c g b = det3 b c g := by simp only [det3_eq]; ring
        rw [e]; exact mul_pos hfcg hbcg
      · have e : det3 g f b = det3 f b g := by simp only [det3_eq]; ring
        rw [e]; exact mul_pos hfcg hB
    · -- `c = g`: then `fbg = fbc < 0`, impossible
      obtain rfl := hcg' hcg2
      linarith
  · -- `b` lies in the triangle `f a c`
    rcases hfa.lt_or_eq with hfa2 | hfa2
    · obtain ⟨hfab, hfac⟩ := four_point_F2 ε hfa2 hab hbc habc hfbc
      refine hnt f hf a ha c hc b hb (hne _ _ (by linarith)) (hne _ _ (by linarith))
        (hne _ _ (by linarith)) ((inTriangle_iff_eps hεε).2 ⟨?_, ?_, ?_⟩)
      · exact mul_pos hfac hfab
      · have e : det3 a c b = - det3 a b c := by simp only [det3_eq]; ring
        rw [e]; nlinarith
      · have e : det3 c f b = det3 f b c := by simp only [det3_eq]; ring
        rw [e]; exact mul_pos hfac hfbc
    · obtain rfl := hfa' hfa2
      linarith

end ErdosSzekeres
