/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ErdosSzekeres.Chains

/-!
# Geometry of fans around the lowest vertex

Planar facts behind the algorithm of Mitchell, Rote, Sundaram and Woeginger
(`ConvexCount.Algorithm`), in terms of `OrderTypes.det3`.

* `key z = (z.2, z.1)` (lexicographic): `s` is the lowest point of a set if its key is minimal.
  The paper assumes distinct `y`-coordinates; ties are broken by `x`.
* `det3_trans`: the angular order about `s` (`0 < det3 s a b`) is transitive on points above `s`.
* `five_point`: for `a, b, c, d` in angular order about `s`, left turns `abc` and `bcd` imply
  `abd` and `acd` (Grassmann–Plücker identities with `s`).
* `sep_of_triples`: if all triples of `q 0, …, q (m-1)` are positively oriented, every `q i` is
  separated from the others by a closed half-plane; with `ErdosSzekeres.convexIndependent_of_sep`
  the points are in convex position.
* `pos_of_convexIndependent`: in convex position, three points in angular order about a fourth
  point `s` make a left turn (else the middle one lies in a triangle of the others).
-/

namespace ConvexCount

open OrderTypes ErdosSzekeres

/-- The lexicographic key `(y, x)` of a point. -/
def key (z : ℝ × ℝ) : ℝ ×ₗ ℝ := toLex (z.2, z.1)

theorem key_lt_iff {z w : ℝ × ℝ} : key z < key w ↔ z.2 < w.2 ∨ (z.2 = w.2 ∧ z.1 < w.1) :=
  Prod.Lex.toLex_lt_toLex

theorem key_injective : Function.Injective key := fun z w h => by
  have h' : ((z.2, z.1) : ℝ × ℝ) = (w.2, w.1) := toLex.injective h
  simp only [Prod.mk.injEq] at h'
  exact Prod.ext h'.2 h'.1

/-- The angular order about `s` is transitive on points above `s`. -/
theorem det3_trans {s a b c : ℝ × ℝ} (ha : key s < key a) (hb : key s < key b)
    (hc : key s < key c) (hab : 0 < det3 s a b) (hbc : 0 < det3 s b c) : 0 < det3 s a c := by
  rw [key_lt_iff] at ha hb hc
  rw [det3_eq] at hab hbc
  have e : (b.2 - s.2) * ((a.1 - s.1) * (c.2 - s.2) - (a.2 - s.2) * (c.1 - s.1)) =
      (a.2 - s.2) * ((b.1 - s.1) * (c.2 - s.2) - (b.2 - s.2) * (c.1 - s.1)) +
        (c.2 - s.2) * ((a.1 - s.1) * (b.2 - s.2) - (a.2 - s.2) * (b.1 - s.1)) := by ring
  have ha2 : 0 ≤ a.2 - s.2 := by rcases ha with h | ⟨h, _⟩ <;> linarith
  have hc2 : 0 ≤ c.2 - s.2 := by rcases hc with h | ⟨h, _⟩ <;> linarith
  have hb2 : 0 < b.2 - s.2 := by
    rcases hb with h | ⟨h, h1⟩
    · linarith
    · exfalso
      rw [← h, sub_self, mul_zero, zero_sub] at hab
      nlinarith [mul_nonneg ha2 (sub_nonneg.2 h1.le)]
  rw [det3_eq]
  refine pos_of_mul_pos_right (e ▸ ?_) hb2.le
  rcases ha with ha | ⟨ha, ha1⟩
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hbc) (mul_nonneg hc2 hab.le)
  · have hc2' : 0 < c.2 - s.2 := by
      rcases hc with h | ⟨h, h1⟩
      · linarith
      · exfalso
        rw [← h, sub_self, mul_zero, zero_sub] at hbc
        nlinarith [mul_pos hb2 (sub_pos.2 h1)]
    have h0 : a.2 - s.2 = 0 := by linarith
    have := mul_pos hc2' hab
    simp only [h0, zero_mul, zero_add, sub_zero] at this ⊢
    exact this

/-- Five-point rule: for `a, b, c, d` in angular order about `s`, `abc > 0` and `bcd > 0` imply
`abd > 0` and `acd > 0`. -/
theorem five_point {s a b c d : ℝ × ℝ} (hab : 0 < det3 s a b) (hbc : 0 < det3 s b c)
    (hac : 0 < det3 s a c) (hbd : 0 < det3 s b d) (hcd : 0 < det3 s c d)
    (h1 : 0 < det3 a b c) (h2 : 0 < det3 b c d) : 0 < det3 a b d ∧ 0 < det3 a c d := by
  have e1 : det3 s b c * det3 a b d = det3 s a b * det3 b c d + det3 s b d * det3 a b c := by
    simp only [det3_eq]; ring
  have e2 : det3 s b c * det3 a c d = det3 s a c * det3 b c d + det3 s c d * det3 a b c := by
    simp only [det3_eq]; ring
  exact ⟨pos_of_mul_pos_right (e1 ▸ add_pos (mul_pos hab h2) (mul_pos hbd h1)) hbc.le,
    pos_of_mul_pos_right (e2 ▸ add_pos (mul_pos hac h2) (mul_pos hcd h1)) hbc.le⟩

/-- The closed half-plane to the left of the line `u w` is convex. -/
theorem convex_left (u w : ℝ × ℝ) : Convex ℝ {z | 0 ≤ det3 u w z} := by
  have := (convex_of_affine (f := fun z => 1 * det3 u w z)
    fun x y a => det3_affine 1 u w x y a).1
  simpa using this

/-- If all triples of `q 0, …, q (m-1)` are positively oriented, every `q i` is separated from
the others by a closed half-plane (bounded by the line through its two cyclic neighbours). -/
theorem sep_of_triples (q : ℕ → ℝ × ℝ) {m : ℕ} (hm : 3 ≤ m)
    (hall : ∀ i j k, i < j → j < k → k < m → 0 < det3 (q i) (q j) (q k)) {i : ℕ} (hi : i < m) :
    ∃ C : Set (ℝ × ℝ), Convex ℝ C ∧ q i ∉ C ∧ ∀ j < m, j ≠ i → q j ∈ C := by
  have perm : ∀ x y z, x < y → y < z → z < m → 0 < det3 (q x) (q y) (q z) ∧
      0 < det3 (q y) (q z) (q x) ∧ 0 < det3 (q z) (q x) (q y) ∧ det3 (q x) (q z) (q y) < 0 ∧
      det3 (q y) (q x) (q z) < 0 ∧ det3 (q z) (q y) (q x) < 0 := fun x y z hxy hyz hzm => by
    have h := hall x y z hxy hyz hzm
    refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [det3_eq] at h ⊢ <;> linarith
  -- the separating line through `q a` and `q b`
  have fin : ∀ a b, det3 (q a) (q b) (q i) < 0 → (∀ j < m, j ≠ i → j ≠ a → j ≠ b →
      0 < det3 (q a) (q b) (q j)) →
      ∃ C : Set (ℝ × ℝ), Convex ℝ C ∧ q i ∉ C ∧ ∀ j < m, j ≠ i → q j ∈ C := by
    intro a b h1 h2
    refine ⟨{z | 0 ≤ det3 (q a) (q b) z}, convex_left _ _, by simpa using h1, fun j hj hji => ?_⟩
    by_cases hja : j = a
    · subst hja; simp only [Set.mem_ofPred_eq]; rw [show det3 (q j) (q b) (q j) = 0 by
        simp only [det3_eq]; ring]
    by_cases hjb : j = b
    · subst hjb; simp only [Set.mem_ofPred_eq]; rw [show det3 (q a) (q j) (q j) = 0 by
        simp only [det3_eq]; ring]
    exact (h2 j hj hji hja hjb).le
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · refine fin (m - 1) 1 (perm 0 1 (m - 1) (by omega) (by omega) (by omega)).2.2.2.2.2
      fun j hj hj0 hja hjb => (perm 1 j (m - 1) (by omega) (by omega) (by omega)).2.2.1
  by_cases him : i = m - 1
  · subst him
    refine fin (m - 2) 0 (perm 0 (m - 2) (m - 1) (by omega) (by omega) (by omega)).2.2.2.2.1
      fun j hj hji hja hjb => (perm 0 j (m - 2) (by omega) (by omega) (by omega)).2.2.1
  refine fin (i - 1) (i + 1) ?_ fun j hj hji hja hjb => ?_
  · have := (perm (i - 1) i (i + 1) (by omega) (by omega) (by omega)).2.2.2.1
    exact this
  · rcases Nat.lt_or_gt_of_ne hji with h | h
    · exact (perm j (i - 1) (i + 1) (by omega) (by omega) (by omega)).2.1
    · exact (perm (i - 1) (i + 1) j (by omega) (by omega) (by omega)).1

/-- If `a, b, c` are in angular order about `s`, `abc` is not collinear and `b` does not lie in
the triangle `s a c`, then `abc` is a left turn. -/
theorem pos_of_not_inTriangle {s a b c : ℝ × ℝ} (hno : ¬ InTriangle s a c b)
    (hab : 0 < det3 s a b) (hbc' : 0 < det3 s b c) (hac : 0 < det3 s a c)
    (h0 : det3 a b c ≠ 0) : 0 < det3 a b c := by
  by_contra hneg
  have hlt : det3 a b c < 0 := lt_of_le_of_ne (not_lt.1 hneg) h0
  refine hno ⟨mul_pos hac hab, mul_pos hac ?_, mul_pos hac ?_⟩
  · have : det3 a c b = -det3 a b c := by simp only [det3_eq]; ring
    rw [this]; linarith
  · have : det3 c s b = det3 s b c := by simp only [det3_eq]; ring
    rw [this]; exact hbc'

/-- In convex position, if `a, b, c` are in angular order about `s` and `abc` is not
collinear, then `abc` is a left turn: otherwise `b` lies inside the triangle `s a c`. -/
theorem pos_of_convexIndependent {ι : Type*} {f : ι → ℝ × ℝ} (hf : ConvexIndependent ℝ f)
    {s a b c : ι} (hbs : b ≠ s) (hba : b ≠ a) (hbc : b ≠ c) (hab : 0 < det3 (f s) (f a) (f b))
    (hbc' : 0 < det3 (f s) (f b) (f c)) (hac : 0 < det3 (f s) (f a) (f c))
    (h0 : det3 (f a) (f b) (f c) ≠ 0) : 0 < det3 (f a) (f b) (f c) :=
  pos_of_not_inTriangle (not_inTriangle_of_convexIndependent hf hbs hba hbc) hab hbc' hac h0

end ConvexCount
