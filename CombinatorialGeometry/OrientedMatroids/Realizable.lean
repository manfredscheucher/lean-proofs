/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrientedMatroids.Rank3
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases

/-!
# Realizable sign maps are chirotopes (rank 3)

* `signDet_alternating`: the sign map of a vector configuration is alternating (any rank);
* `isChirotope_signDet`: in rank 3 it satisfies the exchange axiom and the three-term
  Grassmann–Plücker relations, so it is a chirotope as soon as it is not identically zero.

Hence every class of the catalog is a chirotope (`Catalog`: realizable by the kernel check, and
not identically zero).
-/

namespace OrientedMatroids

open Matrix Function

variable {r n : ℕ}

/-- The sign map of vectors is alternating (any rank). -/
theorem signDet_alternating (v : Fin n → Fin r → ℝ) (a : Fin r → Fin n) (i j : Fin r)
    (hij : i ≠ j) : signDet v (a ∘ Equiv.swap i j) = -signDet v a := by
  simp only [signDet]
  have : (Matrix.of fun k => v ((a ∘ Equiv.swap i j) k)) =
      (Matrix.of fun k => v (a k)).submatrix (Equiv.swap i j) id := by
    ext k l; simp
  rw [this, det_permute, Equiv.Perm.sign_swap hij]
  simp [Left.sign_neg]

/-- Three reals with sum zero have signs as in a Grassmann–Plücker relation. -/
theorem gpSigns_of_sum_eq_zero {p q s : ℝ} (h : p + q + s = 0) :
    GPSigns (SignType.sign p) (SignType.sign q) (SignType.sign s) := by
  rcases lt_trichotomy p 0 with hp | hp | hp <;> rcases lt_trichotomy q 0 with hq | hq | hq <;>
    rcases lt_trichotomy s 0 with hs | hs | hs <;>
    simp [GPSigns, sign_neg, sign_pos, hp, hq, hs] <;> linarith

/-- The determinant of `update a i x` (rows `v ∘ a`, row `i` replaced by the vector `x`) is
linear in `x`: with `B` invertible, `det B • f(x) = Σⱼ det (B with row j := x) • f(bⱼ)`
(Cramer's rule, rank 3). -/
theorem cramer3 (M B : Fin 3 → Fin 3 → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    (Matrix.of B).det * (Matrix.of (update M i x)).det =
      ∑ j, (Matrix.of (update B j x)).det * (Matrix.of (update M i (B j))).det := by
  fin_cases i <;>
    simp [Fin.sum_univ_three, Matrix.det_fin_three, update, Fin.ext_iff] <;> ring

/-- The sign map of vectors in `ℝ³` satisfies the exchange axiom. -/
theorem signDet_exchange (v : Fin n → Fin 3 → ℝ) (a b : Fin 3 → Fin n)
    (ha : signDet v a ≠ 0) (hb : signDet v b ≠ 0) (i : Fin 3) :
    ∃ j, signDet v (update a i (b j)) ≠ 0 := by
  by_contra h
  push Not at h
  simp only [signDet, ne_eq, sign_eq_zero_iff] at ha hb h
  have key := cramer3 (fun k => v (a k)) (fun k => v (b k)) i (v (a i))
  have hupd : ∀ y : Fin n, (Matrix.of fun k => v (update a i y k)) =
      Matrix.of (update (fun k => v (a k)) i (v y)) := by
    intro y; ext k l; by_cases hk : k = i <;> simp [update, hk]
  have h0 : ∀ j, (Matrix.of (update (fun k => v (a k)) i (v (b j)))).det = 0 := by
    intro j; rw [← hupd]; exact h j
  have hself : update (fun k => v (a k)) i (v (a i)) = fun k => v (a k) := by
    ext k; by_cases hk : k = i <;> simp [update, hk]
  rw [hself] at key
  simp only [h0, mul_zero, Finset.sum_const_zero] at key
  exact mul_ne_zero hb ha key

/-- The sign map of vectors in `ℝ³` satisfies the three-term Grassmann–Plücker relations. -/
theorem signDet_gp (v : Fin n → Fin 3 → ℝ) (l : Fin 3 → Fin n) (i j : Fin 3) (hij : i ≠ j)
    (a b c d : Fin n) :
    let T := fun x y => signDet v (update (update l i x) j y)
    GPSigns (T a b * T c d) (-(T a c * T b d)) (T a d * T b c) := by
  intro T
  let D := fun x y => (Matrix.of fun k => v (update (update l i x) j y k)).det
  have hT : ∀ x y, T x y = SignType.sign (D x y) := fun _ _ => rfl
  simp only [hT, ← sign_mul, ← Left.sign_neg]
  apply gpSigns_of_sum_eq_zero
  simp only [D]
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [Matrix.det_fin_three, Function.update_apply] <;> ring

/-- A rank-3 sign map of vectors that is not identically zero is a chirotope. -/
theorem isChirotope_signDet (v : Fin n → Fin 3 → ℝ) (h : ∃ a, signDet v a ≠ 0) :
    IsChirotope (signDet v) where
  alternating := signDet_alternating v
  nonzero := h
  exchange := signDet_exchange v
  gp := signDet_gp v

/-- A realizable rank-3 sign map that is not identically zero is a chirotope. -/
theorem Realizable.isChirotope {χ : SignMap 3 n} (hχ : Realizable χ) (h : ∃ a, χ a ≠ 0) :
    IsChirotope χ := by
  obtain ⟨v, rfl⟩ := hχ
  exact isChirotope_signDet v h

end OrientedMatroids
