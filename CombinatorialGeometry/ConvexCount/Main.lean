/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ConvexCount.Incremental

/-!
# Counting convex k-gons and k-holes of integer point sets

The oracle `intOracle P` of an integer point set is computable (`detZ` and the lexicographic
order `(y, x)`), and equals the oracle of the same points in the real plane (`intOracle_eq`).
So the tabulated recursion (`countFast`, `countEmptyFast`) and the incremental evaluation
(`countInc`, `countEmptyInc`) are executable and, for points in general position, return the
number of convex `k`-gons (`countFast_eq_card`, `countInc_eq_card`) and of `k`-holes
(`countEmptyFast_eq_holeCount`, `countEmptyInc_eq_holeCount`), `3 ≤ k`.
-/

namespace ConvexCount

open OrderTypes Finset

variable {n : ℕ}

/-- The oracle of an integer point set. -/
def intOracle (P : Fin n → ℤ × ℤ) : Oracle n where
  pos a b c := decide (0 < detZ (P a) (P b) (P c))
  above s p := decide ((P s).2 < (P p).2 ∨ ((P s).2 = (P p).2 ∧ (P s).1 < (P p).1))

theorem intOracle_eq (P : Fin n → ℤ × ℤ) : intOracle P = realOracle (castZ ∘ P) := by
  simp only [intOracle, realOracle, Function.comp_apply, det3_castZ, Int.cast_pos]
  simp only [key_lt_iff, castZ, Int.cast_lt, Int.cast_inj]

open Classical in
/-- The executable algorithm counts the convex `k`-gons of an integer point set in general
position. -/
theorem countFast_eq_card {P : Fin n → ℤ × ℤ} (hP : Nondegenerate (castZ ∘ P)) {k : ℕ}
    (hk : 3 ≤ k) : (intOracle P).countFast k = (univ.filter fun T : Finset (Fin n) =>
      T.card = k ∧ ConvexIndependent ℝ (fun x : T => castZ (P x))).card := by
  rw [Oracle.countFast_eq, intOracle_eq]
  exact count_eq_card hP hk

/-- The executable algorithm counts the `k`-holes of an integer point set in general position. -/
theorem countEmptyFast_eq_holeCount {P : Fin n → ℤ × ℤ} (hP : Nondegenerate (castZ ∘ P))
    {k : ℕ} (hk : 3 ≤ k) : (intOracle P).countEmptyFast k = KHoles.holeCount k (castZ ∘ P) := by
  rw [Oracle.countEmptyFast_eq, intOracle_eq]
  exact countEmpty_eq_holeCount hP hk

open Classical in
/-- The incremental evaluation counts the convex `k`-gons of an integer point set in general
position. -/
theorem countInc_eq_card {P : Fin n → ℤ × ℤ} (hP : Nondegenerate (castZ ∘ P)) {k : ℕ}
    (hk : 3 ≤ k) : (intOracle P).countInc k = (univ.filter fun T : Finset (Fin n) =>
      T.card = k ∧ ConvexIndependent ℝ (fun x : T => castZ (P x))).card := by
  rw [intOracle_eq, countInc_eq hP]
  exact count_eq_card hP hk

/-- The incremental evaluation counts the `k`-holes of an integer point set in general position. -/
theorem countEmptyInc_eq_holeCount {P : Fin n → ℤ × ℤ} (hP : Nondegenerate (castZ ∘ P))
    {k : ℕ} (hk : 3 ≤ k) : (intOracle P).countEmptyInc k = KHoles.holeCount k (castZ ∘ P) := by
  rw [intOracle_eq, countEmptyInc_eq hP]
  exact countEmpty_eq_holeCount hP hk

/-! ### Examples -/

/-- A convex pentagon with one point inside. -/
def pentagon : Fin 6 → ℤ × ℤ := ![(0, 0), (4, 0), (5, 3), (2, 5), (-1, 3), (2, 2)]

/-- Eight points: convex `k`-gons and `k`-holes for `k = 3, …, 6`. -/
def eight : Fin 8 → ℤ × ℤ := ![(0, 0), (7, 1), (10, 5), (5, 11), (1, 7), (4, 3), (3, 6), (6, 5)]

example : (List.range' 3 4).map (intOracle pentagon).countFast = [20, 10, 1, 0] := by decide
example : (List.range' 3 4).map (intOracle pentagon).countEmptyFast = [15, 5, 0, 0] := by decide

/-- info: ([56, 38, 5, 0], [56, 38, 5, 0]) -/
#guard_msgs in
#eval ((List.range' 3 4).map (intOracle eight).countFast,
  (List.range' 3 4).map (intOracle eight).countInc)

/-- info: ([34, 14, 1, 0], [34, 14, 1, 0]) -/
#guard_msgs in
#eval ((List.range' 3 4).map (intOracle eight).countEmptyFast,
  (List.range' 3 4).map (intOracle eight).countEmptyInc)

end ConvexCount
