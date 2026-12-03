/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrientedMatroids.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Rank 3: the chirotope of integer vectors

* `chiOf n vs`: the sign map of a list of integer vectors `vs` in `ℤ³` (signs of the
  determinants; realizable by definition);
* `nonzeroVecs n vs`: a `Bool` computation (run by the kernel via `decide +kernel`) that some
  sorted triple has a nonzero determinant; soundness `nonzero_of_allL`.
-/

namespace OrientedMatroids.Rank3

open Matrix

variable {n : ℕ}

/-- The determinant of three rows `u, v, w ∈ ℝ³`. -/
theorem det_rows (u v w : Fin 3 → ℝ) :
    (Matrix.of ![u, v, w]).det =
      u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0) := by
  simp [Matrix.det_fin_three]; ring

theorem signDet_apply (v : Fin n → Fin 3 → ℝ) (a : Fin 3 → Fin n) :
    signDet v a = SignType.sign (Matrix.of ![v (a 0), v (a 1), v (a 2)]).det := by
  rw [signDet]; congr 2

/-- The sorted triples `i < j < k < n` in colex order (`(i, j, k)` before `(i', j', k')` iff
`(k, j, i) < (k', j', i')` lexicographically). -/
def colexTriples (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun k => (List.range k).flatMap fun j => (List.range j).map fun i =>
    (i, j, k)

/-- `List.all` by the recursor (cheap to evaluate in the kernel). -/
def allL {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec true (fun a _ r => f a && r) l

theorem allL_eq {α : Type} (f : α → Bool) (l : List α) : allL f l = l.all f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [allL] at ih ⊢; rw [ih]; rfl

/-! ### Integer vectors and the kernel check -/

/-- A vector of `ℤ³` as a triple. -/
abbrev V3 := ℤ × ℤ × ℤ

/-- `l[i]`, with default `(0, 0, 0)`, by the recursor. -/
def nthL (l : List V3) : ℕ → V3 :=
  List.rec (motive := fun _ => ℕ → V3) (fun _ => (0, 0, 0))
    (fun a _ r i => Nat.casesOn (motive := fun _ => V3) i a fun i' => r i') l

/-- The determinant of three vectors of `ℤ³` (rows). -/
def det3 (u v w : V3) : ℤ :=
  Int.add (Int.sub (Int.mul u.1 (Int.sub (Int.mul v.2.1 w.2.2) (Int.mul v.2.2 w.2.1)))
      (Int.mul u.2.1 (Int.sub (Int.mul v.1 w.2.2) (Int.mul v.2.2 w.1))))
    (Int.mul u.2.2 (Int.sub (Int.mul v.1 w.2.1) (Int.mul v.2.1 w.1)))

theorem det3_eq (u v w : V3) : det3 u v w =
    u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) - u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
      u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1) := rfl

/-- The real vectors of a list of integer vectors. -/
noncomputable def vecR (n : ℕ) (vs : List V3) : Fin n → Fin 3 → ℝ := fun e =>
  ![((nthL vs e).1 : ℝ), ((nthL vs e).2.1 : ℝ), ((nthL vs e).2.2 : ℝ)]

theorem det_vecR (n : ℕ) (vs : List V3) (i j k : Fin n) :
    (Matrix.of ![vecR n vs i, vecR n vs j, vecR n vs k]).det =
      (det3 (nthL vs i) (nthL vs j) (nthL vs k) : ℝ) := by
  rw [det_rows, det3_eq]; simp [vecR]

/-- `List.any` by the recursor. -/
def anyL {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec false (fun a _ r => f a || r) l

theorem anyL_eq {α : Type} (f : α → Bool) (l : List α) : anyL f l = l.any f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [anyL] at ih ⊢; rw [ih]; rfl

theorem lt_of_mem_colexTriples {n i j k : ℕ} (h : (i, j, k) ∈ colexTriples n) :
    i < j ∧ j < k ∧ k < n := by
  simp only [colexTriples, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨k', hk, j', hj, i', hi, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨hi, hj, hk⟩

/-- Some sorted triple of the vectors has a nonzero determinant. -/
def nonzeroVecs (n : ℕ) (vs : List V3) : Bool :=
  anyL (fun p => det3 (nthL vs p.1) (nthL vs p.2.1) (nthL vs p.2.2) != 0) (colexTriples n)

theorem exists_signDet_ne_zero {vs : List V3} (h : nonzeroVecs n vs = true) :
    ∃ a, signDet (vecR n vs) a ≠ 0 := by
  simp only [nonzeroVecs, anyL_eq, List.any_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨i, j, k⟩, hm, hd⟩ := h
  obtain ⟨hij, hjk, hk⟩ := lt_of_mem_colexTriples hm
  refine ⟨![⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, hk⟩], ?_⟩
  rw [signDet_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [det_vecR, sign_ne_zero]
  exact_mod_cast hd

/-- The rank-3 sign map (chirotope) of integer vectors: `a ↦ sign det (v_{a 0}, v_{a 1}, v_{a 2})`
for the `n` first vectors of `vs` (rows). -/
noncomputable def chiOf (n : ℕ) (vs : List V3) : SignMap 3 n := signDet (vecR n vs)

theorem realizable_chiOf (vs : List V3) : Realizable (chiOf n vs) := ⟨_, rfl⟩

/-- A successful kernel check of all lists: each sign map is not identically zero. -/
theorem nonzero_of_allL {pts : List (List V3)} (h : allL (nonzeroVecs n) pts = true) :
    ∀ vs ∈ pts, ∃ a, chiOf n vs a ≠ 0 := by
  rw [allL_eq, List.all_eq_true] at h
  exact fun vs hvs => exists_signDet_ne_zero (h vs hvs)

end OrientedMatroids.Rank3
