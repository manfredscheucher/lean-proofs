/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Real.Basic

/-!
# Order types of planar point sets: the core model

Following M. Scheucher, *Many Order Types on Integer Grids of Polynomial Size*,
https://arxiv.org/abs/2007.15334, Section 1:

* a set of `n` labeled points `p_1, …, p_n` in the plane induces a *chirotope*
  `χ : [n]³ → {+, 0, -}`, `χ(a,b,c) = sgn det [[1,1,1],[x_a,x_b,x_c],[y_a,y_b,y_c]]`;
* two (labeled) point sets are equivalent if they induce the same chirotope, and the equivalence
  classes are the *order types*. So the order type of `P` is determined by, and determines,
  `chirotope P`; counting order types means counting chirotopes. Order types are labeled
  (not taken up to relabeling);
* an order type is *degenerate* if three of its points lie on a common line.

Main definitions: `det3`, `orient`, `chirotope`, `Nondegenerate`, `gridOrderTypes` (the order
types of non-degenerate point sets on the integer grid `{0, …, N-1}²`) and
`realizableNondeg` (all non-degenerate order types).
-/

namespace OrderTypes

/-- The determinant `det [[1,1,1],[p.1,q.1,r.1],[p.2,q.2,r.2]]` of arXiv:2007.15334. -/
noncomputable def det3 (p q r : ℝ × ℝ) : ℝ :=
  Matrix.det !![1, 1, 1; p.1, q.1, r.1; p.2, q.2, r.2]

theorem det3_eq (p q r : ℝ × ℝ) :
    det3 p q r = (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
  ring

/-- The orientation of the triple `(p, q, r)`: `+` if `r` lies to the left of the directed line
from `p` to `q`, `-` if to the right, `0` if the three points are collinear. -/
noncomputable def orient (p q r : ℝ × ℝ) : SignType :=
  SignType.sign (det3 p q r)

/-- Chirotopes on `n` labeled points. -/
abbrev Chirotope (n : ℕ) := Fin n → Fin n → Fin n → SignType

/-- The chirotope of a labeled point set; it represents the order type of `P`. -/
noncomputable def chirotope {n : ℕ} (P : Fin n → ℝ × ℝ) : Chirotope n :=
  fun a b c => orient (P a) (P b) (P c)

/-- No three of the (labeled) points are collinear. -/
def Nondegenerate {n : ℕ} (P : Fin n → ℝ × ℝ) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (P a) (P b) (P c) ≠ 0

/-- A point of the integer grid `{0, …, N-1}²`, as a point of the plane. -/
def gridPoint {N : ℕ} (z : Fin N × Fin N) : ℝ × ℝ := (((z.1 : ℕ) : ℝ), ((z.2 : ℕ) : ℝ))

open Classical in
/-- The non-degenerate order types of `n` points that are realizable on the integer grid
`{0, …, N-1}²` ("an integer grid of size `N × N`"). -/
noncomputable def gridOrderTypes (n N : ℕ) : Finset (Chirotope n) :=
  (Finset.univ.filter fun P : Fin n → Fin N × Fin N => Nondegenerate (gridPoint ∘ P)).image
    fun P => chirotope (gridPoint ∘ P)

/-- All non-degenerate order types of `n` points (realizable with real coordinates). -/
def realizableNondeg (n : ℕ) : Set (Chirotope n) :=
  {χ | ∃ P : Fin n → ℝ × ℝ, Nondegenerate P ∧ chirotope P = χ}

/-! ### Basic facts -/

theorem orient_eq_zero_iff (p q r : ℝ × ℝ) : orient p q r = 0 ↔ det3 p q r = 0 := by
  simp [orient]

theorem det3_swap12 (p q r : ℝ × ℝ) : det3 q p r = -det3 p q r := by
  rw [det3_eq, det3_eq]; ring

theorem det3_swap23 (p q r : ℝ × ℝ) : det3 p r q = -det3 p q r := by
  rw [det3_eq, det3_eq]; ring

theorem det3_rotate (p q r : ℝ × ℝ) : det3 q r p = det3 p q r := by
  rw [det3_eq, det3_eq]; ring

theorem gridOrderTypes_subset (n N : ℕ) :
    (↑(gridOrderTypes n N) : Set (Chirotope n)) ⊆ realizableNondeg n := by
  intro χ hχ
  simp only [gridOrderTypes, Finset.coe_image, Finset.coe_filter, Set.mem_image,
    Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hχ
  obtain ⟨P, hP, rfl⟩ := hχ
  exact ⟨_, hP, rfl⟩

/-! ### Integer points -/

/-- The integer version of `det3` (in the expanded form of `det3_eq`). -/
def detZ (p q r : ℤ × ℤ) : ℤ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- An integer point as a point of the plane. -/
def castZ (z : ℤ × ℤ) : ℝ × ℝ := ((z.1 : ℝ), (z.2 : ℝ))

theorem det3_castZ (p q r : ℤ × ℤ) : det3 (castZ p) (castZ q) (castZ r) = detZ p q r := by
  rw [det3_eq, detZ]; simp [castZ]

theorem orient_castZ (p q r : ℤ × ℤ) :
    orient (castZ p) (castZ q) (castZ r) = SignType.sign (detZ p q r) := by
  rw [orient, det3_castZ]; exact sign_intCast _

theorem detZ_swap12 (p q r : ℤ × ℤ) : detZ q p r = -detZ p q r := by unfold detZ; ring

theorem detZ_swap23 (p q r : ℤ × ℤ) : detZ p r q = -detZ p q r := by unfold detZ; ring

theorem detZ_rotate (p q r : ℤ × ℤ) : detZ q r p = detZ p q r := by unfold detZ; ring

/-- Translations do not change `detZ`. -/
theorem detZ_add (p q r t : ℤ × ℤ) : detZ (p + t) (q + t) (r + t) = detZ p q r := by
  simp only [detZ, Prod.fst_add, Prod.snd_add]; ring

/-- Swapping the two coordinates negates `detZ`. -/
theorem detZ_swap (p q r : ℤ × ℤ) : detZ p.swap q.swap r.swap = -detZ p q r := by
  simp only [detZ, Prod.fst_swap, Prod.snd_swap]; ring

end OrderTypes
