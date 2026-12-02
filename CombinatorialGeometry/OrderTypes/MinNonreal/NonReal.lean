/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.MinNonreal.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# `χ_l` is not realizable

J. Bokowski, B. Sturmfels, *An infinite family of minor-minimal nonrealizable 3-chirotopes*,
Math. Z. 200 (1989) 583–589, p. 586, proof of Lemma 1 (i) (after Goodman–Pollack): in a
realization `x`, for every `i` the points `x_i, x_{i+1}, x_{i+2}, x_{i+3}` and `x_{i'}` force
`⟨(x_{i+3} - x_i) ∧ (x_{i+2} - x_{i+1}), e_3⟩ > 0`, but the sum over `i` vanishes.

The forcing is the bi-quadratic final polynomial (identity `cr_mul_det3`)
`cross(b-a, d-c) [acp] = ([cdp] - [acd]) [abc] + [abp] [acd]`
with `a, c, d, b = x_i, x_{i+1}, x_{i+2}, x_{i+3}`, `p = x_{i'}` and the signs
`[abp] = +`, `[cdp] = -`, `[acd] = +`, `[abc] = -`, `[acp] = +` of `χ_l`.

Main result: `not_realizable_bsChirotope` (`l ≥ 5`).
-/

namespace OrderTypes.MinNonreal

open Finset

variable {l : ℕ}

/-- The cross product `u₁ v₂ - u₂ v₁` (the paper's `⟨u ∧ v, e₃⟩`). -/
def cr (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The bi-quadratic final polynomial. -/
theorem cr_mul_det3 (a b c d p : ℝ × ℝ) :
    cr (b - a) (d - c) * det3 a c p =
      (det3 c d p - det3 a c d) * det3 a b c + det3 a b p * det3 a c d := by
  simp only [cr, det3_eq, Prod.fst_sub, Prod.snd_sub]; ring

theorem cr_pos_of_orient {a b c d p : ℝ × ℝ} (h1 : orient a b p = 1) (h2 : orient c d p = -1)
    (h3 : orient a c d = 1) (h4 : orient a b c = -1) (h5 : orient a c p = 1) :
    0 < cr (b - a) (d - c) := by
  simp only [orient, sign_eq_one_iff, sign_eq_neg_one_iff] at h1 h2 h3 h4 h5
  have key := cr_mul_det3 a b c d p
  have : 0 < cr (b - a) (d - c) * det3 a c p := by rw [key]; nlinarith
  by_contra hc
  push Not at hc
  nlinarith

/-- The sum over `i` of `cross(x_{i+3} - x_i, x_{i+2} - x_{i+1})` vanishes. -/
theorem sum_cr_eq_zero [NeZero l] (x : Fin l → ℝ × ℝ) :
    ∑ i, cr (x (i + 3) - x i) (x (i + 2) - x (i + 1)) = 0 := by
  have sh : ∀ (f : Fin l → ℝ) (k : Fin l), ∑ i, f (i + k) = ∑ i, f i := fun f k =>
    Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _ => rfl)
  have e1 : ∀ i : Fin l, i + 3 = i + 2 + 1 := fun i => by
    rw [add_assoc]; congr 1; ext; simp [Fin.val_add]
  have e2 : ∀ i : Fin l, i + 3 = i + 1 + 2 := fun i => by
    rw [add_assoc]; congr 1; ext; simp [Fin.val_add]
  have hexp : ∀ i : Fin l, cr (x (i + 3) - x i) (x (i + 2) - x (i + 1)) =
      -cr (x (i + 2)) (x (i + 2 + 1)) + cr (x (i + 1)) (x (i + 1 + 2)) -
        cr (x i) (x (i + 2)) + cr (x i) (x (i + 1)) := by
    intro i
    rw [← e1, ← e2]
    simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
  simp only [hexp, sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  rw [sh (fun j => cr (x j) (x (j + 1))) 2, sh (fun j => cr (x j) (x (j + 2))) 1]
  ring

/-! ### The five signs -/

section Signs

variable [NeZero l] (hl : 5 ≤ l)
include hl

theorem add_ne_self_one (i : Fin l) : i + 1 ≠ i := by
  intro h
  have e := zz_add i 1
  rw [h, zz_one (by omega)] at e
  have := zz_lt i
  split_ifs at e <;> omega

theorem add_ne_self_two (i : Fin l) : i + 2 ≠ i := by
  intro h
  have e := zz_add i 2
  rw [h, zz_two (by omega)] at e
  have := zz_lt i
  split_ifs at e <;> omega

theorem one_ne_two' : (1 : Fin l) ≠ 2 := by
  intro h
  have := congrArg zz h
  rw [zz_one (by omega), zz_two (by omega)] at this
  omega

theorem vvf_i_i3 (i : Fin l) : vvf i (i + 3) i = 1 := by
  have nb : ¬Bent i (i + 3) i := by
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact add_ne_self_one hl i h.symm
    · exact add_ne_self_two hl i h.symm
  have h0 := zz_nonneg i; have h1 := zz_lt i
  have e := zz_add i 3
  rw [zz_three (by omega)] at e
  unfold vvf; rw [if_neg nb, one_mul]
  have hl0 : 0 < l := by omega
  split_ifs at e <;> rw [e] <;>
    simp (disch := omega) only [sgnS_of_pos hl0, sgnS_of_neg, sgnP_of_lt hl0, sgnP_of_ge] <;>
    decide

theorem vvf_i1_i2 (i : Fin l) : vvf (i + 1) (i + 2) i = -1 := by
  have hb : Bent (i + 1) (i + 2) i := Or.inl ⟨rfl, rfl⟩
  have h0 := zz_nonneg i; have h1 := zz_lt i
  have e1 := zz_add i 1; have e2 := zz_add i 2
  rw [zz_one (by omega)] at e1; rw [zz_two (by omega)] at e2
  unfold vvf; rw [if_pos hb]
  have hl0 : 0 < l := by omega
  split_ifs at e1 e2 <;> rw [e1, e2] <;>
    simp (disch := omega) only [sgnS_of_pos hl0, sgnS_of_neg, sgnP_of_lt hl0, sgnP_of_ge] <;>
    first
    | decide
    | (rw [show 2 * zz i + 3 - (zz i + 1 - l) - (zz i + 2 - l) = 0 + 2 * (l : ℤ) by ring,
        sgnP_add_two_mul, sgnP_of_lt hl0 le_rfl (by positivity)]; decide)

theorem vvf_i_i1 (i : Fin l) : vvf i (i + 1) i = 1 := by
  have nb : ¬Bent i (i + 1) i := by
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact add_ne_self_one hl i h.symm
    · exact add_ne_self_two hl i h.symm
  have h0 := zz_nonneg i; have h1 := zz_lt i
  have e := zz_add i 1
  rw [zz_one (by omega)] at e
  unfold vvf; rw [if_neg nb, one_mul]
  have hl0 : 0 < l := by omega
  split_ifs at e <;> rw [e] <;>
    simp (disch := omega) only [sgnS_of_pos hl0, sgnS_of_neg, sgnP_of_lt hl0, sgnP_of_ge] <;>
    decide

theorem vvv_i_i1_i2 (i : Fin l) : vvv i (i + 1) (i + 2) = 1 := by
  have h0 := zz_nonneg i; have h1 := zz_lt i
  have e1 := zz_add i 1; have e2 := zz_add i 2
  rw [zz_one (by omega)] at e1; rw [zz_two (by omega)] at e2
  unfold vvv
  have hl0 : 0 < l := by omega
  split_ifs at e1 e2 <;> rw [e1, e2] <;>
    simp (disch := omega) only [sgnS_of_pos hl0, sgnS_of_neg] <;>
    decide

theorem vvv_i_i3_i1 (i : Fin l) : vvv i (i + 3) (i + 1) = -1 := by
  have h0 := zz_nonneg i; have h1 := zz_lt i
  have e1 := zz_add i 1; have e3 := zz_add i 3
  rw [zz_one (by omega)] at e1; rw [zz_three (by omega)] at e3
  unfold vvv
  have hl0 : 0 < l := by omega
  split_ifs at e1 e3 <;> rw [e1, e3] <;>
    simp (disch := omega) only [sgnS_of_pos hl0, sgnS_of_neg] <;>
    first | decide | (exfalso; omega)

end Signs

/-- **`χ_l` is not realizable** by points in the plane (Bokowski–Sturmfels 1989, p. 586,
Lemma 1, proof (i)). -/
theorem not_realizable_bsChirotope [NeZero l] (hl : 5 ≤ l) : ¬Realizable (bsChirotope l) := by
  rintro ⟨P, hP⟩
  set Q : El l → ℝ × ℝ := P ∘ (labeling l).symm
  have hQ : ∀ x y z, orient (Q x) (Q y) (Q z) = chiS x y z := by
    intro x y z
    have := congrFun (congrFun (congrFun hP ((labeling l).symm x)) ((labeling l).symm y))
      ((labeling l).symm z)
    simpa [chirotope, bsChirotope, Q] using this
  set x : Fin l → ℝ × ℝ := fun i => Q (.inl i)
  have hpos : ∀ i, 0 < cr (x (i + 3) - x i) (x (i + 2) - x (i + 1)) := by
    intro i
    refine cr_pos_of_orient (p := Q (.inr i)) ?_ ?_ ?_ ?_ ?_
    · rw [hQ]; exact vvf_i_i3 hl i
    · rw [hQ]; exact vvf_i1_i2 hl i
    · rw [hQ]; exact vvv_i_i1_i2 hl i
    · rw [hQ]; exact vvv_i_i3_i1 hl i
    · rw [hQ]; exact vvf_i_i1 hl i
  have := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  rw [sum_cr_eq_zero] at this
  exact lt_irrefl _ this

end OrderTypes.MinNonreal
