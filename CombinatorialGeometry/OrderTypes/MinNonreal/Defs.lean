/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.Chirotope3
import Mathlib.Data.Fin.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Bokowski–Sturmfels chirotopes `χ_l`

J. Bokowski, B. Sturmfels, *An infinite family of minor-minimal nonrealizable 3-chirotopes*,
Math. Z. 200 (1989) 583–589, p. 586 (Definition of `χ_l`, Fig. 1): a regular `l`-gon with
vertices `V_0, …, V_{l-1}` (counterclockwise) and for every `i` a point `F_i` (the paper's `i'`)
at infinity in the direction of the parallel lines `V_i V_{i+3}` and `V_{i+1} V_{i+2}`, bent so
that `χ(V_i, V_{i+3}, F_i) = +1` and `χ(V_{i+1}, V_{i+2}, F_i) = -1`. Indices modulo `l`.

The paper leaves the orientations of `F_i` with the other chords parallel to `V_i V_{i+3}` and of
triples with two or three far points undefined. Completion (decision MN-D1 in
`_private/doc/ordertypes-minimal.md`): `F_i` is the point at infinity in the direction of
`V_i → V_{i+3}` turned by an infinitesimal angle counterclockwise, and only
`χ(V_{i+1}, V_{i+2}, F_i)` is flipped. With `ω = π / l`, `s(k) = sign sin(kω)` (`sgnS`) and
`s⁺(k) = sign sin(kω + 0⁺)` (`sgnP`), and vertex indices `a, b, c` and far indices `i` read as
integers in `{0, …, l-1}`:
* `χ(V_a, V_b, V_c) = χ(F_a, F_b, F_c) = s(b-a) s(c-b) s(c-a)`;
* `χ(V_a, V_b, F_i) = s⁺(2i+3-a-b) s(b-a)`, negated if `{a, b} = {i+1, i+2}`;
* `χ(V_c, F_a, F_b) = s(2(b-a))`;
* the other orders by alternation.

Main definitions: `sgnP`, `sgnS`, `chiS` (on `Fin l ⊕ Fin l`, `inl a = V_a`, `inr i = F_i`),
`bsChirotope l : Chirotope (2 * l)`.
-/

namespace OrderTypes.MinNonreal

variable (l : ℕ)

/-- `s⁺(k)`: the sign of `sin (kπ/l + 0⁺)`, i.e. `+1` iff `k mod 2l < l`. -/
def sgnP (k : ℤ) : SignType := if k % (2 * (l : ℤ)) < l then 1 else -1

/-- `s(k)`: the sign of `sin (kπ/l)`. -/
def sgnS (k : ℤ) : SignType := if k % (l : ℤ) = 0 then 0 else sgnP l k

/-- The elements of `χ_l`: `inl a` is the vertex `V_a`, `inr i` is the far point `F_i`. -/
abbrev El := Fin l ⊕ Fin l

variable {l}

/-- A residue as an integer in `{0, …, l-1}`. -/
def zz (a : Fin l) : ℤ := (a : ℕ)

/-- Cyclic orientation of three vertices (or three far points). -/
def vvv (a b c : Fin l) : SignType :=
  sgnS l (zz b - zz a) * sgnS l (zz c - zz b) * sgnS l (zz c - zz a)

/-- `{a, b} = {i+1, i+2}`: the chord whose orientation with `F_i` is bent. -/
def Bent [NeZero l] (a b i : Fin l) : Prop :=
  (a = i + 1 ∧ b = i + 2) ∨ (a = i + 2 ∧ b = i + 1)

open Classical in
/-- `χ(V_a, V_b, F_i)`. -/
noncomputable def vvf [NeZero l] (a b i : Fin l) : SignType :=
  (if Bent a b i then -1 else 1) * (sgnP l (2 * zz i + 3 - zz a - zz b) * sgnS l (zz b - zz a))

/-- `χ(V_c, F_a, F_b)` (independent of `c`). -/
def vff (a b : Fin l) : SignType := sgnS l (2 * (zz b - zz a))

/-- The Bokowski–Sturmfels sign map on `Fin l ⊕ Fin l`. -/
noncomputable def chiS [NeZero l] : El l → El l → El l → SignType
  | .inl a, .inl b, .inl c => vvv a b c
  | .inl a, .inl b, .inr i => vvf a b i
  | .inl a, .inr i, .inl b => -vvf a b i
  | .inr i, .inl a, .inl b => vvf a b i
  | .inl _, .inr a, .inr b => vff a b
  | .inr a, .inl _, .inr b => -vff a b
  | .inr a, .inr b, .inl _ => vff a b
  | .inr a, .inr b, .inr c => vvv a b c

/-- The labeling `Fin (2 l) ≃ Fin l ⊕ Fin l`: `0, …, l-1` are the vertices, `l, …, 2l-1` the
far points. -/
def labeling (l : ℕ) : Fin (2 * l) ≃ El l :=
  (finCongr (two_mul l)).trans finSumFinEquiv.symm

/-- **The Bokowski–Sturmfels chirotope** `χ_l` on `2 l` elements (Bokowski–Sturmfels 1989,
p. 586, completed by decision MN-D1). -/
noncomputable def bsChirotope (l : ℕ) [NeZero l] : Chirotope (2 * l) :=
  fun x y z => chiS (labeling l x) (labeling l y) (labeling l z)

/-! ### Evaluating `sgnP` and `sgnS` -/

section Eval

variable (hl : 0 < l)
include hl

theorem sgnP_of_lt {k : ℤ} (h0 : 0 ≤ k) (h1 : k < l) : sgnP l k = 1 := by
  unfold sgnP
  rw [Int.emod_eq_of_lt h0 (by omega), if_pos h1]

omit hl in
theorem sgnP_of_ge {k : ℤ} (h0 : (l : ℤ) ≤ k) (h1 : k < 2 * l) : sgnP l k = -1 := by
  unfold sgnP
  rw [Int.emod_eq_of_lt (by omega) h1, if_neg (by omega)]

omit hl in
theorem sgnP_add_two_mul (k : ℤ) : sgnP l (k + 2 * l) = sgnP l k := by
  unfold sgnP; rw [Int.add_emod_right]

theorem sgnP_add (k : ℤ) : sgnP l (k + l) = -sgnP l k := by
  unfold sgnP
  have h2 : (0 : ℤ) < 2 * l := by omega
  have hr := Int.emod_nonneg k h2.ne'
  have hr' := Int.emod_lt_of_pos k h2
  have hk : k + l = (k % (2 * l) + l) + 2 * l * (k / (2 * l)) := by
    have := Int.mul_ediv_add_emod k (2 * l); linarith
  rw [hk, Int.add_mul_emod_self_left]
  by_cases h : k % (2 * l) < l
  · rw [Int.emod_eq_of_lt (by omega) (by omega), if_neg (by omega), if_pos h]
  · have : k % (2 * l) + l = (k % (2 * l) - l) + 2 * l := by ring
    rw [this, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega), if_pos (by omega),
      if_neg h]; rfl

theorem sgnP_sub (k : ℤ) : sgnP l (k - l) = -sgnP l k := by
  have := sgnP_add hl (k - l); rw [sub_add_cancel] at this; rw [this, neg_neg]

omit hl in
theorem sgnP_neg_of_lt {k : ℤ} (h0 : -(l : ℤ) ≤ k) (h1 : k < 0) : sgnP l k = -1 := by
  rw [← sgnP_add_two_mul, sgnP_of_ge (by omega) (by omega)]

omit hl in
theorem sgnS_of_mod_ne {k : ℤ} (h : k % (l : ℤ) ≠ 0) : sgnS l k = sgnP l k := by
  unfold sgnS; rw [if_neg h]

omit hl in
theorem sgnS_of_dvd {k : ℤ} (h : (l : ℤ) ∣ k) : sgnS l k = 0 := by
  unfold sgnS; rw [if_pos (Int.emod_eq_zero_of_dvd h)]

theorem sgnS_of_pos {k : ℤ} (h0 : 0 < k) (h1 : k < l) : sgnS l k = 1 := by
  rw [sgnS_of_mod_ne (by rw [Int.emod_eq_of_lt (by omega) h1]; omega), sgnP_of_lt hl h0.le h1]

omit hl in
theorem sgnS_of_neg {k : ℤ} (h0 : -(l : ℤ) < k) (h1 : k < 0) : sgnS l k = -1 := by
  have : k % (l : ℤ) ≠ 0 := by
    have e : k = (k + l) + (l : ℤ) * (-1) := by ring
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  rw [sgnS_of_mod_ne this, sgnP_neg_of_lt h0.le h1]

theorem sgnS_add (k : ℤ) : sgnS l (k + l) = -sgnS l k := by
  unfold sgnS
  rw [Int.add_emod_right]
  split_ifs
  · rfl
  · exact sgnP_add hl k

theorem sgnS_sub (k : ℤ) : sgnS l (k - l) = -sgnS l k := by
  have := sgnS_add hl (k - l); rw [sub_add_cancel] at this; rw [this, neg_neg]

theorem sgnS_neg (k : ℤ) : sgnS l (-k) = -sgnS l k := by
  by_cases hd : (l : ℤ) ∣ k
  · rw [sgnS_of_dvd hd, sgnS_of_dvd ((dvd_neg).2 hd), neg_zero]
  · have hd' : ¬(l : ℤ) ∣ -k := fun h => hd ((dvd_neg).1 h)
    rw [sgnS_of_mod_ne (fun h => hd' (Int.dvd_of_emod_eq_zero h)),
      sgnS_of_mod_ne (fun h => hd (Int.dvd_of_emod_eq_zero h))]
    unfold sgnP
    have h2 : (0 : ℤ) < 2 * l := by omega
    have hr := Int.emod_nonneg k h2.ne'
    have hr' := Int.emod_lt_of_pos k h2
    -- `-k ≡ 2l - (k mod 2l)`
    have hk : -k = (2 * l - k % (2 * l)) + 2 * l * (-(k / (2 * l)) - 1) := by
      have := Int.mul_ediv_add_emod k (2 * l); linarith
    have hne : k % (2 * l) ≠ 0 ∧ k % (2 * l) ≠ l := by
      constructor <;> intro h <;> apply hd
      · have := Int.mul_ediv_add_emod k (2 * l)
        exact ⟨2 * (k / (2 * l)), by linarith⟩
      · have := Int.mul_ediv_add_emod k (2 * l)
        exact ⟨2 * (k / (2 * l)) + 1, by linarith⟩
    rw [hk, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    by_cases h : k % (2 * l) < l
    · rw [if_neg (by omega), if_pos h]
    · rw [if_pos (by omega), if_neg h]; rfl

end Eval

theorem sgnP_ne_zero (k : ℤ) : sgnP l k ≠ 0 := by
  unfold sgnP; split_ifs <;> decide

/-! ### Residues as integers -/

theorem zz_lt (a : Fin l) : zz a < l := by unfold zz; exact_mod_cast a.isLt

theorem zz_nonneg (a : Fin l) : 0 ≤ zz a := by unfold zz; positivity

theorem zz_inj {a b : Fin l} (h : zz a = zz b) : a = b := by
  unfold zz at h; exact Fin.ext (by exact_mod_cast h)

theorem zz_add [NeZero l] (a b : Fin l) :
    zz (a + b) = if zz a + zz b < l then zz a + zz b else zz a + zz b - l := by
  unfold zz
  rw [Fin.val_add]
  have ha := a.isLt; have hb := b.isLt
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]; push_cast; ring
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; push_cast [Nat.cast_sub (by omega : l ≤ (a : ℕ) + b)]; ring

theorem zz_one [NeZero l] (hl : 1 < l) : zz (1 : Fin l) = 1 := by
  unfold zz; simp [Nat.mod_eq_of_lt hl]

theorem zz_two [NeZero l] (hl : 2 < l) : zz (2 : Fin l) = 2 := by
  unfold zz; simp [Nat.mod_eq_of_lt hl]

theorem zz_three [NeZero l] (hl : 3 < l) : zz (3 : Fin l) = 3 := by
  unfold zz; simp [Nat.mod_eq_of_lt hl]

theorem neg_ne_zero_of {s : SignType} (h : s ≠ 0) : -s ≠ 0 := by simpa using h

/-- The sign of a nonzero difference of residues. -/
theorem sgnS_sub_ne_zero (hl : 0 < l) {a b : Fin l} (h : a ≠ b) : sgnS l (zz b - zz a) ≠ 0 := by
  have ha := zz_lt a; have hb := zz_lt b; have ha0 := zz_nonneg a; have hb0 := zz_nonneg b
  have hne : zz b - zz a ≠ 0 := fun e => h (zz_inj (by omega))
  rcases lt_or_gt_of_ne hne with hn | hn
  · rw [sgnS_of_neg (by omega) hn]; decide
  · rw [sgnS_of_pos hl hn (by omega)]; decide

/-- For odd `l`, `l ∣ 2 x` implies `l ∣ x`. -/
theorem dvd_of_dvd_two_mul (hodd : Odd l) {x : ℤ} (h : (l : ℤ) ∣ 2 * x) : (l : ℤ) ∣ x := by
  obtain ⟨m, hm⟩ := hodd
  have h1 : (l : ℤ) ∣ 2 * x * (m + 1) := dvd_mul_of_dvd_left h _
  have h2 : 2 * x * (m + 1) = (l : ℤ) * x + x := by rw [hm]; push_cast; ring
  rw [h2] at h1
  exact (dvd_add_right (dvd_mul_right _ _)).1 h1

theorem vff_ne_zero (hodd : Odd l) {a b : Fin l} (h : a ≠ b) : vff a b ≠ 0 := by
  have hl : 0 < l := hodd.pos
  have ha := zz_lt a; have hb := zz_lt b; have ha0 := zz_nonneg a; have hb0 := zz_nonneg b
  unfold vff sgnS
  rw [if_neg]
  · exact sgnP_ne_zero _
  · intro h0
    obtain ⟨q, hq⟩ := dvd_of_dvd_two_mul hodd (Int.dvd_of_emod_eq_zero h0)
    have : q = 0 := by
      rcases lt_trichotomy q 0 with hq0 | hq0 | hq0
      · nlinarith
      · exact hq0
      · nlinarith
    exact h (zz_inj (by subst this; omega))

theorem vvv_ne_zero (hl : 0 < l) {a b c : Fin l} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    vvv a b c ≠ 0 := by
  unfold vvv
  exact mul_ne_zero (mul_ne_zero (sgnS_sub_ne_zero hl hab) (sgnS_sub_ne_zero hl hbc))
    (sgnS_sub_ne_zero hl hac)

theorem vvf_ne_zero [NeZero l] {a b : Fin l} (i : Fin l) (hab : a ≠ b) : vvf a b i ≠ 0 := by
  unfold vvf
  refine mul_ne_zero (by split_ifs <;> decide) (mul_ne_zero (sgnP_ne_zero _) ?_)
  exact sgnS_sub_ne_zero (Nat.pos_of_ne_zero (NeZero.ne l)) hab

/-- `χ_l` is uniform (simplicial): non-zero on triples of distinct elements. -/
theorem chiS_ne_zero (hodd : Odd l) [NeZero l] {x y z : El l} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : chiS x y z ≠ 0 := by
  have hl : 0 < l := hodd.pos
  rcases x with a | a <;> rcases y with b | b <;> rcases z with c | c <;>
    simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true] at hxy hxz hyz <;>
    simp only [chiS]
  · exact vvv_ne_zero hl hxy hxz hyz
  · exact vvf_ne_zero c hxy
  · exact neg_ne_zero_of (vvf_ne_zero b hxz)
  · exact vff_ne_zero hodd hyz
  · exact vvf_ne_zero a hyz
  · exact neg_ne_zero_of (vff_ne_zero hodd hxz)
  · exact vff_ne_zero hodd hxy
  · exact vvv_ne_zero hl hxy hxz hyz

end OrderTypes.MinNonreal
