/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fans of almost-horizontal lines

Sign computations for the construction of arXiv:2007.15334, Section 2, in an abstract form.
The points `L i = (-σ i, A + s i)` and `R j = (m + σ j, A + s j)` (with `0 ≤ σ ≤ p`) span
almost-horizontal lines. A point `z` "in the wedge `(a, b)`", i.e. close to the middle line
between `L a R b` and `L a R (b+1)`, lies above the line `L a'' R b''` if and only if
`(a'', b'') ≤ (a, b)` lexicographically (`sign_detZ_LR`). The vertical lines through
`D i = (A + s i, -σ i)` and `U j = (A + s j, m + σ j)` are handled by swapping coordinates.
-/

namespace OrderTypes.Wedge

theorem abs_mul_le' {a b P Q : ℤ} (ha : |a| ≤ P) (hb : |b| ≤ Q) : |a * b| ≤ P * Q := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

variable (s A m : ℤ) (σ : ℕ → ℤ)

/-- Left points `L i = (-σ i, A + s i)`. -/
def Lp (i : ℕ) : ℤ × ℤ := (-σ i, A + s * i)
/-- Right points `R j = (m + σ j, A + s j)`. -/
def Rp (j : ℕ) : ℤ × ℤ := (m + σ j, A + s * j)
/-- Bottom points `D i = (A + s i, -σ i)`. -/
def Dp (i : ℕ) : ℤ × ℤ := (A + s * i, -σ i)
/-- Top points `U j = (A + s j, m + σ j)`. -/
def Up (j : ℕ) : ℤ × ℤ := (A + s * j, m + σ j)

theorem Dp_eq_swap (i : ℕ) : Dp s A σ i = (Lp s A σ i).swap := rfl
theorem Up_eq_swap (j : ℕ) : Up s A m σ j = (Rp s A m σ j).swap := rfl

theorem detZ_LR (a b : ℕ) (z : ℤ × ℤ) :
    detZ (Lp s A σ a) (Rp s A m σ b) z =
      (m + σ b + σ a) * (z.2 - A - s * a) - s * ((b : ℤ) - a) * (z.1 + σ a) := by
  simp only [detZ, Lp, Rp]; ring

theorem detZ_DU (a b : ℕ) (z : ℤ × ℤ) :
    detZ (Dp s A σ a) (Up s A m σ b) z = -detZ (Lp s A σ a) (Rp s A m σ b) z.swap := by
  rw [Dp_eq_swap, Up_eq_swap, ← detZ_swap]; rfl

variable {s A m σ}

/-- **Sign pattern of a wedge point.** -/
theorem sign_detZ_LR {p E B : ℤ} (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ p) {a b : ℕ} {z : ℤ × ℤ}
    (hs : 0 < s) (hm : 0 < m) (hsp : s * p ≤ A) (hpA : p ≤ A)
    (hz1 : 0 ≤ z.1) (hz1' : z.1 ≤ 3 * A) (hX : A ≤ 2 * (z.1 + σ a))
    (hY : |z.2 - A - s * a| ≤ B)
    (hE : |2 * m * (z.2 - A - s * a) - s * (2 * ((b : ℤ) - a) + 1) * (z.1 + σ a)| ≤ E)
    (h1 : 2 * E + 8 * p * B < s * A) (h2 : 4 * A * A < m * (s - B))
    {a' b' : ℕ} (ha' : (a' : ℤ) ≤ p) (hb' : (b' : ℤ) ≤ p) :
    (a' < a ∨ (a' = a ∧ b' ≤ b) → 0 < detZ (Lp s A σ a') (Rp s A m σ b') z) ∧
      (¬ (a' < a ∨ (a' = a ∧ b' ≤ b)) → detZ (Lp s A σ a') (Rp s A m σ b') z < 0) := by
  rw [detZ_LR]
  have hB : 0 ≤ B := (abs_nonneg _).trans hY
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE
  obtain ⟨hσa0, hσap⟩ := hσ a
  obtain ⟨hσa'0, hσa'p⟩ := hσ a'
  obtain ⟨hσb'0, hσb'p⟩ := hσ b'
  have hp0 : 0 ≤ p := hσa0.trans hσap
  have hA0 : 0 ≤ A := hp0.trans hpA
  set Y := z.2 - A - s * a with hYdef
  set X := z.1 + σ a with hXdef
  -- the bound on the second term, used when `a' ≠ a`
  have hsec : |s * ((b' : ℤ) - a') * (z.1 + σ a')| ≤ A * (4 * A) := by
    apply abs_mul_le'
    · rw [abs_mul, abs_of_pos hs]
      calc s * |(b' : ℤ) - a'| ≤ s * p := by
            apply mul_le_mul_of_nonneg_left _ hs.le
            rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg a' : (0 : ℤ) ≤ a'),
              (Nat.cast_nonneg b' : (0 : ℤ) ≤ b')]
        _ ≤ A := hsp
    · rw [abs_le]; constructor <;> linarith
  have hsec' := abs_le.1 hsec
  have hmσ : m ≤ m + σ b' + σ a' := by linarith
  have hsB : 0 ≤ s - B := by
    by_contra hc
    have := mul_neg_of_pos_of_neg hm (lt_of_not_ge hc)
    have : 0 ≤ 4 * A * A := by positivity
    linarith
  by_cases haa : a' = a
  · subst haa
    -- `2 detZ = (2mY - sβX) + s (2(b - b') + 1) X + 2 (σ a' + σ b') Y`
    have hid : 2 * ((m + σ b' + σ a') * Y - s * ((b' : ℤ) - a') * X) =
        (2 * m * Y - s * (2 * ((b : ℤ) - a') + 1) * X) + s * (2 * ((b : ℤ) - b') + 1) * X +
          2 * (σ a' + σ b') * Y := by ring
    have hthird : |2 * (σ a' + σ b') * Y| ≤ (4 * p) * B := by
      apply abs_mul_le' _ hY
      rw [abs_le]; constructor <;> linarith
    have ht := abs_le.1 hthird
    have hf := abs_le.1 hE
    have hX0 : 0 ≤ X := by linarith
    have hsX : s * A ≤ 2 * (s * X) := by
      have := mul_le_mul_of_nonneg_left hX hs.le; linarith
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact absurd h (lt_irrefl _)
      have hk : (1 : ℤ) ≤ 2 * ((b : ℤ) - b') + 1 := by
        have : (b' : ℤ) ≤ b := by exact_mod_cast h
        linarith
      have hmid : s * X ≤ s * (2 * ((b : ℤ) - b') + 1) * X := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hs.le) hX0
        linarith
      linarith
    · intro h
      have hbb : b < b' := by
        by_contra h'; exact h (Or.inr ⟨rfl, Nat.le_of_not_lt h'⟩)
      have hk : 2 * ((b : ℤ) - b') + 1 ≤ -1 := by
        have : (b : ℤ) + 1 ≤ b' := by exact_mod_cast hbb
        linarith
      have hmid : s * (2 * ((b : ℤ) - b') + 1) * X ≤ -(s * X) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hs.le) hX0
        linarith
      linarith
  · have hY' := abs_le.1 hY
    rcases Nat.lt_or_gt_of_ne haa with hlt | hgt
    · constructor
      · intro _
        have hsa : s ≤ s * ((a : ℤ) - a') := by
          have : (1 : ℤ) ≤ (a : ℤ) - a' := by
            have : (a' : ℤ) + 1 ≤ a := by exact_mod_cast hlt
            linarith
          have := mul_le_mul_of_nonneg_left this hs.le; linarith
        have hW : z.2 - A - s * a' = Y + s * ((a : ℤ) - a') := by rw [hYdef]; ring
        have hpos : s - B ≤ z.2 - A - s * a' := by linarith
        have hfirst : m * (s - B) ≤ (m + σ b' + σ a') * (z.2 - A - s * a') := by
          have h0 : 0 ≤ s - B := hsB
          calc m * (s - B) ≤ m * (z.2 - A - s * a') := mul_le_mul_of_nonneg_left hpos hm.le
            _ ≤ _ := mul_le_mul_of_nonneg_right hmσ (h0.trans hpos)
        linarith
      · intro h; exact absurd (Or.inl hlt) h
    · constructor
      · rintro (h | ⟨h, -⟩)
        · omega
        · omega
      · intro _
        have hsa : s ≤ s * ((a' : ℤ) - a) := by
          have : (1 : ℤ) ≤ (a' : ℤ) - a := by
            have : (a : ℤ) + 1 ≤ a' := by exact_mod_cast hgt
            linarith
          have := mul_le_mul_of_nonneg_left this hs.le; linarith
        have hneg : z.2 - A - s * a' ≤ -(s - B) := by
          have : z.2 - A - s * a' = Y - s * ((a' : ℤ) - a) := by rw [hYdef]; ring
          linarith
        have hfirst : (m + σ b' + σ a') * (z.2 - A - s * a') ≤ -(m * (s - B)) := by
          have hn : z.2 - A - s * a' ≤ 0 := by linarith
          calc (m + σ b' + σ a') * (z.2 - A - s * a') ≤ m * (z.2 - A - s * a') :=
                mul_le_mul_of_nonpos_right hmσ hn
            _ ≤ m * (-(s - B)) := mul_le_mul_of_nonneg_left hneg hm.le
            _ = -(m * (s - B)) := by ring
        linarith

end OrderTypes.Wedge
