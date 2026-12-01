/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.Wedge
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The frame `D ∪ U ∪ L ∪ R` is non-degenerate

arXiv:2007.15334, Section 2: the four copies `D, U, L, R` of the point set `Q_p` (scaled and
translated) form a non-degenerate point set. Abstract version: `σ : ℕ → ℤ` with `0 ≤ σ ≤ p` and
the "Vandermonde" condition `hvand` (for `σ i = i² mod p` it is checked in `Construction.lean`).

* two points of the same copy and a third point of the same copy: `hvand`;
* two points of the same copy and a point of another copy: the line through the two points is
  almost parallel to the copy and the third point is far away;
* three different copies: two of them are opposite (`D, U` or `L, R`), and the third point is
  far from the line through those two.
-/

namespace OrderTypes.Wedge

variable {s A m p : ℤ} {σ : ℕ → ℤ}

/-- The Vandermonde-type expression of three indices. -/
def vand (σ : ℕ → ℤ) (i j k : ℕ) : ℤ :=
  ((j : ℤ) - i) * (σ k - σ i) - (σ j - σ i) * ((k : ℤ) - i)

/-- The four copies `D, U, L, R` (`q = 0, 1, 2, 3`). -/
def FP (s A m : ℤ) (σ : ℕ → ℤ) : Fin 4 → ℕ → ℤ × ℤ
  | 0, i => Dp s A σ i
  | 1, i => Up s A m σ i
  | 2, i => Lp s A σ i
  | 3, i => Rp s A m σ i

/-- Reflection `x ↦ m - x`. -/
def refl (m : ℤ) (z : ℤ × ℤ) : ℤ × ℤ := (m - z.1, z.2)

theorem detZ_refl (u v w : ℤ × ℤ) : detZ (refl m u) (refl m v) (refl m w) = -detZ u v w := by
  simp only [detZ, refl]; ring

theorem refl_Rp (i : ℕ) : refl m (Rp s A m σ i) = Lp s A σ i := by
  simp [refl, Rp, Lp]

/-! ### Same copy -/

theorem detZ_same (q : Fin 4) (i j k : ℕ) :
    detZ (FP s A m σ q i) (FP s A m σ q j) (FP s A m σ q k) = s * vand σ i j k ∨
      detZ (FP s A m σ q i) (FP s A m σ q j) (FP s A m σ q k) = -(s * vand σ i j k) := by
  fin_cases q <;> simp only [FP, detZ, Dp, Up, Lp, Rp, vand] <;>
    first | (left; ring1) | (right; ring1)

/-! ### Two points of one copy, the third point far away -/

theorem detZ_LL_ne (hs : 0 < s) (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ p) (hsp : s * p ≤ A)
    (hF2 : p * (m + p + 2 * A) < s * A) (hm0 : 0 ≤ m) {i j : ℕ} (hij : i ≠ j) (hi : (i : ℤ) ≤ p)
    {z : ℤ × ℤ} (hz1 : A ≤ z.1) (hz2 : -p ≤ z.2) (hz2' : z.2 ≤ m + p) :
    detZ (Lp s A σ i) (Lp s A σ j) z ≠ 0 := by
  have e : detZ (Lp s A σ i) (Lp s A σ j) z =
      -((σ j - σ i) * (z.2 - A - s * i)) - s * ((j : ℤ) - i) * (z.1 + σ i) := by
    simp only [detZ, Lp]; ring
  rw [e]
  obtain ⟨hi0, hip⟩ := hσ i
  obtain ⟨hj0, hjp⟩ := hσ j
  have hp0 : 0 ≤ p := hi0.trans hip
  have hA0 : 0 ≤ A := le_trans (mul_nonneg hs.le hp0) hsp
  have hsi : s * i ≤ A := le_trans (mul_le_mul_of_nonneg_left hi hs.le) hsp
  have hsi0 : 0 ≤ s * i := mul_nonneg hs.le (Nat.cast_nonneg _)
  have hfirst : |(σ j - σ i) * (z.2 - A - s * i)| ≤ p * (m + p + 2 * A) := by
    apply abs_mul_le' <;> rw [abs_le] <;> constructor <;> linarith
  have hf := abs_le.1 hfirst
  have hX : A ≤ z.1 + σ i := by linarith
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have hk : (1 : ℤ) ≤ (j : ℤ) - i := by
      have : (i : ℤ) + 1 ≤ j := by exact_mod_cast h
      linarith
    have : s * A ≤ s * ((j : ℤ) - i) * (z.1 + σ i) := by
      calc s * A = s * 1 * A := by ring
        _ ≤ s * ((j : ℤ) - i) * A :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hs.le) hA0
        _ ≤ s * ((j : ℤ) - i) * (z.1 + σ i) :=
            mul_le_mul_of_nonneg_left hX (mul_nonneg hs.le (by linarith))
    intro h0; linarith
  · have hk : (j : ℤ) - i ≤ -1 := by
      have : (j : ℤ) + 1 ≤ i := by exact_mod_cast h
      linarith
    have : s * ((j : ℤ) - i) * (z.1 + σ i) ≤ -(s * A) := by
      calc s * ((j : ℤ) - i) * (z.1 + σ i) ≤ s * ((j : ℤ) - i) * A :=
            mul_le_mul_of_nonpos_left hX (mul_nonpos_of_nonneg_of_nonpos hs.le (by linarith))
        _ ≤ s * (-1) * A := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hs.le) hA0
        _ = -(s * A) := by ring
    intro h0; linarith

theorem detZ_RR_ne (hs : 0 < s) (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ p) (hsp : s * p ≤ A)
    (hF2 : p * (m + p + 2 * A) < s * A) (hm0 : 0 ≤ m) {i j : ℕ} (hij : i ≠ j) (hi : (i : ℤ) ≤ p)
    {z : ℤ × ℤ} (hz1 : z.1 ≤ m - A) (hz2 : -p ≤ z.2) (hz2' : z.2 ≤ m + p) :
    detZ (Rp s A m σ i) (Rp s A m σ j) z ≠ 0 := by
  have := detZ_LL_ne (m := m) (z := refl m z) hs hσ hsp hF2 hm0 hij hi
    (by simp [refl]; linarith) hz2 hz2'
  rw [← refl_Rp, ← refl_Rp, detZ_refl] at this
  exact fun h => this (by rw [h, neg_zero])

theorem detZ_DD_ne (hs : 0 < s) (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ p) (hsp : s * p ≤ A)
    (hF2 : p * (m + p + 2 * A) < s * A) (hm0 : 0 ≤ m) {i j : ℕ} (hij : i ≠ j) (hi : (i : ℤ) ≤ p)
    {z : ℤ × ℤ} (hz2 : A ≤ z.2) (hz1 : -p ≤ z.1) (hz1' : z.1 ≤ m + p) :
    detZ (Dp s A σ i) (Dp s A σ j) z ≠ 0 := by
  have := detZ_LL_ne (m := m) (z := z.swap) hs hσ hsp hF2 hm0 hij hi hz2 hz1 hz1'
  rw [Dp_eq_swap, Dp_eq_swap, ← z.swap_swap, detZ_swap]
  exact fun h => this (neg_eq_zero.1 h)

theorem detZ_UU_ne (hs : 0 < s) (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ p) (hsp : s * p ≤ A)
    (hF2 : p * (m + p + 2 * A) < s * A) (hm0 : 0 ≤ m) {i j : ℕ} (hij : i ≠ j) (hi : (i : ℤ) ≤ p)
    {z : ℤ × ℤ} (hz2 : z.2 ≤ m - A) (hz1 : -p ≤ z.1) (hz1' : z.1 ≤ m + p) :
    detZ (Up s A m σ i) (Up s A m σ j) z ≠ 0 := by
  have := detZ_RR_ne (z := z.swap) hs hσ hsp hF2 hm0 hij hi hz2 hz1 hz1'
  rw [Up_eq_swap, Up_eq_swap, ← z.swap_swap, detZ_swap]
  exact fun h => this (neg_eq_zero.1 h)

/-! ### Opposite copies -/

theorem detZ_LR_far (hs : 0 < s) (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ p) (hsp : s * p ≤ A)
    (hpA : p ≤ A) (hm : 4 * A < m) (hA : 0 < A) {a b : ℕ} (ha : (a : ℤ) ≤ p) (hb : (b : ℤ) ≤ p)
    {z : ℤ × ℤ} (hz1 : 0 ≤ z.1) (hz1' : z.1 ≤ 3 * A) (hz2 : z.2 ≤ 0 ∨ m ≤ z.2) :
    detZ (Lp s A σ a) (Rp s A m σ b) z ≠ 0 := by
  rw [detZ_LR]
  obtain ⟨ha0, hap⟩ := hσ a
  obtain ⟨hb0, hbp⟩ := hσ b
  have hsa : s * a ≤ A := le_trans (mul_le_mul_of_nonneg_left ha hs.le) hsp
  have hsa0 : 0 ≤ s * a := mul_nonneg hs.le (Nat.cast_nonneg _)
  have hsec : |s * ((b : ℤ) - a) * (z.1 + σ a)| ≤ A * (4 * A) := by
    apply abs_mul_le'
    · rw [abs_mul, abs_of_pos hs]
      calc s * |(b : ℤ) - a| ≤ s * p := by
            apply mul_le_mul_of_nonneg_left _ hs.le
            rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg a : (0 : ℤ) ≤ a),
              (Nat.cast_nonneg b : (0 : ℤ) ≤ b)]
        _ ≤ A := hsp
    · rw [abs_le]; constructor <;> linarith
  have hs2 := abs_le.1 hsec
  have hmσ : m ≤ m + σ b + σ a := by linarith
  have hmA : 4 * A * A < m * A := mul_lt_mul_of_pos_right hm hA
  rcases hz2 with h | h
  · have hn : z.2 - A - s * a ≤ -A := by linarith
    have : (m + σ b + σ a) * (z.2 - A - s * a) ≤ -(m * A) := by
      calc (m + σ b + σ a) * (z.2 - A - s * a) ≤ m * (z.2 - A - s * a) :=
            mul_le_mul_of_nonpos_right hmσ (by linarith)
        _ ≤ m * (-A) := mul_le_mul_of_nonneg_left hn (by linarith)
        _ = -(m * A) := by ring
    intro h0; nlinarith
  · have hn : A ≤ z.2 - A - s * a := by linarith
    have : m * A ≤ (m + σ b + σ a) * (z.2 - A - s * a) := by
      calc m * A ≤ m * (z.2 - A - s * a) := mul_le_mul_of_nonneg_left hn (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right hmσ (by linarith)
    intro h0; nlinarith

theorem detZ_DU_far (hs : 0 < s) (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ p) (hsp : s * p ≤ A)
    (hpA : p ≤ A) (hm : 4 * A < m) (hA : 0 < A) {a b : ℕ} (ha : (a : ℤ) ≤ p) (hb : (b : ℤ) ≤ p)
    {z : ℤ × ℤ} (hz2 : 0 ≤ z.2) (hz2' : z.2 ≤ 3 * A) (hz1 : z.1 ≤ 0 ∨ m ≤ z.1) :
    detZ (Dp s A σ a) (Up s A m σ b) z ≠ 0 := by
  rw [detZ_DU]
  exact fun h => detZ_LR_far hs hσ hsp hpA hm hA ha hb (z := z.swap) hz2 hz2' hz1
    (neg_eq_zero.1 h)

/-! ### All triples -/

theorem detZ_ne_rot {x y z : ℤ × ℤ} (h : detZ y z x ≠ 0) : detZ x y z ≠ 0 := by
  rwa [detZ_rotate] at h

theorem detZ_ne_swap {x y z : ℤ × ℤ} (h : detZ y x z ≠ 0) : detZ x y z ≠ 0 := by
  rw [detZ_swap12] at h; exact fun h0 => h (by rw [h0, neg_zero])

/-- The hypotheses on the parameters used for the frame. -/
structure FrameHyp (s A m p : ℤ) (σ : ℕ → ℤ) : Prop where
  hs : 0 < s
  hA : 0 < A
  hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ p
  hsp : s * p ≤ A
  hpA : p ≤ A
  hm : 4 * A < m
  hF2 : p * (m + p + 2 * A) < s * A
  hvand : ∀ i j k : ℕ, (i : ℤ) < p → (j : ℤ) < p → (k : ℤ) < p → i ≠ j → i ≠ k → j ≠ k →
    vand σ i j k ≠ 0

variable (H : FrameHyp s A m p σ)
include H

/-- Coordinates of the frame points. -/
theorem FP_bounds (q : Fin 4) {i : ℕ} (hi : (i : ℤ) ≤ p) :
    let z := FP s A m σ q i
    (q = 0 → A ≤ z.1 ∧ z.1 ≤ 2 * A ∧ -p ≤ z.2 ∧ z.2 ≤ 0) ∧
    (q = 1 → A ≤ z.1 ∧ z.1 ≤ 2 * A ∧ m ≤ z.2 ∧ z.2 ≤ m + p) ∧
    (q = 2 → -p ≤ z.1 ∧ z.1 ≤ 0 ∧ A ≤ z.2 ∧ z.2 ≤ 2 * A) ∧
    (q = 3 → m ≤ z.1 ∧ z.1 ≤ m + p ∧ A ≤ z.2 ∧ z.2 ≤ 2 * A) := by
  obtain ⟨h0, hp⟩ := H.hσ i
  have hsi : s * i ≤ A := le_trans (mul_le_mul_of_nonneg_left hi H.hs.le) H.hsp
  have hsi0 : 0 ≤ s * i := mul_nonneg H.hs.le (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hq <;> subst hq <;>
    simp only [FP, Dp, Up, Lp, Rp] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem pair_ne (q q' : Fin 4) {i j k : ℕ} (hi : (i : ℤ) < p) (hj : (j : ℤ) < p)
    (hk : (k : ℤ) < p) (hij : i ≠ j) (hik : q = q' → i ≠ k) (hjk : q = q' → j ≠ k) :
    detZ (FP s A m σ q i) (FP s A m σ q j) (FP s A m σ q' k) ≠ 0 := by
  have hm0 : 0 ≤ m := by linarith [H.hm, H.hA]
  by_cases hq : q = q'
  · subst hq
    have hv := H.hvand i j k hi hj hk hij (hik rfl) (hjk rfl)
    have hs := H.hs.ne'
    rcases detZ_same (m := m) q i j k with h | h <;> rw [h]
    · exact mul_ne_zero hs hv
    · exact neg_ne_zero.2 (mul_ne_zero hs hv)
  have hb := FP_bounds H q' hk.le
  fin_cases q <;> fin_cases q' <;> simp only [Fin.isValue, Fin.reduceFinMk] at hq hb ⊢ <;>
    simp only [Fin.isValue, Fin.reduceEq, IsEmpty.forall_iff, forall_const, true_and,
      and_true, FP] at hb ⊢ <;> first
    | exact (hq trivial).elim
    | exact absurd rfl hq
    | (refine detZ_DD_ne H.hs H.hσ H.hsp H.hF2 hm0 hij hi.le ?_ ?_ ?_ <;> linarith [H.hm, H.hA])
    | (refine detZ_UU_ne H.hs H.hσ H.hsp H.hF2 hm0 hij hi.le ?_ ?_ ?_ <;> linarith [H.hm, H.hA])
    | (refine detZ_LL_ne H.hs H.hσ H.hsp H.hF2 hm0 hij hi.le ?_ ?_ ?_ <;> linarith [H.hm, H.hA])
    | (refine detZ_RR_ne H.hs H.hσ H.hsp H.hF2 hm0 hij hi.le ?_ ?_ ?_ <;> linarith [H.hm, H.hA])

theorem comp_DU_ne (q : Fin 4) (hq : q = 2 ∨ q = 3) {a b k : ℕ} (ha : (a : ℤ) < p)
    (hb : (b : ℤ) < p) (hk : (k : ℤ) < p) :
    detZ (FP s A m σ 0 a) (FP s A m σ 1 b) (FP s A m σ q k) ≠ 0 := by
  have hbd := FP_bounds H q hk.le
  have hpA := H.hpA
  rcases hq with rfl | rfl <;> simp only [Fin.isValue, Fin.reduceEq, IsEmpty.forall_iff,
    forall_const, true_and, and_true, FP] at hbd ⊢ <;>
    refine detZ_DU_far H.hs H.hσ H.hsp H.hpA H.hm H.hA ha.le hb.le (by linarith) (by linarith) ?_
  · left; linarith
  · right; linarith

theorem comp_LR_ne (q : Fin 4) (hq : q = 0 ∨ q = 1) {a b k : ℕ} (ha : (a : ℤ) < p)
    (hb : (b : ℤ) < p) (hk : (k : ℤ) < p) :
    detZ (FP s A m σ 2 a) (FP s A m σ 3 b) (FP s A m σ q k) ≠ 0 := by
  have hbd := FP_bounds H q hk.le
  have hpA := H.hpA
  rcases hq with rfl | rfl <;> simp only [Fin.isValue, Fin.reduceEq, IsEmpty.forall_iff,
    forall_const, true_and, and_true, FP] at hbd ⊢ <;>
    refine detZ_LR_far H.hs H.hσ H.hsp H.hpA H.hm H.hA ha.le hb.le (by linarith) (by linarith) ?_
  · left; linarith
  · right; linarith

/-- Opposite copies (`D, U` or `L, R`) and a third point of another copy. -/
theorem comp_ne (q q' q'' : Fin 4) (h : q ≠ q') (hax : q.val / 2 = q'.val / 2) (h1 : q'' ≠ q)
    (h2 : q'' ≠ q') {a b k : ℕ} (ha : (a : ℤ) < p) (hb : (b : ℤ) < p) (hk : (k : ℤ) < p) :
    detZ (FP s A m σ q a) (FP s A m σ q' b) (FP s A m σ q'' k) ≠ 0 := by
  fin_cases q <;> fin_cases q' <;> simp at h hax <;> fin_cases q'' <;> simp at h1 h2 <;> first
    | exact comp_DU_ne H _ (by decide) ha hb hk
    | exact detZ_ne_swap (comp_DU_ne H _ (by decide) hb ha hk)
    | exact comp_LR_ne H _ (by decide) ha hb hk
    | exact detZ_ne_swap (comp_LR_ne H _ (by decide) hb ha hk)

/-- **The frame is non-degenerate.** -/
theorem frame_nondeg (q₁ q₂ q₃ : Fin 4) {i₁ i₂ i₃ : ℕ} (h₁ : (i₁ : ℤ) < p) (h₂ : (i₂ : ℤ) < p)
    (h₃ : (i₃ : ℤ) < p) (h12 : (q₁, i₁) ≠ (q₂, i₂)) (h13 : (q₁, i₁) ≠ (q₃, i₃))
    (h23 : (q₂, i₂) ≠ (q₃, i₃)) :
    detZ (FP s A m σ q₁ i₁) (FP s A m σ q₂ i₂) (FP s A m σ q₃ i₃) ≠ 0 := by
  by_cases e12 : q₁ = q₂
  · subst e12
    exact pair_ne H q₁ q₃ h₁ h₂ h₃ (fun h => h12 (by rw [h]))
      (fun h h' => h13 (by rw [h, h'])) (fun h h' => h23 (by rw [h, h']))
  by_cases e13 : q₁ = q₃
  · subst e13
    apply detZ_ne_rot; apply detZ_ne_rot
    exact pair_ne H q₁ q₂ h₃ h₁ h₂ (fun h => h13 (by rw [h]))
      (fun h h' => h23 (by rw [← h, h'])) (fun h h' => h12 (by rw [h, h']))
  by_cases e23 : q₂ = q₃
  · subst e23
    apply detZ_ne_rot
    exact pair_ne H q₂ q₁ h₂ h₃ h₁ (fun h => h23 (by rw [h]))
      (fun h h' => h12 (by rw [h, h'])) (fun h h' => h13 (by rw [h, h']))
  have hax : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      a.val / 2 = b.val / 2 ∨ a.val / 2 = c.val / 2 ∨ b.val / 2 = c.val / 2 := by decide
  rcases hax q₁ q₂ q₃ e12 e13 e23 with h | h | h
  · exact comp_ne H q₁ q₂ q₃ e12 h (Ne.symm e13) (Ne.symm e23) h₁ h₂ h₃
  · apply detZ_ne_rot; apply detZ_ne_rot
    exact comp_ne H q₃ q₁ q₂ (Ne.symm e13) h.symm e23 (Ne.symm e12) h₃ h₁ h₂
  · apply detZ_ne_rot
    exact comp_ne H q₂ q₃ q₁ e23 h e12 e13 h₂ h₃ h₁

end OrderTypes.Wedge
