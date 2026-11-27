/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# Shellable arrangements are realizable with any slopes (FROS Lemma 9)

FROS = Y. Alves Radtke, S. Felsner, J. Obenaus, S. Roch, M. Scheucher, B. Vogtenhuber, *Flip Graph
Connectivity for Arrangements of Pseudolines and Pseudocircles*, https://arxiv.org/abs/2310.19711.

FROS Lemma 9: "Let `S` be a shellable arrangement with shelling sequence `s_σ(1), …, s_σ(n)` and let
`λ₁ < λ₂ < … < λₙ` be a sequence of real numbers. Then `S` can be realized as an arrangement of
lines where for each `i` the line `s_i` has slope `λ_i`." Proof: insert the lines in reverse
shelling order, each one above or below all crossings of the lines inserted before.

Here the insertion is done at once: the line `e` gets the intercept `±K^r`, where `r` is the
number of elements after `e` in the shelling order and `K` is large compared with the ratios of
slope differences. In every triple the intercept of the first element dominates
(`shellable_realizes`).
-/
import Pca.FlipGraph.PL.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset Function

namespace Pca.FlipGraph.PL

variable {n : ℕ}

/-- The difference of the lines `b` and `a` at the crossing of `a` and `c`, times `s c - s a`. -/
lemma cross_diff (s t : Fin n → ℝ) {a c : Fin n} (b : Fin n) (h : s a ≠ s c) :
    (s b * crossX s t a c + t b) - (s a * crossX s t a c + t a) =
      (t a * (s b - s c) + t b * (s c - s a) + t c * (s a - s b)) / (s c - s a) := by
  have h' : s c - s a ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have h'' : s a - s c ≠ 0 := sub_ne_zero.2 h
  unfold crossX
  field_simp
  ring

/-- The dominating term decides the sign: if `|β|, |γ| ≤ M < K |α| / 2` and `|x|, |y| ≤ Q`, then
`α * (u * K * Q) + β * x + γ * y` has the sign of `α * u` (`u = ±1`). -/
lemma dom_sign {α β γ u x y K Q M : ℝ} (hu : u = 1 ∨ u = -1) (hQ : 0 < Q) (hx : |x| ≤ Q)
    (hy : |y| ≤ Q) (hβ : |β| ≤ M) (hγ : |γ| ≤ M) (hK : 2 * M < K * |α|) :
    0 < (α * u) * (α * (u * K * Q) + β * x + γ * y) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) hβ
  have h1 : |β * x| ≤ M * Q := by
    rw [abs_mul]; exact mul_le_mul hβ hx (abs_nonneg _) hM
  have h2 : |γ * y| ≤ M * Q := by
    rw [abs_mul]; exact mul_le_mul hγ hy (abs_nonneg _) hM
  have hu2 : u * u = 1 := by rcases hu with rfl | rfl <;> norm_num
  have hau : |α * u| = |α| := by rcases hu with rfl | rfl <;> simp
  have h3 : |(α * u) * (β * x + γ * y)| ≤ |α| * (2 * M * Q) := by
    rw [abs_mul, hau]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |β * x + γ * y| ≤ |β * x| + |γ * y| := abs_add_le _ _
      _ ≤ 2 * M * Q := by linarith
  have hα : 0 < |α| := by
    by_contra h
    have : |α| = 0 := le_antisymm (not_lt.1 h) (abs_nonneg _)
    rw [this, mul_zero] at hK
    linarith
  have h4 : |α| * (2 * M * Q) < |α| * |α| * K * Q := by
    have : |α| * (2 * M) < |α| * (K * |α|) := mul_lt_mul_of_pos_left hK hα
    nlinarith
  have h5 : (α * u) * (α * (u * K * Q)) = |α| * |α| * K * Q := by
    have : α * α = |α| * |α| := (abs_mul_abs_self α).symm
    calc (α * u) * (α * (u * K * Q)) = (α * α) * (u * u) * K * Q := by ring
      _ = |α| * |α| * K * Q := by rw [this, hu2]; ring
  have h6 := neg_abs_le ((α * u) * (β * x + γ * y))
  have : (α * u) * (α * (u * K * Q) + β * x + γ * y) =
      (α * u) * (α * (u * K * Q)) + (α * u) * (β * x + γ * y) := by ring
  rw [this, h5]
  linarith

section Construction

variable (p : Fin n → ℕ) (ε : Fin n → Bool) (s : Fin n → ℝ)

/-- The number of elements after `e` in the shelling order. -/
def rank (e : Fin n) : ℕ := (univ.filter (fun y => p e < p y)).card

lemma rank_lt {e x : Fin n} (h : p e < p x) : rank p x < rank p e := by
  apply card_lt_card
  refine ⟨fun y hy => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact h.trans hy
  · have : x ∈ univ.filter (fun y => p x < p y) := hsub (by simp [h])
    simp at this

/-- The pairs `i < j`. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun q => q.1 < q.2)

/-- A constant larger than `1 + 2 (s l - s k) / (s j - s i)` for all pairs `i < j`, `k < l`. -/
noncomputable def bigK : ℝ :=
  1 + 2 * ∑ q ∈ pairs n, ∑ q' ∈ pairs n, (s q'.2 - s q'.1) / (s q.2 - s q.1)

/-- The intercepts: `-K^r` if the crossings of the later lines are above `e`, `K^r` otherwise. -/
noncomputable def icpt (e : Fin n) : ℝ := (if ε e then -1 else 1) * bigK s ^ rank p e

variable {s}

lemma term_nonneg (hs : StrictMono s) {q q' : Fin n × Fin n} (hq : q ∈ pairs n)
    (hq' : q' ∈ pairs n) : 0 ≤ (s q'.2 - s q'.1) / (s q.2 - s q.1) := by
  simp only [pairs, mem_filter, mem_univ, true_and] at hq hq'
  exact div_nonneg (sub_nonneg.2 (hs hq').le) (sub_nonneg.2 (hs hq).le)

lemma one_le_bigK (hs : StrictMono s) : 1 ≤ bigK s := by
  unfold bigK
  have : 0 ≤ ∑ q ∈ pairs n, ∑ q' ∈ pairs n, (s q'.2 - s q'.1) / (s q.2 - s q.1) :=
    sum_nonneg fun q hq => sum_nonneg fun q' hq' => term_nonneg hs hq hq'
  linarith

/-- `K (s j - s i) > 2 (s l - s k)` for pairs `i < j`, `k < l`. -/
lemma bigK_mul (hs : StrictMono s) {i j k l : Fin n} (hij : i < j) (hkl : k < l) :
    2 * (s l - s k) < bigK s * (s j - s i) := by
  have hq : (i, j) ∈ pairs n := by simp [pairs, hij]
  have hq' : (k, l) ∈ pairs n := by simp [pairs, hkl]
  have h1 : (s l - s k) / (s j - s i) ≤
      ∑ q ∈ pairs n, ∑ q' ∈ pairs n, (s q'.2 - s q'.1) / (s q.2 - s q.1) := by
    refine le_trans ?_ (single_le_sum (fun q hq => sum_nonneg fun q' hq' =>
      term_nonneg hs hq hq') hq)
    exact single_le_sum (f := fun q' : Fin n × Fin n => (s q'.2 - s q'.1) / (s j - s i))
      (fun q' hq' => term_nonneg hs hq hq') hq'
  have hd : 0 < s j - s i := sub_pos.2 (hs hij)
  have h2 : (s l - s k) / (s j - s i) * (s j - s i) = s l - s k := div_mul_cancel₀ _ hd.ne'
  unfold bigK
  nlinarith

end Construction

/-- The sign of the triple `a < b < c` in the construction, for the first element `e` of the triple
and the other two `x, y`: the term of `e` dominates. -/
lemma sign_first (p : Fin n → ℕ) (ε : Fin n → Bool) {s : Fin n → ℝ} (hs : StrictMono s)
    {e x y : Fin n} (hx : p e < p x) (hy : p e < p y) {α β γ M : ℝ}
    (hβ : |β| ≤ M) (hγ : |γ| ≤ M) (hK : 2 * M < bigK s * |α|) :
    0 < (α * (if ε e then -1 else 1)) *
      (α * icpt p ε s e + β * icpt p ε s x + γ * icpt p ε s y) := by
  have hK1 := one_le_bigK hs
  have hre : 1 ≤ rank p e := lt_of_le_of_lt (Nat.zero_le _) (rank_lt p hx)
  set Q := bigK s ^ (rank p e - 1)
  have hQ : 0 < Q := pow_pos (by linarith) _
  have habs : ∀ z, p e < p z → |icpt p ε s z| ≤ Q := by
    intro z hz
    unfold icpt
    rw [abs_mul, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < bigK s)]
    have : |(if ε z then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
    rw [this, one_mul]
    exact pow_le_pow_right₀ hK1 (by have := rank_lt p hz; omega)
  have he : icpt p ε s e = (if ε e then -1 else 1) * bigK s * Q := by
    unfold icpt
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hre]
  rw [he]
  exact dom_sign (by split_ifs <;> simp) hQ (habs x hx) (habs y hy) hβ hγ hK

/-- **FROS Lemma 9**: a shellable signotope is realized by lines with any increasing slopes. -/
theorem shellable_realizes {σ : Finset (Fin n) → Bool} (hσ : IsShellable σ) {s : Fin n → ℝ}
    (hs : StrictMono s) : ∃ t, Realizes s t σ := by
  obtain ⟨p, ε, hp, hσ⟩ := hσ
  refine ⟨icpt p ε s, hs, fun a b c hab hbc => ?_⟩
  set t := icpt p ε s
  have hac := hab.trans hbc
  have sab := hs hab
  have sbc := hs hbc
  have sac := hs hac
  set E := t a * (s b - s c) + t b * (s c - s a) + t c * (s a - s b) with hE
  have hd := cross_diff s t b sac.ne
  -- the sign of `E` decides
  suffices key : E ≠ 0 ∧ σ {a, b, c} = decide (0 < E) by
    have hpos : 0 < s c - s a := sub_pos.2 sac
    rw [hE] at key
    obtain ⟨k1, k2⟩ := key
    refine ⟨fun h => k1 ?_, ?_⟩
    · have : (s b * crossX s t a c + t b) - (s a * crossX s t a c + t a) = 0 := by rw [h]; ring
      rw [hd, div_eq_zero_iff] at this
      exact this.resolve_right hpos.ne'
    · rw [k2]
      congr 1
      apply propext
      rw [show (s a * crossX s t a c + t a < s b * crossX s t a c + t b) ↔
        0 < (s b * crossX s t a c + t b) - (s a * crossX s t a c + t a) from sub_pos.symm, hd]
      exact ⟨fun h => div_pos h hpos, fun h => (div_pos_iff_of_pos_right hpos).1 h⟩
  have hsigma := hσ a b c hab hbc
  have hne : ∀ {u v : Fin n}, u ≠ v → p u ≠ p v := fun h h' => h (hp h')
  have pab := hne hab.ne
  have pbc := hne hbc.ne
  have pac := hne hac.ne
  -- `|s i - s j| ≤ s c - s a` within the triple
  have b1 : |s b - s c| ≤ s c - s a := by rw [abs_of_neg (by linarith)]; linarith
  have b2 : |s c - s a| ≤ s c - s a := by rw [abs_of_pos (by linarith)]
  have b3 : |s a - s b| ≤ s c - s a := by rw [abs_of_neg (by linarith)]; linarith
  unfold shellSign at hsigma
  split_ifs at hsigma with h1 h2
  · -- `a` first
    have hK : 2 * (s c - s a) < bigK s * |s b - s c| := by
      rw [abs_of_neg (by linarith)]
      have := bigK_mul hs hbc hac
      linarith
    have := sign_first p ε hs h1.1 h1.2 b2 b3 hK
    have hEq : E = (s b - s c) * t a + (s c - s a) * t b + (s a - s b) * t c := by rw [hE]; ring
    rw [← hEq] at this
    refine ⟨fun h => by rw [h, mul_zero] at this; exact lt_irrefl _ this, ?_⟩
    rw [hsigma]
    cases hε : ε a <;> simp only [hε, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg] at this ⊢
    · have : E < 0 := by nlinarith
      simp [not_lt.2 this.le]
    · have : 0 < E := by nlinarith
      simp [this]
  · -- `b` first
    have h1' : p b < p a := by
      rcases not_and_or.1 h1 with h | h
      · exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm pab)
      · exact lt_trans h2 (lt_of_le_of_ne (not_lt.1 h) (Ne.symm pac))
    have hK : 2 * (s c - s a) < bigK s * |s c - s a| := by
      rw [abs_of_pos (by linarith)]
      have := bigK_mul hs hac hac
      linarith
    have := sign_first p ε hs h1' h2 b1 b3 hK
    have hEq : E = (s c - s a) * t b + (s b - s c) * t a + (s a - s b) * t c := by rw [hE]; ring
    rw [← hEq] at this
    refine ⟨fun h => by rw [h, mul_zero] at this; exact lt_irrefl _ this, ?_⟩
    rw [hsigma]
    cases hε : ε b <;> simp only [hε, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg] at this ⊢
    · have : 0 < E := by nlinarith
      simp [this]
    · have : E < 0 := by nlinarith
      simp [not_lt.2 this.le]
  · -- `c` first
    have h2' : p c < p b := lt_of_le_of_ne (not_lt.1 h2) (Ne.symm pbc)
    have h1' : p c < p a := by
      rcases not_and_or.1 h1 with h | h
      · exact lt_trans h2' (lt_of_le_of_ne (not_lt.1 h) (Ne.symm pab))
      · exact lt_of_le_of_ne (not_lt.1 h) pac.symm
    have hK : 2 * (s c - s a) < bigK s * |s a - s b| := by
      rw [abs_of_neg (by linarith)]
      have := bigK_mul hs hab hac
      linarith
    have := sign_first p ε hs h1' h2' b1 b2 hK
    have hEq : E = (s a - s b) * t c + (s b - s c) * t a + (s c - s a) * t b := by rw [hE]; ring
    rw [← hEq] at this
    refine ⟨fun h => by rw [h, mul_zero] at this; exact lt_irrefl _ this, ?_⟩
    rw [hsigma]
    cases hε : ε c <;> simp only [hε, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg] at this ⊢
    · have : E < 0 := by nlinarith
      simp [not_lt.2 this.le]
    · have : 0 < E := by nlinarith
      simp [this]

end Pca.FlipGraph.PL
