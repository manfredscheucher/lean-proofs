/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# Iterated rotations of an `r`-signotope on `Fin n` (BFS section 2, Propositions 3.3, 3.4)

BFS = H. Bergold, S. Felsner, M. Scheucher, *An extension theorem for signotopes*,
https://arxiv.org/abs/2303.04079.

Rank-`r` version of `Pca/Great/Sig_Twist.lean`. The order after `j` clockwise rotations
(`key n j`) and the signs (`twist j σ`, the sign of `T` changes once for each element of `T`
below `j`) are rank independent and reused from there. After `n` rotations every element of an
`r`-set has been rotated once, so for odd `r` every sign is reversed (BFS proof of Proposition
3.4); this is the only place where odd rank is used.

* BFS Lemma 2.1 iterated: `isSigOrdR_twist`, and back (odd `r`): `isSigOrdR_of_twist`.
* Acyclicity after `j` rotations: `precR_irrefl_twist` (from `precR_irrefl`).
* BFS Proposition 3.4 (odd `r`): `prop34R`.
-/
import Pca.Great.Sig_Twist
import Pca.Great.SigR_Order
import Mathlib.Algebra.Ring.Parity

open Finset Relation Function

namespace Pca.Great.Sig

variable {n r : ℕ}

lemma key_zero_eq : key n 0 = fun x : Fin n => x.val := funext key_zero

/-- BFS Lemma 2.1, iterated: after `j ≤ n` rotations an `r`-signotope is an `r`-signotope. -/
theorem isSigOrdR_twist {σ : Finset (Fin n) → Bool} (hσ : IsSigOrdR r (fun x : Fin n => x.val) σ) :
    ∀ j, j ≤ n → IsSigOrdR r (key n j) (twist j σ)
  | 0, _ => by rw [twist_zero, key_zero_eq]; exact hσ
  | j + 1, hj => isSigOrdR_rot (isSigOrdR_twist hσ j (by omega)) (isRot_twist σ (by omega))

/-- After `n` rotations every sign of an `r`-set is reversed, for odd `r` (BFS proof of
Proposition 3.4). -/
lemma twist_full_odd (hr : Odd r) (σ : Finset (Fin n) → Bool) {T : Finset (Fin n)}
    (hT : T.card = r) : twist n σ T = !σ T := by
  have h1 : r % 2 = 1 := Nat.odd_iff.1 hr
  simp [twist, hT, h1]

/-- Conversely (odd `r`), a signotope after `j` rotations comes from a signotope: rotate on to `n`
rotations, where all signs are reversed. -/
theorem isSigOrdR_of_twist (hr : Odd r) {σ : Finset (Fin n) → Bool} {j : ℕ} (hj : j ≤ n)
    (h : IsSigOrdR r (key n j) (twist j σ)) : IsSigOrdR r (fun x : Fin n => x.val) σ := by
  have hm : ∀ m, j + m ≤ n → IsSigOrdR r (key n (j + m)) (twist (j + m) σ) := by
    intro m
    induction m with
    | zero => intro _; exact h
    | succ m ih => intro hm; exact isSigOrdR_rot (ih (by omega)) (isRot_twist σ (by omega))
  have hn := hm (n - j) (by omega)
  rw [Nat.add_sub_cancel' hj] at hn
  intro X hX x hx y hy z hz hxy hyz
  beta_reduce at hxy hyz
  have hX' : ∀ w ∈ X, (X.erase w).card = r := fun w hw => by
    rw [card_erase_of_mem hw, hX]; rfl
  have := hn X hX x hx y hy z hz (by simp only [key_full]; omega) (by simp only [key_full]; omega)
  rw [twist_full_odd hr σ (hX' x hx), twist_full_odd hr σ (hX' y hy),
    twist_full_odd hr σ (hX' z hz)] at this
  revert this
  bool_cases [σ (X.erase x), σ (X.erase y), σ (X.erase z)]

lemma stepR_full_of_zero (hr : Odd r) {σ : Finset (Fin n) → Bool} {P Q : Finset (Fin n)}
    (h : StepR r (key n 0) (twist 0 σ) P Q) : StepR r (key n n) (twist n σ) Q P :=
  stepR_swap_of_neg (fun x y hxy => by simp only [key_zero, key_full] at *; omega)
    (fun X hX => by rw [twist_full_odd hr σ hX, twist_zero]) h

section Acyclic

variable {σ : Finset (Fin n) → Bool} (hσ : IsSigOrdR r (fun x : Fin n => x.val) σ)
include hσ

/-- The relation `≺` after `j ≤ n` rotations is acyclic (`precR_irrefl`). -/
theorem precR_irrefl_twist {j : ℕ} (hj : j ≤ n) (P : Finset (Fin n)) :
    ¬ PrecR r (key n j) (twist j σ) P P :=
  precR_irrefl r _ _ (key_injective j) (isSigOrdR_twist hσ j hj) P

/-- BFS Proposition 3.3 for the rotation from `j` to `j + 1`. -/
theorem prop33R_twist {j : ℕ} (hj : j < n) {I J : Finset (Fin n)}
    (hIJ : PrecR r (key n j) (twist j σ) I J) (hf : ¬ ((⟨j, hj⟩ : Fin n) ∈ I ∧ ⟨j, hj⟩ ∈ J)) :
    ¬ PrecR r (key n (j + 1)) (twist (j + 1) σ) J I :=
  prop33R (isSigOrdR_twist hσ j hj.le) (isRot_twist σ hj) (precR_irrefl_twist hσ (by omega))
    hIJ hf

/-- BFS Proposition 3.4, the case `I ≺ J` at the start: some rotation `k < n` makes `I`, `J`
incomparable. -/
lemma prop34R_aux (hr : Odd r) {I J : Finset (Fin n)} (hIJ : Disjoint I J) (hn : 0 < n)
    (h0 : PrecR r (key n 0) (twist 0 σ) I J)
    (hcomp : ∀ k < n, PrecR r (key n k) (twist k σ) I J ∨ PrecR r (key n k) (twist k σ) J I) :
    False := by
  have hdisj : ∀ x, ¬ (x ∈ I ∧ x ∈ J) := fun x h => disjoint_left.1 hIJ h.1 h.2
  have hall : ∀ k, k < n → PrecR r (key n k) (twist k σ) I J := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      rcases hcomp (k + 1) hk with h | h
      · exact h
      · exact absurd h (prop33R_twist hσ (by omega) (ih (by omega)) (hdisj _))
  have hrev : PrecR r (key n n) (twist n σ) J I :=
    (TransGen.swap _ _ h0).lift id fun _ _ hab => stepR_full_of_zero hr hab
  have e : n - 1 + 1 = n := by omega
  have := prop33R_twist hσ (j := n - 1) (by omega) (hall (n - 1) (by omega)) (hdisj _)
  rw [e] at this
  exact this hrev

/-- BFS Proposition 3.4: for odd `r` and disjoint `I`, `J` there is `k < n` such that `I` and `J`
are incomparable after `k` clockwise rotations. -/
theorem prop34R (hr : Odd r) {I J : Finset (Fin n)} (hIJ : Disjoint I J) (hn : 0 < n) :
    ∃ k < n, ¬ PrecR r (key n k) (twist k σ) I J ∧ ¬ PrecR r (key n k) (twist k σ) J I := by
  by_contra hc
  have hcomp : ∀ k < n, PrecR r (key n k) (twist k σ) I J ∨ PrecR r (key n k) (twist k σ) J I := by
    intro k hk
    by_contra h
    exact hc ⟨k, hk, not_or.1 h⟩
  by_cases h0 : PrecR r (key n 0) (twist 0 σ) I J
  · exact prop34R_aux hσ hr hIJ hn h0 hcomp
  · have h0' := (hcomp 0 hn).resolve_left h0
    exact prop34R_aux hσ hr hIJ.symm hn h0' fun k hk => (hcomp k hk).symm

end Acyclic

end Pca.Great.Sig
