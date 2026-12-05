/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Translate.AllowableEquiv
import Mathlib.Order.Interval.Finset.Fin

/-!
# Sweeping with local up/down information

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Section 6.3 ("Application of local sequences: counting arrangements"). A simple marked
arrangement of `n` pseudolines is determined by much less than its local sequences: for every line
it suffices to know, crossing by crossing, whether the line crosses a line with a larger or a
smaller label (Felsner Thm 6.6), or, for every crossing, which kind of crossing comes next on each
of the two lines (Felsner Lemma 6.8, replace matrices; see `Translate.CountingBound`).

The book proves this with the *bit-sweep* algorithm, which reconstructs the canonical sweep. Here
the uniqueness argument is done once, for any information that tells, at every point of a sweep,
whether the next crossing of a line is with a larger line (`NextUp`):

* `sweep_step`: if two allowable words agree on the first `m` moves and on `NextUp` after them,
  the move `m` of the first word can be brought to position `m` in the second one by commutations.
  This is the book's observation `(⋆)`: the two lines at positions `i, i + 1` cross at an
  admissible vertex iff the upper one goes down next and the lower one goes up next.
* `sweep_unique`: a family of allowable words, closed under commutation, in which the prefix
  determines `NextUp`, consists of equivalent words, i.e. of sweeps of one arrangement.

Conventions as in `Translate.Allowable`: line `0` is on top on the left, a crossing of `p` with a
line `q > p` moves `p` down. The book labels from the bottom, so its "line `i` moves up" is "line
`i` crosses a line with a larger label" in both conventions, and the book's `b^i_j = 1` is our
"the `j`-th crossing of `p` is with a larger line".
-/

open Finset

namespace Translate.Allowable

open Pca.Great.Sig Pca.FlipGraph.PL.FK

/-! ## Common prefixes -/

section Prefix

variable {v w : List ℕ} {s : ℕ}

lemma getElem?_of_take (h : v.take s = w.take s) {t : ℕ} (ht : t < s) : v[t]? = w[t]? := by
  have := congrArg (·[t]?) h
  simpa [List.getElem?_take, ht] using this

lemma wpos_of_take (h : v.take s = w.take s) : ∀ t ≤ s, ∀ p, wpos v t p = wpos w t p
  | 0, _, _ => rfl
  | t + 1, ht, p => by
    rw [wpos_succ, wpos_succ, getElem?_of_take h (by omega), wpos_of_take h t (by omega)]

lemma moves_of_take (h : v.take s = w.take s) {t : ℕ} (ht : t < s) (p q : ℕ) :
    Moves v t p q ↔ Moves w t p q := by
  unfold Moves
  rw [getElem?_of_take h ht, wpos_of_take h t ht.le, wpos_of_take h t ht.le]

variable {n : ℕ}

lemma tw_lt_iff_of_take_lt (hv : IsAllowable n v) (hw : IsAllowable n w) (h : v.take s = w.take s)
    {x y : Fin n} (hxy : x < y) : tw n v x y < s ↔ tw n w x y < s := by
  rw [← inv_iff_tw hv hxy, ← inv_iff_tw hw hxy, wpos_of_take h s le_rfl,
    wpos_of_take h s le_rfl]

/-- Two allowable words with a common prefix of length `s` agree on which pairs cross before `s`. -/
lemma tw_lt_iff_of_take (hv : IsAllowable n v) (hw : IsAllowable n w) (h : v.take s = w.take s)
    {x y : Fin n} (hxy : x ≠ y) : tw n v x y < s ↔ tw n w x y < s := by
  rcases lt_or_gt_of_ne hxy with hxy | hxy
  · exact tw_lt_iff_of_take_lt hv hw h hxy
  · rw [tw_comm, tw_comm (w := w)]; exact tw_lt_iff_of_take_lt hv hw h hxy

lemma tw_eq_of_take_lt (hw : IsAllowable n w) (hv : IsAllowable n v) (h : v.take s = w.take s)
    {x y : Fin n} (hxy : x < y) (hs : tw n v x y < s) : tw n v x y = tw n w x y :=
  (moves_iff hw hxy).1 ((moves_of_take h hs x y).1 (moves_tw hv hxy))

/-- ... and on the times of these crossings. -/
lemma tw_eq_of_take (hv : IsAllowable n v) (hw : IsAllowable n w) (h : v.take s = w.take s)
    {x y : Fin n} (hxy : x ≠ y) (hs : tw n v x y < s) : tw n v x y = tw n w x y := by
  rcases lt_or_gt_of_ne hxy with hxy | hxy
  · exact tw_eq_of_take_lt hw hv h hxy hs
  · rw [tw_comm] at hs ⊢; rw [tw_comm (w := w)]; exact tw_eq_of_take_lt hw hv h hxy hs

end Prefix

/-! ## Moving a letter to the front -/

/-- A letter commutes past a block of letters that are all far from it. -/
lemma comm_far {i : ℕ} : ∀ y : List ℕ, (∀ j ∈ y, i + 2 ≤ j ∨ j + 2 ≤ i) → ∀ x z : List ℕ,
    Relation.ReflTransGen Comm (x ++ (y ++ i :: z)) (x ++ i :: (y ++ z))
  | [], _, _, _ => by simpa using Relation.ReflTransGen.refl
  | j :: y, hy, x, z => by
    have ih := comm_far y (fun k hk => hy k (List.mem_cons_of_mem _ hk)) (x ++ [j]) z
    simp only [List.append_assoc, List.singleton_append] at ih
    refine ih.tail ?_
    have := Comm.swap x (y ++ z) j i (hy j (by simp)).symm
    simpa using this

/-- Commutation preserves a property of words that is preserved by one commutation. -/
lemma reflTransGen_closed {S : List ℕ → Prop} (hc : ∀ v v', S v → Comm v v' → S v')
    {v v' : List ℕ} (h : Relation.ReflTransGen Comm v v') (hv : S v) : S v' := by
  induction h with
  | refl => exact hv
  | tail _ h ih => exact hc _ _ ih h

/-! ## The next crossing of a line -/

variable {n : ℕ}

/-- After the first `s` moves of `w`, the next crossing of the line `p` is with a line `q > p`
(Felsner's state bit `s_i = 1`, "line `p` moves up at its next crossing" in the book's
convention). -/
def NextUp (n : ℕ) (w : List ℕ) (s : ℕ) (p : Fin n) : Prop :=
  ∃ q : Fin n, p < q ∧ s ≤ tw n w p q ∧
    ∀ r : Fin n, r ≠ p → s ≤ tw n w p r → tw n w p q ≤ tw n w p r

/-- A line does not move while all letters are far from its position. -/
lemma wpos_stay {w : List ℕ} {m i p : ℕ} (hp : wpos w m p = i ∨ wpos w m p = i + 1) {T : ℕ}
    (hT : m ≤ T) (hfar : ∀ t j, m ≤ t → t < T → w[t]? = some j → i + 2 ≤ j ∨ j + 2 ≤ i) :
    wpos w T p = wpos w m p := by
  induction T, hT using Nat.le_induction with
  | base => rfl
  | succ T hT ih =>
    rw [wpos_succ, ih (fun t j h1 h2 => hfar t j h1 (by omega))]
    cases h : w[T]? with
    | none => rfl
    | some j =>
      have := hfar T j hT (by omega) h
      exact swapAt_of_ne (by omega) (by omega)

/-- The letter at time `t` moves the line `p` iff `p` is at one of its two positions. -/
lemma exists_moves_of_letter {w : List ℕ} (hw : IsAllowable n w) {t j : ℕ} (hj : w[t]? = some j)
    {p : Fin n} (hp : wpos w t p = j ∨ wpos w t p = j + 1) :
    ∃ q : Fin n, Moves w t p q ∨ Moves w t q p := by
  have hjn := hw.lt j (List.mem_of_getElem? hj)
  rcases hp with hp | hp
  · obtain ⟨q, hq⟩ := exists_wpos_eq hw.lt t hjn
    exact ⟨q, Or.inl ⟨j, hj, hp, hq⟩⟩
  · obtain ⟨q, hq⟩ := exists_wpos_eq hw.lt t (show j < n by omega)
    exact ⟨q, Or.inr ⟨j, hj, hq, hp⟩⟩

/-- If `p` moves at time `t`, then `tw p q = t` for its partner `q`. -/
lemma tw_eq_of_moves_or {w : List ℕ} (hw : IsAllowable n w) {t : ℕ} {p q : Fin n}
    (h : Moves w t p q ∨ Moves w t q p) : q ≠ p ∧ tw n w p q = t := by
  rcases h with h | h
  · have hpq := hw.inc t p q h
    exact ⟨hpq.ne', ((moves_iff hw hpq).1 h).symm⟩
  · have hqp := hw.inc t q p h
    rw [tw_comm]; exact ⟨hqp.ne, ((moves_iff hw hqp).1 h).symm⟩

/-- **Felsner's observation `(⋆)`** in the proof of Thm 6.6, as a statement about sweeps: let two
allowable words agree on the first `m` moves and, after them, on the directions of the next
crossings of all lines. Then the move `m` of `v` is, up to commutations, also the next move of `w`. -/
theorem sweep_step {v w : List ℕ} (hv : IsAllowable n v) (hw : IsAllowable n w) {m : ℕ}
    (hm : m < v.length) (htake : v.take m = w.take m)
    (hup : ∀ p : Fin n, NextUp n v m p ↔ NextUp n w m p) :
    ∃ w', Relation.ReflTransGen Comm w w' ∧ w'.take (m + 1) = v.take (m + 1) := by
  classical
  obtain ⟨a, b, hab, hmv⟩ := exists_moves_at hv hm
  have htab : tw n v a b = m := ((moves_iff hv hab).1 hmv).symm
  obtain ⟨i, hi, ha, hb⟩ := hmv
  -- in `v`, line `a` crosses a larger line next, line `b` a smaller one
  have hupa : NextUp n w m a := (hup a).1 ⟨b, hab, htab.ge, fun r _ _ => by omega⟩
  have hupb : ¬ NextUp n w m b := fun h => by
    obtain ⟨q, hbq, hq1, hq⟩ := (hup b).2 h
    have hba : tw n v b a = m := by rw [tw_comm]; exact htab
    have := hq a hab.ne hba.ge
    exact hab.ne (tw_inj hv hab hbq (by omega)).1
  -- the positions of `a` and `b` after `m` moves of `w`
  have ha' : wpos w m a = i := (wpos_of_take htake m le_rfl a).symm.trans ha
  have hb' : wpos w m b = i + 1 := (wpos_of_take htake m le_rfl b).symm.trans hb
  have hin : i + 1 < n := hv.lt i (List.mem_of_getElem? hi)
  -- the first move of `w` at or after `m` that touches the positions `i`, `i + 1`
  let C : ℕ → Prop := fun t => m ≤ t ∧ ∃ j, w[t]? = some j ∧ ¬ (i + 2 ≤ j ∨ j + 2 ≤ i)
  have hex : ∃ t, C t := by
    by_contra hno
    push Not at hno
    have hT : m ≤ tw n w a b := by
      by_contra hlt
      have := (inv_iff_tw hw hab m).2 (by omega)
      omega
    have hst := wpos_stay (w := w) (Or.inl ha') hT (fun t j h1 _ hj => by
      by_contra hc; exact hno t ⟨h1, j, hj, hc⟩)
    obtain ⟨j, hj, h1, -⟩ := moves_tw hw hab
    exact hno _ ⟨hT, j, hj, by omega⟩
  let t0 := Nat.find hex
  have ht0 : C t0 := Nat.find_spec hex
  have hfar : ∀ t j, m ≤ t → t < t0 → w[t]? = some j → i + 2 ≤ j ∨ j + 2 ≤ i :=
    fun t j h1 h2 hj => by
      by_contra hc; exact Nat.find_min hex h2 ⟨h1, j, hj, hc⟩
  obtain ⟨hmt, j, hj, hjc⟩ := ht0
  have ha0 : wpos w t0 a = i := (wpos_stay (Or.inl ha') hmt hfar).trans ha'
  have hb0 : wpos w t0 b = i + 1 := (wpos_stay (Or.inr hb') hmt hfar).trans hb'
  -- a line that stays at a position `i` or `i + 1` does not move in `[m, t0)`
  have hnomove : ∀ (p q : Fin n), (wpos w m p = i ∨ wpos w m p = i + 1) → q ≠ p →
      m ≤ tw n w p q → t0 ≤ tw n w p q := by
    intro p q hp hqp hm'
    by_contra hlt
    push Not at hlt
    have hpos := wpos_stay hp hm' (fun t j h1 h2 hj => hfar t j h1 (by omega) hj)
    have hmv : Moves w (tw n w p q) p q ∨ Moves w (tw n w p q) q p := by
      rcases lt_or_gt_of_ne hqp with h | h
      · rw [tw_comm]; exact Or.inr (moves_tw hw h)
      · exact Or.inl (moves_tw hw h)
    rcases hmv with ⟨k, hk, h1, -⟩ | ⟨k, hk, -, h1⟩
    · have := hfar _ k hm' hlt hk; omega
    · have := hfar _ k hm' hlt hk; omega
  have hcases : j + 1 = i ∨ j = i ∨ j = i + 1 := by omega
  rcases hcases with hj1 | hji | rfl
  · -- `a` would move up at time `t0`: contradiction with `hupa`
    exfalso
    obtain ⟨c, hc⟩ := exists_wpos_eq hw.lt t0 (show j < n by omega)
    have hmc : Moves w t0 c a := ⟨j, hj, hc, by omega⟩
    have hca := hw.inc t0 c a hmc
    have htca : tw n w a c = t0 := by rw [tw_comm]; exact ((moves_iff hw hca).1 hmc).symm
    obtain ⟨q, haq, hq1, hq2⟩ := hupa
    have h1 := hq2 c hca.ne (by omega)
    have h2 := hnomove a q (Or.inl ha') haq.ne' hq1
    have e := tw_inj hw haq hca (by have := tw_comm (w := w) c a; omega)
    exact hca.ne e.1.symm
  · -- the good case: the letter `i` at time `t0`
    rw [hji] at hj
    have ht0l : t0 < w.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
    have hml : m ≤ w.length := by omega
    let y := (w.drop m).take (t0 - m)
    have hy : ∀ k ∈ y, i + 2 ≤ k ∨ k + 2 ≤ i := by
      intro k hk
      obtain ⟨l, hl, hlk⟩ := List.getElem_of_mem hk
      have hl' : l < t0 - m := by simp [y] at hl; omega
      refine hfar (m + l) k (by omega) (by omega) ?_
      rw [← hlk]
      simp [y]
    have hdec : w = w.take m ++ (y ++ i :: w.drop (t0 + 1)) := by
      have e1 : w.drop m = y ++ (w.drop m).drop (t0 - m) := (List.take_append_drop _ _).symm
      have e2 : (w.drop m).drop (t0 - m) = w.drop t0 := by
        rw [List.drop_drop]; congr 1; omega
      have e3 : w.drop t0 = i :: w.drop (t0 + 1) := by
        rw [List.drop_eq_getElem_cons ht0l]
        congr 1
        exact Option.some_inj.1 ((List.getElem?_eq_getElem ht0l).symm.trans hj)
      calc w = w.take m ++ w.drop m := (List.take_append_drop _ _).symm
        _ = _ := by rw [e1, e2, e3]
    refine ⟨w.take m ++ i :: (y ++ w.drop (t0 + 1)), ?_, ?_⟩
    · have := comm_far y hy (w.take m) (w.drop (t0 + 1))
      rwa [← hdec] at this
    · have hl : (w.take m).length = m := by simp; omega
      have e := List.take_length_add_append (l₁ := w.take m) (l₂ := i :: (y ++ w.drop (t0 + 1))) 1
      rw [hl] at e
      rw [e, List.take_add_one (l := v), hi, htake]
      simp
  · -- `b` would move down at time `t0`: contradiction with `hupb`
    exfalso
    obtain ⟨d, hd⟩ := exists_wpos_eq hw.lt t0 (hw.lt _ (List.mem_of_getElem? hj))
    have hmd : Moves w t0 b d := ⟨i + 1, hj, hb0, hd⟩
    have hbd := hw.inc t0 b d hmd
    have htbd : tw n w b d = t0 := ((moves_iff hw hbd).1 hmd).symm
    exact hupb ⟨d, hbd, by omega, fun r hr hmr => by
      have := hnomove b r (Or.inr hb') hr hmr; omega⟩

/-- **Uniqueness of the sweep.** Let `S` be a family of allowable words, closed under commutation
of far letters, such that in `S` the first `s` moves determine the directions of the next
crossings of all lines. Then any two words of `S` are equivalent, so they have the same
triangle-sign function (`sigW_eq_iff`): the information in `S` determines the arrangement. -/
theorem sweep_unique (S : List ℕ → Prop) (hS : ∀ v, S v → IsAllowable n v)
    (hc : ∀ v v', S v → Comm v v' → S v')
    (hdet : ∀ v w s, S v → S w → v.take s = w.take s → ∀ p : Fin n, NextUp n v s p ↔ NextUp n w s p)
    {v w : List ℕ} (hv : S v) (hw : S w) : Relation.ReflTransGen Comm w v := by
  suffices key : ∀ d (v w : List ℕ), S v → S w → v.take (v.length - d) = w.take (v.length - d) →
      Relation.ReflTransGen Comm w v from
    key v.length v w hv hw (by simp)
  intro d
  induction d with
  | zero =>
    intro v w hv hw h
    have hl : v.length = w.length := by
      rw [length_eq_card (hS v hv), length_eq_card (hS w hw)]
    rw [Nat.sub_zero, List.take_of_length_le le_rfl, hl, List.take_of_length_le le_rfl] at h
    rw [h]
  | succ d ih =>
    intro v w hv hw h
    rcases Nat.lt_or_ge d v.length with hd | hd
    · have hm : v.length - (d + 1) < v.length := by omega
      obtain ⟨w', hww', hw'⟩ := sweep_step (hS v hv) (hS w hw) hm h (hdet v w _ hv hw h)
      have hSw' := reflTransGen_closed hc hww' hw
      refine hww'.trans (ih v w' hv hSw' ?_)
      rw [show v.length - d = v.length - (d + 1) + 1 by omega, hw']
    · exact ih v w hv hw (by rw [show v.length - d = 0 by omega]; simp)

end Translate.Allowable
