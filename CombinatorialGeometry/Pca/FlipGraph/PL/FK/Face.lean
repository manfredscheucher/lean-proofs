/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# Faces of the wiring diagram (Felsner–Kriegel, Lemma 6)

S. Felsner, K. Kriegel, *Triangles in Euclidean arrangements*, Discrete Comput. Geom. 22 (1999),
429–438, Lemma 6: a triangle has three `⊕` labels, every other bounded face at most two.

In a timing (`Pca/FlipGraph/PL/FK/Time.lean`) a bounded face is a pair of consecutive crossings
`P < Q` (time `t₁`) and `U < L` (time `t₂`) of the same level `i` (`IsFace`): between them the face
lies between the positions `i` and `i + 1`. The line at position `i` only moves down in the index
order (`upper_anti`), the one at position `i + 1` only up (`lower_mono`). The charges of
`Pca/FlipGraph/PL/FK/Charge.lean` at the two ends of the face are the `⊕` labels of its two edges
at `t₁` and of its two edges at `t₂`; with the monotonicity this gives FK Lemma 6 in the form
`face_charge`: `cR (P, Q) + cL (U, L) ≤ 2`, or `3` for a triangle (`FaceTri`). The first crossing of
a level has no charge from the left (`cL_first`), the last one none from the right (`cR_last`): the
`⊕` side of a bounded edge is a bounded face (FK, proof of Lemma 5).
-/
import Pca.FlipGraph.PL.FK.Charge

open Finset Function

namespace Pca.FlipGraph.PL.FK

variable {n : ℕ} {σ : Finset (Fin n) → Bool} {t : Fin n → Fin n → ℕ}

/-! ## Moving lines -/

/-- After the crossing of `x` and `c`, `x` has the old position of `c`. -/
lemma pos_swap (ht : IsTiming σ t) {x c : Fin n} (hxc : x ≠ c) :
    pos t (t x c + 1) x = pos t (t x c) c := by
  rcases lt_or_gt_of_ne hxc with h | h
  · exact pos_cross_a ht h
  · rw [ht.symm x c]; exact pos_cross_b ht h

/-- At the crossing of `x` and `c`, the line with the larger index is directly below. -/
lemma pos_cross' (ht : IsTiming σ t) {x c : Fin n} (h : c < x) :
    pos t (t x c) x = pos t (t x c) c + 1 := by
  rw [ht.symm x c]; exact pos_cross ht h

lemma pos_le_iff' (ht : IsTiming σ t) {i s s' : ℕ} (hss : s ≤ s')
    (h : ∀ a b, a < b → s ≤ t a b → t a b < s' → lev t a b ≠ i) (x : Fin n) :
    pos t s x ≤ i ↔ pos t s' x ≤ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hss
  exact pos_le_iff ht k h x

/-- Between two crossings of level `i` the line at position `i` only decreases. -/
lemma upper_anti (ht : IsTiming σ t) {i s s' : ℕ} (hss : s ≤ s')
    (h : ∀ a b, a < b → s ≤ t a b → t a b < s' → lev t a b ≠ i) {x y : Fin n}
    (hx : pos t s x = i) (hy : pos t s' y = i) : y ≤ x := by
  rcases eq_or_ne x y with rfl | hne
  · exact le_rfl
  have h1 := (pos_le_iff' ht hss h y).2 hy.le
  have h2 := (pos_le_iff' ht hss h x).1 hx.le
  have a1 : Above t s y x := above_of_pos_lt ht (by
    rcases h1.lt_or_eq with h1 | h1
    · omega
    · exact absurd (pos_inj ht (h1.trans hx.symm)) hne.symm)
  have a2 : Above t s' x y := above_of_pos_lt ht (by
    rcases h2.lt_or_eq with h2 | h2
    · omega
    · exact absurd (pos_inj ht (h2.trans hy.symm)) hne)
  by_contra hxy
  rw [not_le] at hxy
  unfold Above at a1 a2
  rw [ht.symm y x] at a2
  rcases a1 with ⟨h3, -⟩ | ⟨-, h3⟩
  · exact absurd h3 (not_lt.2 hxy.le)
  rcases a2 with ⟨-, h4⟩ | ⟨h4, -⟩
  · omega
  · exact absurd h4 (not_lt.2 hxy.le)

/-- Between two crossings of level `i` the line at position `i + 1` only increases. -/
lemma lower_mono (ht : IsTiming σ t) {i s s' : ℕ} (hss : s ≤ s')
    (h : ∀ a b, a < b → s ≤ t a b → t a b < s' → lev t a b ≠ i) {x y : Fin n}
    (hx : pos t s x = i + 1) (hy : pos t s' y = i + 1) : x ≤ y := by
  rcases eq_or_ne x y with rfl | hne
  · exact le_rfl
  have h1 : ¬ pos t s y ≤ i := fun h' => by have := (pos_le_iff' ht hss h y).1 h'; omega
  have h2 : ¬ pos t s' x ≤ i := fun h' => by have := (pos_le_iff' ht hss h x).2 h'; omega
  have a1 : Above t s x y := above_of_pos_lt ht (by
    rcases Nat.lt_or_ge (i + 1) (pos t s y) with h3 | h3
    · omega
    · exact absurd (pos_inj ht (show pos t s y = pos t s x by omega)) hne.symm)
  have a2 : Above t s' y x := above_of_pos_lt ht (by
    rcases Nat.lt_or_ge (i + 1) (pos t s' x) with h3 | h3
    · omega
    · exact absurd (pos_inj ht (show pos t s' x = pos t s' y by omega)) hne)
  by_contra hxy
  rw [not_le] at hxy
  unfold Above at a1 a2
  rw [ht.symm y x] at a1
  rcases a1 with ⟨h3, -⟩ | ⟨-, h3⟩
  · exact absurd h3 (not_lt.2 hxy.le)
  rcases a2 with ⟨-, h4⟩ | ⟨h4, -⟩
  · omega
  · exact absurd h4 (not_lt.2 hxy.le)

/-- A line keeps its position between two consecutive crossings. -/
lemma pos_of_cons_next {x y z : Fin n} (h : Cons t x y z) :
    pos t (t x z) x = pos t (t x y + 1) x := by
  apply pos_eq_of_no_cross (Nat.succ_le_of_lt h.lt)
  intro w hw ⟨h1, h2⟩
  exact h.gap hw ⟨by omega, h2⟩

/-! ## Faces -/

/-- A bounded face: the crossings `P < Q` and `U < L` are consecutive crossings of level `i`. -/
structure IsFace (t : Fin n → Fin n → ℕ) (i : ℕ) (P Q U L : Fin n) : Prop where
  PQ : P < Q
  UL : U < L
  lev₁ : lev t P Q = i
  lev₂ : lev t U L = i
  lt : t P Q < t U L
  gap : ∀ a b, a < b → t P Q < t a b → t a b < t U L → lev t a b ≠ i

namespace IsFace

variable {i : ℕ} {P Q U L : Fin n}

lemma gap' (hf : IsFace t i P Q U L) :
    ∀ a b, a < b → t P Q + 1 ≤ t a b → t a b < t U L → lev t a b ≠ i :=
  fun a b hab h1 h2 => hf.gap a b hab (by omega) h2

lemma posQ (ht : IsTiming σ t) (hf : IsFace t i P Q U L) : pos t (t P Q + 1) Q = i := by
  have := pos_swap ht hf.PQ.ne'
  rw [ht.symm Q P] at this
  rw [this]
  exact hf.lev₁

lemma posP (ht : IsTiming σ t) (hf : IsFace t i P Q U L) : pos t (t P Q + 1) P = i + 1 := by
  rw [pos_swap ht hf.PQ.ne, pos_cross ht hf.PQ]
  exact congrArg (· + 1) hf.lev₁

lemma posU (hf : IsFace t i P Q U L) : pos t (t U L) U = i := hf.lev₂

lemma posL (ht : IsTiming σ t) (hf : IsFace t i P Q U L) : pos t (t U L) L = i + 1 := by
  rw [pos_cross ht hf.UL]; exact congrArg (· + 1) hf.lev₂

lemma not_QU_PL (hf : IsFace t i P Q U L) (ht : IsTiming σ t) : ¬ (Q = U ∧ P = L) := by
  rintro ⟨rfl, rfl⟩
  have := hf.lt
  rw [ht.symm Q P] at this
  exact lt_irrefl _ this

/-- The next crossing `c` of `Q` after `t₁`: the end of the upper edge at `t₁`. -/
lemma next_Q (ht : IsTiming σ t) (hf : IsFace t i P Q U L) :
    ∃ c, Cons t Q P c ∧ ((Q = U ∧ c = L) ∨
      (Q ≠ U ∧ c < Q ∧ U ≤ c ∧ t P Q < t Q c ∧ t Q c < t U L ∧ pos t (t Q c + 1) c = i)) := by
  have hPQ := hf.PQ
  -- a later crossing of `Q` up to `t₂`
  obtain ⟨w, hwQ, hw1, hw2⟩ : ∃ w, w ≠ Q ∧ t P Q < t Q w ∧ t Q w ≤ t U L := by
    by_cases hQU : Q = U
    · subst hQU
      exact ⟨L, hf.UL.ne', hf.lt, le_rfl⟩
    · by_contra hno
      simp only [not_exists, not_and] at hno
      have := pos_eq_of_no_cross (t := t) (x := Q) (Nat.succ_le_of_lt hf.lt) fun y hy h =>
        hno y hy (by omega) (by omega)
      rw [hf.posQ ht, ← hf.posU] at this
      exact hQU (pos_inj ht this)
  obtain ⟨c, hc, hcw⟩ := exists_cons (t := t) hPQ.ne hwQ (by rw [ht.symm]; exact hw1)
  refine ⟨c, hc, ?_⟩
  have hcQ := hc.ne₂
  have hlt : t P Q < t Q c := by have := hc.lt; rwa [ht.symm] at this
  have hposQ : pos t (t Q c) Q = i := by
    rw [pos_of_cons_next hc, ht.symm, hf.posQ ht]
  rcases (hcw.trans hw2).lt_or_eq with hs | hs
  · right
    have hcQ' : c < Q := by
      rcases lt_or_gt_of_ne hcQ with h | h
      · exact h
      · exact absurd hposQ (hf.gap Q c h hlt hs)
    have hposc : pos t (t Q c + 1) c = i := by
      rw [ht.symm Q c, pos_swap ht hcQ, ht.symm c Q]; exact hposQ
    have hUc : U ≤ c := upper_anti ht (Nat.succ_le_of_lt hs) (fun a b hab h1 h2 =>
      hf.gap a b hab (by omega) h2) hposc hf.posU
    exact ⟨fun h => absurd (h ▸ hUc) (not_le.2 hcQ'), hcQ', hUc, hlt, hs, hposc⟩
  · left
    rcases ht.inj Q c U L hcQ.symm hf.UL.ne hs with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨h1, h2⟩
    · subst h1
      have := hf.posL ht
      rw [← hs] at this
      omega

/-- The next crossing `d` of `P` after `t₁`: the end of the lower edge at `t₁`. -/
lemma next_P (ht : IsTiming σ t) (hf : IsFace t i P Q U L) :
    ∃ d, Cons t P Q d ∧ ((P = L ∧ d = U) ∨
      (P ≠ L ∧ P < d ∧ d ≤ L ∧ t P Q < t P d ∧ t P d < t U L ∧ pos t (t P d + 1) d = i + 1)) := by
  have hPQ := hf.PQ
  obtain ⟨w, hwP, hw1, hw2⟩ : ∃ w, w ≠ P ∧ t P Q < t P w ∧ t P w ≤ t U L := by
    by_cases hPL : P = L
    · subst hPL
      exact ⟨U, hf.UL.ne, by rw [ht.symm P U]; exact hf.lt, by rw [ht.symm P U]⟩
    · by_contra hno
      simp only [not_exists, not_and] at hno
      have := pos_eq_of_no_cross (t := t) (x := P) (Nat.succ_le_of_lt hf.lt) fun y hy h =>
        hno y hy (by omega) (by omega)
      rw [hf.posP ht, ← hf.posL ht] at this
      exact hPL (pos_inj ht this)
  obtain ⟨d, hd, hdw⟩ := exists_cons (t := t) hPQ.ne' hwP hw1
  refine ⟨d, hd, ?_⟩
  have hdP := hd.ne₂
  have hlt : t P Q < t P d := hd.lt
  have hposP : pos t (t P d) P = i + 1 := by
    rw [pos_of_cons_next hd, hf.posP ht]
  rcases (hdw.trans hw2).lt_or_eq with hs | hs
  · right
    have hPd : P < d := by
      rcases lt_or_gt_of_ne hdP with h | h
      · have h' := pos_cross' ht h
        rw [hposP] at h'
        refine absurd ?_ (hf.gap d P h (by rw [ht.symm d P]; exact hlt)
          (by rw [ht.symm d P]; exact hs))
        show pos t (t d P) d = i
        rw [ht.symm d P]
        omega
      · exact h
    have hposd : pos t (t P d + 1) d = i + 1 := by
      rw [ht.symm P d, pos_swap ht hdP, ht.symm d P]; exact hposP
    have hdL : d ≤ L := lower_mono ht (Nat.succ_le_of_lt hs) (fun a b hab h1 h2 =>
      hf.gap a b hab (by omega) h2) hposd (hf.posL ht)
    exact ⟨fun h => absurd (h ▸ hdL) (not_le.2 hPd), hPd, hdL, hlt, hs, hposd⟩
  · left
    rcases ht.inj P d U L hdP.symm hf.UL.ne hs with ⟨h1, -⟩ | ⟨h1, h2⟩
    · subst h1
      have := hf.posU
      rw [← hs] at this
      omega
    · exact ⟨h1, h2⟩

/-- The previous crossing `c'` of `U` before `t₂`: the start of the upper edge at `t₂`. -/
lemma prev_U (ht : IsTiming σ t) (hf : IsFace t i P Q U L) :
    ∃ c', Cons t U c' L ∧ ((U = Q ∧ c' = P) ∨
      (U ≠ Q ∧ U < c' ∧ c' ≤ Q ∧ t P Q < t U c' ∧ t U c' < t U L ∧ pos t (t U c') c' = i)) := by
  have hUL := hf.UL
  obtain ⟨w, hwU, hw1, hw2⟩ : ∃ w, w ≠ U ∧ t P Q ≤ t U w ∧ t U w < t U L := by
    by_cases hUQ : U = Q
    · subst hUQ
      exact ⟨P, hf.PQ.ne, by rw [ht.symm U P], by rw [ht.symm U P]; exact hf.lt⟩
    · by_contra hno
      simp only [not_exists, not_and] at hno
      have := pos_eq_of_no_cross (t := t) (x := U) (Nat.succ_le_of_lt hf.lt) fun y hy h =>
        hno y hy (by omega) h.2
      rw [hf.posU, ← hf.posQ ht] at this
      exact hUQ (pos_inj ht this.symm)
  obtain ⟨c', hc, hcw⟩ := exists_cons' (t := t) hUL.ne' hwU hw2
  refine ⟨c', hc, ?_⟩
  have hcU := hc.ne₁
  have hposU : pos t (t U c' + 1) U = i := by
    rw [← pos_of_cons_next hc]; exact hf.posU
  have hposc : pos t (t U c') c' = i := by
    rw [← pos_swap ht hcU.symm]; exact hposU
  rcases (hw1.trans hcw).lt_or_eq with hs | hs
  · right
    have hUc : U < c' := by
      rcases lt_or_gt_of_ne hcU with h | h
      · refine absurd ?_ (hf.gap c' U h (by rw [ht.symm c' U]; exact hs)
          (by rw [ht.symm c' U]; exact hc.lt))
        show pos t (t c' U) c' = i
        rw [ht.symm c' U]
        exact hposc
      · exact h
    have hcQ : c' ≤ Q := upper_anti ht (Nat.succ_le_of_lt hs) (fun a b hab h1 h2 =>
      hf.gap a b hab (by omega) (by have := hc.lt; omega)) (hf.posQ ht) hposc
    exact ⟨fun h => absurd (h ▸ hcQ) (not_le.2 hUc), hUc, hcQ, hs, hc.lt, hposc⟩
  · left
    rcases ht.inj U c' P Q hcU.symm hf.PQ.ne hs.symm with ⟨h1, -⟩ | ⟨h1, h2⟩
    · subst h1
      have := hf.posP ht
      rw [hs] at this
      omega
    · exact ⟨h1, h2⟩

/-- The previous crossing `d'` of `L` before `t₂`: the start of the lower edge at `t₂`. -/
lemma prev_L (ht : IsTiming σ t) (hf : IsFace t i P Q U L) :
    ∃ d', Cons t L d' U ∧ ((L = P ∧ d' = Q) ∨
      (L ≠ P ∧ d' < L ∧ P ≤ d' ∧ t P Q < t L d' ∧ t L d' < t U L ∧
        pos t (t L d') d' = i + 1)) := by
  have hUL := hf.UL
  have hLU : t L U = t U L := ht.symm L U
  obtain ⟨w, hwL, hw1, hw2⟩ : ∃ w, w ≠ L ∧ t P Q ≤ t L w ∧ t L w < t L U := by
    by_cases hLP : L = P
    · subst hLP
      exact ⟨Q, hf.PQ.ne', le_rfl, hLU ▸ hf.lt⟩
    · by_contra hno
      simp only [not_exists, not_and] at hno
      have := pos_eq_of_no_cross (t := t) (x := L) (Nat.succ_le_of_lt hf.lt) fun y hy h =>
        hno y hy (by omega) (by rw [hLU]; exact h.2)
      rw [hf.posL ht, ← hf.posP ht] at this
      exact hLP (pos_inj ht this.symm)
  obtain ⟨d', hd, hdw⟩ := exists_cons' (t := t) hUL.ne hwL hw2
  refine ⟨d', hd, ?_⟩
  have hdL := hd.ne₁
  have hposL : pos t (t L d' + 1) L = i + 1 := by
    rw [← pos_of_cons_next hd, hLU]; exact hf.posL ht
  have hposd : pos t (t L d') d' = i + 1 := by
    rw [← pos_swap ht hdL.symm]; exact hposL
  have hd2 : t L d' < t U L := hLU ▸ hd.lt
  rcases (hw1.trans hdw).lt_or_eq with hs | hs
  · right
    have hdL' : d' < L := by
      rcases lt_or_gt_of_ne hdL with h | h
      · exact h
      · have h' := pos_cross ht h
        rw [hposd] at h'
        refine absurd ?_ (hf.gap L d' h hs hd2)
        show pos t (t L d') L = i
        omega
    have hPd : P ≤ d' := lower_mono ht (Nat.succ_le_of_lt hs) (fun a b hab h1 h2 =>
      hf.gap a b hab (by omega) (by omega)) (hf.posP ht) hposd
    exact ⟨fun h => absurd (h ▸ hPd) (not_le.2 hdL'), hdL', hPd, hs, hd2, hposd⟩
  · left
    rcases ht.inj L d' P Q hdL.symm hf.PQ.ne hs.symm with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨h1, h2⟩
    · subst h1
      have := hf.posQ ht
      rw [hs] at this
      omega

/-- Upper edges: the first one ends at `c`, the last one starts at `c'`. Either `c' ≤ c`, or the
upper side is a single crossing (`c = U`, `c' = Q`). -/
lemma upper_cmp (ht : IsTiming σ t) (hf : IsFace t i P Q U L) {c c' : Fin n} (hc : Cons t Q P c)
    (hc' : Cons t U c' L) (hQU : Q ≠ U) (h2 : pos t (t Q c + 1) c = i) (h3 : t P Q < t U c')
    (h4 : t U c' < t U L) (h5 : pos t (t U c') c' = i) (h6 : pos t (t U c' + 1) U = i) :
    c' ≤ c ∨ (c = U ∧ c' = Q) := by
  rcases lt_trichotomy (t Q c) (t U c') with h | h | h
  · exact Or.inl (upper_anti ht (Nat.succ_le_of_lt h) (fun a b hab h7 h8 =>
      hf.gap a b hab (by have := hc.lt; rw [ht.symm Q P] at this; omega) (by omega)) h2 h5)
  · right
    rcases ht.inj Q c U c' hc.ne₂.symm hc'.ne₁.symm h with ⟨h7, -⟩ | ⟨h7, h8⟩
    · exact absurd h7 hQU
    · exact ⟨h8, h7.symm⟩
  · exfalso
    have hQ : pos t (t U c' + 1) Q = i := by
      rw [pos_eq_of_no_cross (x := Q) (s := t P Q + 1) (by omega) fun w hw ⟨h7, h8⟩ =>
        hc.gap hw ⟨by rw [ht.symm Q P]; omega, by omega⟩]
      exact hf.posQ ht
    exact hQU (pos_inj ht (hQ.trans h6.symm))

/-- Lower edges: the first one ends at `d`, the last one starts at `d'`. Either `d ≤ d'`, or the
lower side is a single crossing (`d = L`, `d' = P`). -/
lemma lower_cmp (ht : IsTiming σ t) (hf : IsFace t i P Q U L) {d d' : Fin n} (hd : Cons t P Q d)
    (hd' : Cons t L d' U) (hPL : P ≠ L) (h2 : pos t (t P d + 1) d = i + 1) (h3 : t P Q < t L d')
    (h4 : t L d' < t U L) (h5 : pos t (t L d') d' = i + 1)
    (h6 : pos t (t L d' + 1) L = i + 1) :
    d ≤ d' ∨ (d = L ∧ d' = P) := by
  rcases lt_trichotomy (t P d) (t L d') with h | h | h
  · exact Or.inl (lower_mono ht (Nat.succ_le_of_lt h) (fun a b hab h7 h8 =>
      hf.gap a b hab (by have := hd.lt; omega) (by omega)) h2 h5)
  · right
    rcases ht.inj P d L d' hd.ne₂.symm hd'.ne₁.symm h with ⟨h7, -⟩ | ⟨h7, h8⟩
    · exact absurd h7 hPL
    · exact ⟨h8, h7.symm⟩
  · exfalso
    have hP : pos t (t L d' + 1) P = i + 1 := by
      rw [pos_eq_of_no_cross (x := P) (s := t P Q + 1) (by omega) fun w hw ⟨h7, h8⟩ =>
        hd.gap hw ⟨by omega, by omega⟩]
      exact hf.posP ht
    exact hPL (pos_inj ht (hP.trans h6.symm))

end IsFace

lemma tn_eq (ht : IsTiming σ t) {x y z : Fin n} (h : Cons t x y z) :
    tn t x y = if (if y < x then x < z ∨ z < y else z < x ∨ y < z) then 1 else 0 := by
  unfold tn
  by_cases hc : (if y < x then x < z ∨ z < y else z < x ∨ y < z)
  · rw [if_pos ⟨z, h, hc⟩, if_pos hc]
  · rw [if_neg hc, if_neg]
    rintro ⟨z', h', hc'⟩
    rw [Cons.unique₂ ht h h'] at hc
    exact hc hc'

lemma tp_eq (ht : IsTiming σ t) {x y z : Fin n} (h : Cons t x z y) :
    tp t x y = if (if x < y then y < z else z < y) then 1 else 0 := by
  unfold tp
  by_cases hc : (if x < y then y < z else z < y)
  · rw [if_pos ⟨z, h, hc⟩, if_pos hc]
  · rw [if_neg hc, if_neg]
    rintro ⟨z', h', hc'⟩
    rw [Cons.unique₁ ht h h'] at hc
    exact hc hc'

/-- The face is a triangle: `Q = U` and the lower side is the single line `L`, or `P = L` and the
upper side is the single line `U`. The three crossings are then consecutive on each line. -/
def FaceTri (t : Fin n → Fin n → ℕ) (P Q U L : Fin n) : Prop :=
  (Q = U ∧ Cons t P Q L ∧ Cons t L P U ∧ Cons t Q P L) ∨
    (P = L ∧ Cons t Q P U ∧ Cons t U Q L ∧ Cons t P Q U)

/-- **FK Lemma 6** for the charges at the two ends of a bounded face: at most `2`, or `3` for a
triangle. -/
theorem face_charge (ht : IsTiming σ t) {i : ℕ} {P Q U L : Fin n} (hf : IsFace t i P Q U L) :
    cR t (P, Q) + cL t (U, L) ≤ 2 ∨
      (cR t (P, Q) + cL t (U, L) ≤ 3 ∧ FaceTri t P Q U L) := by
  obtain ⟨c, hc, hc'⟩ := hf.next_Q ht
  obtain ⟨d, hd, hd'⟩ := hf.next_P ht
  obtain ⟨c', hc1, hc1'⟩ := hf.prev_U ht
  obtain ⟨d', hd1, hd1'⟩ := hf.prev_L ht
  have hPQ := hf.PQ
  have hUL := hf.UL
  have hU6 : pos t (t U c' + 1) U = i := by rw [← pos_of_cons_next hc1]; exact hf.posU
  have hL6 : pos t (t L d' + 1) L = i + 1 := by
    rw [← pos_of_cons_next hd1, ht.symm L U]; exact hf.posL ht
  unfold cR cL
  rw [tn_eq ht hc, tn_eq ht hd, tp_eq ht hc1, tp_eq ht hd1]
  simp only [hPQ, hUL, if_true, not_lt.2 hPQ.le, not_lt.2 hUL.le, if_false]
  by_cases hQU : Q = U <;> by_cases hPL : P = L
  · exact absurd ⟨hQU, hPL⟩ (hf.not_QU_PL ht)
  · -- `p = 0`: the upper side is one edge
    obtain ⟨-, rfl⟩ := hc'.resolve_right (fun h => h.1 hQU)
    obtain ⟨-, rfl⟩ := hc1'.resolve_right (fun h => h.1 hQU.symm)
    obtain ⟨-, hPd, hdL, hd2, hd3, hd4⟩ := hd'.resolve_left (fun h => hPL h.1)
    obtain ⟨-, hdL', hPd', hd5, hd6, hd7⟩ := hd1'.resolve_left (fun h => hPL h.1.symm)
    subst hQU
    rcases IsFace.lower_cmp ht hf hd hd1 hPL hd4 hd5 hd6 hd7 hL6 with hle | ⟨rfl, rfl⟩
    · left
      split_ifs <;> simp only [Fin.lt_def, Fin.le_def] at * <;> omega
    · right
      refine ⟨by split_ifs <;> omega, Or.inl ⟨rfl, hd, hd1, hc⟩⟩
  · -- `q = 0`: the lower side is one edge
    obtain ⟨-, rfl⟩ := hd'.resolve_right (fun h => h.1 hPL)
    obtain ⟨-, rfl⟩ := hd1'.resolve_right (fun h => h.1 hPL.symm)
    obtain ⟨-, hcQ, hUc, hc2, hc3, hc4⟩ := hc'.resolve_left (fun h => hQU h.1)
    obtain ⟨-, hUc', hcQ', hc5, hc6, hc7⟩ := hc1'.resolve_left (fun h => hQU h.1.symm)
    subst hPL
    rcases IsFace.upper_cmp ht hf hc hc1 hQU hc4 hc5 hc6 hc7 hU6 with hle | ⟨rfl, rfl⟩
    · left
      split_ifs <;> simp only [Fin.lt_def, Fin.le_def] at * <;> omega
    · right
      refine ⟨by split_ifs <;> omega, Or.inr ⟨rfl, hc, hc1, hd⟩⟩
  · left
    obtain ⟨-, hcQ, hUc, -⟩ := hc'.resolve_left (fun h => hQU h.1)
    obtain ⟨-, hPd, hdL, -⟩ := hd'.resolve_left (fun h => hPL h.1)
    obtain ⟨-, hUc', hcQ', -⟩ := hc1'.resolve_left (fun h => hQU h.1.symm)
    obtain ⟨-, hdL', hPd', -⟩ := hd1'.resolve_left (fun h => hPL h.1.symm)
    split_ifs <;> simp only [Fin.lt_def, Fin.le_def] at * <;> omega

/-- The last crossing of a level has no charge on its right side: the faces there are
unbounded. -/
theorem cR_last (ht : IsTiming σ t) {P Q : Fin n} (hPQ : P < Q)
    (hlast : ∀ a b, a < b → t P Q < t a b → lev t a b ≠ lev t P Q) : cR t (P, Q) = 0 := by
  obtain ⟨M, hM⟩ := exists_bound t
  have hQ1 : pos t (t P Q + 1) Q = lev t P Q := by
    have := pos_swap ht hPQ.ne'
    rw [ht.symm Q P] at this
    rw [this]; rfl
  have hP1 : pos t (t P Q + 1) P = lev t P Q + 1 := by
    rw [pos_swap ht hPQ.ne, pos_cross ht hPQ]; rfl
  have inv : ∀ s, t P Q + 1 ≤ s → s ≤ M → ∀ x, (pos t s x ≤ lev t P Q ↔ pos t M x ≤ lev t P Q) :=
    fun s hs hsM x => pos_le_iff' ht hsM (fun a b hab h1 _ => hlast a b hab (by omega)) x
  have hfin := pos_final (t := t) hM
  unfold cR
  have e1 : tn t Q P = 0 := by
    unfold tn
    rw [if_neg]
    rintro ⟨c, hc, hcond⟩
    simp only [hPQ, if_true] at hcond
    have hcQ := hc.ne₂
    have hlt : t P Q < t Q c := by have := hc.lt; rwa [ht.symm Q P] at this
    have hposQ : pos t (t Q c) Q = lev t P Q := by
      rw [pos_of_cons_next hc, ht.symm Q P, hQ1]
    have hcQ' : c < Q := by
      rcases lt_or_gt_of_ne hcQ with h | h
      · exact h
      · exact absurd hposQ (hlast Q c h hlt)
    have hposc : pos t (t Q c + 1) c = lev t P Q := by
      rw [ht.symm Q c, pos_swap ht hcQ, ht.symm c Q]; exact hposQ
    have h1 := (inv (t Q c + 1) (by omega) (by have := hM Q c; omega) c).1 hposc.le
    have h2 : ¬ pos t M P ≤ lev t P Q := fun h => by
      have := (inv _ le_rfl (by have := hM P Q; omega) P).2 h; omega
    rw [hfin] at h1 h2
    simp only [Fin.lt_def] at hcond hcQ'
    omega
  have e2 : tn t P Q = 0 := by
    unfold tn
    rw [if_neg]
    rintro ⟨d, hd, hcond⟩
    simp only [not_lt.2 hPQ.le, if_false] at hcond
    have hdP := hd.ne₂
    have hlt : t P Q < t P d := hd.lt
    have hposP : pos t (t P d) P = lev t P Q + 1 := by
      rw [pos_of_cons_next hd, hP1]
    have hPd : P < d := by
      rcases lt_or_gt_of_ne hdP with h | h
      · have h' := pos_cross' ht h
        rw [hposP] at h'
        refine absurd ?_ (hlast d P h (by rw [ht.symm d P]; exact hlt))
        show pos t (t d P) d = lev t P Q
        rw [ht.symm d P]
        omega
      · exact h
    have hposd : pos t (t P d + 1) d = lev t P Q + 1 := by
      rw [ht.symm P d, pos_swap ht hdP, ht.symm d P]; exact hposP
    have h1 : ¬ pos t M d ≤ lev t P Q := fun h => by
      have := (inv (t P d + 1) (by omega) (by have := hM P d; omega) d).2 h; omega
    have h2 := (inv _ le_rfl (by have := hM P Q; omega) Q).1 hQ1.le
    rw [hfin] at h1 h2
    simp only [Fin.lt_def] at hcond hPd
    omega
  simp only [e1, e2]

/-- The first crossing of a level has no charge on its left side. -/
theorem cL_first (ht : IsTiming σ t) {U L : Fin n} (hUL : U < L)
    (hfirst : ∀ a b, a < b → t a b < t U L → lev t a b ≠ lev t U L) : cL t (U, L) = 0 := by
  have inv : ∀ s, s ≤ t U L → ∀ x, (pos t 0 x ≤ lev t U L ↔ pos t s x ≤ lev t U L) :=
    fun s hs x => pos_le_iff' ht (Nat.zero_le s) (fun a b hab _ h2 => hfirst a b hab (by omega)) x
  have hU : pos t (t U L) U = lev t U L := rfl
  have hL : pos t (t U L) L = lev t U L + 1 := pos_cross ht hUL
  unfold cL
  have e1 : tp t U L = 0 := by
    unfold tp
    rw [if_neg]
    rintro ⟨c, hc, hcond⟩
    simp only [hUL, if_true] at hcond
    have hcU := hc.ne₁
    have hposU : pos t (t U c + 1) U = lev t U L := by rw [← pos_of_cons_next hc]; rfl
    have hposc : pos t (t U c) c = lev t U L := by rw [← pos_swap ht hcU.symm]; exact hposU
    have hUc : U < c := by
      rcases lt_or_gt_of_ne hcU with h | h
      · refine absurd ?_ (hfirst c U h (by rw [ht.symm c U]; exact hc.lt))
        show pos t (t c U) c = lev t U L
        rw [ht.symm c U]
        exact hposc
      · exact h
    have h1 := (inv _ hc.lt.le c).2 hposc.le
    have h2 : ¬ pos t 0 L ≤ lev t U L := fun h => by
      have := (inv _ le_rfl L).1 h; omega
    rw [pos_zero] at h1 h2
    simp only [Fin.lt_def] at hcond
    omega
  have e2 : tp t L U = 0 := by
    unfold tp
    rw [if_neg]
    rintro ⟨d, hd, hcond⟩
    simp only [not_lt.2 hUL.le, if_false] at hcond
    have hdL := hd.ne₁
    have hlt : t L d < t U L := by have := hd.lt; rwa [ht.symm L U] at this
    have hposL : pos t (t L d + 1) L = lev t U L + 1 := by
      rw [← pos_of_cons_next hd, ht.symm L U]; exact hL
    have hposd : pos t (t L d) d = lev t U L + 1 := by
      rw [← pos_swap ht hdL.symm]; exact hposL
    have hdL' : d < L := by
      rcases lt_or_gt_of_ne hdL with h | h
      · exact h
      · have h' := pos_cross ht h
        rw [hposd] at h'
        refine absurd ?_ (hfirst L d h hlt)
        show pos t (t L d) L = lev t U L
        omega
    have h1 : ¬ pos t 0 d ≤ lev t U L := fun h => by
      have := (inv _ hlt.le d).1 h; omega
    have h2 := (inv _ le_rfl U).2 hU.le
    rw [pos_zero] at h1 h2
    simp only [Fin.lt_def] at hcond
    omega
  simp only [e1, e2]

end Pca.FlipGraph.PL.FK
