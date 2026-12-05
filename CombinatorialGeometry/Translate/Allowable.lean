/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Pca.FlipGraph.PL.FK.Time

/-!
# Simple allowable sequences and 3-signotopes

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Section 6.1: sweeping a marked arrangement of `n` pseudolines (lines `0, …, n-1` from
top to bottom on the left) from left to right yields a sequence of permutations `π₀, …, π_r` with

1. `π₀` the identity and `π_r` the reverse permutation,
2. each `π_k` obtained from `π_{k-1}` by reversing a block of consecutive elements (a *move*),
3. any two elements reversed in exactly one move,

an **allowable sequence** (Goodman–Pollack, *On the combinatorial classification of nondegenerate
configurations in the plane*, JCTA 29 (1980); *Semispaces of configurations, cell complexes of
arrangements*, JCTA 37 (1984)). It is **simple** if every move is an adjacent transposition; then
it is determined by the positions of the moves, a word `w` of length `r = C(n,2)`, i.e. a reduced
word of the longest permutation.

Here a word is a `List ℕ`; the letter `i` swaps the elements at positions `i` and `i + 1`
(`0` = top). `wpos w s p` is the position after `s` moves of the line that starts at position
`p`. `IsAllowable n w` is the form "every move reverses a pair that was in order, and the final
permutation is the reverse"; `isAllowable_iff` shows that it is Felsner's (1)–(3).

Main results:
* `isTiming_tw`: the move times `tw n w` of an allowable word are a timing
  (`Pca.FlipGraph.PL.FK.IsTiming`) of the triangle-sign function `sigW n w`, so `sigW n w` is a
  3-signotope (`isSig_sigW`). This is the direction "allowable sequence → arrangement" of
  Felsner Thm 6.3 (simple case) and Prop 6.20 for `r = 3`.
* `wpos_eq_pos`: the positions in the allowable sequence are the positions `FK.pos` of the wiring
  diagram given by the timing.
-/

open Finset

namespace Translate.Allowable

open Pca.Great.Sig Pca.FlipGraph.PL.FK

/-! ## Words and positions -/

/-- The adjacent transposition of the positions `i` and `i + 1`, acting on a position `p`. -/
def swapAt (i p : ℕ) : ℕ := if p = i then i + 1 else if p = i + 1 then i else p

/-- A move (`some i`: swap the positions `i`, `i + 1`) or no move (`none`, after the end). -/
def stepAt : Option ℕ → ℕ → ℕ
  | some i, p => swapAt i p
  | none, p => p

/-- The position after `s` moves of the word `w` of the line that starts at position `p`. -/
def wpos (w : List ℕ) : ℕ → ℕ → ℕ
  | 0, p => p
  | s + 1, p => stepAt w[s]? (wpos w s p)

/-- In move `s` of `w` the line starting at `p` is directly above the line starting at `q`, and
the two are swapped. -/
def Moves (w : List ℕ) (s p q : ℕ) : Prop :=
  ∃ i, w[s]? = some i ∧ wpos w s p = i ∧ wpos w s q = i + 1

/-- A **simple allowable sequence** of `[n]` (Felsner, Section 6.1), as a word: every letter is a
position `i` with `i + 1 < n`, every move swaps two lines that are still in their initial order
(smaller index above), and at the end the order is reversed. `isAllowable_iff` gives the book's
form (1)–(3). -/
structure IsAllowable (n : ℕ) (w : List ℕ) : Prop where
  lt : ∀ i ∈ w, i + 1 < n
  inc : ∀ s (x y : Fin n), Moves w s x y → x < y
  final : ∀ x : Fin n, wpos w w.length x = n - 1 - x

lemma swapAt_swapAt (i p : ℕ) : swapAt i (swapAt i p) = p := by
  unfold swapAt; split_ifs <;> omega

lemma swapAt_inj {i p q : ℕ} (h : swapAt i p = swapAt i q) : p = q := by
  rw [← swapAt_swapAt i p, h, swapAt_swapAt]

lemma swapAt_of_ne {i p : ℕ} (h1 : p ≠ i) (h2 : p ≠ i + 1) : swapAt i p = p := by
  unfold swapAt; split_ifs <;> omega

/-- Two positions change their order under `swapAt i` iff they are `i` and `i + 1`. -/
lemma swapAt_lt_iff (i p q : ℕ) :
    swapAt i p < swapAt i q ↔ (p < q ∧ ¬ (p = i ∧ q = i + 1)) ∨ (p = i + 1 ∧ q = i) := by
  unfold swapAt; split_ifs <;> omega

lemma wpos_zero (w : List ℕ) (p : ℕ) : wpos w 0 p = p := rfl

lemma wpos_succ (w : List ℕ) (s p : ℕ) : wpos w (s + 1) p = stepAt w[s]? (wpos w s p) := rfl

lemma stepAt_inj {o : Option ℕ} {p q : ℕ} (h : stepAt o p = stepAt o q) : p = q := by
  cases o with
  | none => exact h
  | some i => exact swapAt_inj h

lemma wpos_inj {w : List ℕ} : ∀ {s p q : ℕ}, wpos w s p = wpos w s q → p = q
  | 0, _, _, h => h
  | s + 1, _, _, h => wpos_inj (s := s) (stepAt_inj h)

lemma wpos_lt {n : ℕ} {w : List ℕ} (hw : ∀ i ∈ w, i + 1 < n) {p : ℕ} (hp : p < n) :
    ∀ s, wpos w s p < n
  | 0 => hp
  | s + 1 => by
    rw [wpos_succ]
    have ih := wpos_lt hw hp s
    cases h : w[s]? with
    | none => exact ih
    | some i =>
      have := hw i (List.mem_of_getElem? h)
      simp only [stepAt, swapAt]
      split_ifs <;> omega

lemma wpos_of_length_le {w : List ℕ} {s : ℕ} (hs : w.length ≤ s) (p : ℕ) :
    wpos w (s + 1) p = wpos w s p := by
  rw [wpos_succ, List.getElem?_eq_none hs]; rfl

lemma wpos_length_le {w : List ℕ} : ∀ {s : ℕ}, w.length ≤ s → ∀ p, wpos w s p = wpos w w.length p
  | s, hs, p => by
    induction s with
    | zero => rw [Nat.le_zero.1 hs]
    | succ s ih =>
      rcases Nat.lt_or_ge s w.length with h | h
      · rw [show s + 1 = w.length by omega]
      · rw [wpos_of_length_le h, ih h]

lemma moves_lt_length {w : List ℕ} {s p q : ℕ} (h : Moves w s p q) : s < w.length := by
  obtain ⟨i, hi, -⟩ := h
  by_contra hs
  rw [List.getElem?_eq_none (by omega)] at hi
  cases hi

/-- The order of two lines changes exactly at the move that swaps them. -/
lemma wpos_succ_lt_iff (w : List ℕ) (s p q : ℕ) :
    wpos w (s + 1) p < wpos w (s + 1) q ↔
      (wpos w s p < wpos w s q ∧ ¬ Moves w s p q) ∨ Moves w s q p := by
  rw [wpos_succ, wpos_succ]
  unfold Moves
  cases h : w[s]? with
  | none => simp [stepAt]
  | some i =>
    simp only [stepAt, Option.some.injEq, exists_eq_left']
    rw [swapAt_lt_iff]
    omega

/-- Positions at a fixed time are a bijection onto `[0, n)`. -/
lemma exists_wpos_eq {n : ℕ} {w : List ℕ} (hw : ∀ i ∈ w, i + 1 < n) (s : ℕ) {p : ℕ}
    (hp : p < n) : ∃ x : Fin n, wpos w s x = p := by
  have hinj : Set.InjOn (fun x : Fin n => wpos w s x) (univ : Finset (Fin n)) :=
    fun x _ y _ h => Fin.ext (wpos_inj h)
  have hsub : univ.image (fun x : Fin n => wpos w s x) ⊆ range n := by
    intro k hk
    simp only [mem_image, mem_univ, true_and] at hk
    obtain ⟨x, rfl⟩ := hk
    exact mem_range.2 (wpos_lt hw x.isLt s)
  have he := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injOn hinj, card_univ, Fintype.card_fin, card_range])
  have hp' : p ∈ univ.image (fun x : Fin n => wpos w s x) := by rw [he]; exact mem_range.2 hp
  simpa using hp'

/-! ## Allowable words: every pair is swapped exactly once -/

section Allowable

variable {n : ℕ} {w : List ℕ}

lemma not_moves_gt (hw : IsAllowable n w) {s : ℕ} {x y : Fin n} (hxy : x < y) :
    ¬ Moves w s y x := fun h => absurd (hw.inc s y x h) (not_lt.2 hxy.le)

/-- `y` is above `x` after `s` moves iff they were swapped in one of the first `s` moves. -/
lemma inv_iff (hw : IsAllowable n w) {x y : Fin n} (hxy : x < y) :
    ∀ s, wpos w s y < wpos w s x ↔ ∃ s' < s, Moves w s' x y
  | 0 => by simp [wpos_zero, hxy.le]
  | s + 1 => by
    rw [wpos_succ_lt_iff, inv_iff hw hxy s]
    simp only [not_moves_gt hw hxy, not_false_eq_true, and_true]
    constructor
    · rintro (⟨s', hs', h⟩ | h)
      · exact ⟨s', by omega, h⟩
      · exact ⟨s, by omega, h⟩
    · rintro ⟨s', hs', h⟩
      rcases Nat.lt_or_ge s' s with h' | h'
      · exact Or.inl ⟨s', h', h⟩
      · exact Or.inr (by rw [show s = s' by omega]; exact h)

lemma moves_unique (hw : IsAllowable n w) {x y : Fin n} (hxy : x < y) {s s' : ℕ}
    (h : Moves w s x y) (h' : Moves w s' x y) : s = s' := by
  have key : ∀ {s s'}, Moves w s x y → Moves w s' x y → ¬ s < s' := by
    intro s s' h h' hlt
    have hinv := (inv_iff hw hxy s').2 ⟨s, hlt, h⟩
    obtain ⟨i, -, h1, h2⟩ := h'
    omega
  rcases lt_trichotomy s s' with hl | he | hl
  · exact absurd hl (key h h')
  · exact he
  · exact absurd hl (key h' h)

lemma exists_moves (hw : IsAllowable n w) {x y : Fin n} (hxy : x < y) :
    ∃ s, Moves w s x y := by
  have h := hw.final
  obtain ⟨s, -, hs⟩ := (inv_iff hw hxy w.length).1 (by
    rw [h x, h y]; have := y.isLt; simp only [Fin.lt_def] at hxy; omega)
  exact ⟨s, hs⟩

/-- The time of the move that swaps `x` and `y` (any order; `0` if there is none). -/
noncomputable def tw (n : ℕ) (w : List ℕ) (x y : Fin n) : ℕ := by
  classical
  exact if h : ∃ s, Moves w s (min x y) (max x y) then Nat.find h else 0

lemma tw_comm (x y : Fin n) : tw n w x y = tw n w y x := by
  unfold tw; rw [min_comm, max_comm]

lemma moves_tw (hw : IsAllowable n w) {x y : Fin n} (hxy : x < y) : Moves w (tw n w x y) x y := by
  classical
  have h := exists_moves hw hxy
  unfold tw
  rw [min_eq_left (Fin.lt_def.1 hxy).le, max_eq_right (Fin.lt_def.1 hxy).le, dif_pos h]
  exact Nat.find_spec h

/-- `x < y` are swapped exactly at time `tw n w x y`. -/
lemma moves_iff (hw : IsAllowable n w) {x y : Fin n} (hxy : x < y) {s : ℕ} :
    Moves w s x y ↔ s = tw n w x y :=
  ⟨fun h => moves_unique hw hxy h (moves_tw hw hxy), fun h => h ▸ moves_tw hw hxy⟩

lemma tw_lt_length (hw : IsAllowable n w) {x y : Fin n} (hxy : x < y) : tw n w x y < w.length :=
  moves_lt_length (moves_tw hw hxy)

/-- `y` is above `x < y` after `s` moves iff their swap time is `< s`. -/
lemma inv_iff_tw (hw : IsAllowable n w) {x y : Fin n} (hxy : x < y) (s : ℕ) :
    wpos w s y < wpos w s x ↔ tw n w x y < s := by
  rw [inv_iff hw hxy]
  constructor
  · rintro ⟨s', hs', h⟩
    rw [moves_iff hw hxy] at h
    omega
  · intro h
    exact ⟨_, h, moves_tw hw hxy⟩

/-- The triangle-sign function of an allowable word: for `a < b < c` the sign is `+` iff `ab` is
swapped before `ac` (equivalently, the crossing of `a` and `c` lies below `b`).

This is the complement of Felsner's triangle-sign function `f` (Section 6.5), because here line `0`
is the top line on the left, while the book's line 1 is the bottom wire. Thms 6.3, 6.16 and 6.17
are invariant under complementing all signs. The level `lvl` (lines above a crossing in this
picture) is nevertheless exactly Felsner's level (lines below it in his picture). -/
noncomputable def sigW (n : ℕ) (w : List ℕ) : Finset (Fin n) → Bool := fun S => by
  classical
  exact decide (∃ a b c : Fin n, a < b ∧ b < c ∧ S = {a, b, c} ∧ tw n w a b < tw n w a c)

/-- A 3-set has only one sorted representation. -/
lemma triple_eq {a b c a' b' c' : Fin n} (h1 : a < b) (h2 : b < c) (h1' : a' < b') (h2' : b' < c')
    (h : ({a, b, c} : Finset (Fin n)) = {a', b', c'}) : a = a' ∧ b = b' ∧ c = c' := by
  have m1 : a ∈ ({a', b', c'} : Finset (Fin n)) := h ▸ by simp
  have m2 : b ∈ ({a', b', c'} : Finset (Fin n)) := h ▸ by simp
  have m3 : c ∈ ({a', b', c'} : Finset (Fin n)) := h ▸ by simp
  have m4 : a' ∈ ({a, b, c} : Finset (Fin n)) := h.symm ▸ by simp
  have m5 : b' ∈ ({a, b, c} : Finset (Fin n)) := h.symm ▸ by simp
  have m6 : c' ∈ ({a, b, c} : Finset (Fin n)) := h.symm ▸ by simp
  simp only [mem_insert, mem_singleton, Fin.ext_iff] at m1 m2 m3 m4 m5 m6
  simp only [Fin.lt_def] at h1 h2 h1' h2'
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> omega

lemma sigW_triple {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    sigW n w {a, b, c} = decide (tw n w a b < tw n w a c) := by
  unfold sigW
  rw [decide_eq_decide]
  constructor
  · rintro ⟨a', b', c', h1, h2, hS, ht⟩
    obtain ⟨rfl, rfl, rfl⟩ := triple_eq hab hbc h1 h2 hS
    exact ht
  · exact fun h => ⟨a, b, c, hab, hbc, rfl, h⟩

/-- Two lines are swapped at the same time only if they are the same pair. -/
lemma tw_inj (hw : IsAllowable n w) {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (h : tw n w a b = tw n w c d) : a = c ∧ b = d := by
  obtain ⟨i, hi, h1, h2⟩ := moves_tw hw hab
  obtain ⟨j, hj, h3, h4⟩ := moves_tw hw hcd
  rw [h, hi] at *
  cases hj
  rw [h] at h1 h2
  exact ⟨Fin.ext (wpos_inj (h1.trans h3.symm)), Fin.ext (wpos_inj (h2.trans h4.symm))⟩

/-- **Allowable sequence → signotope** (Felsner Thm 6.3 simple case, Prop 6.20 for `r = 3`): the
move times of an allowable word are a timing of its triangle-sign function. -/
theorem isTiming_tw (hw : IsAllowable n w) : IsTiming (sigW n w) (tw n w) where
  symm := tw_comm
  inj a b c d hab hcd h := by
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
    · exact Or.inl (tw_inj hw h1 h2 h)
    · rw [tw_comm c d] at h
      obtain ⟨e1, e2⟩ := tw_inj hw h1 h2 h
      exact Or.inr ⟨e1, e2⟩
    · rw [tw_comm a b] at h
      obtain ⟨e1, e2⟩ := tw_inj hw h1 h2 h
      exact Or.inr ⟨e2, e1⟩
    · rw [tw_comm a b, tw_comm c d] at h
      obtain ⟨e1, e2⟩ := tw_inj hw h1 h2 h
      exact Or.inl ⟨e2, e1⟩
  mono a b c hab hbc := by
    have hac := hab.trans hbc
    obtain ⟨i, -, h1, h2⟩ := moves_tw hw hac
    have i1 := inv_iff_tw hw hab (tw n w a c)
    have i2 := inv_iff_tw hw hbc (tw n w a c)
    have n1 : tw n w a b ≠ tw n w a c := fun h => by
      have := (tw_inj hw hab hac h).2; exact hbc.ne this
    have n2 : tw n w b c ≠ tw n w a c := fun h => by
      have := (tw_inj hw hbc hac h).1; exact hab.ne' this
    have b1 : wpos w (tw n w a c) b ≠ i := fun h => hab.ne' (Fin.ext (wpos_inj (h.trans h1.symm)))
    have b2 : wpos w (tw n w a c) b ≠ i + 1 := fun h => hbc.ne (Fin.ext (wpos_inj (h.trans h2.symm)))
    unfold Mono3
    rw [h1] at i1
    rw [h2] at i2
    omega
  sign a b c hab hbc := sigW_triple hab hbc

/-- The triangle-sign function of a simple allowable sequence is a 3-signotope. -/
theorem isSig_sigW (hw : IsAllowable n w) : IsSig (sigW n w) :=
  isSig_of_mono (isTiming_tw hw).mono (isTiming_tw hw).sign

/-! ## Felsner's definition (1)–(3) -/

/-- If no move swaps `x` and `y` before time `s`, their order is the initial one. -/
lemma wpos_lt_of_no_moves {x y : ℕ} (hxy : x < y) :
    ∀ s, (∀ s' < s, ¬ Moves w s' x y ∧ ¬ Moves w s' y x) → wpos w s x < wpos w s y
  | 0, _ => hxy
  | s + 1, h => by
    rw [wpos_succ_lt_iff]
    exact Or.inl ⟨wpos_lt_of_no_moves hxy s (fun s' hs' => h s' (by omega)),
      (h s (by omega)).1⟩

/-- `IsAllowable` is Felsner's definition of a simple allowable sequence (Section 6.1): moves are
adjacent transpositions, the last permutation is the reverse one, and any two elements are
swapped in exactly one move. -/
theorem isAllowable_iff :
    IsAllowable n w ↔ (∀ i ∈ w, i + 1 < n) ∧ (∀ x : Fin n, wpos w w.length x = n - 1 - x) ∧
      ∀ x y : Fin n, x < y → ∃! s, Moves w s x y ∨ Moves w s y x := by
  constructor
  · intro hw
    refine ⟨hw.lt, hw.final, fun x y hxy => ⟨tw n w x y, Or.inl (moves_tw hw hxy), ?_⟩⟩
    rintro s (h | h)
    · exact (moves_iff hw hxy).1 h
    · exact absurd h (not_moves_gt hw hxy)
  · rintro ⟨hlt, hfin, hone⟩
    refine ⟨hlt, fun s x y h => ?_, hfin⟩
    by_contra hxy
    have hne : x ≠ y := by
      rintro rfl; obtain ⟨i, -, h1, h2⟩ := h; omega
    have hyx : y < x := lt_of_le_of_ne (not_lt.1 hxy) hne.symm
    obtain ⟨s₀, -, hu⟩ := hone y x hyx
    have hs := hu s (Or.inr h)
    have := wpos_lt_of_no_moves (w := w) (Fin.lt_def.1 hyx) s (fun s' hs' => by
      constructor
      · exact fun h' => by have := hu s' (Or.inl h'); omega
      · exact fun h' => by have := hu s' (Or.inr h'); omega)
    obtain ⟨i, -, h1, h2⟩ := h
    omega

/-! ## Positions agree with the wiring diagram of the timing -/

/-- Every move swaps some pair of lines. -/
lemma exists_moves_at (hw : IsAllowable n w) {s : ℕ} (hs : s < w.length) :
    ∃ x y : Fin n, x < y ∧ Moves w s x y := by
  have hi := List.getElem?_eq_getElem hs
  have hlt := hw.lt _ (List.getElem_mem hs)
  obtain ⟨x, hx⟩ := exists_wpos_eq hw.lt s (show w[s] < n by omega)
  obtain ⟨y, hy⟩ := exists_wpos_eq hw.lt s hlt
  have h : Moves w s x y := ⟨_, hi, hx, hy⟩
  exact ⟨x, y, hw.inc s x y h, h⟩

/-- The positions of an allowable sequence are the positions `FK.pos` of its timing: the allowable
sequence is the sweep of the wiring diagram. -/
theorem wpos_eq_pos (hw : IsAllowable n w) :
    ∀ s, s ≤ w.length → ∀ x : Fin n, wpos w s x = pos (tw n w) s x
  | 0, _, x => by rw [wpos_zero, pos_zero]
  | s + 1, hs, z => by
    have ht := isTiming_tw hw
    have ih := wpos_eq_pos hw s (by omega)
    obtain ⟨x, y, hxy, hm⟩ := exists_moves_at hw (by omega : s < w.length)
    have e := (moves_iff hw hxy).1 hm
    obtain ⟨i, hi, h1, h2⟩ := hm
    rw [wpos_succ, hi]
    simp only [stepAt]
    rw [ih z, e]
    rw [ih x, e] at h1
    rw [ih y, e] at h2
    rcases eq_or_ne z x with rfl | hzx
    · rw [h1, pos_cross_a ht hxy, h2]; simp [swapAt]
    rcases eq_or_ne z y with rfl | hzy
    · rw [h2, pos_cross_b ht hxy, h1]; simp [swapAt]
    · rw [pos_succ_of_ne ht hxy.ne hzx hzy]
      apply swapAt_of_ne
      · rw [← h1]; exact fun h => hzx (pos_inj ht h)
      · rw [← h2]; exact fun h => hzy (pos_inj ht h)

end Allowable

end Translate.Allowable
