/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Rotate
import Mathlib.Data.Finset.Card

/-!
# Davenport–Schinzel sequences of order 2

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Lemma 1.16; H. Davenport, A. Schinzel, *A combinatorial problem connected with
differential equations*, Amer. J. Math. 87 (1965).

A sequence is a *Davenport–Schinzel sequence of order 2* (`IsDS2`) if no two adjacent entries are
equal and it contains no subsequence `a b a b` with `a ≠ b` (`NoABAB`). It is *circular*
(`IsCircDS2`) if in addition the last and the first entry differ and no rotation contains `a b a b`.

* `IsDS2.length_add_one_le`: a Davenport–Schinzel sequence of order 2 on `n ≥ 1` symbols has
  length at most `2n - 1`.
* `IsCircDS2.length_add_two_le`: **Felsner Lemma 1.16**, a circular one on `n` symbols has length
  at most `2n - 2`.
* `exists_isCircDS2`: the bound `2n - 2` is attained for every `n ≥ 2` (`a b a c a d …`).

The proof differs from the book's (which splits at the occurrences of one symbol): the symbol
whose first occurrence is the latest occurs exactly once; deleting it (and one copy of a neighbour
if the two neighbours become equal) removes one symbol and at most two entries. The circular bound
follows by appending the first entry at the end.
-/

namespace GeometricGraphs

open List

variable {α : Type*}

/-- `l` has no subsequence `a b a b` with `a ≠ b`. -/
def NoABAB (l : List α) : Prop :=
  ∀ a b, a ≠ b → ¬ [a, b, a, b] <+ l

/-- A Davenport–Schinzel sequence of order 2: no two adjacent entries are equal and there is no
subsequence `a b a b` with `a ≠ b`. -/
def IsDS2 (l : List α) : Prop :=
  l.IsChain (· ≠ ·) ∧ NoABAB l

/-- A circular Davenport–Schinzel sequence of order 2 (Felsner Section 1.6): no two cyclically
adjacent entries are equal (in particular the first and the last entry differ, and a single entry
is adjacent to itself), and no rotation has a subsequence `a b a b` with `a ≠ b`. -/
def IsCircDS2 (l : List α) : Prop :=
  l.IsChain (· ≠ ·) ∧ (∀ a ∈ l.head?, ∀ b ∈ l.getLast?, a ≠ b) ∧ ∀ k, NoABAB (l.rotate k)

lemma NoABAB.sublist {l l' : List α} (h : NoABAB l) (hs : l' <+ l) : NoABAB l' :=
  fun a b hab h' => h a b hab (h'.trans hs)

variable [DecidableEq α]

/-- Split at the symbol whose first occurrence is the latest: `l = A ++ b :: B` where `b` does not
occur in `A` and every entry of `B` occurs in `A` or is `b`. -/
lemma exists_split_last_new {l : List α} (hl : l ≠ []) :
    ∃ A b B, l = A ++ b :: B ∧ b ∉ A ∧ ∀ x ∈ B, x ∈ A ∨ x = b := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton l x ih =>
    by_cases hl' : l = []
    · subst hl'
      exact ⟨[], x, [], by simp, by simp, by simp⟩
    obtain ⟨A, b, B, rfl, hbA, hB⟩ := ih hl'
    by_cases hx : x ∈ A ∨ x = b
    · refine ⟨A, b, B ++ [x], by simp, hbA, fun y hy => ?_⟩
      rcases mem_append.1 hy with hy | hy
      · exact hB y hy
      · rw [mem_singleton.1 hy]; exact hx
    · refine ⟨A ++ b :: B, x, [], by simp, fun hx' => ?_, by simp⟩
      rcases mem_append.1 hx' with h | h
      · exact hx (Or.inl h)
      · rcases mem_cons.1 h with h | h
        · exact hx (Or.inr h)
        · exact hx (hB x h)

omit [DecidableEq α] in
/-- The symbol whose first occurrence is the latest occurs only once. -/
lemma not_mem_of_split {A B : List α} {b : α} (h : IsDS2 (A ++ b :: B))
    (hB : ∀ x ∈ B, x ∈ A ∨ x = b) : b ∉ B := by
  intro hbB
  cases B with
  | nil => simp at hbB
  | cons c B₀ =>
    have hch := (isChain_append.1 h.1).2.1
    have hbc : b ≠ c := (isChain_cons_cons.1 hch).1
    have hcA : c ∈ A := (hB c mem_cons_self).resolve_right (Ne.symm hbc)
    have hbB₀ : b ∈ B₀ := (mem_cons.1 hbB).resolve_left hbc
    apply h.2 c b (Ne.symm hbc)
    have := (singleton_sublist.2 hcA).append
      (((singleton_sublist.2 hbB₀).cons_cons c).cons_cons b)
    simpa using this

/-- Deleting the symbol `b` that occurs once (and one of its neighbours if they are equal). -/
lemma exists_delete {A B : List α} {b : α} (h : IsDS2 (A ++ b :: B)) (hbA : b ∉ A)
    (hbB : b ∉ B) :
    ∃ l', IsDS2 l' ∧ b ∉ l' ∧ (∀ x, x ∈ A ++ b :: B ↔ x = b ∨ x ∈ l') ∧
      (A ++ b :: B).length ≤ l'.length + 2 ∧ (l' = [] → A ++ b :: B = [b]) := by
  obtain ⟨hA, hbBc, hj⟩ := isChain_append.1 h.1
  cases B with
  | nil =>
    refine ⟨A, ⟨hA, h.2.sublist (sublist_append_left _ _)⟩, hbA, fun x => ?_, by simp,
      fun hA0 => by simp [hA0]⟩
    simp only [mem_append, mem_cons, not_mem_nil, or_false]
    tauto
  | cons c B₀ =>
    have hc := isChain_cons_cons.1 hbBc
    by_cases hlast : A.getLast? = some c
    · have hcA : c ∈ A := mem_of_mem_getLast? hlast
      refine ⟨A ++ B₀, ⟨?_, h.2.sublist ?_⟩, ?_, fun x => ?_, by simp; omega, fun h0 => ?_⟩
      · refine isChain_append.2 ⟨hA, hc.2.tail, fun x hx y hy => ?_⟩
        rw [hlast, Option.mem_some_iff] at hx
        subst hx
        cases B₀ with
        | nil => simp at hy
        | cons d B₁ =>
          simp only [head?_cons, Option.mem_some_iff] at hy
          subst hy
          exact (isChain_cons_cons.1 hc.2).1
      · exact ((sublist_cons_self c B₀).trans (sublist_cons_self b _)).append_left A
      · simp only [mem_append, not_or]
        exact ⟨hbA, fun hb => hbB (mem_cons_of_mem _ hb)⟩
      · simp only [mem_append, mem_cons]
        constructor
        · rintro (hx | hx | hx | hx)
          · exact Or.inr (Or.inl hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inl (hx ▸ hcA))
          · exact Or.inr (Or.inr hx)
        · rintro (hx | hx | hx)
          · exact Or.inr (Or.inl hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inr (Or.inr hx))
      · simp only [append_eq_nil_iff] at h0
        simp [h0.1] at hlast
    · refine ⟨A ++ c :: B₀, ⟨?_, h.2.sublist ?_⟩, ?_, fun x => ?_, by simp; omega,
        fun h0 => by simp at h0⟩
      · refine isChain_append.2 ⟨hA, hc.2, fun x hx y hy => ?_⟩
        simp only [head?_cons, Option.mem_some_iff] at hy
        subst hy
        rintro rfl
        exact hlast hx
      · exact (sublist_cons_self _ _).append_left A
      · simp only [mem_append, not_or]
        exact ⟨hbA, hbB⟩
      · simp only [mem_append, mem_cons]
        tauto

/-- **Davenport–Schinzel sequences of order 2**: a sequence on `n ≥ 1` symbols without two equal
adjacent entries and without a subsequence `a b a b` has length at most `2n - 1`. -/
theorem IsDS2.length_add_one_le {l : List α} (h : IsDS2 l) (hl : l ≠ []) :
    l.length + 1 ≤ 2 * l.toFinset.card := by
  suffices ∀ m (l : List α), l.toFinset.card = m → IsDS2 l → l ≠ [] → l.length + 1 ≤ 2 * m from
    this _ l rfl h hl
  intro m
  induction m with
  | zero =>
    intro l hc _ hl
    exact absurd (toFinset_eq_empty_iff _ |>.1 (Finset.card_eq_zero.1 hc)) hl
  | succ m ih =>
    intro l hc h hl
    obtain ⟨A, b, B, rfl, hbA, hB⟩ := exists_split_last_new hl
    have hbB := not_mem_of_split h hB
    obtain ⟨l', h', hbl', hmem, hlen, h0⟩ := exists_delete h hbA hbB
    have hfin : (A ++ b :: B).toFinset = insert b l'.toFinset := by
      ext x; simp only [mem_toFinset, Finset.mem_insert]; exact hmem x
    rw [hfin, Finset.card_insert_of_notMem (by simpa using hbl')] at hc
    by_cases hl' : l' = []
    · rw [h0 hl']; simp; omega
    · have := ih l' (by omega) h' hl'
      omega

/-- **Felsner Lemma 1.16** (circular Davenport–Schinzel sequences of order 2): a circular sequence
on `n` symbols with no two cyclically adjacent equal entries and no circular subsequence `a b a b`
has length at most `2n - 2`. -/
theorem IsCircDS2.length_add_two_le {l : List α} (h : IsCircDS2 l) (hl : l ≠ []) :
    l.length + 2 ≤ 2 * l.toFinset.card := by
  obtain ⟨hch, hends, hrot⟩ := h
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    have hab : NoABAB (a :: t) := by simpa using hrot 0
    have hds : IsDS2 ((a :: t) ++ [a]) := by
      refine ⟨isChain_append.2 ⟨hch, isChain_singleton a, fun x hx y hy => ?_⟩, ?_⟩
      · simp only [head?_cons, Option.mem_some_iff] at hy
        subst hy
        exact (hends a (by simp) x hx).symm
      · intro x y hxy hs
        obtain ⟨l₁, l₂, he, h₁, h₂⟩ := sublist_append_iff.1 hs
        rcases sublist_singleton.1 h₂ with rfl | rfl
        · simp only [append_nil] at he
          exact hab x y hxy (he ▸ h₁)
        · obtain ⟨h1, h2⟩ := List.append_inj' (show [x, y, x] ++ [y] = l₁ ++ [a] from he) rfl
          obtain rfl : y = a := by simpa using h2
          subst h1
          have hxt : [x, y, x] <+ t := by
            rcases h₁ with _ | ⟨_, h₁'⟩ | ⟨_, h₁'⟩
            · exact h₁'
            · exact absurd rfl hxy
          exact hab y x (Ne.symm hxy) (hxt.cons_cons y)
    have := hds.length_add_one_le (by simp)
    have hfin : ((a :: t) ++ [a]).toFinset = (a :: t).toFinset := by
      ext x; simp only [mem_toFinset, mem_append, mem_cons]; tauto
    rw [hfin] at this
    simp only [length_append, length_cons] at this ⊢
    omega

/-! ## Tightness -/

/-- The sequence `0 1 0 2 … 0 m`. -/
def dsExample : ℕ → List ℕ
  | 0 => []
  | m + 1 => dsExample m ++ [0, m + 1]

lemma mem_dsExample {m x : ℕ} : x ∈ dsExample m ↔ 0 < m ∧ x ≤ m := by
  induction m with
  | zero => simp [dsExample]
  | succ m ih =>
    simp only [dsExample, mem_append, ih, mem_cons, not_mem_nil, or_false]
    omega

lemma count_dsExample {m x : ℕ} (hx : x ≠ 0) : (dsExample m).count x ≤ 1 := by
  induction m with
  | zero => simp [dsExample]
  | succ m ih =>
    simp only [dsExample, count_append, count_cons, count_nil, beq_iff_eq]
    by_cases h : x = m + 1
    · subst h
      have : (dsExample m).count (m + 1) = 0 :=
        count_eq_zero.2 fun hm => by have := (mem_dsExample.1 hm).2; omega
      simp [this]
    · split_ifs <;> omega

lemma getLast?_dsExample (m : ℕ) : (dsExample (m + 1)).getLast? = some (m + 1) := by
  simp [dsExample, getLast?_append]

lemma head?_dsExample (m : ℕ) : (dsExample (m + 1)).head? = some 0 := by
  induction m with
  | zero => simp [dsExample]
  | succ m ih => rw [dsExample, head?_append, ih]; rfl

lemma isChain_dsExample (m : ℕ) : (dsExample m).IsChain (· ≠ ·) := by
  induction m with
  | zero => simp [dsExample]
  | succ m ih =>
    refine isChain_append.2 ⟨ih, by simp, fun x hx y hy => ?_⟩
    simp only [head?_cons, Option.mem_some_iff] at hy
    subst hy
    cases m with
    | zero => simp [dsExample] at hx
    | succ m =>
      rw [getLast?_dsExample, Option.mem_some_iff] at hx
      omega

/-- **Lemma 1.16 is best possible**: for every `n ≥ 2` there is a circular Davenport–Schinzel
sequence of order 2 on `n` symbols of length `2n - 2`. -/
theorem exists_isCircDS2 {n : ℕ} (hn : 2 ≤ n) :
    ∃ l : List ℕ, IsCircDS2 l ∧ l.toFinset.card = n ∧ l.length = 2 * n - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨dsExample (m + 1), ⟨isChain_dsExample _, fun a ha b hb => ?_, fun k x y hxy hs => ?_⟩,
    ?_, ?_⟩
  · rw [head?_dsExample, Option.mem_some_iff] at ha
    rw [getLast?_dsExample, Option.mem_some_iff] at hb
    omega
  · have two : ∀ z, z = x ∨ z = y → 2 ≤ (dsExample (m + 1)).count z := fun z hz => by
      rw [← (rotate_perm _ k).count_eq]
      refine le_trans ?_ (hs.count_le z)
      rcases hz with rfl | rfl <;> simp [hxy, Ne.symm hxy]
    have hx := two x (Or.inl rfl)
    have hy := two y (Or.inr rfl)
    by_cases h0 : x = 0
    · subst h0
      exact absurd hy (by have := count_dsExample (m := m + 1) (Ne.symm hxy); omega)
    · exact absurd hx (by have := count_dsExample (m := m + 1) h0; omega)
  · have : (dsExample (m + 1)).toFinset = Finset.range (m + 2) := by
      ext x; simp only [mem_toFinset, mem_dsExample, Finset.mem_range]; omega
    simp [this]
  · have : ∀ k, (dsExample k).length = 2 * k := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => simp [dsExample, ih]; omega
    rw [this]; omega

end GeometricGraphs
