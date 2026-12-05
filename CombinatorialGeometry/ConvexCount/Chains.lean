/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ConvexCount.Algorithm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
# What the recursion counts

For an oracle `O` and a lowest vertex `s`, the recursion `O.g s m p q` counts the lists
`p :: q :: t` (`t.length = m`) all of whose consecutive triples `a b c` satisfy
`O.next s a b c` (`card_chains`); `O.gEmpty` counts those whose consecutive pairs `a b` moreover
span empty triangles `s a b` (`card_chains_filter`). `O.fans s m` collects these lists over all
valid first edges `p q`; `count_eq` and `countEmpty_eq` express `count` and `countEmpty` by them.
This part is purely combinatorial; the geometry is in `ConvexCount.Fans`.
-/

namespace ConvexCount.Oracle

open Finset

variable {n : ℕ} (O : Oracle n)

/-- All consecutive triples `a b c` of the list satisfy `next s a b c`. -/
def nextChain (s : Fin n) : List (Fin n) → Bool
  | p :: q :: r :: t => O.next s p q r && nextChain s (q :: r :: t)
  | _ => true

/-- All consecutive pairs `a b` of the list span empty triangles `s a b`. -/
def emptyChain (s : Fin n) : List (Fin n) → Bool
  | p :: q :: t => O.emptyTri s p q && emptyChain s (q :: t)
  | _ => true

theorem nextChain_iff {s : Fin n} : ∀ {L : List (Fin n)}, O.nextChain s L = true ↔
    ∀ i (h : i + 2 < L.length), O.next s L[i] L[i + 1] L[i + 2] = true
  | [] => by simp [nextChain]
  | [_] => by simp [nextChain]
  | [_, _] => by simp [nextChain]
  | p :: q :: r :: t => by
    rw [nextChain, Bool.and_eq_true, nextChain_iff]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i => exact h i (by simp at hi ⊢; omega)
    · intro h
      exact ⟨by simpa using h 0 (by simp),
        fun i hi => h (i + 1) (by simp at hi ⊢; omega)⟩

theorem emptyChain_iff {s : Fin n} : ∀ {L : List (Fin n)}, O.emptyChain s L = true ↔
    ∀ i (h : i + 1 < L.length), O.emptyTri s L[i] L[i + 1] = true
  | [] => by simp [emptyChain]
  | [_] => by simp [emptyChain]
  | p :: q :: t => by
    rw [emptyChain, Bool.and_eq_true, emptyChain_iff]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i => exact h i (by simp at hi ⊢; omega)
    · intro h
      exact ⟨by simpa using h 0 (by simp),
        fun i hi => h (i + 1) (by simp at hi ⊢; omega)⟩

/-- The lists counted by `g s m p q`. -/
def chains (s : Fin n) : ℕ → Fin n → Fin n → Finset (List (Fin n))
  | 0, p, q => {[p, q]}
  | m + 1, p, q =>
    (univ.filter fun r => O.next s p q r = true).biUnion fun r => (chains s m q r).image (p :: ·)

theorem mem_chains {s : Fin n} {m : ℕ} {p q : Fin n} {L : List (Fin n)} :
    L ∈ O.chains s m p q ↔ ∃ t, L = p :: q :: t ∧ t.length = m ∧ O.nextChain s L = true := by
  induction m generalizing p q L with
  | zero =>
    simp only [chains, mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl, rfl⟩
    · rintro ⟨t, rfl, rfl, -⟩; rfl
  | succ m ih =>
    simp only [chains, mem_biUnion, mem_filter, mem_univ, true_and, mem_image, ih]
    constructor
    · rintro ⟨r, hr, _, ⟨t, rfl, ht, hc⟩, rfl⟩
      exact ⟨r :: t, rfl, by simp [ht], by simp [nextChain, hr, hc]⟩
    · rintro ⟨t, rfl, ht, hc⟩
      obtain ⟨r, t, rfl⟩ := List.exists_cons_of_length_eq_add_one ht
      simp only [nextChain, Bool.and_eq_true] at hc
      exact ⟨r, hc.1, _, ⟨t, rfl, by simpa using ht, hc.2⟩, rfl⟩

theorem card_chains (s : Fin n) (m : ℕ) (p q : Fin n) : (O.chains s m p q).card = O.g s m p q := by
  induction m generalizing p q with
  | zero => simp [chains, g]
  | succ m ih =>
    rw [chains, card_biUnion, g, ← sum_filter]
    · refine sum_congr rfl fun r _ => ?_
      rw [card_image_of_injective _ List.cons_injective, ih]
    · intro r _ r' _ hrr'
      refine disjoint_left.2 fun L h h' => ?_
      simp only [mem_image, mem_chains] at h h'
      obtain ⟨_, ⟨t, rfl, -⟩, rfl⟩ := h
      obtain ⟨_, ⟨t', e, -⟩, he⟩ := h'
      simp only [List.cons.injEq, true_and] at he
      rw [he] at e
      simp only [List.cons.injEq] at e
      exact hrr' e.2.1

theorem card_chains_filter (s : Fin n) (m : ℕ) (p q : Fin n) :
    ((O.chains s m p q).filter fun L => O.emptyChain s L = true).card = O.gEmpty s m p q := by
  induction m generalizing p q with
  | zero =>
    by_cases h : O.emptyTri s p q
    · rw [chains, gEmpty, if_pos h, filter_singleton, if_pos (by simp [emptyChain, h])]; rfl
    · simp [chains, gEmpty, emptyChain, h]
  | succ m ih =>
    rw [chains, filter_biUnion, gEmpty]
    by_cases h : O.emptyTri s p q
    · rw [if_pos h, card_biUnion, ← sum_filter]
      · refine sum_congr rfl fun r _ => ?_
        rw [← ih, filter_image, card_image_of_injective _ List.cons_injective]
        congr 1
        refine filter_congr fun L hL => ?_
        obtain ⟨t, rfl, -⟩ := (O.mem_chains).1 hL
        simp [emptyChain, h]
      · intro r _ r' _ hrr'
        refine disjoint_left.2 fun L h h' => ?_
        simp only [mem_filter, mem_image, mem_chains] at h h'
        obtain ⟨⟨_, ⟨t, rfl, -⟩, rfl⟩, -⟩ := h
        obtain ⟨⟨_, ⟨t', e, -⟩, he⟩, -⟩ := h'
        simp only [List.cons.injEq, true_and] at he
        rw [he] at e
        simp only [List.cons.injEq] at e
        exact hrr' e.2.1
    · rw [if_neg h, card_eq_zero]
      refine eq_empty_of_forall_notMem fun L hL => ?_
      obtain ⟨r, -, hL⟩ := mem_biUnion.1 hL
      obtain ⟨hL, he⟩ := mem_filter.1 hL
      obtain ⟨L', hL', rfl⟩ := mem_image.1 hL
      obtain ⟨t, rfl, -⟩ := (O.mem_chains).1 hL'
      simp [emptyChain, h] at he

/-- The lists counted by `count` for the lowest vertex `s`: all `chains s m p q` over the valid
first edges `p q`. -/
def fans (s : Fin n) (m : ℕ) : Finset (List (Fin n)) :=
  (univ.filter fun pq : Fin n × Fin n => O.first s pq.1 pq.2 = true).biUnion
    fun pq => O.chains s m pq.1 pq.2

theorem mem_fans {s : Fin n} {m : ℕ} {L : List (Fin n)} :
    L ∈ O.fans s m ↔ ∃ p q t, L = p :: q :: t ∧ t.length = m ∧ O.first s p q = true ∧
      O.nextChain s L = true := by
  simp only [fans, mem_biUnion, mem_filter, mem_univ, true_and, mem_chains, Prod.exists]
  constructor
  · rintro ⟨p, q, hf, t, rfl, ht, hc⟩; exact ⟨p, q, t, rfl, ht, hf, hc⟩
  · rintro ⟨p, q, t, rfl, ht, hf, hc⟩; exact ⟨p, q, hf, t, rfl, ht, hc⟩

theorem sum_first_eq (s : Fin n) (m : ℕ) (F : Fin n → Fin n → Finset (List (Fin n)))
    (hF : ∀ p q, F p q ⊆ O.chains s m p q) :
    ∑ p, ∑ q, (if O.first s p q then (F p q).card else 0) =
      ((univ.filter fun pq : Fin n × Fin n => O.first s pq.1 pq.2 = true).biUnion
        fun pq => F pq.1 pq.2).card := by
  rw [card_biUnion, sum_filter, ← univ_product_univ, sum_product]
  intro pq _ pq' _ hne
  refine disjoint_left.2 fun L h h' => hne ?_
  obtain ⟨t, rfl, -⟩ := (O.mem_chains).1 (hF _ _ h)
  obtain ⟨t', e, -⟩ := (O.mem_chains).1 (hF _ _ h')
  simp only [List.cons.injEq] at e
  exact Prod.ext e.1 e.2.1

theorem count_eq (k : ℕ) : O.count k = ∑ s, (O.fans s (k - 3)).card := by
  refine sum_congr rfl fun s _ => ?_
  rw [fans, ← O.sum_first_eq s (k - 3) _ fun _ _ => subset_rfl]
  simp only [card_chains]

theorem countEmpty_eq (k : ℕ) :
    O.countEmpty k = ∑ s, ((O.fans s (k - 3)).filter fun L => O.emptyChain s L = true).card := by
  refine sum_congr rfl fun s _ => ?_
  rw [fans, filter_biUnion, ← O.sum_first_eq s (k - 3) _ fun _ _ => filter_subset _ _]
  simp only [card_chains_filter]

end ConvexCount.Oracle
