/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.Order.Antichain
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Sqrt

/-!
# Covering a poset by `√n` chains and `√n` antichains

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Theorem 1.12 (used there for the `O(k² n)` bound of Tóth on geometric graphs
without `k + 1` pairwise disjoint edges, Theorem 1.11).

* `exists_antichain_cover`: a finite set in which every chain has at most `h` elements is the union
  of `h` antichains (the easy dual of Dilworth's theorem, L. Mirsky, Amer. Math. Monthly 78
  (1971)); the antichains are the successive sets of maximal elements.
* `exists_chain_antichain_cover`: **Felsner Theorem 1.12**, a finite set of `n` elements of a
  partial order is covered by at most `⌊√n⌋` chains and at most `⌊√n⌋` antichains. Remove chains
  with more than `⌊√n⌋` elements as long as there are any; after `⌊√n⌋` removals fewer than
  `⌊√n⌋ + 1` elements remain.
-/

namespace GeometricGraphs

open Finset

variable {α : Type*} [PartialOrder α] [DecidableEq α]

/-- **Mirsky's theorem** (the easy direction suffices): a finite set in which every chain has at
most `h` elements is covered by at most `h` antichains. -/
theorem exists_antichain_cover (h : ℕ) (s : Finset α)
    (hs : ∀ c ⊆ s, IsChain (· ≤ ·) (c : Set α) → c.card ≤ h) :
    ∃ A : Finset (Finset α), A.card ≤ h ∧ (∀ a ∈ A, IsAntichain (· ≤ ·) (a : Set α)) ∧
      ∀ x ∈ s, ∃ a ∈ A, x ∈ a := by
  induction h generalizing s with
  | zero =>
    refine ⟨∅, by simp, by simp, fun x hx => ?_⟩
    have := hs {x} (by simpa using hx) (by simp [IsChain])
    simp at this
  | succ h ih =>
    classical
    set M := s.filter fun x => ∀ y ∈ s, x ≤ y → x = y
    have hM : IsAntichain (· ≤ ·) (M : Set α) := fun x hx y hy hxy hle => by
      simp only [M, coe_filter] at hx
      exact hxy (hx.2 y (mem_filter.1 hy).1 hle)
    obtain ⟨A, hA, hanti, hcov⟩ := ih (s \ M) fun c hc hch => by
      rcases c.eq_empty_or_nonempty with rfl | hne
      · simp
      obtain ⟨t, ht⟩ := c.exists_maximal hne
      have htop : ∀ x ∈ c, x ≤ t := fun x hx => by
        rcases eq_or_ne x t with rfl | hxt
        · exact le_rfl
        rcases hch hx ht.1 hxt with h | h
        · exact h
        · exact ht.2 hx h
      have hts := hc ht.1
      obtain ⟨m, htm, hm⟩ := s.exists_le_maximal (mem_sdiff.1 hts).1
      have hmM : m ∈ M := mem_filter.2 ⟨hm.1, fun y hy hmy => le_antisymm hmy (hm.2 hy hmy)⟩
      have hmc : m ∉ c := fun h => (mem_sdiff.1 (hc h)).2 hmM
      have hch' : IsChain (· ≤ ·) ((insert m c : Finset α) : Set α) := by
        rw [coe_insert]
        refine hch.insert fun x hx _ => Or.inr ((htop x hx).trans htm)
      have := hs (insert m c) (insert_subset hm.1 (hc.trans sdiff_subset)) hch'
      rw [card_insert_of_notMem hmc] at this
      omega
    refine ⟨insert M A, (card_insert_le _ _).trans (by omega), ?_, fun x hx => ?_⟩
    · intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact hM
      · exact hanti a ha
    · by_cases hxM : x ∈ M
      · exact ⟨M, mem_insert_self _ _, hxM⟩
      · obtain ⟨a, ha, hxa⟩ := hcov x (mem_sdiff.2 ⟨hx, hxM⟩)
        exact ⟨a, mem_insert_of_mem ha, hxa⟩

/-- Removing chains of more than `q` elements: a set of fewer than `(j + 1)(q + 1)` elements is
covered by at most `j` chains and at most `q` antichains. -/
lemma exists_cover_aux (q : ℕ) (j : ℕ) (s : Finset α) (hs : s.card < (j + 1) * (q + 1)) :
    ∃ C A : Finset (Finset α), C.card ≤ j ∧ A.card ≤ q ∧
      (∀ c ∈ C, IsChain (· ≤ ·) (c : Set α)) ∧ (∀ a ∈ A, IsAntichain (· ≤ ·) (a : Set α)) ∧
      ∀ x ∈ s, (∃ c ∈ C, x ∈ c) ∨ ∃ a ∈ A, x ∈ a := by
  by_cases hlong : ∃ c ⊆ s, IsChain (· ≤ ·) (c : Set α) ∧ q + 1 ≤ c.card
  · obtain ⟨c, hcs, hc, hcard⟩ := hlong
    cases j with
    | zero => have := card_le_card hcs; omega
    | succ j =>
      have hcard' : (s \ c).card < (j + 1) * (q + 1) := by
        rw [card_sdiff_of_subset hcs]
        have := card_le_card hcs
        rw [Nat.add_mul] at hs
        omega
      obtain ⟨C, A, hC, hA, hch, hanti, hcov⟩ := exists_cover_aux q j (s \ c) hcard'
      refine ⟨insert c C, A, (card_insert_le _ _).trans (by omega), hA, ?_, hanti,
        fun x hx => ?_⟩
      · intro d hd
        rcases mem_insert.1 hd with rfl | hd
        · exact hc
        · exact hch d hd
      · by_cases hxc : x ∈ c
        · exact Or.inl ⟨c, mem_insert_self _ _, hxc⟩
        · rcases hcov x (mem_sdiff.2 ⟨hx, hxc⟩) with ⟨d, hd, hxd⟩ | h
          · exact Or.inl ⟨d, mem_insert_of_mem hd, hxd⟩
          · exact Or.inr h
  · push Not at hlong
    obtain ⟨A, hA, hanti, hcov⟩ := exists_antichain_cover q s fun c hc hch => by
      have := hlong c hc hch; omega
    exact ⟨∅, A, by simp, hA, by simp, hanti, fun x hx => Or.inr (hcov x hx)⟩

/-- **Felsner Theorem 1.12**: the elements of a finite subset `s` of a partial order, `n = |s|`,
are covered by at most `⌊√n⌋` chains together with at most `⌊√n⌋` antichains, all contained in
`s`. -/
theorem exists_chain_antichain_cover (s : Finset α) :
    ∃ C A : Finset (Finset α), C.card ≤ Nat.sqrt s.card ∧ A.card ≤ Nat.sqrt s.card ∧
      (∀ c ∈ C, c ⊆ s ∧ IsChain (· ≤ ·) (c : Set α)) ∧
      (∀ a ∈ A, a ⊆ s ∧ IsAntichain (· ≤ ·) (a : Set α)) ∧
      ∀ x ∈ s, (∃ c ∈ C, x ∈ c) ∨ ∃ a ∈ A, x ∈ a := by
  obtain ⟨C, A, hC, hA, hch, hanti, hcov⟩ := exists_cover_aux _ _ s (Nat.lt_succ_sqrt s.card)
  refine ⟨C.image (· ∩ s), A.image (· ∩ s), card_image_le.trans hC, card_image_le.trans hA,
    ?_, ?_, fun x hx => ?_⟩
  · simp only [mem_image, forall_exists_index, and_imp]
    rintro _ c hc rfl
    exact ⟨inter_subset_right, (hch c hc).mono (by simp)⟩
  · simp only [mem_image, forall_exists_index, and_imp]
    rintro _ a ha rfl
    exact ⟨inter_subset_right, (hanti a ha).subset (by simp)⟩
  · rcases hcov x hx with ⟨c, hc, hxc⟩ | ⟨a, ha, hxa⟩
    · exact Or.inl ⟨c ∩ s, mem_image_of_mem _ hc, mem_inter.2 ⟨hxc, hx⟩⟩
    · exact Or.inr ⟨a ∩ s, mem_image_of_mem _ ha, mem_inter.2 ⟨hxa, hx⟩⟩

end GeometricGraphs
