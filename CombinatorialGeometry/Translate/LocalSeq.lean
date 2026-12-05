/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Translate.AllowableSig

/-!
# Local sequences

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Thm 6.17 (Streinu, *Clusters of stars*, SoCG 1997; Felsner–Weil, *Sweeps, arrangements
and signotopes*, Discrete Appl. Math. 109 (2001), Thm 8). The **local sequence** `αᵢ` of line `i` in
a simple marked arrangement is the order in which the other lines cross `i` from left to right. For
an allowable word `w` it is the order of the lines `j ≠ i` by the move times `tw n w i j`.

A family of permutations `αᵢ` of `[n] \ {i}` is given here by rankings `r i : Fin n → ℕ`
(`j` comes before `k` in `αᵢ` iff `r i j < r i k`), injective on `[n] \ {i}`. Felsner's condition:
for all `i < j < k` the pairs `(i,j)`, `(i,k)`, `(j,k)` are inversions in `α_k`, `α_j`, `α_i`
respectively, or all three are non-inversions (`IsLocalFamily`).

Main result, `isLocalFamily_iff` (Felsner Thm 6.17): a family is the family of local sequences of a
simple allowable sequence (equivalently, of a simple marked arrangement) iff it satisfies the
triple condition. The proof goes through the triangle-sign function `σ(a,b,c) = +` iff `a`
crosses `c` before `b` does, which is shown to be monotone on 4-sets (`isSig_sigL`), and then uses
`exists_allowable`. This is the book's triangle-sign function `f` up to complementing all signs:
the book numbers the lines from the bottom (line 1 is the lowest wire on the left), here line `0`
is the top one. Thm 6.17 is invariant under complementing all signs.
-/

open Finset

namespace Translate.Allowable

open Pca.Great.Sig Pca.FlipGraph.PL.FK

variable {n : ℕ}

/-- Felsner's condition (Thm 6.17) on a family of rankings `r i` of `[n] \ {i}`. -/
structure IsLocalFamily (r : Fin n → Fin n → ℕ) : Prop where
  inj : ∀ i j k, j ≠ i → k ≠ i → j ≠ k → r i j ≠ r i k
  triple : ∀ i j k, i < j → j < k →
    (r k j < r k i ↔ r j k < r j i) ∧ (r j k < r j i ↔ r i k < r i j)

/-- The local sequences of the allowable word `w` are given by the rankings `r`. -/
def LocalSeqs (n : ℕ) (w : List ℕ) (r : Fin n → Fin n → ℕ) : Prop :=
  ∀ i j k : Fin n, j ≠ i → k ≠ i → (tw n w i j < tw n w i k ↔ r i j < r i k)

/-- The move times themselves form a family of local sequences (necessity in Thm 6.17). -/
theorem isLocalFamily_tw {w : List ℕ} (hw : IsAllowable n w) : IsLocalFamily (tw n w) := by
  have ht := isTiming_tw hw
  refine ⟨fun i j k hj hk hjk h => ?_, fun i j k hij hjk => ?_⟩
  · rcases ht.inj _ _ _ _ hj.symm hk.symm h with ⟨-, h⟩ | ⟨h, -⟩
    · exact hjk h
    · exact hk h.symm
  · have m := ht.mono i j k hij hjk
    unfold Mono3 at m
    rw [ht.symm k j, ht.symm k i, ht.symm j i]
    rcases m with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> constructor <;> intro <;> omega

/-- The triangle-sign function of a family of local sequences: `σ(a,b,c) = +` iff `a` comes
before `b` in `α_c`. This is the complement of Felsner's `f` (Section 6.5: `f(i,j,k) = +` iff
`(i,j)` is an inversion of `α_k`), because the book numbers the lines from the bottom and here
line `0` is on top; see `sigW`. -/
noncomputable def sigL (r : Fin n → Fin n → ℕ) : Finset (Fin n) → Bool := fun S => by
  classical
  exact decide (∃ a b c : Fin n, a < b ∧ b < c ∧ S = {a, b, c} ∧ r c a < r c b)

section Family

variable {r : Fin n → Fin n → ℕ}

lemma sigL_triple {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    sigL r {a, b, c} = decide (r c a < r c b) := by
  unfold sigL
  rw [decide_eq_decide]
  constructor
  · rintro ⟨a', b', c', h1, h2, hS, h⟩
    obtain ⟨rfl, rfl, rfl⟩ := triple_eq hab hbc h1 h2 hS
    exact h
  · exact fun h => ⟨a, b, c, hab, hbc, rfl, h⟩

/-- The sign of a triple, read off in each of the three local sequences. -/
lemma read3 (hr : IsLocalFamily r) {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    (sigL r {a, b, c} = true ∧ r c a < r c b ∧ r b a < r b c ∧ r a b < r a c) ∨
      (sigL r {a, b, c} = false ∧ r c b < r c a ∧ r b c < r b a ∧ r a c < r a b) := by
  have hac := hab.trans hbc
  have t := hr.triple a b c hab hbc
  have i1 := hr.inj c a b hac.ne hbc.ne hab.ne
  have i2 := hr.inj b a c hab.ne hbc.ne' hac.ne
  have i3 := hr.inj a b c hab.ne' hac.ne' hbc.ne
  rw [sigL_triple hab hbc]
  by_cases h : r c a < r c b
  · left
    refine ⟨by simpa using h, h, ?_, ?_⟩
    · have : ¬ r b c < r b a := fun h' => by have := t.1.2 h'; omega
      omega
    · have : ¬ r a c < r a b := fun h' => by have := t.1.2 (t.2.2 h'); omega
      omega
  · right
    have h' : r c b < r c a := by omega
    exact ⟨by simpa using h, h', t.1.1 h', t.2.1 (t.1.1 h')⟩

/-- The triangle-sign function of a family with Felsner's condition is a 3-signotope. -/
theorem isSig_sigL (hr : IsLocalFamily r) : IsSig (sigL r) := by
  intro x₁ x₂ x₃ x₄ h12 h23 h34
  rcases read3 hr h23 h34 with ⟨e1, a1, a2, a3⟩ | ⟨e1, a1, a2, a3⟩ <;>
  rcases read3 hr (h12.trans h23) h34 with ⟨e2, b1, b2, b3⟩ | ⟨e2, b1, b2, b3⟩ <;>
  rcases read3 hr h12 (h23.trans h34) with ⟨e3, c1, c2, c3⟩ | ⟨e3, c1, c2, c3⟩ <;>
  rcases read3 hr h12 h23 with ⟨e4, d1, d2, d3⟩ | ⟨e4, d1, d2, d3⟩ <;>
  simp only [e1, e2, e3, e4] <;> first | decide | omega

/-- For a word with the triangle-sign function `sigL r`, the six local orders of a triple agree
with `r`. -/
lemma local_sorted (hr : IsLocalFamily r) {w : List ℕ} (hw : IsAllowable n w)
    (hs : ∀ a b c : Fin n, a < b → b < c → sigW n w {a, b, c} = sigL r {a, b, c})
    {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    (tw n w a b < tw n w a c ↔ r a b < r a c) ∧ (tw n w a c < tw n w a b ↔ r a c < r a b) ∧
    (tw n w b a < tw n w b c ↔ r b a < r b c) ∧ (tw n w b c < tw n w b a ↔ r b c < r b a) ∧
    (tw n w c a < tw n w c b ↔ r c a < r c b) ∧ (tw n w c b < tw n w c a ↔ r c b < r c a) := by
  have ht := isTiming_tw hw
  have m := ht.mono a b c hab hbc
  have e := hs a b c hab hbc
  rw [sigW_triple hab hbc] at e
  unfold Mono3 at m
  rw [tw_comm b a, tw_comm c a, tw_comm c b]
  rcases read3 hr hab hbc with ⟨e1, a1, a2, a3⟩ | ⟨e1, a1, a2, a3⟩ <;> rw [e1] at e <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at e <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intro <;> omega

/-- Sufficiency in Thm 6.17: a family with Felsner's condition is the family of local sequences
of a simple allowable sequence. -/
theorem exists_localSeqs (hr : IsLocalFamily r) : ∃ w, IsAllowable n w ∧ LocalSeqs n w r := by
  obtain ⟨w, hw, hs⟩ := exists_allowable (isSig_sigL hr)
  refine ⟨w, hw, fun i j k hj hk => ?_⟩
  rcases eq_or_ne j k with rfl | hjk
  · simp
  have L := fun {a b c : Fin n} (hab : a < b) (hbc : b < c) => local_sorted hr hw hs hab hbc
  rcases lt_or_gt_of_ne hj.symm with h1 | h1 <;> rcases lt_or_gt_of_ne hk.symm with h2 | h2 <;>
    rcases lt_or_gt_of_ne hjk with h3 | h3
  · exact (L h1 h3).1
  · exact (L h2 h3).2.1
  · exact absurd (h1.trans h3) (lt_asymm h2)
  · exact (L h2 h1).2.2.2.1
  · exact (L h1 h2).2.2.1
  · exact absurd (h3.trans h1) (lt_asymm h2)
  · exact (L h3 h2).2.2.2.2.1
  · exact (L h3 h1).2.2.2.2.2

end Family

/-- **Felsner Thm 6.17** (Streinu; Felsner–Weil Thm 8): a family of rankings `r i` of
`[n] \ {i}` is the family of local sequences of a simple allowable sequence (a simple marked
arrangement) iff for all `i < j < k` the pairs `(i,j)`, `(i,k)`, `(j,k)` are inversions in `α_k`,
`α_j`, `α_i`, or all three are non-inversions. -/
theorem isLocalFamily_iff {r : Fin n → Fin n → ℕ} :
    IsLocalFamily r ↔ ∃ w, IsAllowable n w ∧ LocalSeqs n w r := by
  refine ⟨exists_localSeqs, ?_⟩
  rintro ⟨w, hw, hl⟩
  have ht := isLocalFamily_tw hw
  refine ⟨fun i j k hj hk hjk h => ?_, fun i j k hij hjk => ?_⟩
  · have := ht.inj i j k hj hk hjk
    rcases Nat.lt_or_gt_of_ne this with h' | h'
    · have := (hl i j k hj hk).1 h'; omega
    · have := (hl i k j hk hj).1 h'; omega
  · have hik := hij.trans hjk
    rw [← hl k j i hjk.ne hik.ne, ← hl j k i hjk.ne' hij.ne, ← hl i k j hik.ne' hij.ne']
    exact ht.triple i j k hij hjk

end Translate.Allowable
