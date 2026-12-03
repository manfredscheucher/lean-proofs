/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# Charging the bounded edges (Felsner–Kriegel, Lemma 5)

S. Felsner, K. Kriegel, *Triangles in Euclidean arrangements*, Discrete Comput. Geom. 22 (1999),
429–438, Proposition 2.1 and Lemma 5: every bounded edge `e` of a simple Euclidean arrangement has
exactly one `⊕` side, the side of the finite triangle spanned by the line of `e` and the two lines
crossing it at the ends of `e`.

In a timing (`Pca/FlipGraph/PL/FK/Time.lean`) a bounded edge of the line `x` is a pair of
consecutive crossings `y, z` of `x` (`Cons t x y z`). Its `⊕` label is charged to one of its two
ends, decided by the index order of `x, y, z` only (this is where the face on the `⊕` side has its
leftmost resp. rightmost vertex, see `Pca/FlipGraph/PL/FK/Face.lean`): to the crossing `xy` if
`tn t x y = 1`, to `xz` if `tp t x z = 1`, and exactly one of the two holds. Summing over all lines
(`sum_charge`): the charges of all crossings add up to `n (n - 2)`, the number of bounded edges.

* `SuccIn s k y z`: `z` directly follows `y` in `s` for the key `k`; `card_le_sum_succ`,
  `sum_le_succ`: sums over consecutive pairs (by induction on the maximum).
* `sum_pairs`: a sum over ordered pairs of distinct lines as a sum over crossings `a < b`.
-/
import Pca.FlipGraph.PL.FK.Time
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators

open Finset Function

namespace Pca.FlipGraph.PL.FK

/-! ## Consecutive elements -/

section Succ

variable {α : Type*} [DecidableEq α]

/-- `z` directly follows `y` in `s` for the key `k`. -/
def SuccIn (s : Finset α) (k : α → ℕ) (y z : α) : Prop :=
  y ∈ s ∧ z ∈ s ∧ k y < k z ∧ ∀ w ∈ s, ¬ (k y < k w ∧ k w < k z)

variable {k : α → ℕ}

lemma succIn_insert {s : Finset α} {a : α} (ha : ∀ x ∈ s, k x < k a) {y z : α}
    (h : SuccIn s k y z) : SuccIn (insert a s) k y z := by
  obtain ⟨hy, hz, hyz, hw⟩ := h
  refine ⟨mem_insert_of_mem hy, mem_insert_of_mem hz, hyz, fun w hw' => ?_⟩
  rcases mem_insert.1 hw' with rfl | hw'
  · have := ha z hz; omega
  · exact hw w hw'

lemma succIn_max {s : Finset α} {a m : α} (ha : ∀ x ∈ s, k x < k a) (hm : m ∈ s)
    (hmax : ∀ x ∈ s, k x ≤ k m) : SuccIn (insert a s) k m a := by
  refine ⟨mem_insert_of_mem hm, mem_insert_self a s, ha m hm, fun w hw' => ?_⟩
  rcases mem_insert.1 hw' with rfl | hw'
  · omega
  · have := hmax w hw'; omega

lemma key_lt_of_insert {s : Finset α} {a : α} (has : a ∉ s) (hle : ∀ x ∈ s, k x ≤ k a)
    (hk : Set.InjOn k (↑(insert a s) : Set α)) : ∀ x ∈ s, k x < k a := by
  intro x hx
  rcases (hle x hx).lt_or_eq with h | h
  · exact h
  · exact absurd (hk (mem_coe.2 (mem_insert_of_mem hx)) (mem_coe.2 (mem_insert_self a s)) h ▸ hx) has

lemma card_le_sum_succ_aux (F G : α → ℕ) (s : Finset α) :
    Set.InjOn k s → (∀ y z, SuccIn s k y z → 1 ≤ F y + G z) →
      ∀ m ∈ s, (∀ x ∈ s, k x ≤ k m) → s.card + F m ≤ ∑ y ∈ s, (F y + G y) + 1 := by
  induction s using Finset.induction_on_max_value k with
  | empty => simp
  | insert a s has hle ih =>
    intro hk hF m hm hmax
    have hlt := key_lt_of_insert has hle hk
    have hma : m = a := by
      rcases mem_insert.1 hm with h | h
      · exact h
      · have := hlt m h; have := hmax a (mem_insert_self a s); omega
    subst hma
    rw [sum_insert has, card_insert_of_notMem has]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [card_empty, sum_empty]
      omega
    obtain ⟨m', hm', hmax'⟩ := s.exists_max_image k hne
    have h1 := ih (hk.mono (by simp)) (fun y z h => hF y z (succIn_insert hlt h)) m' hm' hmax'
    have h2 := hF m' m (succIn_max hlt hm' hmax')
    omega

/-- If every consecutive pair `y, z` has `F y + G z ≥ 1`, the sum of `F + G` is at least
`#s - 1`. -/
theorem card_le_sum_succ (F G : α → ℕ) {s : Finset α} (hk : Set.InjOn k s)
    (h : ∀ y z, SuccIn s k y z → 1 ≤ F y + G z) : s.card ≤ ∑ y ∈ s, (F y + G y) + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image k hne
  have := card_le_sum_succ_aux F G s hk h m hm hmax
  omega

lemma sum_le_succ_aux (F G h : α → ℕ) (s : Finset α) :
    Set.InjOn k s → (∀ y z, SuccIn s k y z → F y + G z ≤ 2 + h y) →
      ∀ m₀ ∈ s, (∀ x ∈ s, k m₀ ≤ k x) → ∀ m ∈ s, (∀ x ∈ s, k x ≤ k m) →
        ∑ y ∈ s, (F y + G y) + 2 + h m ≤ 2 * s.card + ∑ y ∈ s, h y + G m₀ + F m := by
  induction s using Finset.induction_on_max_value k with
  | empty => simp
  | insert a s has hle ih =>
    intro hk hF m₀ hm₀ hmin m hm hmax
    have hlt := key_lt_of_insert has hle hk
    have hma : m = a := by
      rcases mem_insert.1 hm with h | h
      · exact h
      · have := hlt m h; have := hmax a (mem_insert_self a s); omega
    subst hma
    rw [sum_insert has, sum_insert has, card_insert_of_notMem has]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · have : m₀ = m := by simpa using hm₀
      subst this
      simp
      omega
    have hm₀s : m₀ ∈ s := by
      rcases mem_insert.1 hm₀ with h | h
      · obtain ⟨x, hx⟩ := hne
        have := hmin x (mem_insert_of_mem hx); have := hlt x hx; subst h; omega
      · exact h
    obtain ⟨m', hm', hmax'⟩ := s.exists_max_image k hne
    have h1 := ih (hk.mono (by simp)) (fun y z h => hF y z (succIn_insert hlt h)) m₀ hm₀s
      (fun x hx => hmin x (mem_insert_of_mem hx)) m' hm' hmax'
    have h2 := hF m' m (succIn_max hlt hm' hmax')
    omega

/-- If every consecutive pair `y, z` has `F y + G z ≤ 2 + h y`, `G` vanishes at the first and
`F` at the last element, then the sum of `F + G` is at most `2 (#s - 1) + Σ h`. -/
theorem sum_le_succ (F G h : α → ℕ) {s : Finset α} (hne : s.Nonempty) (hk : Set.InjOn k s)
    (hF : ∀ y z, SuccIn s k y z → F y + G z ≤ 2 + h y)
    (hG0 : ∀ m₀ ∈ s, (∀ x ∈ s, k m₀ ≤ k x) → G m₀ = 0)
    (hF0 : ∀ m ∈ s, (∀ x ∈ s, k x ≤ k m) → F m = 0) :
    ∑ y ∈ s, (F y + G y) + 2 ≤ 2 * s.card + ∑ y ∈ s, h y := by
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image k hne
  obtain ⟨m₀, hm₀, hmin⟩ := s.exists_min_image k hne
  have := sum_le_succ_aux F G h s hk hF m₀ hm₀ hmin m hm hmax
  rw [hG0 m₀ hm₀ hmin, hF0 m hm hmax] at this
  omega

end Succ

/-! ## Charges along a line -/

variable {n : ℕ} {σ : Finset (Fin n) → Bool} {t : Fin n → Fin n → ℕ}

/-- `z` is the line crossed by `x` directly after `y`. -/
def Cons (t : Fin n → Fin n → ℕ) (x y z : Fin n) : Prop := SuccIn (univ.erase x) (t x) y z

lemma injOn_t (ht : IsTiming σ t) (x : Fin n) : Set.InjOn (t x) (univ.erase x : Finset (Fin n)) := by
  intro y hy z hz h
  simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
    true_and] at hy hz
  rcases ht.inj x y x z (Ne.symm hy) (Ne.symm hz) h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h.symm hz

lemma Cons.ne₁ {x y z : Fin n} (h : Cons t x y z) : y ≠ x := by
  have := h.1; simpa using this

lemma Cons.ne₂ {x y z : Fin n} (h : Cons t x y z) : z ≠ x := by
  have := h.2.1; simpa using this

lemma Cons.lt {x y z : Fin n} (h : Cons t x y z) : t x y < t x z := h.2.2.1

lemma Cons.gap {x y z : Fin n} (h : Cons t x y z) {w : Fin n} (hw : w ≠ x) :
    ¬ (t x y < t x w ∧ t x w < t x z) := h.2.2.2 w (by simpa using hw)

lemma Cons.unique₂ (ht : IsTiming σ t) {x y z z' : Fin n} (h : Cons t x y z) (h' : Cons t x y z') :
    z = z' := by
  have a := h.gap h'.ne₂
  have b := h'.gap h.ne₂
  have := h.lt
  have := h'.lt
  exact injOn_t ht x (by simpa using h.ne₂) (by simpa using h'.ne₂) (by omega)

lemma Cons.unique₁ (ht : IsTiming σ t) {x y y' z : Fin n} (h : Cons t x y z) (h' : Cons t x y' z) :
    y = y' := by
  have a := h.gap h'.ne₁
  have b := h'.gap h.ne₁
  have := h.lt
  have := h'.lt
  exact injOn_t ht x (by simpa using h.ne₁) (by simpa using h'.ne₁) (by omega)

/-- A later crossing on `x` gives a next one. -/
lemma exists_cons {x y w : Fin n} (hy : y ≠ x) (hw : w ≠ x) (hlt : t x y < t x w) :
    ∃ z, Cons t x y z ∧ t x z ≤ t x w := by
  have hne : (univ.filter (fun z => z ≠ x ∧ t x y < t x z)).Nonempty := ⟨w, by simp [hw, hlt]⟩
  obtain ⟨z, hz, hmin⟩ := exists_min_image _ (t x) hne
  simp only [mem_filter, mem_univ, true_and] at hz hmin
  refine ⟨z, ⟨by simpa using hy, by simpa using hz.1, hz.2, fun v hv => ?_⟩, hmin w ⟨hw, hlt⟩⟩
  rintro ⟨h1, h2⟩
  have := hmin v ⟨by simpa using hv, h1⟩
  omega

/-- An earlier crossing on `x` gives a previous one. -/
lemma exists_cons' {x z w : Fin n} (hz : z ≠ x) (hw : w ≠ x) (hlt : t x w < t x z) :
    ∃ y, Cons t x y z ∧ t x w ≤ t x y := by
  have hne : (univ.filter (fun y => y ≠ x ∧ t x y < t x z)).Nonempty := ⟨w, by simp [hw, hlt]⟩
  obtain ⟨y, hy, hmax⟩ := exists_max_image _ (t x) hne
  simp only [mem_filter, mem_univ, true_and] at hy hmax
  refine ⟨y, ⟨by simpa using hy.1, by simpa using hz, hy.2, fun v hv => ?_⟩, hmax w ⟨hw, hlt⟩⟩
  rintro ⟨h1, h2⟩
  have := hmax v ⟨by simpa using hv, h2⟩
  omega

open Classical in
/-- Charge of the edge after the crossing `xy` on `x`, at `xy`. -/
noncomputable def tn (t : Fin n → Fin n → ℕ) (x y : Fin n) : ℕ :=
  if ∃ z, Cons t x y z ∧ (if y < x then x < z ∨ z < y else z < x ∨ y < z) then 1 else 0

open Classical in
/-- Charge of the edge before the crossing `xy` on `x`, at `xy`. -/
noncomputable def tp (t : Fin n → Fin n → ℕ) (x y : Fin n) : ℕ :=
  if ∃ z, Cons t x z y ∧ (if x < y then y < z else z < y) then 1 else 0

/-- Each bounded edge `y, z` of `x` is charged to at least one of its ends. -/
lemma one_le_tn_add_tp {x y z : Fin n} (h : Cons t x y z) : 1 ≤ tn t x y + tp t x z := by
  have hyx := h.ne₁
  have hzx := h.ne₂
  have hyz : y ≠ z := by rintro rfl; exact absurd h.lt (lt_irrefl _)
  by_cases c : (if y < x then x < z ∨ z < y else z < x ∨ y < z)
  · have : tn t x y = 1 := if_pos ⟨z, h, c⟩
    omega
  · have c' : (if x < z then z < y else y < z) := by
      split_ifs at c ⊢ <;> simp only [Fin.lt_def, Fin.ext_iff, ne_eq] at * <;> omega
    have : tp t x z = 1 := if_pos ⟨y, h, c'⟩
    omega

/-- Along one line: `n - 2` bounded edges, each charged. -/
lemma line_charge (ht : IsTiming σ t) (x : Fin n) :
    n - 2 ≤ ∑ y ∈ univ.erase x, (tn t x y + tp t x y) := by
  have := card_le_sum_succ (tn t x) (tp t x) (injOn_t ht x) fun y z h => one_le_tn_add_tp h
  rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at this
  omega

/-! ## Sums over crossings -/

/-- The crossings: pairs `a < b`. -/
def prs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun p => p.1 < p.2)

/-- A sum over ordered pairs of distinct lines as a sum over crossings. -/
lemma sum_pairs (f : Fin n → Fin n → ℕ) :
    ∑ p ∈ prs n, (f p.1 p.2 + f p.2 p.1) = ∑ x, ∑ y ∈ univ.erase x, f x y := by
  have e1 : ∀ x, ∑ y ∈ univ.erase x, f x y =
      ∑ y, ((if x < y then f x y else 0) + (if y < x then f x y else 0)) := by
    intro x
    rw [← filter_ne' univ x, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h, h.ne', not_lt.2 h.le]
    · simp
    · simp [h, h.ne, not_lt.2 h.le]
  have e2 : ∀ a b : Fin n, (if a < b then f a b + f b a else 0) =
      (if a < b then f a b else 0) + (if a < b then f b a else 0) := by
    intro a b; split_ifs <;> simp
  rw [prs, sum_filter, Fintype.sum_prod_type]
  simp only [e1, e2, sum_add_distrib]
  congr 1
  exact sum_comm

/-- `2 · #crossings = n (n - 1)`. -/
lemma two_mul_card_prs : 2 * (prs n).card = n * (n - 1) := by
  have := sum_pairs (n := n) (fun _ _ => 1)
  simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    Nat.nsmul_eq_mul, mul_one] at this
  omega

/-- The charges of a crossing `a < b`: `cR` at its right side, `cL` at its left side. -/
noncomputable def cR (t : Fin n → Fin n → ℕ) (p : Fin n × Fin n) : ℕ := tn t p.2 p.1 + tn t p.1 p.2

/-- See `cR`. -/
noncomputable def cL (t : Fin n → Fin n → ℕ) (p : Fin n × Fin n) : ℕ := tp t p.1 p.2 + tp t p.2 p.1

/-- **FK Lemma 5, summed**: the charges add up to at least the number `n (n - 2)` of bounded
edges. -/
theorem sum_charge (ht : IsTiming σ t) : n * (n - 2) ≤ ∑ p ∈ prs n, (cR t p + cL t p) := by
  have e : ∀ p : Fin n × Fin n, cR t p + cL t p =
      (tn t p.1 p.2 + tp t p.1 p.2) + (tn t p.2 p.1 + tp t p.2 p.1) := by
    intro p; unfold cR cL; omega
  simp only [e]
  rw [sum_pairs (fun x y => tn t x y + tp t x y)]
  calc n * (n - 2) = ∑ _x : Fin n, (n - 2) := by simp
    _ ≤ _ := sum_le_sum fun x _ => line_charge ht x

end Pca.FlipGraph.PL.FK
