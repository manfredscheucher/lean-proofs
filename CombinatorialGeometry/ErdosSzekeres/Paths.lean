/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Fin.Basic

/-!
# Monotone paths in 2-coloured ordered complete graphs (Erdős–Szekeres for sequences)

Sources: P. Erdős, G. Szekeres, *A combinatorial problem in geometry*, Compositio Math. 2 (1935);
J. Fox, J. Pach, B. Sudakov, A. Suk, *Erdős–Szekeres-type theorems for monotone paths and convex
bodies*, Proc. London Math. Soc. (2012), https://arxiv.org/abs/1105.2097 (FPSS), equation (1).

The edges `{i < j}` of the complete graph on a linearly ordered set are coloured with two colours
(`c : α → α → Bool`, only the values `c i j` with `i < j` matter). A **monotone path** of colour
`b` is an increasing list `x₁ < x₂ < … < x_m` with `c xᵢ xᵢ₊₁ = b` for all consecutive pairs
(`IsEdgePath`).

* `edgePath`: if `r * s < N`, every 2-colouring of the edges of the ordered complete graph on
  `Fin N` has a monotone path of colour `true` with `r + 1` vertices or of colour `false` with
  `s + 1` vertices (the 2-colour case of FPSS (1), asymmetric form; proof: label every vertex by the numbers of vertices
  of the longest paths of both colours ending there, as in Erdős–Szekeres).
* `edgePath_tight`: the bound is tight, a colouring of `r * s` vertices without such paths.
* `erdosSzekeres_seq`: Erdős–Szekeres for sequences, the special case `c i j = (f i < f j)`: a
  sequence of more than `r * s` distinct values has an increasing subsequence of length `r + 1` or
  a decreasing one of length `s + 1` (as `Theorems100.erdos_szekeres` in Mathlib's Archive).
-/

namespace ErdosSzekeres

open Finset

variable {α : Type*}

/-- A list along which `g` strictly increases and stays below `m` has at most `m` entries. -/
lemma length_le_of_isChain {g : α → ℕ} {m : ℕ} {l : List α}
    (h : l.IsChain (fun x y => g x < g y)) (hb : ∀ x ∈ l, g x < m) : l.length ≤ m := by
  have hc : (l.map g).IsChain (· < ·) := List.isChain_map_of_isChain g (fun _ _ h => h) h
  have hn : (l.map g).Nodup := (List.isChain_iff_pairwise.1 hc).imp (fun h => ne_of_lt h)
  have hs : l.map g ⊆ List.range m := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact List.mem_range.2 (hb x hx)
  simpa using (hn.subperm hs).length_le

/-- An increasing list in `Fin N` has at most `N` entries. -/
lemma length_le_of_isChain_lt {N : ℕ} {R : Fin N → Fin N → Prop} {l : List (Fin N)}
    (hR : ∀ x y, R x y → x < y) (h : l.IsChain R) : l.length ≤ N :=
  length_le_of_isChain (g := Fin.val) (h.imp (fun x y hxy => hR x y hxy)) (fun x _ => x.isLt)

/-- `l` is a **monotone path of colour `b`** in the edge colouring `c`: increasing, and every pair
of consecutive entries has colour `b`. -/
def IsEdgePath [LT α] (c : α → α → Bool) (b : Bool) (l : List α) : Prop :=
  l.IsChain (fun x y => x < y ∧ c x y = b)

section Fin

variable {N : ℕ} (c : Fin N → Fin N → Bool) (b : Bool)

open Classical in
/-- The largest `k ≤ N` such that a monotone path of colour `b` with `k + 1` vertices ends in `i`. -/
noncomputable def longest (i : Fin N) : ℕ :=
  Nat.findGreatest (fun k => ∃ l, IsEdgePath c b (l ++ [i]) ∧ l.length = k) N

lemma longest_spec (i : Fin N) :
    ∃ l, IsEdgePath c b (l ++ [i]) ∧ l.length = longest c b i := by
  classical
  exact Nat.findGreatest_spec (P := fun k => ∃ l, IsEdgePath c b (l ++ [i]) ∧ l.length = k)
    (Nat.zero_le N) ⟨[], List.isChain_singleton i, rfl⟩

lemma longest_lt {i j : Fin N} (hij : i < j) (hc : c i j = b) : longest c b i < longest c b j := by
  classical
  obtain ⟨l, hl, hlen⟩ := longest_spec c b i
  have hp : IsEdgePath c b ((l ++ [i]) ++ [j]) :=
    hl.append (List.isChain_singleton j) (by simp [hij, hc])
  have hN := length_le_of_isChain_lt (fun _ _ h => h.1) hp
  simp only [List.length_append, List.length_singleton] at hN
  have : l.length + 1 ≤ longest c b j :=
    Nat.le_findGreatest (P := fun k => ∃ l, IsEdgePath c b (l ++ [j]) ∧ l.length = k)
      (m := l.length + 1) (by omega) ⟨l ++ [i], hp, by simp⟩
  omega

/-- A monotone path with at least `m` vertices ending in `i` gives one with exactly `m` vertices. -/
lemma exists_path_of_le {i : Fin N} {m : ℕ} (hm : m ≤ longest c b i + 1) :
    ∃ l, IsEdgePath c b l ∧ l.length = m := by
  obtain ⟨l, hl, hlen⟩ := longest_spec c b i
  refine ⟨(l ++ [i]).drop (l.length + 1 - m), hl.drop _, ?_⟩
  simp only [List.length_drop, List.length_append, List.length_singleton]
  omega

/-- **FPSS (1)** (Erdős–Szekeres, asymmetric form): every 2-colouring of the edges of the ordered
complete graph on more than `r * s` vertices has a monotone path of colour `true` with `r + 1`
vertices or a monotone path of colour `false` with `s + 1` vertices. -/
theorem edgePath {r s : ℕ} (hN : r * s < N) :
    (∃ l, IsEdgePath c true l ∧ l.length = r + 1) ∨
      (∃ l, IsEdgePath c false l ∧ l.length = s + 1) := by
  by_contra hno
  simp only [not_or, not_exists, not_and] at hno
  have hr : ∀ i, longest c true i < r := fun i => by
    by_contra h
    obtain ⟨l, hl, hlen⟩ := exists_path_of_le c true (i := i) (m := r + 1) (by omega)
    exact hno.1 l hl hlen
  have hs : ∀ i, longest c false i < s := fun i => by
    by_contra h
    obtain ⟨l, hl, hlen⟩ := exists_path_of_le c false (i := i) (m := s + 1) (by omega)
    exact hno.2 l hl hlen
  have hinj : Set.InjOn (fun i => (longest c true i, longest c false i))
      (univ : Finset (Fin N)) := by
    intro i _ j _ hij
    simp only [Prod.mk.injEq] at hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · cases hc : c i j
      · exact absurd hij.2 (longest_lt c false h hc).ne
      · exact absurd hij.1 (longest_lt c true h hc).ne
    · cases hc : c j i
      · exact absurd hij.2.symm (longest_lt c false h hc).ne
      · exact absurd hij.1.symm (longest_lt c true h hc).ne
  have := card_le_card_of_injOn (t := range r ×ˢ range s) _
    (fun i _ => by simp [hr i, hs i]) hinj
  rw [card_univ, Fintype.card_fin, card_product, card_range, card_range] at this
  omega

/-- The bound of `edgePath` is tight: a colouring of the ordered complete graph on `r * s`
vertices (vertex `i` in block `i / s` at position `i % s`; an edge is coloured `true` iff its
position does not increase) without a monotone path of colour `true` with `r + 1` vertices or of
colour `false` with `s + 1` vertices. -/
theorem edgePath_tight (r s : ℕ) :
    ∃ c : Fin (r * s) → Fin (r * s) → Bool,
      (∀ l, IsEdgePath c true l → l.length ≤ r) ∧ (∀ l, IsEdgePath c false l → l.length ≤ s) := by
  have hs : ∀ x : Fin (r * s), 0 < s := fun x =>
    Nat.pos_of_ne_zero (by rintro rfl; exact absurd x.isLt (by simp))
  refine ⟨fun i j => decide (j.val % s ≤ i.val % s), fun l hl => ?_, fun l hl => ?_⟩
  · refine length_le_of_isChain (g := fun x : Fin (r * s) => x.val / s)
      (hl.imp fun x y h => ?_) (fun x _ => ?_)
    · obtain ⟨hxy, hc⟩ := h
      have hc' : y.val % s ≤ x.val % s := by simpa using hc
      have hxy' : x.val < y.val := hxy
      have h1 := Nat.div_add_mod x.val s
      have h2 := Nat.div_add_mod y.val s
      show x.val / s < y.val / s
      by_contra hle
      have h3 : s * (y.val / s) ≤ s * (x.val / s) := Nat.mul_le_mul_left s (by omega)
      omega
    · exact Nat.div_lt_of_lt_mul (by have := x.isLt; have := Nat.mul_comm r s; omega)
  · refine length_le_of_isChain (g := fun x : Fin (r * s) => x.val % s)
      (hl.imp fun x y h => ?_) (fun x _ => Nat.mod_lt _ (hs x))
    have hc' : ¬ y.val % s ≤ x.val % s := by simpa using h.2
    show x.val % s < y.val % s
    omega

end Fin

/-- **Erdős–Szekeres for sequences**: a sequence of more than `r * s` distinct values has an
increasing subsequence of length `r + 1` or a decreasing subsequence of length `s + 1`. -/
theorem erdosSzekeres_seq {β : Type*} [LinearOrder β] {N r s : ℕ} (f : Fin N → β)
    (hf : Function.Injective f) (hN : r * s < N) :
    (∃ l : List (Fin N), l.length = r + 1 ∧ l.IsChain (fun x y => x < y ∧ f x < f y)) ∨
      (∃ l : List (Fin N), l.length = s + 1 ∧ l.IsChain (fun x y => x < y ∧ f y < f x)) := by
  rcases edgePath (fun i j => decide (f i < f j)) hN with ⟨l, hl, hlen⟩ | ⟨l, hl, hlen⟩
  · exact Or.inl ⟨l, hlen, hl.imp fun x y ⟨h, hc⟩ => ⟨h, by simpa using hc⟩⟩
  · refine Or.inr ⟨l, hlen, hl.imp fun x y ⟨h, hc⟩ => ⟨h, ?_⟩⟩
    simp only [decide_eq_false_iff_not, not_lt] at hc
    exact lt_of_le_of_ne hc (fun e => h.ne (hf e).symm)

end ErdosSzekeres
