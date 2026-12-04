/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.Data.List.Chain
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic

/-!
# The cup–cap theorem for 2-coloured triples

Sources: P. Erdős, G. Szekeres, *A combinatorial problem in geometry*, Compositio Math. 2 (1935)
(the cup–cap argument); J. Fox, J. Pach, B. Sudakov, A. Suk, *Erdős–Szekeres-type theorems for
monotone paths and convex bodies*, Proc. London Math. Soc. (2012),
https://arxiv.org/abs/1105.2097 (FPSS), Theorem 1.1.

The triples `{x < y < z}` of a linearly ordered set are coloured with two colours
(`c : α → α → α → Bool`; only the values on increasing triples matter). A **monotone path** of
colour `b` (FPSS: monotone tight path) is an increasing list `x₁ < … < x_m` with
`c xᵢ xᵢ₊₁ xᵢ₊₂ = b` for all consecutive triples (`IsMonoPath`). For the orientations of a point
set sorted by `x`-coordinate (colour `true` = positively oriented) the monotone paths of colour
`true` are the **cups** and those of colour `false` the **caps**; for a 3-signotope `σ` take
`c x y z = σ {x, y, z}`. No axiom on `c` is needed.

* `cupCap`: if `C(k + l, k) < |S|`, then `S` contains a monotone path of colour `true` with `k + 2`
  elements or one of colour `false` with `l + 2` elements, i.e. with `C(k+l-4, k-2) + 1` elements
  there is a `k`-cup or an `l`-cap (ES 1935; FPSS Theorem 1.1 for `k = l`). Proof as in ES: the
  right endpoints `A` of the `(k+1)`-cups; outside `A` there is no `(k+1)`-cup, inside `A` an
  `l`-cap starting at the end of a `(k+1)`-cup extends one of the two.
* `IsMonoPath.all_triples`: if `c` satisfies the rule `abc, bcd ⇒ abd, acd` (which holds for
  signotopes and for point sets sorted by `x`), every triple of a monotone path has colour `b`.

Tightness (a point set with `C(k+l, k)` points and no such cup or cap) is in `Points.lean`.
-/

namespace ErdosSzekeres

open Finset

variable {α : Type*}

/-- `p` is a **monotone path of colour `b`**: increasing, and every three consecutive entries have
colour `b`. -/
def IsMonoPath [LT α] (c : α → α → α → Bool) (b : Bool) (p : List α) : Prop :=
  p.IsChain (· < ·) ∧ ∀ i (h : i + 2 < p.length), c p[i] p[i + 1] p[i + 2] = b

variable [LinearOrder α] {c : α → α → α → Bool} {b : Bool}

lemma isMonoPath_pair {x y : α} (h : x < y) : IsMonoPath c b [x, y] :=
  ⟨List.isChain_pair.2 h, fun i hi => by simp at hi; omega⟩

lemma IsMonoPath.cons {u v w : α} {q : List α} (h : IsMonoPath c b (v :: w :: q)) (huv : u < v)
    (hc : c u v w = b) : IsMonoPath c b (u :: v :: w :: q) := by
  refine ⟨List.IsChain.cons_cons huv h.1, fun i hi => ?_⟩
  cases i with
  | zero => simpa using hc
  | succ i =>
    have := h.2 i (by simp at hi ⊢; omega)
    simpa using this

lemma IsMonoPath.snoc {l : List α} {u v w : α} (h : IsMonoPath c b (l ++ [u, v])) (hvw : v < w)
    (hc : c u v w = b) : IsMonoPath c b (l ++ [u, v, w]) := by
  have e : l ++ [u, v, w] = (l ++ [u, v]) ++ [w] := by simp
  refine ⟨?_, fun i hi => ?_⟩
  · rw [e]
    exact h.1.append (List.isChain_singleton w) (by simp [hvw])
  · simp only [List.length_append, List.length_cons, List.length_nil] at hi
    by_cases hlt : i + 2 < l.length + 2
    · have := h.2 i (by simp; omega)
      have h0 : i < (l ++ [u, v]).length := by simp; omega
      have h1 : i + 1 < (l ++ [u, v]).length := by simp; omega
      have h2 : i + 2 < (l ++ [u, v]).length := by simp; omega
      simp only [e]
      rw [List.getElem_append_left h0, List.getElem_append_left h1, List.getElem_append_left h2]
      exact this
    · obtain rfl : i = l.length := by omega
      simpa using hc

/-- An increasing list is pairwise increasing. -/
lemma getElem_lt_of_isChain {p : List α} (h : p.IsChain (· < ·)) {i j : ℕ} (hij : i < j)
    (hj : j < p.length) : p[i] < p[j] :=
  List.pairwise_iff_getElem.1 (List.isChain_iff_pairwise.1 h) i j (by omega) hj hij

/-- If the colouring satisfies `abc, bcd ⇒ abd, acd` (colour `b`), all triples of a monotone path
of colour `b` have colour `b`. -/
theorem IsMonoPath.all_triples {p : List α} (h : IsMonoPath c b p)
    (hR : ∀ x y z w : α, x < y → y < z → z < w → c x y z = b → c y z w = b →
      c x y w = b ∧ c x z w = b) :
    ∀ i j k (hij : i < j) (hjk : j < k) (hk : k < p.length), c p[i] p[j] p[k] = b := by
  have hs := fun i j (hij : i < j) (hj : j < p.length) => getElem_lt_of_isChain h.1 hij hj
  -- consecutive last two entries
  have hQ : ∀ j i (hij : i < j) (hj : j + 1 < p.length), c p[i] p[j] p[j + 1] = b := by
    intro j
    induction j with
    | zero => intro i hij; omega
    | succ j ih =>
      intro i hij hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
      · have h1 := ih i hij (by omega)
        have h2 := h.2 j (by omega)
        exact (hR _ _ _ _ (hs i j hij (by omega)) (hs j (j + 1) (by omega) (by omega))
          (hs (j + 1) (j + 2) (by omega) hj) h1 h2).2
      · exact h.2 i hj
  intro i j k
  induction k generalizing i j with
  | zero => intro hij hjk; omega
  | succ k ih =>
    intro hij hjk hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hjk | rfl
    · have h1 := ih i j hij hjk (by omega)
      have h2 := hQ k j hjk hk
      exact (hR _ _ _ _ (hs i j hij (by omega)) (hs j k hjk (by omega))
        (hs k (k + 1) (by omega) hk) h1 h2).1
    · exact hQ j i hij hk

/-- Two elements of a set with more than one element, as a monotone path of any colour. -/
lemma exists_pair {S : Finset α} (hS : 1 < S.card) (b : Bool) :
    ∃ p, IsMonoPath c b p ∧ p.length = 2 ∧ ∀ x ∈ p, x ∈ S := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hS
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨[x, y], isMonoPath_pair h, rfl, by simp [hx, hy]⟩
  · exact ⟨[y, x], isMonoPath_pair h, rfl, by simp [hx, hy]⟩

/-- **Cup–cap theorem** (Erdős–Szekeres 1935, FPSS Theorem 1.1): for every 2-colouring of the
triples, every set of more than `C(k + l, k)` elements contains a monotone path of colour `true`
with `k + 2` elements or a monotone path of colour `false` with `l + 2` elements. -/
theorem cupCap (c : α → α → α → Bool) :
    ∀ (k l : ℕ) (S : Finset α), (k + l).choose k < S.card →
      (∃ p, IsMonoPath c true p ∧ p.length = k + 2 ∧ ∀ x ∈ p, x ∈ S) ∨
        (∃ p, IsMonoPath c false p ∧ p.length = l + 2 ∧ ∀ x ∈ p, x ∈ S) := by
  classical
  intro k
  induction k with
  | zero => intro l S hS; exact Or.inl (exists_pair (by simpa using hS) true)
  | succ k ihk =>
    intro l
    induction l with
    | zero => intro S hS; exact Or.inr (exists_pair (by simpa using hS) false)
    | succ l ihl =>
      intro S hS
      have hch : (k + 1 + (l + 1)).choose (k + 1) =
          (k + (l + 1)).choose k + (k + 1 + l).choose (k + 1) := by
        rw [show k + 1 + (l + 1) = (k + l + 1) + 1 by omega, Nat.choose_succ_succ,
          show k + (l + 1) = k + l + 1 by omega, show k + 1 + l = k + l + 1 by omega]
      -- `A`: right endpoints of monotone paths of colour `true` with `k + 2` elements
      set A := S.filter (fun v => ∃ p, IsMonoPath c true (p ++ [v]) ∧ p.length = k + 1 ∧
        ∀ x ∈ p, x ∈ S) with hA
      set B := S.filter (fun v => ¬ ∃ p, IsMonoPath c true (p ++ [v]) ∧ p.length = k + 1 ∧
        ∀ x ∈ p, x ∈ S) with hB
      have hAB : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
      by_cases hBc : (k + (l + 1)).choose k < B.card
      · rcases ihk (l + 1) B hBc with ⟨p, hp, hlen, hpB⟩ | ⟨q, hq, hlen, hqB⟩
        · exfalso
          rcases List.eq_nil_or_concat p with rfl | ⟨p', v, rfl⟩
          · simp at hlen
          · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hlen
            have hv := (Finset.mem_filter.1 (hpB v (by simp))).2
            exact hv ⟨p', by simpa using hp, by omega, fun x hx =>
              (Finset.mem_filter.1 (hpB x (by simp [hx]))).1⟩
        · exact Or.inr ⟨q, hq, hlen, fun x hx => (Finset.mem_filter.1 (hqB x hx)).1⟩
      · have hAc : (k + 1 + l).choose (k + 1) < A.card := by omega
        rcases ihl A hAc with ⟨p, hp, hlen, hpA⟩ | ⟨q, hq, hlen, hqA⟩
        · exact Or.inl ⟨p, hp, hlen, fun x hx => (Finset.mem_filter.1 (hpA x hx)).1⟩
        · obtain ⟨v, w, q', rfl⟩ : ∃ v w q', q = v :: w :: q' := by
            match q, hlen with
            | v :: w :: q', _ => exact ⟨v, w, q', rfl⟩
          obtain ⟨hvS, p'', hp'', hlen'', hp''S⟩ := Finset.mem_filter.1 (hqA v (by simp))
          rcases List.eq_nil_or_concat p'' with rfl | ⟨p', u, rfl⟩
          · simp at hlen''
          simp only [List.concat_eq_append, List.length_append, List.length_singleton]
            at hlen''
          have hp2 : IsMonoPath c true (p' ++ [u, v]) := by simpa using hp''
          have hvw : v < w := (List.isChain_cons_cons.1 hq.1).1
          have huv : u < v := List.isChain_pair.1 (hp2.1.right_of_append)
          have hwS : w ∈ S := (Finset.mem_filter.1 (hqA w (by simp))).1
          have huS : u ∈ S := hp''S u (by simp)
          cases hc : c u v w
          · refine Or.inr ⟨u :: v :: w :: q', hq.cons huv hc, by simp at hlen ⊢; omega, ?_⟩
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact huS
            · exact (Finset.mem_filter.1 (hqA x (by simpa using hx))).1
          · refine Or.inl ⟨p' ++ [u, v, w], hp2.snoc hvw hc, by simp; omega, ?_⟩
            intro x hx
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with hx | rfl | rfl | rfl
            · exact hp''S x (by simp [hx])
            · exact huS
            · exact hvS
            · exact hwS

/-- The cup–cap theorem on `Fin N` in the classical form: for `k, l ≥ 2`, every 2-colouring of the
triples of a set of more than `C(k + l - 4, k - 2)` elements has a monotone path of colour `true`
with `k` elements or one of colour `false` with `l` elements. -/
theorem cupCap_fin {N k l : ℕ} (c : Fin N → Fin N → Fin N → Bool) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hN : (k + l - 4).choose (k - 2) < N) :
    (∃ p, IsMonoPath c true p ∧ p.length = k) ∨ (∃ p, IsMonoPath c false p ∧ p.length = l) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rcases cupCap c k l Finset.univ (by simpa [show k + 2 + (l + 2) - 4 = k + l by omega] using hN)
    with ⟨p, hp, hlen, _⟩ | ⟨p, hp, hlen, _⟩
  · exact Or.inl ⟨p, hp, hlen⟩
  · exact Or.inr ⟨p, hp, hlen⟩

end ErdosSzekeres
