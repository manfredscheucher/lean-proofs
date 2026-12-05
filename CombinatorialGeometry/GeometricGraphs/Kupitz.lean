/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

/-!
# Convex geometric graphs without `k + 1` pairwise disjoint edges

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Theorem 1.9; Y. S. Kupitz, *Extremal problems in combinatorial geometry*, Aarhus
University Lecture Notes Series 53 (1979).

A convex geometric graph has its vertices in convex position, labeled `0, …, n-1` in cyclic
order, and straight edges. Two edges `ab` and `cd` (`a < b`, `c < d`) are disjoint segments iff
they share no endpoint and do not cross, i.e. iff the intervals `[a, b]` and `[c, d]` are disjoint
or strictly nested (`ChordDisj`). The geometry enters only through this standard combinatorial
description; points in the plane are not used.

* `card_edgeFinset_le`: **Felsner Thm 1.9, upper bound**: a convex geometric graph on `n` vertices
  without `k + 1` pairwise disjoint edges has at most `k n` edges (for every `n`). The `n` classes
  `a + b ≡ c (mod n)` consist of pairwise disjoint edges (`chordDisj_of_mod`).
* `card_edgeFinset_kupitzGraph`, `card_le_of_kupitzGraph`, `isGreatest_odd`: **Felsner Thm 1.9,
  lower bound for odd `n ≥ 2k + 1`**: the graph `G_k(n)` of the book (all chords whose two sides
  contain at least `⌊n/2⌋ - k` vertices each) has `k n` edges and no `k + 1` pairwise disjoint
  edges, so `kn` is the maximum.
* `two_mul_card_add_le`: pairwise disjoint chords whose sides all contain at least `s` vertices
  number at most `(n - 2s) / 2`. This replaces the book's argument with the outerplanar dual tree:
  the interior of a shortest chord contains no endpoint, and neither does the interior of a
  shortest chord disjoint from it or, if there is none, the outside of a longest chord.

For even `n` the book states without proof that `G_k(n)` also works when `k` is even, and that it
must be modified when `k` is odd (then it contains `k + 1` pairwise disjoint edges); neither is
formalized here, so for even `n` only the upper bound is proved.
-/

namespace GeometricGraphs

open Finset

/-- Two chords `e = (a, b)` and `f = (c, d)` (`a < b`, `c < d`) of a convex polygon with vertices
`0, …, n-1` in cyclic order are disjoint segments: the intervals `[a, b]` and `[c, d]` are
disjoint or strictly nested (no common endpoint and no crossing). -/
def ChordDisj (e f : ℕ × ℕ) : Prop :=
  e.2 < f.1 ∨ f.2 < e.1 ∨ (e.1 < f.1 ∧ f.2 < e.2) ∨ (f.1 < e.1 ∧ e.2 < f.2)

variable {n : ℕ}

/-- The edges of a graph on `Fin n`, as pairs `(a, b)` of natural numbers with `a < b`. -/
def edgePairs (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (ℕ × ℕ) :=
  ((univ : Finset (Fin n × Fin n)).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).image
    fun e => ((e.1 : ℕ), (e.2 : ℕ))

lemma mem_edgePairs {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {e : ℕ × ℕ} :
    e ∈ edgePairs G ↔ ∃ (ha : e.1 < n) (hb : e.2 < n), e.1 < e.2 ∧ G.Adj ⟨e.1, ha⟩ ⟨e.2, hb⟩ := by
  simp only [edgePairs, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, hG⟩, rfl⟩
    exact ⟨a.2, b.2, hab, hG⟩
  · rintro ⟨ha, hb, hab, hG⟩
    exact ⟨⟨e.1, ha⟩, ⟨e.2, hb⟩, ⟨hab, hG⟩, rfl⟩

/-- `edgePairs G` lists every edge once. -/
theorem card_edgePairs (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (edgePairs G).card = G.edgeFinset.card := by
  rw [edgePairs, card_image_of_injective _ (fun e f h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2))]
  refine card_bij (fun e _ => s(e.1, e.2)) (fun e he => ?_) (fun e he f hf h => ?_) ?_
  · simp only [mem_filter, mem_univ, true_and] at he
    exact SimpleGraph.mem_edgeFinset.2 he.2
  · simp only [mem_filter, mem_univ, true_and] at he hf
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ h2 ▸ he.1) (lt_asymm hf.1)
  · intro z hz
    induction z using Sym2.ind with
    | _ x y =>
      have hxy := SimpleGraph.mem_edgeFinset.1 hz
      rcases lt_trichotomy x y with h | rfl | h
      · exact ⟨(x, y), by simpa using ⟨h, hxy⟩, rfl⟩
      · exact absurd hxy (G.irrefl)
      · exact ⟨(y, x), by simpa using ⟨h, hxy.symm⟩, Sym2.eq_swap⟩

/-! ## Upper bound -/

lemma mod_cases {x y : ℕ} (hx : x < 2 * n) (hy : y < 2 * n) (h : x % n = y % n) :
    x = y ∨ x = y + n ∨ y = x + n := by
  have ex := Nat.mod_add_div x n
  have ey := Nat.mod_add_div y n
  have qx : x / n < 2 := Nat.div_lt_of_lt_mul (by omega)
  have qy : y / n < 2 := Nat.div_lt_of_lt_mul (by omega)
  interval_cases hqx : x / n <;> interval_cases hqy : y / n <;> omega

/-- Chords with the same sum of endpoints modulo `n` ("parallel" chords) are disjoint. -/
lemma chordDisj_of_mod {e f : ℕ × ℕ} (he : e.1 < e.2) (he' : e.2 < n) (hf : f.1 < f.2)
    (hf' : f.2 < n) (hef : e ≠ f) (h : (e.1 + e.2) % n = (f.1 + f.2) % n) : ChordDisj e f := by
  have hne : ¬ (e.1 = f.1 ∧ e.2 = f.2) := fun h' => hef (Prod.ext h'.1 h'.2)
  unfold ChordDisj
  rcases mod_cases (n := n) (by omega) (by omega) h with h | h | h <;> omega

/-- **Felsner Thm 1.9, upper bound** (Kupitz 1979): a convex geometric graph on `n` vertices in
which every family of pairwise disjoint edges has at most `k` members has at most `k n` edges. -/
theorem card_edgeFinset_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (hG : ∀ M ⊆ edgePairs G, (M : Set (ℕ × ℕ)).Pairwise ChordDisj → M.card ≤ k) :
    G.edgeFinset.card ≤ k * n := by
  rw [← card_edgePairs]
  have hmap : Set.MapsTo (fun e : ℕ × ℕ => (e.1 + e.2) % n) (edgePairs G) (range n) := by
    intro e he
    obtain ⟨ha, -, -, -⟩ := mem_edgePairs.1 he
    exact mem_range.2 (Nat.mod_lt _ (by omega))
  rw [card_eq_sum_card_fiberwise hmap]
  calc ∑ c ∈ range n, ((edgePairs G).filter fun e => (e.1 + e.2) % n = c).card
      ≤ ∑ _c ∈ range n, k := sum_le_sum fun c _ => hG _ (filter_subset _ _) fun e he f hf hef => by
        simp only [coe_filter, Set.mem_ofPred_eq] at he hf
        obtain ⟨-, he', he1, -⟩ := mem_edgePairs.1 he.1
        obtain ⟨-, hf', hf1, -⟩ := mem_edgePairs.1 hf.1
        exact chordDisj_of_mod he1 he' hf1 hf' hef (he.2.trans hf.2.symm)
    _ = k * n := by simp [mul_comm]

/-! ## Few pairwise disjoint long chords -/

/-- Pairwise disjoint chords of an `n`-gon, each with at least `s` vertices strictly on either
side, number at most `(n - 2s) / 2`. -/
theorem two_mul_card_add_le (P : Finset (ℕ × ℕ)) (s : ℕ) (hP : P.Nonempty)
    (hlen : ∀ e ∈ P, e.1 < e.2 ∧ e.2 < n ∧ s + 1 ≤ e.2 - e.1 ∧ e.2 - e.1 + s + 1 ≤ n)
    (hdisj : (P : Set (ℕ × ℕ)).Pairwise ChordDisj) : 2 * P.card + 2 * s ≤ n := by
  -- a shortest chord `e`
  obtain ⟨e, heP, hemin⟩ := P.exists_min_image (fun e => e.2 - e.1) hP
  have hrel : ∀ f ∈ P, f = e ∨ ChordDisj e f := fun f hf => by
    by_cases h : f = e
    · exact Or.inl h
    · exact Or.inr (hdisj heP hf (Ne.symm h))
  set Ends := P.biUnion fun e => ({e.1, e.2} : Finset ℕ)
  have hEnds : Ends.card = 2 * P.card := by
    rw [card_biUnion, sum_const_nat (m := 2), mul_comm]
    · intro f hf
      have := (hlen f hf).1
      rw [card_pair (by omega)]
    · intro f hf g hg hfg
      have := hdisj hf hg hfg
      have := (hlen f hf).1
      have := (hlen g hg).1
      simp only [Function.onFun, disjoint_left, mem_insert, mem_singleton]
      unfold ChordDisj at *
      intro x hx hx'
      omega
  have hEndsR : Ends ⊆ range n := fun x hx => by
    obtain ⟨f, hf, hx⟩ := mem_biUnion.1 hx
    have := hlen f hf
    simp only [mem_insert, mem_singleton] at hx
    exact mem_range.2 (by omega)
  set F₁ := Ioo e.1 e.2
  have hF₁ : s ≤ F₁.card := by have := hlen e heP; rw [Nat.card_Ioo]; omega
  have hEF₁ : Disjoint Ends F₁ := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨f, hf, hx⟩ := mem_biUnion.1 hx
    simp only [mem_insert, mem_singleton] at hx
    have hm := hemin f hf
    have := hlen f hf
    rw [mem_Ioo] at hx'
    rcases hrel f hf with rfl | h
    · omega
    · unfold ChordDisj at h; omega
  -- a second free region `F₂`, disjoint from `F₁`
  obtain ⟨F₂, hF₂, hEF₂, hF₁₂, hF₂R⟩ : ∃ F₂ : Finset ℕ, s ≤ F₂.card ∧ Disjoint Ends F₂ ∧
      Disjoint F₁ F₂ ∧ F₂ ⊆ range n := by
    by_cases hQ : (P.filter fun f => f.2 < e.1 ∨ e.2 < f.1).Nonempty
    · -- a shortest chord `g` disjoint from `e`
      obtain ⟨g, hgQ, hgmin⟩ := (P.filter fun f => f.2 < e.1 ∨ e.2 < f.1).exists_min_image
        (fun e => e.2 - e.1) hQ
      obtain ⟨hgP, hge⟩ := mem_filter.1 hgQ
      have hg := hlen g hgP
      refine ⟨Ioo g.1 g.2, by rw [Nat.card_Ioo]; omega, ?_, ?_, fun x hx => ?_⟩
      · rw [disjoint_left]
        intro x hx hx'
        obtain ⟨f, hf, hx⟩ := mem_biUnion.1 hx
        simp only [mem_insert, mem_singleton] at hx
        have := hlen f hf
        rw [mem_Ioo] at hx'
        by_cases hfg : f = g
        · subst hfg; omega
        have h := hdisj hgP hf (Ne.symm hfg)
        unfold ChordDisj at h
        by_cases hfe : f.2 < e.1 ∨ e.2 < f.1
        · have := hgmin f (mem_filter.2 ⟨hf, hfe⟩); omega
        · omega
      · rw [disjoint_left]
        intro x hx hx'
        rw [mem_Ioo] at hx hx'
        omega
      · rw [mem_Ioo] at hx; exact mem_range.2 (by omega)
    · -- every chord contains `e`; the outside of a longest chord `L` is free
      obtain ⟨L, hLP, hLmax⟩ := P.exists_max_image (fun e => e.2 - e.1) hP
      have hL := hlen L hLP
      have hcont : ∀ f ∈ P, e.1 ≤ f.1 ∧ f.2 ≤ e.2 → f = e ∨ (f.1 < e.1 ∧ e.2 < f.2) := by
        intro f hf _
        rcases hrel f hf with h | h
        · exact Or.inl h
        · have hm := hemin f hf
          have := hlen f hf
          unfold ChordDisj at h
          have : ¬ (f.2 < e.1 ∨ e.2 < f.1) := fun h' => hQ ⟨f, mem_filter.2 ⟨hf, h'⟩⟩
          omega
      have hin : ∀ f ∈ P, L.1 ≤ f.1 ∧ f.2 ≤ L.2 := by
        intro f hf
        have hf' := hlen f hf
        have hM := hLmax f hf
        have hLe : ¬ (L.2 < e.1 ∨ e.2 < L.1) := fun h' => hQ ⟨L, mem_filter.2 ⟨hLP, h'⟩⟩
        have hfe : ¬ (f.2 < e.1 ∨ e.2 < f.1) := fun h' => hQ ⟨f, mem_filter.2 ⟨hf, h'⟩⟩
        rcases hrel f hf with rfl | hf2
        · rcases hrel L hLP with h | h
          · have e1 : L.1 = f.1 := by rw [h]
            have e2 : L.2 = f.2 := by rw [h]
            omega
          · unfold ChordDisj at h; omega
        · by_cases hfL : f = L
          · subst hfL; omega
          have h := hdisj hf hLP hfL
          rcases hrel L hLP with h' | h'
          · have e1 : L.1 = e.1 := by rw [h']
            have e2 : L.2 = e.2 := by rw [h']
            unfold ChordDisj at hf2; omega
          · have := hemin f hf
            have := hemin L hLP
            unfold ChordDisj at h h' hf2; omega
      have heL := hin e heP
      refine ⟨range L.1 ∪ Ioo L.2 n, ?_, ?_, ?_, fun x hx => ?_⟩
      · rw [card_union_of_disjoint (by
          rw [disjoint_left]; intro x hx hx'; rw [mem_range] at hx; rw [mem_Ioo] at hx'; omega),
          card_range, Nat.card_Ioo]
        omega
      · rw [disjoint_left]
        intro x hx hx'
        obtain ⟨f, hf, hx⟩ := mem_biUnion.1 hx
        simp only [mem_insert, mem_singleton] at hx
        have := hin f hf
        have := hlen f hf
        simp only [mem_union, mem_range, mem_Ioo] at hx'
        omega
      · rw [disjoint_left]
        intro x hx hx'
        simp only [F₁, mem_union, mem_range, mem_Ioo] at hx hx'
        omega
      · simp only [mem_union, mem_range, mem_Ioo] at hx
        exact mem_range.2 (by omega)
  have hU : (Ends ∪ F₁ ∪ F₂).card ≤ n := by
    have := card_le_card (union_subset (union_subset hEndsR (fun x hx => by
      have := hlen e heP; have hx' : e.1 < x ∧ x < e.2 := mem_Ioo.1 hx
      exact mem_range.2 (by omega))) hF₂R)
    rwa [card_range] at this
  rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hEF₂, hF₁₂⟩),
    card_union_of_disjoint hEF₁] at hU
  omega

/-! ## Lower bound for odd `n` -/

/-- The chords `ab` with `n - ⌊n/2⌋ - k ≤ |a - b| ≤ ⌊n/2⌋ + k`. For odd `n` this is the graph
`G_k(n)` of Felsner's proof of Thm 1.9 (the chords `x_i x_{i + ⌊n/2⌋ + j}`, `1 ≤ j ≤ k`): both sides
of every chord contain at least `⌊n/2⌋ - k` vertices. For even `n` it is not the book's `G_k(n)`
(it also contains the diameters); it is only used for odd `n`. -/
def kupitzGraph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj a b := (a < b ∧ n - n / 2 - k ≤ (b : ℕ) - a ∧ (b : ℕ) - a ≤ n / 2 + k) ∨
    (b < a ∧ n - n / 2 - k ≤ (a : ℕ) - b ∧ (a : ℕ) - b ≤ n / 2 + k)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact lt_irrefl _ h.1⟩

instance (n k : ℕ) : DecidableRel (kupitzGraph n k).Adj := fun _ _ => by
  unfold kupitzGraph; infer_instance

lemma mem_edgePairs_kupitzGraph {k : ℕ} {e : ℕ × ℕ} :
    e ∈ edgePairs (kupitzGraph n k) ↔
      e.1 < e.2 ∧ e.2 < n ∧ n - n / 2 - k ≤ e.2 - e.1 ∧ e.2 - e.1 ≤ n / 2 + k := by
  rw [mem_edgePairs]
  constructor
  · rintro ⟨ha, hb, hab, h | h⟩
    · exact ⟨hab, hb, h.2⟩
    · exact absurd h.1 (by simp only [Fin.mk_lt_mk]; omega)
  · rintro ⟨hab, hb, h⟩
    exact ⟨by omega, hb, hab, Or.inl ⟨by simpa using hab, h⟩⟩

/-- **`G_k(n)` has `k n` edges** for odd `n ≥ 2k + 1`. -/
theorem card_edgeFinset_kupitzGraph {k : ℕ} (hn : n % 2 = 1) (hk : 2 * k + 1 ≤ n) :
    (kupitzGraph n k).edgeFinset.card = k * n := by
  rw [← card_edgePairs]
  obtain ⟨h, rfl⟩ : ∃ h, n = 2 * h + 1 := ⟨n / 2, by omega⟩
  have hh : (2 * h + 1) / 2 = h := by omega
  -- the edge `x_i x_{i + h + 1 + j}`, indices modulo `n`
  let φ : ℕ × ℕ → ℕ × ℕ := fun x =>
    if x.1 + h + 1 + x.2 < 2 * h + 1 then (x.1, x.1 + h + 1 + x.2)
    else (x.1 + h + 1 + x.2 - (2 * h + 1), x.1)
  have := card_bij (s := range (2 * h + 1) ×ˢ range k) (t := edgePairs (kupitzGraph (2 * h + 1) k))
    (fun x _ => φ x) ?_ ?_ ?_
  · rw [← this, card_product, card_range, card_range, mul_comm]
  · intro x hx
    simp only [mem_product, mem_range] at hx
    rw [mem_edgePairs_kupitzGraph, hh]
    simp only [φ]
    split_ifs <;> simp only <;> omega
  · intro x hx y hy hxy
    simp only [mem_product, mem_range] at hx hy
    simp only [φ] at hxy
    split_ifs at hxy <;> simp only [Prod.mk.injEq] at hxy <;> exact Prod.ext (by omega) (by omega)
  · intro e he
    rw [mem_edgePairs_kupitzGraph, hh] at he
    by_cases hd : h + 1 ≤ e.2 - e.1
    · refine ⟨(e.1, e.2 - e.1 - h - 1), by simp only [mem_product, mem_range]; omega, ?_⟩
      simp only [φ]
      rw [if_pos (by omega)]
      exact Prod.ext rfl (by simp only; omega)
    · refine ⟨(e.2, h - (e.2 - e.1)), by simp only [mem_product, mem_range]; omega, ?_⟩
      simp only [φ]
      rw [if_neg (by omega)]
      exact Prod.ext (by simp only; omega) rfl

/-- **`G_k(n)` has no `k + 1` pairwise disjoint edges** for odd `n ≥ 2k + 1`. -/
theorem card_le_of_kupitzGraph {k : ℕ} (hn : n % 2 = 1) (hk : 2 * k + 1 ≤ n)
    (M : Finset (ℕ × ℕ)) (hM : M ⊆ edgePairs (kupitzGraph n k))
    (hdisj : (M : Set (ℕ × ℕ)).Pairwise ChordDisj) : M.card ≤ k := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · simp
  have := two_mul_card_add_le (n := n) M (n / 2 - k) hne (fun e he => by
    have := mem_edgePairs_kupitzGraph.1 (hM he)
    omega) hdisj
  omega

/-- **Felsner Thm 1.9** for odd `n` (Kupitz 1979): for odd `n ≥ 2k + 1` the maximum number of
edges of a convex geometric graph on `n` vertices without `k + 1` pairwise disjoint edges is
`k n`. -/
theorem isGreatest_odd {k : ℕ} (hn : n % 2 = 1) (hk : 2 * k + 1 ≤ n) :
    IsGreatest {m | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      (∀ M ⊆ edgePairs G, (M : Set (ℕ × ℕ)).Pairwise ChordDisj → M.card ≤ k) ∧
        G.edgeFinset.card = m} (k * n) := by
  refine ⟨⟨kupitzGraph n k, inferInstance, card_le_of_kupitzGraph hn hk,
    card_edgeFinset_kupitzGraph hn hk⟩, ?_⟩
  rintro m ⟨G, _, hG, rfl⟩
  convert card_edgeFinset_le G k hG

end GeometricGraphs
