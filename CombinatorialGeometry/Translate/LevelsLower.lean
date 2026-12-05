/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Translate.Levels

/-!
# The lower bound for `≤ k`-edges: counting critical transpositions

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004, Section 4.3 (the proof of
Lovász, Vesztergombi, Wagner and Welzl, *Convex quadrilaterals and k-sets*, in: Towards a Theory
of Geometric Graphs, Contemp. Math. 342 (2004)). A transposition of a simple allowable sequence of
`[n]` is **critical** if it acts on one of the `k` outermost pairs of positions on either side
(0-based positions `i < k` or `i ≥ n - 1 - k`). This file proves the main counting step of
Felsner Thm 4.16: an allowable sequence without *confined* transpositions has at least
`3 C(k+1, 2)` critical transpositions (`three_mul_choose_le_of_noConf`). The reduction to this case
(Felsner Lemma 4.14) is in `Translate.LevelsConfined`.

Notation (0-based, lines are the elements, position `0` on top): `a_{j+1}` is the line `k - 1 - j`
(starting among the top `k`), `c_{l+1}` is the line `n - k + l` (starting among the bottom `k`).
Both have to cross the positions in `letters n k j`, the `a`'s downwards (`downAt`), the `c`'s
upwards (`upAt`), giving `4 C(k+1, 2)` critical moves; a move is counted twice only if it swaps an
`a` and a `c`. The *liberation time* of `a_{j+1}` is its first crossing of the inner boundary
`k - 1`, that of `c_{l+1}` its first crossing of `n - 1 - k`. Without confined transpositions the
`a`'s and the `c`'s are liberated in increasing order, and the double counts are bounded by
**Felsner Lemma 4.15** (`liberation_sum`, the liberation sequence encoded by `u j`, the number of
`c`'s liberated before `a_{j+1}`).
-/

open Finset

namespace Translate.Allowable

open Pca.FlipGraph.PL.FK

variable {n : ℕ}

/-! ## Lemma 4.15: liberation sequences -/

lemma sum_range_succ_eq_choose : ∀ k : ℕ, ∑ j ∈ range k, (j + 1) = (k + 1).choose 2
  | 0 => rfl
  | k + 1 => by
    rw [sum_range_succ, sum_range_succ_eq_choose k]
    have hC : (k + 1 + 1).choose 2 = (k + 1).choose 1 + (k + 1).choose 2 :=
      Nat.choose_succ_succ (k + 1) 1
    rw [hC, Nat.choose_one_right, add_comm]

/-- Two final segments of `range k` are nested. -/
lemma card_inter_final {k : ℕ} {S T : Finset ℕ} (hS : S ⊆ range k) (hT : T ⊆ range k)
    (hS' : ∀ a ∈ S, ∀ b, a ≤ b → b < k → b ∈ S) (hT' : ∀ a ∈ T, ∀ b, a ≤ b → b < k → b ∈ T) :
    (S ∩ T).card = min S.card T.card := by
  by_cases h : S ⊆ T
  · rw [inter_eq_left.2 h, min_eq_left (card_le_card h)]
  · have hTS : T ⊆ S := by
      intro b hb
      obtain ⟨a, ha, haT⟩ := not_subset.1 h
      rcases le_total a b with hab | hab
      · exact hS' a ha b hab (mem_range.1 (hT hb))
      · exact absurd (hT' b hb a hab (mem_range.1 (hS ha))) haT
    rw [inter_eq_right.2 hTS, min_eq_right (card_le_card hTS)]

/-- **Felsner Lemma 4.15.** A liberation sequence (a shuffle of `a_1, …, a_k` and `c_1, …, c_k`,
each in increasing order) is encoded by `u j`, the number of `c`'s before `a_{j+1}`, a
non-decreasing function. With `λ(a_{j+1}) = min(j + 1, #c's after it)` and
`λ(c_{l+1}) = min(l + 1, #a's after it)` the sum of all `λ` is `C(k+1, 2)`. (The book proves
invariance under adjacent transpositions; here both sums are counted in a triangle.) -/
theorem liberation_sum {k : ℕ} {u : ℕ → ℕ} (hu : ∀ j j', j ≤ j' → j' < k → u j ≤ u j')
    (huk : ∀ j < k, u j ≤ k) :
    ∑ j ∈ range k, min (j + 1) (k - u j) +
      ∑ l ∈ range k, min (l + 1) ((range k).filter fun j => l < u j).card = (k + 1).choose 2 := by
  have h1 : ∀ l ∈ range k, min (l + 1) ((range k).filter fun j => l < u j).card =
      ((range k).filter fun j => l < u j ∧ k ≤ j + l + 1).card := by
    intro l hl
    have hl' := mem_range.1 hl
    have e : ((range k).filter fun j => l < u j ∧ k ≤ j + l + 1) =
        ((range k).filter fun j => l < u j) ∩ ((range k).filter fun j => k ≤ j + l + 1) := by
      ext j; simp only [mem_filter, mem_inter]; tauto
    have hc : ((range k).filter fun j => k ≤ j + l + 1).card = l + 1 := by
      have : ((range k).filter fun j => k ≤ j + l + 1) = Ico (k - (l + 1)) k := by
        ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [this, Nat.card_Ico]; omega
    rw [e, card_inter_final (filter_subset _ _) (filter_subset _ _), hc, min_comm]
    · intro a ha b hab hb
      simp only [mem_filter, mem_range] at ha ⊢
      exact ⟨hb, lt_of_lt_of_le ha.2 (hu a b hab hb)⟩
    · intro a ha b hab hb
      simp only [mem_filter, mem_range] at ha ⊢
      exact ⟨hb, by omega⟩
  rw [sum_congr rfl h1]
  have h2 : ∑ l ∈ range k, ((range k).filter fun j => l < u j ∧ k ≤ j + l + 1).card =
      ∑ j ∈ range k, ((range k).filter fun l => l < u j ∧ k ≤ j + l + 1).card := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [h2, ← sum_add_distrib, ← sum_range_succ_eq_choose]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  have hu' := huk j hj'
  have : ((range k).filter fun l => l < u j ∧ k ≤ j + l + 1) = Ico (k - (j + 1)) (u j) := by
    ext l; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]
  omega

/-! ## Crossing a position -/

section Cross

variable {w : List ℕ}

lemma step_cases (w : List ℕ) (s p : ℕ) :
    wpos w (s + 1) p = wpos w s p ∨
      (w[s]? = some (wpos w s p) ∧ wpos w (s + 1) p = wpos w s p + 1) ∨
      (w[s]? = some (wpos w s p - 1) ∧ 1 ≤ wpos w s p ∧ wpos w (s + 1) p = wpos w s p - 1) := by
  rw [wpos_succ]
  cases h : w[s]? with
  | none => left; rfl
  | some i =>
    simp only [stepAt, swapAt, Option.some.injEq]
    split_ifs <;> omega

/-- A line passing from position `≤ i` to `> i` is moved down by the letter `i`. -/
lemma cross_down {s p i : ℕ} (h1 : wpos w s p ≤ i) (h2 : i < wpos w (s + 1) p) :
    w[s]? = some i ∧ wpos w s p = i := by
  rcases step_cases w s p with h | ⟨h, h'⟩ | ⟨-, -, h'⟩
  · omega
  · refine ⟨?_, by omega⟩
    rw [h]; congr 1; omega
  · omega

/-- A line passing from position `> i` to `≤ i` is moved up by the letter `i`. -/
lemma cross_up {s p i : ℕ} (h1 : i < wpos w s p) (h2 : wpos w (s + 1) p ≤ i) :
    w[s]? = some i ∧ wpos w s p = i + 1 := by
  rcases step_cases w s p with h | ⟨-, h'⟩ | ⟨h, -, h'⟩
  · omega
  · omega
  · refine ⟨?_, by omega⟩
    rw [h]; congr 1; omega

open Classical in
/-- The first move after which the line `p` is below position `i`. -/
noncomputable def downAt (w : List ℕ) (p i : ℕ) : ℕ :=
  if h : ∃ s, i < wpos w (s + 1) p then Nat.find h else 0

open Classical in
/-- The first move after which the line `p` is at position `≤ i`. -/
noncomputable def upAt (w : List ℕ) (p i : ℕ) : ℕ :=
  if h : ∃ s, wpos w (s + 1) p ≤ i then Nat.find h else 0

variable {p i : ℕ}

lemma downAt_le_of (h : ∃ s, i < wpos w (s + 1) p) {s : ℕ} (hs : i < wpos w (s + 1) p) :
    downAt w p i ≤ s := by
  unfold downAt; rw [dif_pos h]; exact Nat.find_min' h hs

lemma wpos_le_of_le_downAt (h : ∃ s, i < wpos w (s + 1) p) (hp : p ≤ i) {s : ℕ}
    (hs : s ≤ downAt w p i) : wpos w s p ≤ i := by
  rcases s with _ | s
  · exact hp
  · have hlt : s < downAt w p i := hs
    unfold downAt at hlt; rw [dif_pos h] at hlt
    exact not_lt.1 (Nat.find_min h hlt)

lemma downAt_spec (h : ∃ s, i < wpos w (s + 1) p) (hp : p ≤ i) :
    w[downAt w p i]? = some i ∧ wpos w (downAt w p i) p = i := by
  refine cross_down (wpos_le_of_le_downAt h hp le_rfl) ?_
  unfold downAt; rw [dif_pos h]; exact Nat.find_spec h

lemma lt_wpos_downAt (h : ∃ s, i < wpos w (s + 1) p) : i < wpos w (downAt w p i + 1) p := by
  unfold downAt; rw [dif_pos h]; exact Nat.find_spec h

lemma upAt_le_of (h : ∃ s, wpos w (s + 1) p ≤ i) {s : ℕ} (hs : wpos w (s + 1) p ≤ i) :
    upAt w p i ≤ s := by
  unfold upAt; rw [dif_pos h]; exact Nat.find_min' h hs

lemma lt_wpos_of_le_upAt (h : ∃ s, wpos w (s + 1) p ≤ i) (hp : i < p) {s : ℕ}
    (hs : s ≤ upAt w p i) : i < wpos w s p := by
  rcases s with _ | s
  · exact hp
  · have hlt : s < upAt w p i := hs
    unfold upAt at hlt; rw [dif_pos h] at hlt
    exact not_le.1 (Nat.find_min h hlt)

lemma upAt_spec (h : ∃ s, wpos w (s + 1) p ≤ i) (hp : i < p) :
    w[upAt w p i]? = some i ∧ wpos w (upAt w p i) p = i + 1 := by
  refine cross_up (lt_wpos_of_le_upAt h hp le_rfl) ?_
  unfold upAt; rw [dif_pos h]; exact Nat.find_spec h

lemma wpos_upAt_le (h : ∃ s, wpos w (s + 1) p ≤ i) : wpos w (upAt w p i + 1) p ≤ i := by
  unfold upAt; rw [dif_pos h]; exact Nat.find_spec h

lemma lt_length_of_getElem? {s i : ℕ} (h : w[s]? = some i) : s < w.length := by
  by_contra hs
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

lemma exists_down (hw : IsAllowable n w) (hp : p < n) (hi : i < n - 1 - p) :
    ∃ s, i < wpos w (s + 1) p := by
  refine ⟨w.length, ?_⟩
  have : wpos w w.length p = n - 1 - p := hw.final ⟨p, hp⟩
  rw [wpos_of_length_le le_rfl, this]
  exact hi

lemma exists_up (hw : IsAllowable n w) (hp : p < n) (hi : n - 1 - p ≤ i) :
    ∃ s, wpos w (s + 1) p ≤ i := by
  refine ⟨w.length, ?_⟩
  have : wpos w w.length p = n - 1 - p := hw.final ⟨p, hp⟩
  rw [wpos_of_length_le le_rfl, this]
  exact hi

end Cross

/-! ## Confined transpositions -/

/-- The line `p` stayed in the region `R` of positions during the first `t + 1` states. -/
def Conf (w : List ℕ) (R : ℕ → Prop) (t p : ℕ) : Prop := ∀ t' ≤ t, R (wpos w t' p)

/-- No move swaps two lines that are confined to `R` (Felsner, Section 4.3: no *confined
transposition*). -/
def NoConf (n : ℕ) (w : List ℕ) (R : ℕ → Prop) : Prop :=
  ∀ t p q, p < n → q < n → Moves w t p q → Conf w R t p → Conf w R t q → False

/-- The **critical** positions: the `k` outermost on each side. -/
def crit (n k i : ℕ) : Bool := decide (i < k ∨ n - 1 - k ≤ i)

/-- The positions that `a_{j+1}` must cross downwards and `c_{j+1}` upwards. -/
def letters (n k j : ℕ) : Finset ℕ := Ico (k - 1 - j) k ∪ Ico (n - 1 - k) (n - k + j)

/-- The time of the move swapping the lines `p` and `q` (as natural numbers). -/
noncomputable def twN (n : ℕ) (w : List ℕ) (p q : ℕ) : ℕ :=
  if h : p < n ∧ q < n then tw n w ⟨p, h.1⟩ ⟨q, h.2⟩ else 0

open Classical in
lemma countP_eq_card (P : ℕ → Bool) :
    ∀ w : List ℕ, w.countP P = ((range w.length).filter fun s => ∃ i, w[s]? = some i ∧ P i).card
  | [] => by simp
  | a :: w => by
    rw [List.countP_cons, countP_eq_card P w, card_eq_sum_ones, card_eq_sum_ones, sum_filter,
      sum_filter, List.length_cons, sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      exists_eq_left']

section Count

variable {w : List ℕ} {k : ℕ}

lemma card_letters {j : ℕ} (hk : 2 * k < n) (hj : j < k) : (letters n k j).card = 2 * (j + 1) := by
  unfold letters
  rw [card_union_of_disjoint (disjoint_left.2 fun i h1 h2 => by
    simp only [mem_Ico] at h1 h2; omega), Nat.card_Ico, Nat.card_Ico]
  omega

lemma hasDown (hw : IsAllowable n w) (hk : 2 * k < n) {j i : ℕ} (hj : j < k)
    (hi : i ∈ letters n k j) : ∃ s, i < wpos w (s + 1) (k - 1 - j) := by
  simp only [letters, mem_union, mem_Ico] at hi
  exact exists_down hw (by omega) (by omega)

lemma hasUp (hw : IsAllowable n w) (hk : 2 * k < n) {l i : ℕ} (hl : l < k)
    (hi : i ∈ letters n k l) : ∃ s, wpos w (s + 1) (n - k + l) ≤ i := by
  simp only [letters, mem_union, mem_Ico] at hi
  exact exists_up hw (by omega) (by omega)

lemma down_spec (hw : IsAllowable n w) (hk : 2 * k < n) {j i : ℕ} (hj : j < k)
    (hi : i ∈ letters n k j) :
    w[downAt w (k - 1 - j) i]? = some i ∧ wpos w (downAt w (k - 1 - j) i) (k - 1 - j) = i := by
  refine downAt_spec (hasDown hw hk hj hi) ?_
  simp only [letters, mem_union, mem_Ico] at hi
  omega

lemma up_spec (hw : IsAllowable n w) (hk : 2 * k < n) {l i : ℕ} (hl : l < k)
    (hi : i ∈ letters n k l) :
    w[upAt w (n - k + l) i]? = some i ∧ wpos w (upAt w (n - k + l) i) (n - k + l) = i + 1 := by
  refine upAt_spec (hasUp hw hk hl hi) ?_
  simp only [letters, mem_union, mem_Ico] at hi
  omega

/-- The move of `a_{j+1}` across `i` swaps it with the line below; if that is `c_{l+1}`, it is the
move swapping the pair. -/
lemma moves_of_eq (hw : IsAllowable n w) (hk : 2 * k < n) {j l i i' : ℕ} (hj : j < k) (hl : l < k)
    (hi : i ∈ letters n k j) (hi' : i' ∈ letters n k l)
    (h : downAt w (k - 1 - j) i = upAt w (n - k + l) i') :
    i = i' ∧ downAt w (k - 1 - j) i = twN n w (k - 1 - j) (n - k + l) := by
  obtain ⟨d1, d2⟩ := down_spec hw hk hj hi
  obtain ⟨u1, u2⟩ := up_spec hw hk hl hi'
  rw [h] at d1 d2
  rw [d1, Option.some.injEq] at u1
  subst u1
  refine ⟨rfl, ?_⟩
  have hx : k - 1 - j < n := by omega
  have hy : n - k + l < n := by omega
  have hxy : (⟨k - 1 - j, hx⟩ : Fin n) < ⟨n - k + l, hy⟩ := by
    rw [Fin.mk_lt_mk]; omega
  have hm : Moves w (upAt w (n - k + l) i) ((⟨k - 1 - j, hx⟩ : Fin n) : ℕ)
      ((⟨n - k + l, hy⟩ : Fin n) : ℕ) := ⟨i, d1, d2, u2⟩
  rw [h, (moves_iff hw hxy).1 hm, twN, dif_pos ⟨hx, hy⟩]

/-- The `a`-crossings are pairwise distinct moves. -/
lemma down_inj (hw : IsAllowable n w) (hk : 2 * k < n) {j j' i i' : ℕ} (hj : j < k) (hj' : j' < k)
    (hi : i ∈ letters n k j) (hi' : i' ∈ letters n k j')
    (h : downAt w (k - 1 - j) i = downAt w (k - 1 - j') i') : j = j' ∧ i = i' := by
  obtain ⟨d1, d2⟩ := down_spec hw hk hj hi
  obtain ⟨e1, e2⟩ := down_spec hw hk hj' hi'
  rw [h] at d1 d2
  rw [d1, Option.some.injEq] at e1
  subst e1
  have := wpos_inj (d2.trans e2.symm)
  exact ⟨by omega, rfl⟩

/-- The `c`-crossings are pairwise distinct moves. -/
lemma up_inj (hw : IsAllowable n w) (hk : 2 * k < n) {l l' i i' : ℕ} (hl : l < k) (hl' : l' < k)
    (hi : i ∈ letters n k l) (hi' : i' ∈ letters n k l')
    (h : upAt w (n - k + l) i = upAt w (n - k + l') i') : l = l' ∧ i = i' := by
  obtain ⟨d1, d2⟩ := up_spec hw hk hl hi
  obtain ⟨e1, e2⟩ := up_spec hw hk hl' hi'
  rw [h] at d1 d2
  rw [d1, Option.some.injEq] at e1
  subst e1
  have := wpos_inj (d2.trans e2.symm)
  exact ⟨by omega, rfl⟩

/-- The liberation time of `a_{j+1}`. -/
noncomputable def libA (w : List ℕ) (k j : ℕ) : ℕ := downAt w (k - 1 - j) (k - 1)

/-- The liberation time of `c_{l+1}`. -/
noncomputable def libC (n : ℕ) (w : List ℕ) (k l : ℕ) : ℕ := upAt w (n - k + l) (n - 1 - k)

lemma mem_letters_top {j : ℕ} (hj : j < k) : k - 1 ∈ letters n k j := by
  simp only [letters, mem_union, mem_Ico]; omega

lemma mem_letters_bot (hk : 2 * k < n) {j : ℕ} : n - 1 - k ∈ letters n k j := by
  simp only [letters, mem_union, mem_Ico]; omega

/-- Without confined transpositions among the `a`'s, they are liberated in increasing order. -/
lemma libA_lt (hw : IsAllowable n w) (hk : 2 * k < n) (hA : NoConf n w (· < k)) {j j' : ℕ}
    (hjj : j < j') (hj' : j' < k) : libA w k j < libA w k j' := by
  have hj : j < k := hjj.trans hj'
  have hD := hasDown hw hk hj (mem_letters_top hj)
  have hD' := hasDown hw hk hj' (mem_letters_top hj')
  obtain ⟨-, e⟩ := down_spec hw hk hj (mem_letters_top hj)
  obtain ⟨-, e'⟩ := down_spec hw hk hj' (mem_letters_top hj')
  unfold libA
  by_contra hc
  rw [not_lt] at hc
  have hne : downAt w (k - 1 - j') (k - 1) ≠ downAt w (k - 1 - j) (k - 1) := by
    intro h
    rw [← h] at e
    have := wpos_inj (e.trans e'.symm)
    omega
  have hs := lt_of_le_of_ne hc hne
  have hpos : wpos w (downAt w (k - 1 - j') (k - 1)) (k - 1 - j) <
      wpos w (downAt w (k - 1 - j') (k - 1)) (k - 1 - j') := by
    have h1 := wpos_le_of_le_downAt hD (by omega) hs.le
    have h2 : wpos w (downAt w (k - 1 - j') (k - 1)) (k - 1 - j) ≠
        wpos w (downAt w (k - 1 - j') (k - 1)) (k - 1 - j') := fun h => by
      have := wpos_inj h; omega
    omega
  have hX : k - 1 - j < n := by omega
  have hX' : k - 1 - j' < n := by omega
  have hlt : (⟨k - 1 - j', hX'⟩ : Fin n) < ⟨k - 1 - j, hX⟩ := by rw [Fin.mk_lt_mk]; omega
  have ht := (inv_iff_tw hw hlt _).1 hpos
  refine hA _ (k - 1 - j') (k - 1 - j) hX' hX (moves_tw hw hlt) (fun t' ht' => ?_)
    (fun t' ht' => ?_)
  · have := wpos_le_of_le_downAt hD' (by omega)
      (show t' ≤ downAt w (k - 1 - j') (k - 1) by omega)
    show wpos w t' (k - 1 - j') < k
    omega
  · have := wpos_le_of_le_downAt hD (by omega)
      (show t' ≤ downAt w (k - 1 - j) (k - 1) by omega)
    show wpos w t' (k - 1 - j) < k
    omega

/-- Without confined transpositions among the `c`'s, they are liberated in increasing order. -/
lemma libC_lt (hw : IsAllowable n w) (hk : 2 * k < n) (hC : NoConf n w (n - k ≤ ·)) {l l' : ℕ}
    (hll : l < l') (hl' : l' < k) : libC n w k l < libC n w k l' := by
  have hl : l < k := hll.trans hl'
  have hU := hasUp hw hk hl (mem_letters_bot (j := l) hk)
  have hU' := hasUp hw hk hl' (mem_letters_bot (j := l') hk)
  obtain ⟨-, e⟩ := up_spec hw hk hl (mem_letters_bot (j := l) hk)
  obtain ⟨-, e'⟩ := up_spec hw hk hl' (mem_letters_bot (j := l') hk)
  unfold libC
  by_contra hc
  rw [not_lt] at hc
  have hne : upAt w (n - k + l') (n - 1 - k) ≠ upAt w (n - k + l) (n - 1 - k) := by
    intro h
    rw [← h] at e
    have := wpos_inj (e.trans e'.symm)
    omega
  have hs := lt_of_le_of_ne hc hne
  have hpos : wpos w (upAt w (n - k + l') (n - 1 - k)) (n - k + l') <
      wpos w (upAt w (n - k + l') (n - 1 - k)) (n - k + l) := by
    have h1 := lt_wpos_of_le_upAt hU (by omega) hs.le
    have h2 : wpos w (upAt w (n - k + l') (n - 1 - k)) (n - k + l) ≠
        wpos w (upAt w (n - k + l') (n - 1 - k)) (n - k + l') := fun h => by
      have := wpos_inj h; omega
    omega
  have hY : n - k + l < n := by omega
  have hY' : n - k + l' < n := by omega
  have hlt : (⟨n - k + l, hY⟩ : Fin n) < ⟨n - k + l', hY'⟩ := by rw [Fin.mk_lt_mk]; omega
  have ht := (inv_iff_tw hw hlt _).1 hpos
  refine hC _ (n - k + l) (n - k + l') hY hY' (moves_tw hw hlt) (fun t' ht' => ?_)
    (fun t' ht' => ?_)
  · have := lt_wpos_of_le_upAt hU (by omega)
      (show t' ≤ upAt w (n - k + l) (n - 1 - k) by omega)
    show n - k ≤ wpos w t' (n - k + l)
    omega
  · have := lt_wpos_of_le_upAt hU' (by omega)
      (show t' ≤ upAt w (n - k + l') (n - 1 - k) by omega)
    show n - k ≤ wpos w t' (n - k + l')
    omega

lemma libA_ne_libC (hw : IsAllowable n w) (hk : 2 * k < n) {j l : ℕ} (hj : j < k) (hl : l < k) :
    libA w k j ≠ libC n w k l := by
  intro h
  obtain ⟨d1, -⟩ := down_spec hw hk hj (mem_letters_top hj)
  obtain ⟨u1, -⟩ := up_spec hw hk hl (mem_letters_bot (j := l) hk)
  unfold libA libC at h
  rw [h, u1, Option.some.injEq] at d1
  omega

/-- If `g` is strictly increasing on `[0, k)`, then `g l < v` holds exactly for the first
`#{l' < k | g l' < v}` values of `l`. -/
lemma lt_iff_lt_card {k : ℕ} {g : ℕ → ℕ} (hg : ∀ l l', l < l' → l' < k → g l < g l') {l v : ℕ}
    (hl : l < k) : g l < v ↔ l < ((range k).filter fun l' => g l' < v).card := by
  constructor
  · intro h
    have : range (l + 1) ⊆ (range k).filter fun l' => g l' < v := by
      intro l' hl'
      rw [mem_range] at hl'
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      rcases Nat.lt_or_ge l' l with h' | h'
      · exact (hg l' l h' hl).trans h
      · rwa [show l' = l by omega]
    have := card_le_card this
    rw [card_range] at this
    omega
  · intro h
    by_contra hc
    have : ((range k).filter fun l' => g l' < v) ⊆ range l := by
      intro l' hl'
      rw [mem_filter, mem_range] at hl'
      rw [mem_range]
      by_contra h'
      rcases Nat.lt_or_ge l l' with h'' | h''
      · have := hg l l' h'' hl'.1; omega
      · exact hc (by rw [show l = l' by omega]; exact hl'.2)
    have := card_le_card this
    rw [card_range] at this
    omega

/-- The `a`-crossings, as a set of moves. -/
noncomputable def imgA (w : List ℕ) (n k : ℕ) : Finset ℕ :=
  (range k).biUnion fun j => (letters n k j).image (downAt w (k - 1 - j))

/-- The `c`-crossings, as a set of moves. -/
noncomputable def imgC (w : List ℕ) (n k : ℕ) : Finset ℕ :=
  (range k).biUnion fun l => (letters n k l).image (upAt w (n - k + l))

lemma card_imgA (hw : IsAllowable n w) (hk : 2 * k < n) :
    (imgA w n k).card = 2 * (k + 1).choose 2 := by
  unfold imgA
  rw [card_biUnion, ← sum_range_succ_eq_choose, mul_sum]
  · refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [card_image_of_injOn fun i hi i' hi' h =>
      (down_inj hw hk hj' hj' (mem_coe.1 hi) (mem_coe.1 hi') h).2, card_letters hk hj']
  · intro j hj j' hj' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro s h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨i, hi, rfl⟩ := h1
    obtain ⟨i', hi', h⟩ := h2
    exact hne (down_inj hw hk (mem_range.1 (mem_coe.1 hj')) (mem_range.1 (mem_coe.1 hj)) hi' hi h).1.symm

lemma card_imgC (hw : IsAllowable n w) (hk : 2 * k < n) :
    (imgC w n k).card = 2 * (k + 1).choose 2 := by
  unfold imgC
  rw [card_biUnion, ← sum_range_succ_eq_choose, mul_sum]
  · refine sum_congr rfl fun l hl => ?_
    have hl' := mem_range.1 hl
    rw [card_image_of_injOn fun i hi i' hi' h =>
      (up_inj hw hk hl' hl' (mem_coe.1 hi) (mem_coe.1 hi') h).2, card_letters hk hl']
  · intro l hl l' hl' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro s h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨i, hi, rfl⟩ := h1
    obtain ⟨i', hi', h⟩ := h2
    exact hne (up_inj hw hk (mem_range.1 (mem_coe.1 hl')) (mem_range.1 (mem_coe.1 hl)) hi' hi h).1.symm

open Classical in
/-- All counted crossings are critical moves. -/
lemma imgA_union_subset (hw : IsAllowable n w) (hk : 2 * k < n) :
    imgA w n k ∪ imgC w n k ⊆
      (range w.length).filter fun s => ∃ i, w[s]? = some i ∧ crit n k i = true := by
  intro s hs
  rw [mem_filter, mem_range]
  rcases mem_union.1 hs with h | h
  · simp only [imgA, mem_biUnion, mem_image, mem_range] at h
    obtain ⟨j, hj, i, hi, rfl⟩ := h
    have d1 := (down_spec hw hk hj hi).1
    refine ⟨lt_length_of_getElem? d1, i, d1, ?_⟩
    simp only [letters, mem_union, mem_Ico] at hi
    simp only [crit, decide_eq_true_eq]
    omega
  · simp only [imgC, mem_biUnion, mem_image, mem_range] at h
    obtain ⟨l, hl, i, hi, rfl⟩ := h
    have d1 := (up_spec hw hk hl hi).1
    refine ⟨lt_length_of_getElem? d1, i, d1, ?_⟩
    simp only [letters, mem_union, mem_Ico] at hi
    simp only [crit, decide_eq_true_eq]
    omega

/-- The double counts in the top part, charged to `c_{l+1}`. -/
noncomputable def dupC (w : List ℕ) (n k l : ℕ) : Finset ℕ :=
  (Ico (k - 1 - l) k).filter fun i => upAt w (n - k + l) i ∈ imgA w n k

/-- The double counts in the bottom part, charged to `a_{j+1}`. -/
noncomputable def dupA (w : List ℕ) (n k j : ℕ) : Finset ℕ :=
  (Ico (n - 1 - k) (n - k + j)).filter fun i => downAt w (k - 1 - j) i ∈ imgC w n k

lemma inter_subset (hw : IsAllowable n w) (hk : 2 * k < n) :
    imgA w n k ∩ imgC w n k ⊆
      ((range k).biUnion fun l => (dupC w n k l).image (upAt w (n - k + l))) ∪
        (range k).biUnion fun j => (dupA w n k j).image (downAt w (k - 1 - j)) := by
  intro s hs
  obtain ⟨hA, hC⟩ := mem_inter.1 hs
  have hA' := hA
  have hC' := hC
  simp only [imgA, mem_biUnion, mem_image, mem_range] at hA'
  simp only [imgC, mem_biUnion, mem_image, mem_range] at hC'
  obtain ⟨j, hj, i, hi, hsA⟩ := hA'
  obtain ⟨l, hl, i', hi', hsC⟩ := hC'
  obtain ⟨e, -⟩ := moves_of_eq hw hk hj hl hi hi' (hsA.trans hsC.symm)
  subst e
  simp only [mem_union, mem_biUnion, mem_image, mem_range, dupC, dupA, mem_filter, mem_Ico]
  by_cases hik : i < k
  · left
    refine ⟨l, hl, i, ⟨⟨?_, hik⟩, hsC ▸ hA⟩, hsC⟩
    simp only [letters, mem_union, mem_Ico] at hi'
    omega
  · right
    refine ⟨j, hj, i, ⟨⟨?_, ?_⟩, hsA ▸ hC⟩, hsA⟩ <;>
    · simp only [letters, mem_union, mem_Ico] at hi
      omega

/-- A double count charged to `c_{l+1}` involves an `a` liberated after `c_{l+1}`; distinct
double counts involve distinct `a`'s. -/
lemma card_dupC_le (hw : IsAllowable n w) (hk : 2 * k < n) {l : ℕ} (hl : l < k) :
    (dupC w n k l).card ≤
      min (l + 1) ((range k).filter fun j => libC n w k l < libA w k j).card := by
  refine le_min ?_ ?_
  · have := card_le_card (filter_subset (fun i => upAt w (n - k + l) i ∈ imgA w n k)
      (Ico (k - 1 - l) k))
    rw [Nat.card_Ico] at this
    unfold dupC
    omega
  · have hsub : dupC w n k l ⊆ ((range k).filter fun j => libC n w k l < libA w k j).image
        fun j => wpos w (twN n w (k - 1 - j) (n - k + l)) (k - 1 - j) := by
      intro i hi
      simp only [dupC, mem_filter, mem_Ico] at hi
      obtain ⟨⟨hi1, hi2⟩, hA⟩ := hi
      simp only [imgA, mem_biUnion, mem_image, mem_range] at hA
      obtain ⟨j, hj, i'', hi'', hs⟩ := hA
      have hiL : i ∈ letters n k l := by simp only [letters, mem_union, mem_Ico]; omega
      obtain ⟨e, ht⟩ := moves_of_eq hw hk hj hl hi'' hiL hs
      have e' := e.symm
      subst e'
      rw [mem_image]
      refine ⟨j, ?_, ?_⟩
      · rw [mem_filter, mem_range]
        refine ⟨hj, ?_⟩
        unfold libA libC
        have hDt := hasDown hw hk hj (mem_letters_top hj)
        have hUb := hasUp hw hk hl (mem_letters_bot (j := l) hk)
        have h1 : downAt w (k - 1 - j) i ≤ downAt w (k - 1 - j) (k - 1) :=
          downAt_le_of (hasDown hw hk hj hi'') (lt_of_le_of_lt (by omega) (lt_wpos_downAt hDt))
        have h2 : upAt w (n - k + l) (n - 1 - k) ≤ upAt w (n - k + l) i :=
          upAt_le_of hUb (le_trans (wpos_upAt_le (hasUp hw hk hl hiL)) (by omega))
        have h3 : upAt w (n - k + l) (n - 1 - k) ≠ upAt w (n - k + l) i := by
          intro h
          obtain ⟨u1, -⟩ := up_spec hw hk hl (mem_letters_bot (j := l) hk)
          obtain ⟨u2, -⟩ := up_spec hw hk hl hiL
          rw [h, u2, Option.some.injEq] at u1
          omega
        rw [← hs] at h2 h3
        omega
      · rw [← ht]
        exact (down_spec hw hk hj hi'').2
    exact (card_le_card hsub).trans card_image_le

/-- A double count charged to `a_{j+1}` involves a `c` liberated after `a_{j+1}`. -/
lemma card_dupA_le (hw : IsAllowable n w) (hk : 2 * k < n) {j : ℕ} (hj : j < k) :
    (dupA w n k j).card ≤
      min (j + 1) ((range k).filter fun l => libA w k j < libC n w k l).card := by
  refine le_min ?_ ?_
  · have := card_le_card (filter_subset (fun i => downAt w (k - 1 - j) i ∈ imgC w n k)
      (Ico (n - 1 - k) (n - k + j)))
    rw [Nat.card_Ico] at this
    unfold dupA
    omega
  · have hsub : dupA w n k j ⊆ ((range k).filter fun l => libA w k j < libC n w k l).image
        fun l => wpos w (twN n w (k - 1 - j) (n - k + l)) (k - 1 - j) := by
      intro i hi
      simp only [dupA, mem_filter, mem_Ico] at hi
      obtain ⟨⟨hi1, hi2⟩, hC⟩ := hi
      simp only [imgC, mem_biUnion, mem_image, mem_range] at hC
      obtain ⟨l, hl, i'', hi'', hs⟩ := hC
      have hiL : i ∈ letters n k j := by simp only [letters, mem_union, mem_Ico]; omega
      obtain ⟨e, ht⟩ := moves_of_eq hw hk hj hl hiL hi'' hs.symm
      rw [mem_image]
      refine ⟨l, ?_, ?_⟩
      · rw [mem_filter, mem_range]
        refine ⟨hl, ?_⟩
        unfold libA libC
        have hDt := hasDown hw hk hj (mem_letters_top hj)
        have hUb := hasUp hw hk hl (mem_letters_bot (j := l) hk)
        have h1 : downAt w (k - 1 - j) (k - 1) ≤ downAt w (k - 1 - j) i :=
          downAt_le_of hDt (lt_of_le_of_lt (by omega) (lt_wpos_downAt (hasDown hw hk hj hiL)))
        have h2 : upAt w (n - k + l) i'' ≤ upAt w (n - k + l) (n - 1 - k) :=
          upAt_le_of (hasUp hw hk hl hi'') (le_trans (wpos_upAt_le hUb) (by omega))
        have h3 := libA_ne_libC hw hk hj hl
        unfold libA libC at h3
        rw [hs] at h2
        omega
      · rw [← ht]
        exact (down_spec hw hk hj hiL).2
    exact (card_le_card hsub).trans card_image_le

/-- **Main counting step of Felsner Thm 4.16**: a simple allowable sequence of `[n]`, `2k < n`,
without confined transpositions (no move swaps two `a`'s that never left the top `k` positions,
nor two `c`'s that never left the bottom `k` positions) has at least `3 C(k+1, 2)` critical
transpositions. -/
theorem three_mul_choose_le_of_noConf (hw : IsAllowable n w) (hk : 2 * k < n)
    (hA : NoConf n w (· < k)) (hC : NoConf n w (n - k ≤ ·)) :
    3 * (k + 1).choose 2 ≤ w.countP (crit n k) := by
  have h1 : (imgA w n k ∪ imgC w n k).card ≤ w.countP (crit n k) := by
    rw [countP_eq_card]
    convert card_le_card (imgA_union_subset hw hk)
  have h2 := card_union_add_card_inter (imgA w n k) (imgC w n k)
  have h3 := (card_le_card (inter_subset hw hk)).trans (card_union_le _ _)
  have h4 := (card_biUnion_le (s := range k)
    (t := fun l => (dupC w n k l).image (upAt w (n - k + l)))).trans
    (sum_le_sum fun l _ => card_image_le)
  have h5 := (card_biUnion_le (s := range k)
    (t := fun j => (dupA w n k j).image (downAt w (k - 1 - j)))).trans
    (sum_le_sum fun j _ => card_image_le)
  have h6 : ∑ l ∈ range k, (dupC w n k l).card + ∑ j ∈ range k, (dupA w n k j).card ≤
      (k + 1).choose 2 := by
    set u : ℕ → ℕ := fun j => ((range k).filter fun l => libC n w k l < libA w k j).card
    have hu : ∀ j j', j ≤ j' → j' < k → u j ≤ u j' := by
      intro j j' hjj hj'
      refine card_le_card fun l hl => ?_
      rw [mem_filter] at hl ⊢
      refine ⟨hl.1, lt_of_lt_of_le hl.2 ?_⟩
      rcases hjj.lt_or_eq with h | h
      · exact (libA_lt hw hk hA h hj').le
      · rw [h]
    have huk : ∀ j < k, u j ≤ k := fun j _ => by
      have := card_le_card (filter_subset (fun l => libC n w k l < libA w k j) (range k))
      rwa [card_range] at this
    have hL := liberation_sum hu huk
    have e1 : ∀ j ∈ range k, ((range k).filter fun l => libA w k j < libC n w k l).card =
        k - u j := by
      intro j hj
      have := card_filter_add_card_filter_not (s := range k) (fun l => libC n w k l < libA w k j)
      rw [card_range] at this
      have e : ((range k).filter fun l => ¬ libC n w k l < libA w k j) =
          (range k).filter fun l => libA w k j < libC n w k l := by
        refine filter_congr fun l hl => ?_
        have := libA_ne_libC hw hk (mem_range.1 hj) (mem_range.1 hl)
        omega
      rw [e] at this
      simp only [u]
      omega
    have e2 : ∀ l ∈ range k, ((range k).filter fun j => libC n w k l < libA w k j).card =
        ((range k).filter fun j => l < u j).card := by
      intro l hl
      congr 1
      refine filter_congr fun j hj => ?_
      exact lt_iff_lt_card (fun l l' h h' => libC_lt hw hk hC h h') (mem_range.1 hl)
    calc ∑ l ∈ range k, (dupC w n k l).card + ∑ j ∈ range k, (dupA w n k j).card
        ≤ ∑ l ∈ range k, min (l + 1) ((range k).filter fun j => l < u j).card +
            ∑ j ∈ range k, min (j + 1) (k - u j) := by
          gcongr with l hl j hj
          · rw [← e2 l hl]; exact card_dupC_le hw hk (mem_range.1 hl)
          · rw [← e1 j hj]; exact card_dupA_le hw hk (mem_range.1 hj)
      _ = (k + 1).choose 2 := by rw [add_comm]; exact hL
  rw [card_imgA hw hk, card_imgC hw hk] at h2
  omega

end Count

end Translate.Allowable
