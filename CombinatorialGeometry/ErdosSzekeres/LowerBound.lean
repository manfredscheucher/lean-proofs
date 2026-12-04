/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ErdosSzekeres.Chains
import ErdosSzekeres.Tight
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Fin

/-!
# The lower bound of Erdős and Szekeres (1961)

Source: P. Erdős, G. Szekeres, *On some extremum problems in elementary geometry*, Ann. Univ.
Sci. Budapest. Eötvös Sect. Math. 3–4 (1960/61), 53–62.

`erdosSzekeres_lower`: for every `n ≥ 2` there are `2^(n-2)` points in general position without
`n` points in convex position, i.e. `g(n) ≥ 2^(n-2) + 1`.

Construction (`m = n - 2`): blocks `B_0, …, B_m`, where `B_k` is a set of `C(m, k)` points without
an `(n-k)`-cup and without a `(k+2)`-cap (`cupCap_tight`). Block `k` is translated by
`(k D, Y H(k))` with `H(k) = k² - 2(m+2)k` (convex and decreasing on `0..m`), `D` and then `Y`
large. Then (`Q1`–`Q4`) the blocks are sorted by `x`; two points of a block and a point of a
later block form a negative triple; a point of a block and two points of a later block form a
positive triple; points of three different blocks form a positive triple.

Counting (`card_le`): let `C` be in convex position, `f`, `g` its leftmost and rightmost points,
in blocks `i ≤ j`. The points on or below `fg` form a cup, those on or above a cap
(`lower_chain`). If `i = j`, `|C| ≤ (n-i-1) + (i+1) - 2`. If `i < j`, the points of `C` in block
`i` form a cap (at most `i + 1`), those in block `j` a cup (at most `n - j - 1`), and every block
strictly between contains at most one point of `C`, so `|C| ≤ n - 1`.
-/

namespace ErdosSzekeres

open OrderTypes Filter Finset

/-- The index set of the construction: `C(m, k)` points in block `k`, `k = 0, …, m`. -/
abbrev Idx (m : ℕ) := Σ k : Fin (m + 1), Fin (m.choose k)

lemma card_idx (m : ℕ) : Fintype.card (Idx m) = 2 ^ m := by
  simp [Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun k => m.choose k) (m + 1),
    Nat.sum_range_choose]

/-- The blocks: `C(m, k)` points without `(m - k + 2)`-cup and `(k + 2)`-cap. -/
lemma exists_blocks (m : ℕ) (k : Fin (m + 1)) :
    ∃ T : Fin (m.choose k) → ℝ × ℝ, StrictMono (fun i => (T i).1) ∧ Nondegenerate T ∧
      (∀ p, IsMonoPath (orientColour T) true p → p.length ≤ m - k + 1) ∧
      (∀ p, IsMonoPath (orientColour T) false p → p.length ≤ k + 1) := by
  obtain ⟨T, h1, h2, h3, h4⟩ := cupCap_tight (m - k) k
  have hk : (k : ℕ) ≤ m := Nat.lt_succ_iff.1 k.isLt
  have hC : m.choose k = (m - k + k).choose (m - k) := by
    rw [Nat.sub_add_cancel hk, Nat.choose_symm hk]
  have hc : StrictMono (Fin.cast hC) := fun x y h => (Fin.cast_lt_cast hC).2 h
  refine ⟨T ∘ Fin.cast hC, h1.comp hc, fun x y z hxy hxz hyz =>
      h2 _ _ _ (hc.injective.ne hxy) (hc.injective.ne hxz) (hc.injective.ne hyz),
    fun p hp => ?_, fun p hp => ?_⟩
  · simpa using h3 (p.map (Fin.cast hC)) ((isMonoPath_map_iff hc).2 hp)
  · simpa using h4 (p.map (Fin.cast hC)) ((isMonoPath_map_iff hc).2 hp)

section Counting

variable {m : ℕ} (T : ∀ k : Fin (m + 1), Fin (m.choose k) → ℝ × ℝ) (Q : Idx m → ℝ × ℝ)

/-- The properties of the construction used in the counting. -/
structure Layout : Prop where
  /-- blocks sorted by `x` -/
  q1 : ∀ p q : Idx m, p.1 < q.1 → (Q p).1 < (Q q).1
  /-- two points of a block and a later point: negative -/
  q2 : ∀ p q r : Idx m, p.1 = q.1 → (Q p).1 < (Q q).1 → q.1 < r.1 → det3 (Q p) (Q q) (Q r) < 0
  /-- a point and two points of a later block: positive -/
  q3 : ∀ p q r : Idx m, p.1 < q.1 → q.1 = r.1 → (Q q).1 < (Q r).1 → 0 < det3 (Q p) (Q q) (Q r)
  /-- three blocks: positive -/
  q4 : ∀ p q r : Idx m, p.1 < q.1 → q.1 < r.1 → 0 < det3 (Q p) (Q q) (Q r)
  /-- inside a block: translated `T k` -/
  q5 : ∀ k i j l, det3 (Q ⟨k, i⟩) (Q ⟨k, j⟩) (Q ⟨k, l⟩) = det3 (T k i) (T k j) (T k l)
  q6 : ∀ k i j, (Q ⟨k, i⟩).1 < (Q ⟨k, j⟩).1 ↔ i < j

variable {T Q}

lemma Layout.x_injective (hL : Layout T Q) : Function.Injective fun p => (Q p).1 := by
  rintro ⟨k, i⟩ ⟨k', j⟩ h
  simp only at h
  rcases lt_trichotomy k k' with hk | rfl | hk
  · exact absurd h (hL.q1 ⟨k, i⟩ ⟨k', j⟩ hk).ne
  · rcases lt_trichotomy i j with hij | rfl | hij
    · exact absurd h ((hL.q6 k i j).2 hij).ne
    · rfl
    · exact absurd h ((hL.q6 k j i).2 hij).ne'
  · exact absurd h (hL.q1 ⟨k', j⟩ ⟨k, i⟩ hk).ne'

lemma Layout.block_le (hL : Layout T Q) {p q : Idx m} (h : (Q p).1 < (Q q).1) : p.1 ≤ q.1 :=
  not_lt.1 fun h' => lt_asymm h (hL.q1 q p h')

/-- General position along `x`. -/
lemma Layout.gp (hL : Layout T Q) (hT : ∀ k, Nondegenerate (T k)) {p q r : Idx m}
    (hpq : (Q p).1 < (Q q).1) (hqr : (Q q).1 < (Q r).1) : det3 (Q p) (Q q) (Q r) ≠ 0 := by
  rcases (hL.block_le hpq).lt_or_eq with h1 | h1 <;>
    rcases (hL.block_le hqr).lt_or_eq with h2 | h2
  · exact (hL.q4 p q r h1 h2).ne'
  · exact (hL.q3 p q r h1 h2 hqr).ne'
  · exact (hL.q2 p q r h1 hpq h2).ne
  · obtain ⟨k, i⟩ := p
    obtain ⟨k', j⟩ := q
    obtain ⟨k'', l⟩ := r
    simp only at h1 h2
    subst h1 h2
    rw [hL.q5]
    have hij := (hL.q6 k i j).1 hpq
    have hjl := (hL.q6 k j l).1 hqr
    have := hT k i j l hij.ne (hij.trans hjl).ne hjl.ne
    simpa [orient] using this

/-- A set of points of one block with all triples (sorted by `x`) of orientation `b` gives a
monotone path of colour `b` of the block. -/
lemma Layout.block_bound (hL : Layout T Q) (k : Fin (m + 1)) (b : Bool) (A : Finset (Idx m))
    (hA : ∀ a ∈ A, a.1 = k)
    (hdet : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, (Q x).1 < (Q y).1 → (Q y).1 < (Q z).1 →
      0 < (if b then 1 else -1) * det3 (Q x) (Q y) (Q z)) :
    ∃ p, IsMonoPath (orientColour (T k)) b p ∧ p.length = A.card := by
  classical
  set A' := (Finset.univ : Finset (Fin (m.choose k))).filter (fun j => (⟨k, j⟩ : Idx m) ∈ A)
  have hAA : A = A'.image (Sigma.mk k) := by
    ext ⟨k', j⟩
    constructor
    · intro h
      obtain rfl : k' = k := hA _ h
      exact Finset.mem_image.2 ⟨j, by simp [A', h], rfl⟩
    · intro h
      obtain ⟨j', hj', e⟩ := Finset.mem_image.1 h
      rw [← e]; simpa [A'] using hj'
  have hcard : A.card = A'.card := by
    rw [hAA, Finset.card_image_of_injective _ sigma_mk_injective]
  refine ⟨A'.sort, ⟨(Finset.sortedLT_sort A').isChain, fun i hi => ?_⟩, by simp [hcard]⟩
  have hs := fun i j (hij : i < j) (hj : j < A'.sort.length) =>
    getElem_lt_of_isChain (Finset.sortedLT_sort A').isChain hij hj
  have mem : ∀ i (h : i < A'.sort.length), (⟨k, A'.sort[i]⟩ : Idx m) ∈ A := fun i h => by
    have := (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem h)
    simpa [A'] using this
  have h := hdet _ (mem i (by omega)) _ (mem (i + 1) (by omega)) _ (mem (i + 2) hi)
    ((hL.q6 k _ _).2 (hs i (i + 1) (by omega) (by omega)))
    ((hL.q6 k _ _).2 (hs (i + 1) (i + 2) (by omega) hi))
  rw [hL.q5] at h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_pos] at h
    rw [← Bool.not_eq_true, orientColour_eq_true]
    exact not_lt.2 h.le
  · simp only [↓reduceIte, one_mul] at h
    exact (orientColour_eq_true _ _ _ _).2 h

/-- **Counting**: a set in convex position has at most `m + 1` points. -/
theorem Layout.card_le (hL : Layout T Q) (hT2 : ∀ k, Nondegenerate (T k))
    (hT3 : ∀ k p, IsMonoPath (orientColour (T k)) true p → p.length ≤ m - k + 1)
    (hT4 : ∀ k p, IsMonoPath (orientColour (T k)) false p → p.length ≤ k + 1)
    (C : Finset (Idx m))
    (hnt : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ w ∈ C, w ≠ x → w ≠ y → w ≠ z →
      ¬ InTriangle (Q x) (Q y) (Q z) (Q w)) :
    C.card ≤ m + 1 := by
  classical
  by_contra hC
  push Not at hC
  have hne : C.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨f, hf, hfmin⟩ := C.exists_min_image (fun c => (Q c).1) hne
  obtain ⟨g, hg, hgmax⟩ := C.exists_max_image (fun c => (Q c).1) hne
  have xinj := hL.x_injective
  have hfg : f ≠ g := by
    intro e
    subst e
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < C.card)
    have := le_antisymm (hgmax x hx) (hfmin x hx)
    have := le_antisymm (hgmax y hy) (hfmin y hy)
    exact hxy (xinj (by simp only; linarith))
  have hxfg : (Q f).1 < (Q g).1 := lt_of_le_of_ne (hfmin g hg) (fun e => hfg (xinj e))
  -- the set `S` of the points
  set S : Set (ℝ × ℝ) := Q '' C
  have hgpS : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x.1 < y.1 → y.1 < z.1 → det3 x y z ≠ 0 := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ _ ⟨z, -, rfl⟩ h1 h2
    exact hL.gp hT2 h1 h2
  have hntS : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, w ≠ x → w ≠ y → w ≠ z →
      ¬ InTriangle x y z w := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h1 h2 h3
    exact hnt x hx y hy z hz w hw (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))
      (fun e => h3 (by rw [e]))
  -- cups below `fg`, caps above
  have chain : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C,
      0 ≤ ε * det3 (Q f) (Q a) (Q g) → 0 ≤ ε * det3 (Q f) (Q b) (Q g) →
      0 ≤ ε * det3 (Q f) (Q c) (Q g) → (Q a).1 < (Q b).1 → (Q b).1 < (Q c).1 →
      0 < ε * det3 (Q a) (Q b) (Q c) := by
    intro ε hε a ha b hb c hc hA hB hC hab hbc
    have hfb : (Q f).1 < (Q b).1 := lt_of_le_of_lt (hfmin a ha) hab
    have hbg : (Q b).1 < (Q g).1 := lt_of_lt_of_le hbc (hgmax c hc)
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    refine lower_chain S hε hgpS hntS (Set.mem_image_of_mem Q hf) (Set.mem_image_of_mem Q hg)
      (Set.mem_image_of_mem Q ha) (Set.mem_image_of_mem Q hb) (Set.mem_image_of_mem Q hc)
      (hfmin a ha) hab hbc (hgmax c hc) (fun e => by rw [xinj e]) (fun e => by rw [xinj e])
      hA (lt_of_le_of_ne hB (mul_ne_zero hε0 (hL.gp hT2 hfb hbg)).symm) hC
  have hf0 : det3 (Q f) (Q f) (Q g) = 0 := by simp only [det3_eq]; ring
  have hg0 : det3 (Q f) (Q g) (Q g) = 0 := by simp only [det3_eq]; ring
  -- blocks of the points
  have hblock : ∀ c ∈ C, f.1 ≤ c.1 ∧ c.1 ≤ g.1 := fun c hc =>
    ⟨not_lt.1 fun h => absurd (hfmin c hc) (not_le.2 (hL.q1 c f h)),
      not_lt.1 fun h => absurd (hgmax c hc) (not_le.2 (hL.q1 g c h))⟩
  -- bound for a set of points of one block with all triples of one sign
  have bound : ∀ (k : Fin (m + 1)) (b : Bool) (A : Finset (Idx m)), A ⊆ C → (∀ a ∈ A, a.1 = k) →
      (∀ a ∈ A, 0 ≤ (if b then 1 else -1) * det3 (Q f) (Q a) (Q g)) →
      A.card ≤ if b then m - k + 1 else k + 1 := by
    intro k b A hAC hA hlow
    obtain ⟨p, hp, hlen⟩ := hL.block_bound k b A hA fun x hx y hy z hz h1 h2 =>
      chain _ (by cases b <;> simp) x (hAC hx) y (hAC hy) z (hAC hz) (hlow x hx) (hlow y hy)
        (hlow z hz) h1 h2
    rw [← hlen]
    cases b
    · exact hT4 k p hp
    · exact hT3 k p hp
  rcases (hblock g hg).1.lt_or_eq with hij | hij
  · -- `f` and `g` in different blocks `i < j`
    set CI := C.filter (fun c => c.1 = f.1)
    set CJ := C.filter (fun c => c.1 = g.1)
    set CM := C.filter (fun c => f.1 < c.1 ∧ c.1 < g.1)
    have hsub : C ⊆ CI ∪ CJ ∪ CM := by
      intro c hc
      obtain ⟨h1, h2⟩ := hblock c hc
      simp only [Finset.mem_union, Finset.mem_filter, CI, CJ, CM]
      rcases h1.lt_or_eq with h1 | h1
      · rcases h2.lt_or_eq with h2 | h2
        · exact Or.inr ⟨hc, h1, h2⟩
        · exact Or.inl (Or.inr ⟨hc, h2⟩)
      · exact Or.inl (Or.inl ⟨hc, h1.symm⟩)
    -- block `i`: a cap
    have hCI : CI.card ≤ f.1 + 1 := by
      have := bound f.1 false CI (Finset.filter_subset _ _) (fun a ha => (Finset.mem_filter.1 ha).2)
        (fun a ha => by
          obtain ⟨haC, hai⟩ := Finset.mem_filter.1 ha
          simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_nonneg]
          by_cases e : a = f
          · rw [e, hf0]
          · exact (hL.q2 f a g hai.symm (lt_of_le_of_ne (hfmin a haC) (fun h => e (xinj h).symm))
              (hai ▸ hij)).le)
      simpa using this
    -- block `j`: a cup
    have hCJ : CJ.card ≤ m - g.1 + 1 := by
      have := bound g.1 true CJ (Finset.filter_subset _ _) (fun a ha => (Finset.mem_filter.1 ha).2)
        (fun a ha => by
          obtain ⟨haC, haj⟩ := Finset.mem_filter.1 ha
          simp only [↓reduceIte, one_mul]
          by_cases e : a = g
          · rw [e, hg0]
          · exact (hL.q3 f a g (haj ▸ hij) haj
              (lt_of_le_of_ne (hgmax a haC) (fun h => e (xinj h)))).le)
      simpa using this
    -- blocks strictly between: at most one point each
    have hCM : CM.card ≤ (Finset.Ioo f.1 g.1).card := by
      refine Finset.card_le_card_of_injOn (fun c => c.1) (fun c hc => ?_) ?_
      · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hc
        exact Finset.mem_Ioo.2 ⟨h1, h2⟩
      · intro c hc c' hc' e
        obtain ⟨hcC, h1, h2⟩ := Finset.mem_filter.1 hc
        obtain ⟨hcC', h1', h2'⟩ := Finset.mem_filter.1 hc'
        simp only at e
        by_contra hne
        have low : ∀ d ∈ C, f.1 < d.1 → d.1 < g.1 → 0 ≤ 1 * det3 (Q f) (Q d) (Q g) :=
          fun d _ h1 h2 => by rw [one_mul]; exact (hL.q4 f d g h1 h2).le
        rcases lt_or_gt_of_ne (fun h => hne (xinj h)) with hlt | hlt
        · have h3 := chain 1 (Or.inl rfl) c hcC c' hcC' g hg (low c hcC h1 h2)
            (low c' hcC' h1' h2') (by rw [hg0, mul_zero]) hlt (hL.q1 c' g h2')
          have h4 := hL.q2 c c' g e hlt h2'
          linarith
        · have h3 := chain 1 (Or.inl rfl) c' hcC' c hcC g hg (low c' hcC' h1' h2')
            (low c hcC h1 h2) (by rw [hg0, mul_zero]) hlt (hL.q1 c g h2)
          have h4 := hL.q2 c' c g e.symm hlt h2
          linarith
    have := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [Fin.card_Ioo] at hCM
    have hj : (g.1 : ℕ) ≤ m := Nat.lt_succ_iff.1 g.1.isLt
    have hij' : (f.1 : ℕ) < g.1 := hij
    omega
  · -- all points in one block
    set L := C.filter (fun c => 0 ≤ 1 * det3 (Q f) (Q c) (Q g))
    set U := C.filter (fun c => 0 ≤ (-1) * det3 (Q f) (Q c) (Q g))
    have hL' : L.card ≤ m - f.1 + 1 := by
      simpa using bound f.1 true L (Finset.filter_subset _ _)
        (fun a ha => le_antisymm ((hblock a (Finset.mem_filter.1 ha).1).2.trans hij.symm.le)
          (hblock a (Finset.mem_filter.1 ha).1).1)
        (fun a ha => by simpa using (Finset.mem_filter.1 ha).2)
    have hU' : U.card ≤ f.1 + 1 := by
      simpa using bound f.1 false U (Finset.filter_subset _ _)
        (fun a ha => le_antisymm ((hblock a (Finset.mem_filter.1 ha).1).2.trans hij.symm.le)
          (hblock a (Finset.mem_filter.1 ha).1).1)
        (fun a ha => by simpa using (Finset.mem_filter.1 ha).2)
    have hsub : C ⊆ L ∪ U := by
      intro c hc
      simp only [Finset.mem_union, Finset.mem_filter, L, U, one_mul, neg_mul, neg_nonneg]
      rcases le_total 0 (det3 (Q f) (Q c) (Q g)) with h | h
      · exact Or.inl ⟨hc, h⟩
      · exact Or.inr ⟨hc, h⟩
    have hint : ({f, g} : Finset (Idx m)) ⊆ L ∩ U := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;>
        simp [L, U, Finset.mem_inter, Finset.mem_filter, hf, hg, hf0, hg0]
    have h1 := Finset.card_union_add_card_inter L U
    have h2 := Finset.card_le_card hint
    rw [Finset.card_pair hfg] at h2
    have h3 := Finset.card_le_card hsub
    have hj : (f.1 : ℕ) ≤ m := Nat.lt_succ_iff.1 f.1.isLt
    omega

end Counting

/-! ### The placement -/

section Placement

variable {m : ℕ} (T : ∀ k : Fin (m + 1), Fin (m.choose k) → ℝ × ℝ)

/-- The heights of the blocks: convex and decreasing on `0, …, m`. -/
def height (m : ℕ) (k : ℕ) : ℝ := (k : ℝ) * k - 2 * (m + 2) * k

lemma height_lt {m a b : ℕ} (hab : a < b) (hb : b ≤ m) : height m b < height m a := by
  have h1 : (a : ℝ) < b := by exact_mod_cast hab
  have h2 : (b : ℝ) ≤ m := by exact_mod_cast hb
  have h3 : (0 : ℝ) ≤ a := by positivity
  unfold height
  nlinarith

/-- The macro position of a point: `x` shifted by `k D`, height `H(k)`. -/
def macroPt (D : ℝ) (p : Idx m) : ℝ × ℝ := ((T p.1 p.2).1 + ((p.1 : ℕ) : ℝ) * D, height m p.1)

/-- The points of the construction. -/
def esPt (D Y : ℝ) (p : Idx m) : ℝ × ℝ :=
  ((T p.1 p.2).1 + ((p.1 : ℕ) : ℝ) * D, (T p.1 p.2).2 + Y * height m p.1)

lemma det3_esPt (D Y : ℝ) (p q r : Idx m) :
    det3 (esPt T D Y p) (esPt T D Y q) (esPt T D Y r) =
      det3 (esPt T D 0 p) (esPt T D 0 q) (esPt T D 0 r) +
        Y * det3 (macroPt T D p) (macroPt T D q) (macroPt T D r) := by
  simp only [esPt, macroPt, det3_eq]; ring

lemma exists_D :
    ∃ D : ℝ, (∀ p q : Idx m, p.1 < q.1 → (macroPt T D p).1 < (macroPt T D q).1) ∧
      (∀ p q r : Idx m, p.1 < q.1 → q.1 < r.1 →
        0 < det3 (macroPt T D p) (macroPt T D q) (macroPt T D r)) := by
  have hD1 : ∀ᶠ D in atTop, ∀ p q : Idx m, p.1 < q.1 →
      (macroPt T D p).1 < (macroPt T D q).1 := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases h : p.1 < q.1
    · have hB : (0 : ℝ) < (q.1 : ℝ) - p.1 := by
        have : ((p.1 : ℕ) : ℝ) < (q.1 : ℕ) := by exact_mod_cast h
        linarith
      exact (eventually_pos ((T q.1 q.2).1 - (T p.1 p.2).1) _ hB).mono fun D hD _ => by
        simp only [macroPt]; nlinarith
    · exact Eventually.of_forall fun D h' => absurd h' h
  have hD2 : ∀ᶠ D in atTop, ∀ p q r : Idx m, p.1 < q.1 → q.1 < r.1 →
      0 < det3 (macroPt T D p) (macroPt T D q) (macroPt T D r) := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => eventually_all.2 fun r => ?_
    by_cases h : p.1 < q.1 ∧ q.1 < r.1
    · set a : ℝ := ((p.1 : ℕ) : ℝ)
      set b : ℝ := ((q.1 : ℕ) : ℝ)
      set c : ℝ := ((r.1 : ℕ) : ℝ)
      have hab : a < b := Nat.cast_lt.2 h.1
      have hbc : b < c := Nat.cast_lt.2 h.2
      have hB : 0 < (b - a) * (c - a) * (c - b) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      refine (eventually_pos (((T q.1 q.2).1 - (T p.1 p.2).1) * (height m r.1 - height m p.1) -
          (height m q.1 - height m p.1) * ((T r.1 r.2).1 - (T p.1 p.2).1)) _ hB).mono
        fun D hD _ _ => ?_
      have e : det3 (macroPt T D p) (macroPt T D q) (macroPt T D r) =
          ((T q.1 q.2).1 - (T p.1 p.2).1) * (height m r.1 - height m p.1) -
            (height m q.1 - height m p.1) * ((T r.1 r.2).1 - (T p.1 p.2).1) +
          D * ((b - a) * (c - a) * (c - b)) := by
        simp only [macroPt, det3_eq, height, a, b, c]; ring
      rw [e]; exact hD
    · exact Eventually.of_forall fun D h1 h2 => absurd ⟨h1, h2⟩ h
  exact (hD1.and hD2).exists

/-- The construction satisfies the layout properties for `D` from `exists_D` and large `Y`. -/
lemma exists_layout (hT : ∀ k, StrictMono fun i => (T k i).1) :
    ∃ Q : Idx m → ℝ × ℝ, Layout T Q := by
  obtain ⟨D, hD1, hD2⟩ := exists_D T
  have hx : ∀ Y p, (esPt T D Y p).1 = (macroPt T D p).1 := fun _ _ => rfl
  have hHlt : ∀ p q : Idx m, p.1 < q.1 → height m q.1 < height m p.1 := fun p q h =>
    height_lt h (Nat.lt_succ_iff.1 q.1.isLt)
  have ev : ∀ (p q r : Idx m) (B : ℝ), 0 < B →
      det3 (macroPt T D p) (macroPt T D q) (macroPt T D r) = B →
      ∀ᶠ Y in atTop, 0 < det3 (esPt T D Y p) (esPt T D Y q) (esPt T D Y r) := fun p q r B hB e =>
    (eventually_pos (det3 (esPt T D 0 p) (esPt T D 0 q) (esPt T D 0 r)) B hB).mono fun Y hY => by
      rw [det3_esPt, e]; exact hY
  have ev' : ∀ (p q r : Idx m) (B : ℝ), 0 < B →
      det3 (macroPt T D p) (macroPt T D q) (macroPt T D r) = -B →
      ∀ᶠ Y in atTop, det3 (esPt T D Y p) (esPt T D Y q) (esPt T D Y r) < 0 := fun p q r B hB e =>
    (eventually_pos (-det3 (esPt T D 0 p) (esPt T D 0 q) (esPt T D 0 r)) B hB).mono fun Y hY => by
      rw [det3_esPt, e]; linarith
  have hY2 : ∀ᶠ Y in atTop, ∀ p q r : Idx m, p.1 = q.1 →
      (esPt T D Y p).1 < (esPt T D Y q).1 → q.1 < r.1 →
      det3 (esPt T D Y p) (esPt T D Y q) (esPt T D Y r) < 0 := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => eventually_all.2 fun r => ?_
    by_cases h : p.1 = q.1 ∧ (macroPt T D p).1 < (macroPt T D q).1 ∧ q.1 < r.1
    · obtain ⟨h1, h2, h3⟩ := h
      have hB : 0 < ((macroPt T D q).1 - (macroPt T D p).1) *
          (height m p.1 - height m r.1) :=
        mul_pos (by linarith) (by linarith [hHlt p r (h1 ▸ h3)])
      refine (ev' p q r _ hB ?_).mono fun Y hY _ _ _ => hY
      have e : height m q.1 = height m p.1 := by rw [h1]
      simp only [det3_eq, macroPt, e] at *; ring
    · exact Eventually.of_forall fun Y h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  have hY3 : ∀ᶠ Y in atTop, ∀ p q r : Idx m, p.1 < q.1 → q.1 = r.1 →
      (esPt T D Y q).1 < (esPt T D Y r).1 →
      0 < det3 (esPt T D Y p) (esPt T D Y q) (esPt T D Y r) := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => eventually_all.2 fun r => ?_
    by_cases h : p.1 < q.1 ∧ q.1 = r.1 ∧ (macroPt T D q).1 < (macroPt T D r).1
    · obtain ⟨h1, h2, h3⟩ := h
      have hB : 0 < (height m p.1 - height m q.1) *
          ((macroPt T D r).1 - (macroPt T D q).1) :=
        mul_pos (by linarith [hHlt p q h1]) (by linarith)
      refine (ev p q r _ hB ?_).mono fun Y hY _ _ _ => hY
      have e : height m r.1 = height m q.1 := by rw [h2]
      simp only [det3_eq, macroPt, e] at *; ring
    · exact Eventually.of_forall fun Y h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  have hY4 : ∀ᶠ Y in atTop, ∀ p q r : Idx m, p.1 < q.1 → q.1 < r.1 →
      0 < det3 (esPt T D Y p) (esPt T D Y q) (esPt T D Y r) := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => eventually_all.2 fun r => ?_
    by_cases h : p.1 < q.1 ∧ q.1 < r.1
    · exact (ev p q r _ (hD2 p q r h.1 h.2) rfl).mono fun Y hY _ _ => hY
    · exact Eventually.of_forall fun Y h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨Y, h2, h3, h4⟩ := (hY2.and (hY3.and hY4)).exists
  refine ⟨esPt T D Y, ⟨fun p q h => by rw [hx, hx]; exact hD1 p q h, h2, h3, h4,
    fun k i j l => ?_, fun k i j => ?_⟩⟩
  · have e : ∀ i, esPt T D Y ⟨k, i⟩ = T k i + (((k : ℕ) : ℝ) * D, Y * height m k) :=
      fun i => Prod.ext rfl rfl
    rw [e, e, e, det3_add]
  · show (T k i).1 + ((k : ℕ) : ℝ) * D < (T k j).1 + ((k : ℕ) : ℝ) * D ↔ i < j
    rw [add_lt_add_iff_right]
    exact (hT k).lt_iff_lt

end Placement

/-- **Erdős–Szekeres lower bound** (1961): for every `n ≥ 2` there is a set of `2^(n-2)` points in
general position in the plane without `n` points in convex position. -/
theorem erdosSzekeres_lower (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : Fin (2 ^ (n - 2)) → ℝ × ℝ, Nondegenerate P ∧
      ∀ g : Fin n → Fin (2 ^ (n - 2)), Function.Injective g → ¬ ConvexIndependent ℝ (P ∘ g) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  show ∃ P : Fin (2 ^ m) → ℝ × ℝ, Nondegenerate P ∧
    ∀ g : Fin (m + 2) → Fin (2 ^ m), Function.Injective g → ¬ ConvexIndependent ℝ (P ∘ g)
  choose T hT1 hT2 hT3 hT4 using exists_blocks m
  obtain ⟨Q, hL⟩ := exists_layout T hT1
  let e := (Fintype.equivFinOfCardEq (card_idx m)).symm
  have xinj := hL.x_injective
  refine ⟨Q ∘ e, ?_, fun g hg hc => ?_⟩
  · -- general position: sort the three points by `x`
    intro a b c hab hac hbc
    have ha := e.injective.ne hab
    have hac' := e.injective.ne hac
    have hbc' := e.injective.ne hbc
    simp only [Function.comp, orient, ne_eq, sign_eq_zero_iff]
    intro h0
    have nx : ∀ {u v : Idx m}, u ≠ v → (Q u).1 ≠ (Q v).1 := fun h e' => h (xinj e')
    rcases lt_or_gt_of_ne (nx ha) with h1 | h1 <;> rcases lt_or_gt_of_ne (nx hac') with h2 | h2 <;>
      rcases lt_or_gt_of_ne (nx hbc') with h3 | h3 <;>
      first
      | (exfalso; linarith)
      | exact hL.gp hT2 h1 h2 (by simp only [det3_eq] at h0 ⊢; linarith)
      | exact hL.gp hT2 h1 h3 (by simp only [det3_eq] at h0 ⊢; linarith)
      | exact hL.gp hT2 h2 h1 (by simp only [det3_eq] at h0 ⊢; linarith)
      | exact hL.gp hT2 h2 h3 (by simp only [det3_eq] at h0 ⊢; linarith)
      | exact hL.gp hT2 h3 h1 (by simp only [det3_eq] at h0 ⊢; linarith)
      | exact hL.gp hT2 h3 h2 (by simp only [det3_eq] at h0 ⊢; linarith)
  · classical
    set C := Finset.univ.image (e ∘ g)
    have hcard : C.card = m + 2 := by
      rw [Finset.card_image_of_injective _ (e.injective.comp hg)]; simp
    have hnt : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ w ∈ C, w ≠ x → w ≠ y → w ≠ z →
        ¬ InTriangle (Q x) (Q y) (Q z) (Q w) := by
      intro x hx y hy z hz w hw h1 h2 h3
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hw
      exact not_inTriangle_of_convexIndependent hc (i := i) (j := j) (k := k) (m := l)
        (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h])) (fun h => h3 (by rw [h]))
    have := hL.card_le hT2 hT3 hT4 C hnt
    omega

end ErdosSzekeres
