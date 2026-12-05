/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Translate.AllowableSig
import Translate.SigChirotope

/-!
# Levels of pseudoline arrangements and `j`-edges

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Sections 4.3 and 6.4. In a simple arrangement of `n` pseudolines given by a
3-signotope `σ` (lines `0, …, n-1` from top to bottom on the left), the **level** `lvl σ a b` of the
crossing of `a` and `b` is the number of lines above it. In the dual reading (points sorted by `x`,
`σ` the orientation of sorted triples) it is the number of points on the negative side of the
directed line `ab`, measured with the alternating sign map `sgn3` of `Translate.SigChirotope`; so
`{a, b}` is a `j`-edge iff its level is `j` or `n - 2 - j`.

The level depends only on `σ`; for every timing (wiring diagram) it is the position `FK.lev` of
the crossing (`lev_eq_lvl`), and in a simple allowable sequence it is the position of the adjacent
transposition that swaps `a` and `b` (`getElem_tw`). This is **Felsner Lemma 4.13** (`j`-edges ↔
transpositions at positions `j` or `n - 2 - j`) in signotope form: `isJEdge_iff_letter`.

**Felsner Prop 6.15** (`card_lvl_lt_le`): at most `k n - C(k+1, 2)` crossings lie on the levels
`0, …, k-1`, and the cyclic arrangement (`σ ≡ +`) attains the bound for all `k`
(`card_lvl_lt_const`). The book proves it with zonotopal tilings (belts of tiles packed into
intervals); here the same packing argument is phrased with the potential
`Σ {labels of the top j+1 lines}`: a crossing of `a < b` on level `j` raises it by `b - a`, so the
widths `b - a` of the crossings on level `j` add up to a number that does not depend on the
arrangement (`sum_width_level`). The book relates the bound to the one of Alon and Győri (*The
number of small semispaces of a finite set of points in the plane*, JCTA 41 (1986)) for `≤ k`-sets;
that bound counts the top and the bottom `k` levels together, so neither statement implies the
other.

**Felsner Thm 6.14** (`card_lvl_eq_le`), the same packing argument for a single level, in the
form "if the `m` smallest widths suffice, at most `m n - C(m+1, 2)` crossings lie on level `k`";
the book's closed form `√(2(k+1)) n - (k+1)` and the asymptotically better bound `O(n k^{1/3})`
(Dey) are not formalized.
-/

open Finset

namespace Translate.Allowable

open Pca.Great.Sig Pca.FlipGraph.PL.FK

variable {n : ℕ}

/-! ## The level of a crossing -/

/-- The **level** of the crossing of `a` and `b`: the number of `z` with `sgn3 σ a b z = -1`. For
`a < b` these are the lines above the crossing; dually, the points on the negative side of the
directed line `ab`. -/
def lvl (σ : Finset (Fin n) → Bool) (a b : Fin n) : ℕ :=
  (univ.filter fun z => sgn3 σ a b z = -1).card

lemma bsign_eq_neg_one {b : Bool} : bsign b = -1 ↔ b = false := by
  cases b <;> simp [bsign]

lemma neg_bsign_eq_neg_one {b : Bool} : -bsign b = -1 ↔ b = true := by
  cases b <;> simp [bsign]

/-- In a wiring diagram the line `y` is above the crossing of `a < b` iff `sgn3 σ a b y = -1`. -/
lemma above_iff_sgn3 {σ : Finset (Fin n) → Bool} {t : Fin n → Fin n → ℕ} (ht : IsTiming σ t)
    {a b : Fin n} (hab : a < b) (y : Fin n) : Above t (t a b) y a ↔ sgn3 σ a b y = -1 := by
  have hs := ht.symm
  rcases lt_trichotomy y a with hya | hya | hay
  · rw [show sgn3 σ a b y = sgn3 σ y a b from sgn3_rot σ y a b, sgn3_of_lt σ hya hab,
      bsign_eq_neg_one, ht.sign y a b hya hab]
    have hm := ht.mono y a b hya hab
    unfold Mono3 at hm
    unfold Above
    rw [hs a y]
    simp only [decide_eq_false_iff_not]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · omega
      · exact absurd hya (not_lt.2 h.le)
    · intro h; exact Or.inl ⟨hya, by omega⟩
  · have h0 : sgn3 σ a b y = 0 := by
      by_contra h; exact (sgn3_ne_zero_iff.1 h).2.1 hya.symm
    rw [h0, hya]
    exact ⟨fun h => absurd h (above_irrefl _ _), fun h => absurd h (by decide)⟩
  · rcases lt_trichotomy y b with hyb | hyb | hby
    · rw [show sgn3 σ a b y = -sgn3 σ a y b from sgn3_swap23 σ a y b, sgn3_of_lt σ hay hyb,
        neg_bsign_eq_neg_one, ht.sign a y b hay hyb]
      unfold Above
      simp only [decide_eq_true_eq]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h (not_lt.2 hay.le)
        · exact h
      · intro h; exact Or.inr ⟨hay, h⟩
    · have h0 : sgn3 σ a b y = 0 := by
        by_contra h; exact (sgn3_ne_zero_iff.1 h).2.2 hyb.symm
      rw [h0, hyb]
      constructor
      · unfold Above
        rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd (h.trans hab) (lt_irrefl _)
        · exact absurd h (lt_irrefl _)
      · intro h; exact absurd h (by decide)
    · rw [sgn3_of_lt σ hab hby, bsign_eq_neg_one, ht.sign a b y hab hby]
      have hm := ht.mono a b y hab hby
      unfold Mono3 at hm
      unfold Above
      simp only [decide_eq_false_iff_not]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h (not_lt.2 hay.le)
        · omega
      · intro h; exact Or.inr ⟨hay, by omega⟩

/-- The level `FK.lev` of a crossing in any wiring diagram (timing) of `σ` is `lvl σ`. -/
theorem lev_eq_lvl {σ : Finset (Fin n) → Bool} {t : Fin n → Fin n → ℕ} (ht : IsTiming σ t)
    {a b : Fin n} (hab : a < b) : lev t a b = lvl σ a b := by
  unfold lev pos lvl
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and]
  exact above_iff_sgn3 ht hab y

/-- The two directions of a pair split the other `n - 2` elements. -/
theorem lvl_add_lvl (σ : Finset (Fin n) → Bool) {a b : Fin n} (hab : a ≠ b) :
    lvl σ a b + lvl σ b a = n - 2 := by
  unfold lvl
  rw [← card_union_of_disjoint]
  · have he : (univ.filter fun z => sgn3 σ a b z = -1) ∪ (univ.filter fun z => sgn3 σ b a z = -1)
        = (univ : Finset (Fin n)) \ {a, b} := by
      ext z
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert,
        mem_singleton, not_or, sgn3_swap12 σ a b z]
      constructor
      · rintro (h | h) <;> refine ⟨fun e => ?_, fun e => ?_⟩ <;> subst e <;>
          simp [sgn3, ori_self] at h
      · rintro ⟨h1, h2⟩
        have h0 : sgn3 σ a b z ≠ 0 := sgn3_ne_zero_iff.2 ⟨hab, Ne.symm h1, Ne.symm h2⟩
        generalize sgn3 σ a b z = u at h0 ⊢
        cases u with
        | zero => exact absurd rfl h0
        | neg => decide
        | pos => decide
    rw [he, card_univ_sdiff, Fintype.card_fin, card_pair hab]
  · rw [disjoint_filter]
    intro z _ h1 h2
    rw [sgn3_swap12, h1] at h2
    exact absurd h2 (by decide)

/-- The level only depends on the signs of the sorted triples. -/
theorem lvl_congr {σ τ : Finset (Fin n) → Bool} {t : Fin n → Fin n → ℕ} (ht : IsTiming τ t)
    (he : ∀ a b c : Fin n, a < b → b < c → τ {a, b, c} = σ {a, b, c}) {a b : Fin n} (hab : a < b) :
    lvl σ a b = lvl τ a b := by
  have ht' : IsTiming σ t :=
    ⟨ht.symm, ht.inj, ht.mono, fun a b c h1 h2 => (he a b c h1 h2).symm.trans (ht.sign a b c h1 h2)⟩
  rw [← lev_eq_lvl ht' hab, lev_eq_lvl ht hab]

/-! ## Levels in allowable sequences (Felsner Lemma 4.13) -/

section Word

variable {w : List ℕ}

/-- In a simple allowable sequence whose move times are a timing of `σ`, the move swapping
`x < y` is the adjacent transposition at the position `lvl σ x y`. -/
theorem getElem_tw_of_isTiming {σ : Finset (Fin n) → Bool} (hw : IsAllowable n w)
    (ht : IsTiming σ (tw n w)) {x y : Fin n} (hxy : x < y) :
    w[tw n w x y]? = some (lvl σ x y) := by
  obtain ⟨i, hi, h1, -⟩ := moves_tw hw hxy
  rw [hi, ← h1, wpos_eq_pos hw _ (tw_lt_length hw hxy).le, ← lev_eq_lvl ht hxy]
  rfl

/-- **Felsner Lemma 4.13** (word form): the move of a simple allowable sequence that swaps
`x < y` is the transposition at position `lvl (sigW n w) x y`, the level of the crossing. -/
theorem getElem_tw (hw : IsAllowable n w) {x y : Fin n} (hxy : x < y) :
    w[tw n w x y]? = some (lvl (sigW n w) x y) :=
  getElem_tw_of_isTiming hw (isTiming_tw hw) hxy

/-- `{a, b}` is a **`j`-edge** of `σ`: one of the two sides of the directed pair has exactly `j`
elements (for point sets: one open half-plane of the line `ab` contains exactly `j` points).

The book (Section 4.1) uses directed `k`-edges (exactly `k` points on the left side). The
undirected version is taken on purpose: with directed edges Lemma 4.13 is not a bijection for even
`n` and `j = (n-2)/2`, where a halving pair gives two directed `j`-edges but only one
transposition. For `2k < n` the pairs with `min` side `< k` (`card_le_kEdges`) are exactly the
book's directed `≤ (k-1)`-edges, counted once each. For point sets the two sides are counted
in `isJEdge_ptSig_iff` (`Translate.PointSig`). -/
def IsJEdge (σ : Finset (Fin n) → Bool) (j : ℕ) (a b : Fin n) : Prop :=
  a ≠ b ∧ (lvl σ a b = j ∨ lvl σ b a = j)

/-- **Felsner Lemma 4.13** (signotope form): in a simple allowable sequence the `j`-edges are
exactly the pairs swapped by a transposition at position `j` or `n - 2 - j` (0-based positions;
the book's transpositions `(j+1, j+2)` and `(n-j-1, n-j)`). -/
theorem isJEdge_iff_letter (hw : IsAllowable n w) {x y : Fin n} (hxy : x < y) {j : ℕ}
    (hj : j + 2 ≤ n) :
    IsJEdge (sigW n w) j x y ↔ w[tw n w x y]? = some j ∨ w[tw n w x y]? = some (n - 2 - j) := by
  rw [getElem_tw hw hxy]
  have h := lvl_add_lvl (sigW n w) hxy.ne
  simp only [IsJEdge, ne_eq, hxy.ne, not_false_eq_true, true_and, Option.some.injEq]
  omega

end Word

/-- Every 3-signotope has a simple allowable sequence in which the move swapping `x < y` is at
position `lvl σ x y`. -/
theorem exists_allowable_lvl {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) :
    ∃ w, IsAllowable n w ∧ IsTiming σ (tw n w) ∧
      ∀ x y : Fin n, x < y → w[tw n w x y]? = some (lvl σ x y) := by
  obtain ⟨w, hw, he⟩ := exists_allowable hσ
  have ht := isTiming_tw hw
  have ht' : IsTiming σ (tw n w) :=
    ⟨ht.symm, ht.inj, ht.mono, fun a b c h1 h2 => (he a b c h1 h2).symm.trans (ht.sign a b c h1 h2)⟩
  exact ⟨w, hw, ht', fun x y hxy => getElem_tw_of_isTiming hw ht' hxy⟩

/-! ## The potential of the top lines -/

section Potential

variable {w : List ℕ}

/-- The sum of the labels of the lines at positions `≤ j` after `s` moves. -/
def topSum (n : ℕ) (w : List ℕ) (j s : ℕ) : ℕ :=
  ∑ z : Fin n, if wpos w s z ≤ j then (z : ℕ) else 0

/-- The sum of `b - a` over the pairs `a < b` swapped before time `s` at position `j`. -/
noncomputable def widthSum (n : ℕ) (w : List ℕ) (j s : ℕ) : ℕ :=
  ∑ p ∈ (pairs n).filter (fun p => tw n w p.1 p.2 < s ∧ w[tw n w p.1 p.2]? = some j),
    ((p.2 : ℕ) - p.1)

lemma topSum_step {j s : ℕ} {x y : Fin n} (hxy : x < y)
    (hm : Moves w s x y) :
    topSum n w j (s + 1) + (if w[s]? = some j then (x : ℕ) else 0) =
      topSum n w j s + (if w[s]? = some j then (y : ℕ) else 0) := by
  obtain ⟨i, hi, h1, h2⟩ := hm
  have hpos : ∀ z : Fin n, wpos w (s + 1) z = swapAt i (wpos w s z) := fun z => by
    rw [wpos_succ, hi]; rfl
  have hy : y ∈ univ.erase x := mem_erase.2 ⟨hxy.ne', mem_univ y⟩
  have split : ∀ f : Fin n → ℕ, ∑ z, f z = f x + f y + ∑ z ∈ (univ.erase x).erase y, f z := by
    intro f
    rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ hy, add_assoc]
  unfold topSum
  rw [split, split]
  have hrest : ∑ z ∈ (univ.erase x).erase y, (if wpos w (s + 1) z ≤ j then (z : ℕ) else 0) =
      ∑ z ∈ (univ.erase x).erase y, (if wpos w s z ≤ j then (z : ℕ) else 0) := by
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hzy, hzx⟩ : z ≠ y ∧ z ≠ x := by
      simp only [mem_erase] at hz; exact ⟨hz.1, hz.2.1⟩
    rw [hpos z, swapAt_of_ne (fun e => hzx (Fin.ext (wpos_inj (e.trans h1.symm))))
      (fun e => hzy (Fin.ext (wpos_inj (e.trans h2.symm))))]
  have e1 : swapAt i i = i + 1 := by simp [swapAt]
  have e2 : swapAt i (i + 1) = i := by simp [swapAt]
  rw [hrest, hpos x, hpos y, h1, h2, e1, e2, hi]
  simp only [Option.some.injEq]
  split_ifs <;> omega

/-- **Potential identity**: the label sum of the top `j + 1` lines grows by `b - a` at every
crossing of `a < b` on level `j`. -/
lemma topSum_eq (hw : IsAllowable n w) (j : ℕ) :
    ∀ s, s ≤ w.length → topSum n w j s = topSum n w j 0 + widthSum n w j s
  | 0, _ => by simp [widthSum]
  | s + 1, hs => by
    obtain ⟨x, y, hxy, hm⟩ := exists_moves_at hw (by omega : s < w.length)
    have hst := topSum_step (j := j) hxy hm
    have ih := topSum_eq hw j s (by omega)
    have hts := (moves_iff hw hxy).1 hm
    have hW : widthSum n w j (s + 1) = widthSum n w j s +
        (if w[s]? = some j then ((y : ℕ) - x) else 0) := by
      unfold widthSum
      have hfil : (pairs n).filter (fun p => tw n w p.1 p.2 < s + 1 ∧ w[tw n w p.1 p.2]? = some j)
          = (if w[s]? = some j then {(x, y)} else ∅) ∪
            (pairs n).filter (fun p => tw n w p.1 p.2 < s ∧ w[tw n w p.1 p.2]? = some j) := by
        ext p
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hp, hlt, hj⟩
          rcases Nat.lt_or_ge (tw n w p.1 p.2) s with h | h
          · exact Or.inr ⟨hp, h, hj⟩
          · left
            have he : tw n w p.1 p.2 = tw n w x y := by omega
            obtain ⟨e1, e2⟩ := tw_inj hw (mem_pairs.1 hp) hxy he
            rw [hts, ← he, hj, if_pos rfl, mem_singleton]
            exact Prod.ext e1 e2
        · rintro (h | ⟨hp, hlt, hj⟩)
          · split_ifs at h with hj
            · rw [mem_singleton] at h
              subst h
              refine ⟨mem_pairs.2 hxy, ?_, ?_⟩
              · show tw n w x y < s + 1
                omega
              · show w[tw n w x y]? = some j
                rw [← hts]; exact hj
            · simp at h
          · exact ⟨hp, by omega, hj⟩
      rw [hfil, sum_union]
      · split_ifs <;> simp [add_comm]
      · split_ifs
        · rw [disjoint_singleton_left]
          simp only [mem_filter, not_and]
          intro _ h
          have : tw n w x y < s := h
          omega
        · exact disjoint_empty_left _
    rw [hW]
    have hyx : (x : ℕ) ≤ y := (Fin.lt_def.1 hxy).le
    split_ifs at hst ⊢ with h
    · omega
    · omega

/-- The value of the potential at the end. -/
lemma topSum_final (hw : IsAllowable n w) (j : ℕ) :
    topSum n w j w.length = ∑ z : Fin n, if n - 1 - (z : ℕ) ≤ j then (z : ℕ) else 0 := by
  unfold topSum
  exact sum_congr rfl fun z _ => by rw [hw.final z]

/-- **The packing identity** (the zonotopal-tiling argument of Felsner Section 6.4 in potential
form): the widths `b - a` of the crossings of `a < b` on level `j` add up to a number depending
only on `n` and `j`. -/
theorem sum_width_level (hw : IsAllowable n w) (j : ℕ) :
    widthSum n w j w.length + ∑ z : Fin n, (if (z : ℕ) ≤ j then (z : ℕ) else 0) =
      ∑ z : Fin n, if n - 1 - (z : ℕ) ≤ j then (z : ℕ) else 0 := by
  have h0 : topSum n w j 0 = ∑ z : Fin n, (if (z : ℕ) ≤ j then (z : ℕ) else 0) := rfl
  rw [← topSum_final hw, topSum_eq hw j _ le_rfl, h0]
  omega

end Potential

/-! ## The `≤ k`-levels (Felsner Prop 6.15) -/

/-- The width sum of the crossings on level `j` of a signotope. -/
lemma widthSum_eq {σ : Finset (Fin n) → Bool} {w : List ℕ} (hw : IsAllowable n w)
    (hl : ∀ x y : Fin n, x < y → w[tw n w x y]? = some (lvl σ x y)) (j : ℕ) :
    widthSum n w j w.length =
      ∑ p ∈ (pairs n).filter (fun p => lvl σ p.1 p.2 = j), ((p.2 : ℕ) - p.1) := by
  unfold widthSum
  congr 1
  ext p
  simp only [mem_filter, and_congr_right_iff]
  intro hp
  rw [hl _ _ (mem_pairs.1 hp), Option.some.injEq]
  exact ⟨fun h => h.2, fun h => ⟨tw_lt_length hw (mem_pairs.1 hp), h⟩⟩

/-- The widths of the crossings on a fixed level have the same sum in all arrangements. -/
theorem sum_width_lvl_eq {σ τ : Finset (Fin n) → Bool} (hσ : IsSig σ) (hτ : IsSig τ) (j : ℕ) :
    ∑ p ∈ (pairs n).filter (fun p => lvl σ p.1 p.2 = j), ((p.2 : ℕ) - p.1) =
      ∑ p ∈ (pairs n).filter (fun p => lvl τ p.1 p.2 = j), ((p.2 : ℕ) - p.1) := by
  obtain ⟨w, hw, -, hl⟩ := exists_allowable_lvl hσ
  obtain ⟨v, hv, -, hl'⟩ := exists_allowable_lvl hτ
  have e1 := sum_width_level hw j
  have e2 := sum_width_level hv j
  rw [widthSum_eq hw hl] at e1
  rw [widthSum_eq hv hl'] at e2
  omega

/-- The constant signotope `+` (the cyclic arrangement, e.g. the tangents `y = 2ax - a²` of a
parabola). -/
theorem isSig_const : IsSig (fun _ : Finset (Fin n) => true) := by
  intro _ _ _ _ _ _ _
  simp [AtMostOneChange]

/-- In the cyclic arrangement the crossing of `a < b` has level `b - a - 1`. -/
theorem lvl_const {a b : Fin n} (hab : a < b) :
    lvl (fun _ => true) a b = (b : ℕ) - a - 1 := by
  unfold lvl
  have : (univ.filter fun z => sgn3 (fun _ => true) a b z = -1) = Ioo a b := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_Ioo]
    rcases lt_trichotomy z a with h | rfl | h
    · rw [show sgn3 (fun _ => true) a b z = sgn3 (fun _ => true) z a b from sgn3_rot _ z a b,
        sgn3_of_lt _ h hab]
      simp [bsign, h.not_gt]
    · simp [sgn3, ori_self]
    · rcases lt_trichotomy z b with h' | rfl | h'
      · rw [sgn3_swap23, sgn3_of_lt _ h h']
        simp [bsign, h, h']
      · simp [sgn3, ori_self]
      · rw [sgn3_of_lt _ hab h']
        simp [bsign, h'.not_gt]
  rw [this, Fin.card_Ioo]

/-- If `P` has total weight at most that of `Q = {w ≤ k}`, then `|P| ≤ |Q|`: replacing elements of
weight `> k` by elements of weight `≤ k` only helps (the greedy packing of Felsner's proof). -/
lemma card_le_of_sum_le {α : Type*} [DecidableEq α] {U P : Finset α} (wt : α → ℕ) (k : ℕ)
    (hP : P ⊆ U) (h : ∑ p ∈ P, wt p ≤ ∑ p ∈ U.filter (fun p => wt p ≤ k), wt p) :
    P.card ≤ (U.filter fun p => wt p ≤ k).card := by
  set Q := U.filter fun p => wt p ≤ k
  have hAB : P.filter (· ∈ Q) = Q.filter (· ∈ P) := by
    ext p; simp only [mem_filter]; tauto
  have sP := sum_filter_add_sum_filter_not P (· ∈ Q) wt
  have sQ := sum_filter_add_sum_filter_not Q (· ∈ P) wt
  have cP := card_filter_add_card_filter_not (s := P) (· ∈ Q)
  have cQ := card_filter_add_card_filter_not (s := Q) (· ∈ P)
  rw [hAB] at sP cP
  have h1 : (k + 1) * (P.filter (· ∉ Q)).card ≤ ∑ p ∈ P.filter (· ∉ Q), wt p := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hp' := mem_filter.1 hp
    have : p ∉ Q := hp'.2
    simp only [Q, mem_filter, not_and, not_le] at this
    exact this (hP hp'.1)
  have h2 : ∑ p ∈ Q.filter (· ∉ P), wt p ≤ k * (Q.filter (· ∉ P)).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    exact (mem_filter.1 (mem_filter.1 hp).1).2
  have h3 : (P.filter (· ∉ Q)).card ≤ (Q.filter (· ∉ P)).card := by
    by_contra hc
    rw [not_le] at hc
    have : k * (Q.filter (· ∉ P)).card < (k + 1) * (P.filter (· ∉ Q)).card := by
      calc k * (Q.filter (· ∉ P)).card ≤ k * (P.filter (· ∉ Q)).card :=
            Nat.mul_le_mul_left _ hc.le
        _ < (k + 1) * (P.filter (· ∉ Q)).card := by rw [Nat.add_mul, one_mul]; omega
    omega
  omega

lemma choose_two_mul (m : ℕ) : (m + 1).choose 2 * 2 = (m + 1) * m := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  exact Nat.div_mul_cancel (by rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd)

/-- There are `n - (d + 1)` pairs `a < b` with `b - a = d + 1`. -/
lemma card_width_eq (d : ℕ) :
    ((pairs n).filter fun p => (p.2 : ℕ) - p.1 = d + 1).card = n - (d + 1) := by
  rw [← card_range (n - (d + 1))]
  refine card_bij (fun p _ => (p.1 : ℕ)) (fun p hp => ?_) (fun p hp q hq e => ?_)
    (fun a ha => ?_)
  · simp only [mem_filter, mem_pairs] at hp
    have := p.2.isLt
    rw [mem_range]; omega
  · simp only [mem_filter, mem_pairs] at hp hq
    have e1 : p.1 = q.1 := Fin.ext e
    have e2 : p.2 = q.2 := Fin.ext (by omega)
    exact Prod.ext e1 e2
  · rw [mem_range] at ha
    refine ⟨(⟨a, by omega⟩, ⟨a + (d + 1), by omega⟩), ?_, rfl⟩
    simp only [mem_filter, mem_pairs, Fin.mk_lt_mk]
    omega

/-- So there are `k n - C(k+1, 2)` pairs with `b - a ≤ k`. -/
lemma card_width_le {k : ℕ} (hk : k ≤ n) :
    ((pairs n).filter fun p => (p.2 : ℕ) - p.1 ≤ k).card = k * n - (k + 1).choose 2 := by
  induction k with
  | zero =>
    rw [card_eq_zero.2]
    · simp
    · ext p; simp only [mem_filter, mem_pairs, notMem_empty, iff_false, not_and]
      intro h; have := Fin.lt_def.1 h; omega
  | succ k ih =>
    have hsplit : (pairs n).filter (fun p => (p.2 : ℕ) - p.1 ≤ k + 1) =
        (pairs n).filter (fun p => (p.2 : ℕ) - p.1 ≤ k) ∪
          (pairs n).filter (fun p => (p.2 : ℕ) - p.1 = k + 1) := by
      ext p
      simp only [mem_filter, mem_union, ← and_or_left]
      exact and_congr_right fun _ => by omega
    rw [hsplit, card_union_of_disjoint (disjoint_filter.2 fun p _ h1 h2 => by omega), ih (by omega)]
    have hd := card_width_eq (n := n) k
    rw [hd, Nat.add_mul, one_mul]
    have h1 := choose_two_mul k
    have hC : (k + 1 + 1).choose 2 = (k + 1).choose 1 + (k + 1).choose 2 :=
      Nat.choose_succ_succ (k + 1) 1
    rw [Nat.choose_one_right] at hC
    have h3 : (k + 1) * k ≤ n * k := Nat.mul_le_mul_right _ (by omega)
    have h4 := Nat.mul_comm n k
    omega

/-- In the cyclic arrangement exactly the pairs with `b - a ≤ k` cross below level `k`. -/
lemma filter_lvl_const_lt (k : ℕ) :
    (pairs n).filter (fun p => lvl (fun _ => true) p.1 p.2 < k) =
      (pairs n).filter (fun p => (p.2 : ℕ) - p.1 ≤ k) := by
  ext p
  simp only [mem_filter, and_congr_right_iff]
  intro hp
  rw [lvl_const (mem_pairs.1 hp)]
  have := Fin.lt_def.1 (mem_pairs.1 hp)
  omega

/-- **Felsner Prop 6.15** (related to the `≤ k`-set bound of Alon and Győri): a simple
arrangement of `n` pseudolines has at most `k n - C(k+1, 2)` crossings on the levels `0, …, k-1`
(`k ≤ n`). Here the level counts the lines above the crossing, which is Felsner's level (he numbers
the lines from the bottom; see `sigW`). -/
theorem card_lvl_lt_le {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) {k : ℕ} (hk : k ≤ n) :
    ((pairs n).filter fun p => lvl σ p.1 p.2 < k).card ≤ k * n - (k + 1).choose 2 := by
  rw [← card_width_le hk]
  refine card_le_of_sum_le (fun p : Fin n × Fin n => (p.2 : ℕ) - p.1) k (filter_subset _ _) ?_
  rw [← filter_lvl_const_lt]
  have key : ∀ τ : Finset (Fin n) → Bool,
      ∑ p ∈ (pairs n).filter (fun p => lvl τ p.1 p.2 < k), ((p.2 : ℕ) - p.1) =
        ∑ j ∈ range k, ∑ p ∈ (pairs n).filter (fun p => lvl τ p.1 p.2 = j), ((p.2 : ℕ) - p.1) := by
    intro τ
    rw [← sum_fiberwise_of_maps_to (g := fun p : Fin n × Fin n => lvl τ p.1 p.2) (t := range k)
      (fun p hp => mem_range.2 (mem_filter.1 hp).2)]
    refine sum_congr rfl fun j hj => ?_
    rw [filter_filter]
    congr 1
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨hp, -, h⟩; exact ⟨hp, h⟩
    · rintro ⟨hp, h⟩; exact ⟨hp, h ▸ mem_range.1 hj, h⟩
  rw [key σ, key (fun _ => true)]
  exact (sum_congr rfl fun j _ => sum_width_lvl_eq hσ isSig_const j).le

/-- **Felsner Prop 6.15, tightness**: the cyclic arrangement has exactly `k n - C(k+1, 2)` crossings
on the levels `0, …, k-1`, for every `k ≤ n`. -/
theorem card_lvl_lt_const {k : ℕ} (hk : k ≤ n) :
    ((pairs n).filter fun p => lvl (fun _ => true) p.1 p.2 < k).card = k * n - (k + 1).choose 2 := by
  rw [filter_lvl_const_lt, card_width_le hk]

/-! ## The `k`-level (Felsner Thm 6.14) -/

/-- The total width of the pairs with `b - a ≤ m` is `Σ_{i<m} (i+1)(n-1-i)`. -/
lemma sum_width_le (m : ℕ) :
    ∑ p ∈ (pairs n).filter (fun p => (p.2 : ℕ) - p.1 ≤ m), ((p.2 : ℕ) - p.1) =
      ∑ i ∈ range m, (i + 1) * (n - 1 - i) := by
  induction m with
  | zero =>
    rw [sum_eq_zero fun p hp => by simp only [mem_filter] at hp; omega]
    rfl
  | succ m ih =>
    have hsplit : (pairs n).filter (fun p => (p.2 : ℕ) - p.1 ≤ m + 1) =
        (pairs n).filter (fun p => (p.2 : ℕ) - p.1 ≤ m) ∪
          (pairs n).filter (fun p => (p.2 : ℕ) - p.1 = m + 1) := by
      ext p
      simp only [mem_filter, mem_union, ← and_or_left]
      exact and_congr_right fun _ => by omega
    rw [hsplit, sum_union (disjoint_filter.2 fun p _ h1 h2 => by omega), ih, sum_range_succ,
      sum_congr rfl fun p hp => (mem_filter.1 hp).2, sum_const, card_width_eq, smul_eq_mul,
      mul_comm, show n - (m + 1) = n - 1 - m by omega]

/-- **Felsner Thm 6.14** (packing form): if the widths `1, …, m` of the `m n - C(m+1, 2)`
narrowest pairs add up to at least `(k+1)(n-1-k)`, then at most `m n - C(m+1, 2)` crossings lie on
level `k`. The book derives the bound `√(2(k+1)) n - (k+1)` from this by an estimate; that bound
is asymptotically improved by Dey's `O(n k^{1/3})` (*Improved bounds for planar k-sets and related problems*,
DCG 19 (1998)), which also holds for pseudolines but needs the crossing lemma. -/
theorem card_lvl_eq_le {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) {k m : ℕ} (hm : m ≤ n)
    (h : (k + 1) * (n - 1 - k) ≤ ∑ i ∈ range m, (i + 1) * (n - 1 - i)) :
    ((pairs n).filter fun p => lvl σ p.1 p.2 = k).card ≤ m * n - (m + 1).choose 2 := by
  rw [← card_width_le hm]
  refine card_le_of_sum_le (fun p : Fin n × Fin n => (p.2 : ℕ) - p.1) m (filter_subset _ _) ?_
  rw [sum_width_lvl_eq hσ isSig_const k, sum_width_le]
  refine le_trans (le_of_eq ?_) h
  have e : (pairs n).filter (fun p => lvl (fun _ => true) p.1 p.2 = k) =
      (pairs n).filter (fun p => (p.2 : ℕ) - p.1 = k + 1) := by
    ext p
    simp only [mem_filter, and_congr_right_iff]
    intro hp
    rw [lvl_const (mem_pairs.1 hp)]
    have := Fin.lt_def.1 (mem_pairs.1 hp)
    omega
  rw [e, sum_congr rfl fun p hp => (mem_filter.1 hp).2, sum_const, card_width_eq, smul_eq_mul,
    mul_comm, show n - (k + 1) = n - 1 - k by omega]

end Translate.Allowable
