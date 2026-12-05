/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Translate.AllowableSig

/-!
# Equivalent allowable sequences give the same signotope

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Section 6.1, before Thm 6.3: two allowable sequences are *elementary equivalent* if
one is obtained from the other by interchanging two consecutive moves on disjoint sets of elements,
and *equivalent* if they are connected by elementary equivalences. In a simple allowable sequence
the lines of two consecutive moves `i, j` occupy the positions `{i, i+1}` and `{j, j+1}` at the same
time, so the moves involve disjoint pairs of lines iff `|i - j| ≥ 2`, and elementary equivalence is
the commutation `u i j v ↔ u j i v` of far letters (`Comm`).

Main result, `sigW_eq_iff` (Felsner Thm 6.3, simple case, with marked simple arrangements encoded
by their triangle-sign functions, i.e. by 3-signotopes, Thm 6.16): two simple allowable sequences
have the same triangle-sign function iff they are equivalent. Together with
`isSig_iff_exists_allowable` this is a bijection between equivalence classes of simple allowable
sequences and 3-signotopes.

The direction "same signotope ⇒ equivalent" is the classical fact that any two topological
sortings of an acyclic graph are connected by swaps of adjacent incomparable elements (Felsner,
Section 6.1), here done directly: if the move times disagree, there are two consecutive moves in
the wrong order (`exists_adjacent`); they share no line, since for three lines the order of
their crossings is fixed by the sign (`lt_iff_of_isTiming`), so they commute, and the number of
disagreeing pairs drops.
-/

open Finset

namespace Translate.Allowable

open Pca.Great.Sig Pca.FlipGraph.PL.FK

/-- **Elementary equivalence** of simple allowable sequences (Felsner, Section 6.1):
interchange two consecutive moves at positions that are not adjacent. -/
inductive Comm : List ℕ → List ℕ → Prop
  | swap (u v : List ℕ) (i j : ℕ) (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
      Comm (u ++ i :: j :: v) (u ++ j :: i :: v)

lemma Comm.symm {w w' : List ℕ} (h : Comm w w') : Comm w' w := by
  obtain ⟨u, v, i, j, h⟩ := h
  exact Comm.swap u v j i h.symm

/-! ## Basic facts on swaps -/

lemma swapAt_comm {i j : ℕ} (hf : i + 2 ≤ j ∨ j + 2 ≤ i) (p : ℕ) :
    swapAt i (swapAt j p) = swapAt j (swapAt i p) := by
  unfold swapAt; split_ifs <;> omega

lemma swapAt_eq_far {i j : ℕ} (hf : i + 2 ≤ j ∨ j + 2 ≤ i) (a : ℕ) :
    (swapAt i a = j ↔ a = j) ∧ (swapAt i a = j + 1 ↔ a = j + 1) := by
  unfold swapAt; constructor <;> split_ifs <;> omega

lemma moves_iff_of_getElem? {w : List ℕ} {s i : ℕ} (h : w[s]? = some i) (p q : ℕ) :
    Moves w s p q ↔ wpos w s p = i ∧ wpos w s q = i + 1 := by
  unfold Moves; rw [h]; simp only [Option.some.injEq, exists_eq_left']

lemma wpos_succ_of_moves {w : List ℕ} {s i p q : ℕ} (h : w[s]? = some i) (hm : Moves w s p q) :
    wpos w (s + 1) p = i + 1 ∧ wpos w (s + 1) q = i := by
  rw [moves_iff_of_getElem? h] at hm
  rw [wpos_succ, wpos_succ, h, hm.1, hm.2]
  simp [stepAt, swapAt]

lemma tw_self {n : ℕ} (w : List ℕ) (a : Fin n) : tw n w a a = 0 := by
  classical
  unfold tw
  rw [dif_neg]
  rintro ⟨s, i, -, h1, h2⟩
  rw [min_self, max_self] at *
  omega

/-! ## Commuting two far letters -/

section Comm

variable {u v : List ℕ} {i j : ℕ}

lemma getElem?_comm (s : ℕ) (h1 : s ≠ u.length) (h2 : s ≠ u.length + 1) :
    (u ++ j :: i :: v)[s]? = (u ++ i :: j :: v)[s]? := by
  rcases Nat.lt_or_ge s u.length with h | h
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [List.getElem?_append_right h, List.getElem?_append_right h]
    obtain ⟨m, hm⟩ : ∃ m, s - u.length = m + 2 := ⟨s - u.length - 2, by omega⟩
    rw [hm]
    rfl

lemma getElem?_k : (u ++ i :: j :: v)[u.length]? = some i := by simp

lemma getElem?_k1 : (u ++ i :: j :: v)[u.length + 1]? = some j := by
  rw [List.getElem?_append_right (by omega)]
  simp

lemma wpos_comm_le : ∀ s, s ≤ u.length → ∀ p,
    wpos (u ++ j :: i :: v) s p = wpos (u ++ i :: j :: v) s p
  | 0, _, _ => rfl
  | s + 1, hs, p => by
    rw [wpos_succ, wpos_succ, wpos_comm_le s (by omega) p, getElem?_comm s (by omega) (by omega)]

lemma wpos_comm_ge (hf : i + 2 ≤ j ∨ j + 2 ≤ i) : ∀ m p,
    wpos (u ++ j :: i :: v) (u.length + 2 + m) p = wpos (u ++ i :: j :: v) (u.length + 2 + m) p
  | 0, p => by
    show wpos _ (u.length + 1 + 1) p = wpos _ (u.length + 1 + 1) p
    simp only [wpos_succ, wpos_comm_le u.length le_rfl p, getElem?_k, getElem?_k1, stepAt]
    exact swapAt_comm hf _
  | m + 1, p => by
    show wpos _ (u.length + 2 + m + 1) p = wpos _ (u.length + 2 + m + 1) p
    rw [wpos_succ, wpos_succ, wpos_comm_ge hf m p, getElem?_comm _ (by omega) (by omega)]

/-- Commuting the letters at times `k = |u|` and `k + 1` changes only the state at time `k + 1`. -/
lemma wpos_comm (hf : i + 2 ≤ j ∨ j + 2 ≤ i) {s : ℕ} (hs : s ≠ u.length + 1) (p : ℕ) :
    wpos (u ++ j :: i :: v) s p = wpos (u ++ i :: j :: v) s p := by
  rcases Nat.lt_or_ge u.length s with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, s = u.length + 2 + m := ⟨s - u.length - 2, by omega⟩
    exact wpos_comm_ge hf m p
  · exact wpos_comm_le s h p

/-- The moves of the commuted word are those of the original word with the times `k`, `k + 1`
interchanged (`swapAt k`). -/
lemma moves_comm (hf : i + 2 ≤ j ∨ j + 2 ≤ i) (s p q : ℕ) :
    Moves (u ++ j :: i :: v) s p q ↔ Moves (u ++ i :: j :: v) (swapAt u.length s) p q := by
  have e0 := wpos_comm (u := u) (v := v) hf (s := u.length) (by omega)
  by_cases h0 : s = u.length
  · subst h0
    have : swapAt u.length u.length = u.length + 1 := by simp [swapAt]
    rw [this, moves_iff_of_getElem? getElem?_k, moves_iff_of_getElem? getElem?_k1, e0, e0,
      wpos_succ, wpos_succ, getElem?_k]
    simp only [stepAt]
    rw [(swapAt_eq_far hf _).1, (swapAt_eq_far hf _).2]
  by_cases h1 : s = u.length + 1
  · subst h1
    have : swapAt u.length (u.length + 1) = u.length := by simp [swapAt]
    rw [this, moves_iff_of_getElem? getElem?_k1, moves_iff_of_getElem? getElem?_k,
      wpos_succ, wpos_succ, getElem?_k, e0, e0]
    simp only [stepAt]
    rw [(swapAt_eq_far hf.symm _).1, (swapAt_eq_far hf.symm _).2]
  · rw [swapAt_of_ne h0 h1]
    unfold Moves
    rw [getElem?_comm s h0 h1, wpos_comm hf h1, wpos_comm hf h1]

variable {n : ℕ}

theorem isAllowable_comm (hf : i + 2 ≤ j ∨ j + 2 ≤ i) (hw : IsAllowable n (u ++ i :: j :: v)) :
    IsAllowable n (u ++ j :: i :: v) where
  lt x hx := hw.lt x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
  inc s x y h := hw.inc _ x y ((moves_comm hf s x y).1 h)
  final x := by
    have : (u ++ j :: i :: v).length = (u ++ i :: j :: v).length := by simp
    rw [this, wpos_comm hf (by simp) x]
    exact hw.final x

lemma tw_comm_eq (hf : i + 2 ≤ j ∨ j + 2 ≤ i) (hw : IsAllowable n (u ++ i :: j :: v)) {x y : Fin n}
    (hxy : x < y) : tw n (u ++ j :: i :: v) x y = swapAt u.length (tw n (u ++ i :: j :: v) x y) := by
  symm
  apply (moves_iff (isAllowable_comm hf hw) hxy).1
  rw [moves_comm hf, swapAt_swapAt]
  exact moves_tw hw hxy

/-- A line takes part in at most one of two consecutive moves at far positions. -/
lemma not_shared (hf : i + 2 ≤ j ∨ j + 2 ≤ i) (hw : IsAllowable n (u ++ i :: j :: v))
    {a b c : Fin n} (hab : a < b) (hac : a < c) :
    ¬ (tw n (u ++ i :: j :: v) a b = u.length ∧ tw n (u ++ i :: j :: v) a c = u.length + 1) := by
  rintro ⟨h1, h2⟩
  have m1 := moves_tw hw hab
  have m2 := moves_tw hw hac
  rw [h1] at m1
  rw [h2] at m2
  have p1 := (wpos_succ_of_moves getElem?_k m1).1
  have p2 := ((moves_iff_of_getElem? getElem?_k1 _ _).1 m2).1
  omega

/-- Elementary equivalence preserves the triangle-sign function. -/
theorem sigW_comm (hf : i + 2 ≤ j ∨ j + 2 ≤ i) (hw : IsAllowable n (u ++ i :: j :: v)) :
    sigW n (u ++ j :: i :: v) = sigW n (u ++ i :: j :: v) := by
  funext S
  unfold sigW
  rw [decide_eq_decide]
  refine exists_congr fun a => exists_congr fun b => exists_congr fun c => ?_
  refine ⟨fun ⟨hab, hbc, hS, h⟩ => ⟨hab, hbc, hS, ?_⟩, fun ⟨hab, hbc, hS, h⟩ => ⟨hab, hbc, hS, ?_⟩⟩
  all_goals
    have hac := hab.trans hbc
    have n1 := not_shared hf hw hab hac
    have n2 := not_shared hf hw hac hab
    have ne := fun h => hbc.ne ((tw_inj hw hab hac h).2)
    rw [tw_comm_eq hf hw hab, tw_comm_eq hf hw hac, swapAt_lt_iff] at *
  · omega
  · omega

theorem isAllowable_of_comm {w w' : List ℕ} (h : Comm w w') (hw : IsAllowable n w) :
    IsAllowable n w' := by
  obtain ⟨u, v, i, j, hf⟩ := h
  exact isAllowable_comm hf hw

theorem sigW_eq_of_comm {w w' : List ℕ} (h : Comm w w') (hw : IsAllowable n w) :
    sigW n w' = sigW n w := by
  obtain ⟨u, v, i, j, hf⟩ := h
  exact sigW_comm hf hw

end Comm

/-! ## Same signotope ⇒ equivalent -/

section Converse

variable {n : ℕ}

lemma cmp3 {p₁ p₂ p₃ q₁ q₂ q₃ : ℕ} (m : p₁ < p₂ ∧ p₂ < p₃ ∨ p₃ < p₂ ∧ p₂ < p₁)
    (m' : q₁ < q₂ ∧ q₂ < q₃ ∨ q₃ < q₂ ∧ q₂ < q₁) (h : p₁ < p₂ ↔ q₁ < q₂) :
    (p₁ < p₂ ↔ q₁ < q₂) ∧ (p₁ < p₃ ↔ q₁ < q₃) ∧ (p₂ < p₃ ↔ q₂ < q₃) ∧
      (p₂ < p₁ ↔ q₂ < q₁) ∧ (p₃ < p₁ ↔ q₃ < q₁) ∧ (p₃ < p₂ ↔ q₃ < q₂) := by
  rcases m with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases m' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intro <;> omega
  · have := h.1 h1; omega
  · have := h.2 h3; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intro <;> omega

/-- For three lines, the order of their crossings is determined by the signotope: two timings of
the same signotope order any two crossings that share a line in the same way. -/
lemma lt_iff_of_isTiming {σ : Finset (Fin n) → Bool} {t t' : Fin n → Fin n → ℕ}
    (ht : IsTiming σ t) (ht' : IsTiming σ t') {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : t x y < t x z ↔ t' x y < t' x z := by
  have key : ∀ a b c : Fin n, a < b → b < c → _ := fun a b c hab hbc =>
    cmp3 (ht.mono a b c hab hbc) (ht'.mono a b c hab hbc) (by
      have := (ht.sign a b c hab hbc).symm.trans (ht'.sign a b c hab hbc)
      simpa using this)
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact (key x y z h1 h3).1
  · exact (key x z y h2 h3).2.2.2.1
  · exact absurd (h1.trans h3) (lt_asymm h2)
  · rw [ht.symm x z, ht'.symm x z]
    exact (key z x y h2 h1).2.2.2.2.1
  · rw [ht.symm x y, ht'.symm x y]
    exact (key y x z h1 h2).2.1
  · exact absurd (h3.trans h1) (lt_asymm h2)
  · rw [ht.symm x y, ht'.symm x y, ht.symm x z, ht'.symm x z]
    exact (key y z x h3 h2).2.2.1
  · rw [ht.symm x y, ht'.symm x y, ht.symm x z, ht'.symm x z]
    exact (key z y x h3 h1).2.2.2.2.2

variable {w w' : List ℕ}

/-- The pairs of crossings ordered differently by the two words. -/
noncomputable def disagree (n : ℕ) (w w' : List ℕ) : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (pairs n ×ˢ pairs n).filter fun PQ => tw n w PQ.1.1 PQ.1.2 < tw n w PQ.2.1 PQ.2.2 ∧
    tw n w' PQ.2.1 PQ.2.2 < tw n w' PQ.1.1 PQ.1.2

/-- If two crossings are in different order, then two crossings consecutive in `w` are. -/
lemma exists_adjacent (hw : IsAllowable n w) (hw' : IsAllowable n w') : ∀ d (P Q : Fin n × Fin n),
    P ∈ pairs n → Q ∈ pairs n → tw n w Q.1 Q.2 - tw n w P.1 P.2 ≤ d →
    tw n w P.1 P.2 < tw n w Q.1 Q.2 → tw n w' Q.1 Q.2 < tw n w' P.1 P.2 →
    ∃ X Y : Fin n × Fin n, X.1 < X.2 ∧ Y.1 < Y.2 ∧ tw n w Y.1 Y.2 = tw n w X.1 X.2 + 1 ∧
      tw n w' Y.1 Y.2 < tw n w' X.1 X.2
  | 0, _, _, _, _, hd, h1, _ => by omega
  | d + 1, P, Q, hP, hQ, hd, h1, h2 => by
    have hm : tw n w P.1 P.2 + 1 < w.length := by
      have := tw_lt_length hw (mem_pairs.1 hQ); omega
    obtain ⟨x, y, hxy, hR⟩ := exists_moves_at hw hm
    have eR := (moves_iff hw hxy).1 hR
    have hPne : tw n w' x y ≠ tw n w' P.1 P.2 := fun h => by
      have := tw_inj hw' hxy (mem_pairs.1 hP) h
      rw [this.1, this.2] at eR; omega
    rcases Nat.lt_or_gt_of_ne hPne with h3 | h3
    · exact ⟨P, (x, y), mem_pairs.1 hP, hxy, eR.symm, h3⟩
    · rcases eq_or_ne (tw n w x y) (tw n w Q.1 Q.2) with h4 | h4
      · have := tw_inj hw hxy (mem_pairs.1 hQ) h4
        refine ⟨P, (x, y), mem_pairs.1 hP, hxy, eR.symm, ?_⟩
        simp only [this.1, this.2] at h3 ⊢
        omega
      · exact exists_adjacent hw hw' d (x, y) Q (mem_pairs.2 hxy) hQ (by simp only; omega)
          (by simp only; have := tw_lt_length hw (mem_pairs.1 hQ); omega) (by simp only; omega)

/-- Two consecutive moves that involve four distinct lines are at far positions. -/
lemma far_of_disjoint (hw : IsAllowable n w) {X Y : Fin n × Fin n} (hX : X.1 < X.2)
    (hY : Y.1 < Y.2) {s : ℕ} (e1 : tw n w X.1 X.2 = s) (e2 : tw n w Y.1 Y.2 = s + 1)
    (h11 : X.1 ≠ Y.1) (h12 : X.1 ≠ Y.2) (h21 : X.2 ≠ Y.1) (h22 : X.2 ≠ Y.2) :
    ∃ i j, w[s]? = some i ∧ w[s + 1]? = some j ∧ (i + 2 ≤ j ∨ j + 2 ≤ i) := by
  have m1 := moves_tw hw hX
  have m2 := moves_tw hw hY
  rw [e1] at m1
  rw [e2] at m2
  obtain ⟨i, hi, -⟩ := m1
  obtain ⟨j, hj, -⟩ := m2
  have p1 := wpos_succ_of_moves hi (e1 ▸ moves_tw hw hX)
  have p2 := (moves_iff_of_getElem? hj _ _).1 (e2 ▸ moves_tw hw hY)
  have d : ∀ a b : Fin n, a ≠ b → wpos w (s + 1) a ≠ wpos w (s + 1) b :=
    fun a b h e => h (Fin.ext (wpos_inj e))
  have := d _ _ h11; have := d _ _ h12; have := d _ _ h21; have := d _ _ h22
  exact ⟨i, j, hi, hj, by omega⟩

lemma tw_eq_card (hw : IsAllowable n w) {a b : Fin n} (hab : a < b) :
    ((pairs n).filter fun Q => tw n w Q.1 Q.2 < tw n w a b).card = tw n w a b := by
  have hinj : Set.InjOn (fun p : Fin n × Fin n => tw n w p.1 p.2)
      ((pairs n).filter fun Q => tw n w Q.1 Q.2 < tw n w a b) := by
    intro p hp q hq h
    obtain ⟨h1, h2⟩ := tw_inj hw (mem_pairs.1 (mem_filter.1 hp).1) (mem_pairs.1 (mem_filter.1 hq).1) h
    exact Prod.ext h1 h2
  rw [← card_image_of_injOn hinj]
  conv_rhs => rw [← card_range (tw n w a b)]
  congr 1
  ext m
  simp only [mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨p, ⟨-, h⟩, rfl⟩; exact h
  · intro hm
    have := tw_lt_length hw hab
    obtain ⟨x, y, hxy, hR⟩ := exists_moves_at hw (show m < w.length by omega)
    have e := (moves_iff hw hxy).1 hR
    exact ⟨(x, y), ⟨mem_pairs.2 hxy, by simp only; omega⟩, by simp only; omega⟩

/-- An allowable word is determined by its move times. -/
lemma eq_of_tw_eq (hw : IsAllowable n w) (hw' : IsAllowable n w')
    (h : ∀ a b : Fin n, a < b → tw n w a b = tw n w' a b) : w = w' := by
  have ht : tw n w = tw n w' := by
    funext a b
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact h a b hab
    · rw [tw_self, tw_self]
    · rw [tw_comm, tw_comm (w := w'), h b a hab]
  have hl : w.length = w'.length := by rw [length_eq_card hw, length_eq_card hw']
  apply List.ext_getElem? fun s => ?_
  rcases Nat.lt_or_ge s w.length with hs | hs
  · obtain ⟨x, y, hxy, hm⟩ := exists_moves_at hw hs
    have hm' : Moves w' s x y := by
      rw [moves_iff hw' hxy, ← ht]; exact (moves_iff hw hxy).1 hm
    obtain ⟨i, hi, h1, -⟩ := hm
    obtain ⟨i', hi', h1', -⟩ := hm'
    rw [hi, hi', ← h1, ← h1', wpos_eq_pos hw s hs.le, wpos_eq_pos hw' s (by omega), ht]
  · rw [List.getElem?_eq_none hs, List.getElem?_eq_none (by omega)]

lemma exists_decomp {s i j : ℕ} (hi : w[s]? = some i) (hj : w[s + 1]? = some j) :
    ∃ u v, w = u ++ i :: j :: v ∧ u.length = s := by
  obtain ⟨hs1, hj'⟩ := List.getElem?_eq_some_iff.1 hj
  obtain ⟨hs, hi'⟩ := List.getElem?_eq_some_iff.1 hi
  refine ⟨w.take s, w.drop (s + 2), ?_, by simp; omega⟩
  conv_lhs => rw [← List.take_append_drop s w]
  rw [List.drop_eq_getElem_cons hs, List.drop_eq_getElem_cons hs1, hi', hj']

/-- Same triangle-sign function ⇒ equivalent, by induction on the number of disagreements. -/
theorem comm_of_sigW_eq (hw' : IsAllowable n w') : ∀ d (w : List ℕ), IsAllowable n w →
    sigW n w = sigW n w' → (disagree n w w').card ≤ d → Relation.ReflTransGen Comm w w'
  | 0, w, hw, _, hd => by
    have h0 : ∀ P ∈ pairs n, ∀ Q ∈ pairs n, tw n w P.1 P.2 < tw n w Q.1 Q.2 →
        tw n w' P.1 P.2 < tw n w' Q.1 Q.2 := by
      intro P hP Q hQ h
      by_contra h'
      have hmem : (P, Q) ∈ disagree n w w' := by
        refine mem_filter.2 ⟨mem_product.2 ⟨hP, hQ⟩, h, ?_⟩
        rcases (not_lt.1 h').lt_or_eq with h'' | h''
        · exact h''
        · obtain ⟨e1, e2⟩ := tw_inj hw' (mem_pairs.1 hQ) (mem_pairs.1 hP) h''
          rw [e1, e2] at h; omega
      have := card_pos.2 ⟨_, hmem⟩
      omega
    rw [eq_of_tw_eq hw hw' fun a b hab => ?_]
    rw [← tw_eq_card hw hab, ← tw_eq_card hw' hab]
    congr 1
    apply filter_congr
    intro Q hQ
    refine ⟨h0 Q hQ (a, b) (mem_pairs.2 hab), fun h => ?_⟩
    by_contra h'
    rcases (not_lt.1 h').lt_or_eq with h'' | h''
    · have := h0 (a, b) (mem_pairs.2 hab) Q hQ h''
      simp only at this; omega
    · obtain ⟨e1, e2⟩ := tw_inj hw hab (mem_pairs.1 hQ) h''
      rw [← e1, ← e2] at h; omega
  | d + 1, w, hw, hσ, hd => by
    by_cases he : (disagree n w w').card = 0
    · exact comm_of_sigW_eq hw' 0 w hw hσ (by omega)
    obtain ⟨⟨P, Q⟩, hPQ⟩ := card_pos.1 (Nat.pos_of_ne_zero he)
    simp only [disagree, mem_filter, mem_product] at hPQ
    obtain ⟨⟨hP, hQ⟩, h1, h2⟩ := hPQ
    obtain ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, hX, hY, e, hXY⟩ := exists_adjacent hw hw' _ P Q hP hQ le_rfl h1 h2
    dsimp only at hX hY e hXY
    have ht := isTiming_tw hw
    have ht' : IsTiming (sigW n w) (tw n w') := hσ ▸ isTiming_tw hw'
    have hsh : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z → tw n w x y < tw n w x z →
        tw n w' x z < tw n w' x y → False := fun x y z h1 h2 h3 h4 h5 => by
      have := (lt_iff_of_isTiming ht ht' h1 h2 h3).1 h4; omega
    have hlt : tw n w x₁ x₂ < tw n w y₁ y₂ := by omega
    have h11 : x₁ ≠ y₁ := by
      intro h
      rw [← h] at hY hlt hXY e
      have : x₂ ≠ y₂ := by intro h'; rw [h'] at e; omega
      exact hsh x₁ x₂ y₂ hX.ne hY.ne this hlt hXY
    have h12 : x₁ ≠ y₂ := by
      intro h
      rw [← h] at hY hlt hXY
      rw [tw_comm y₁ x₁] at hlt
      rw [tw_comm (w := w') y₁ x₁] at hXY
      exact hsh x₁ x₂ y₁ hX.ne hY.ne' (hY.trans hX).ne' hlt hXY
    have h21 : x₂ ≠ y₁ := by
      intro h
      rw [← h] at hY hlt hXY
      rw [tw_comm x₁ x₂] at hlt
      rw [tw_comm (w := w') x₁ x₂] at hXY
      exact hsh x₂ x₁ y₂ hX.ne' hY.ne (hX.trans hY).ne hlt hXY
    have h22 : x₂ ≠ y₂ := by
      intro h
      rw [← h] at hY hlt hXY
      rw [tw_comm x₁ x₂, tw_comm y₁ x₂] at hlt
      rw [tw_comm (w := w') x₁ x₂, tw_comm (w := w') y₁ x₂] at hXY
      exact hsh x₂ x₁ y₁ hX.ne' hY.ne' h11 hlt hXY
    obtain ⟨i, j, hi, hj, hf⟩ := far_of_disjoint hw (X := (x₁, x₂)) (Y := (y₁, y₂)) hX hY rfl e
      h11 h12 h21 h22
    obtain ⟨u, v, rfl, hu⟩ := exists_decomp hi hj
    have hw2 := isAllowable_comm hf hw
    have hσ2 : sigW n (u ++ j :: i :: v) = sigW n w' := (sigW_comm hf hw).trans hσ
    have tw2 := fun {a b : Fin n} (hab : a < b) => tw_comm_eq hf hw hab
    have hsub : disagree n (u ++ j :: i :: v) w' ⊂ disagree n (u ++ i :: j :: v) w' := by
      rw [ssubset_iff_of_subset]
      · refine ⟨((x₁, x₂), (y₁, y₂)), ?_, ?_⟩
        · exact mem_filter.2 ⟨mem_product.2 ⟨mem_pairs.2 hX, mem_pairs.2 hY⟩, hlt, hXY⟩
        · simp only [disagree, mem_filter, not_and]
          intro _ h
          rw [tw2 hX, tw2 hY, ← hu, e, ← hu] at h
          simp [swapAt] at h
      · intro PQ hPQ
        simp only [disagree, mem_filter, mem_product] at hPQ ⊢
        obtain ⟨⟨hP, hQ⟩, h1, h2⟩ := hPQ
        refine ⟨⟨hP, hQ⟩, ?_, h2⟩
        rw [tw2 (mem_pairs.1 hP), tw2 (mem_pairs.1 hQ), swapAt_lt_iff] at h1
        rcases h1 with ⟨h1, -⟩ | ⟨h3, h4⟩
        · exact h1
        · exfalso
          obtain ⟨a1, a2⟩ := tw_inj hw (mem_pairs.1 hQ) hX (h4.trans hu)
          obtain ⟨b1, b2⟩ := tw_inj hw (mem_pairs.1 hP) hY (h3.trans (by rw [hu, e]))
          rw [a1, a2, b1, b2] at h2
          omega
    have := card_lt_card hsub
    exact Relation.ReflTransGen.head (Comm.swap u v i j hf)
      (comm_of_sigW_eq hw' d _ hw2 hσ2 (by omega))

/-- Equivalent words are allowable together and have the same triangle-sign function. -/
theorem sigW_eq_of_reflTransGen (hw : IsAllowable n w) (h : Relation.ReflTransGen Comm w w') :
    IsAllowable n w' ∧ sigW n w' = sigW n w := by
  induction h with
  | refl => exact ⟨hw, rfl⟩
  | tail _ hc ih => exact ⟨isAllowable_of_comm hc ih.1, (sigW_eq_of_comm hc ih.1).trans ih.2⟩

/-- **Felsner Thm 6.3** (simple case; arrangements given by their triangle-sign functions,
Thm 6.16): two simple allowable sequences have the same triangle-sign function iff they are
equivalent (connected by interchanges of consecutive moves on disjoint pairs). -/
theorem sigW_eq_iff (hw : IsAllowable n w) (hw' : IsAllowable n w') :
    sigW n w = sigW n w' ↔ Relation.ReflTransGen Comm w w' :=
  ⟨fun h => comm_of_sigW_eq hw' _ w hw h le_rfl, fun h => (sigW_eq_of_reflTransGen hw h).2.symm⟩

end Converse

end Translate.Allowable
