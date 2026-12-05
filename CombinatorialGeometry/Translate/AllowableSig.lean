/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Translate.Allowable

/-!
# From 3-signotopes to simple allowable sequences

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Thm 6.16 and Prop 6.19 for `r = 3`: every 3-signotope (monotone triangle-sign
function) is the triangle-sign function of a simple allowable sequence. The proof in the book takes
a topological sorting of the acyclic relation `→` on the pairs (Lemma 6.18); here this is
`FK.exists_timing`, whose times are then compressed to `0, …, C(n,2) - 1` (`rk`). The word reads off
the level (`FK.lev`) of the crossing at each time; its positions are the wiring-diagram positions
`FK.pos` (`wpos_word`).

Main results:
* `exists_allowable`: a 3-signotope has a simple allowable sequence with this triangle-sign
  function.
* `isSig_iff_exists_allowable` (Felsner Thm 6.16, simple marked arrangements given by their
  allowable sequences): `σ` is a 3-signotope iff it is the triangle-sign function of a simple
  allowable sequence.
* `length_eq_choose`: a simple allowable sequence has `C(n,2)` moves.
-/

open Finset

namespace Translate.Allowable

open Pca.Great.Sig Pca.FlipGraph.PL.FK

variable {n : ℕ}

/-- The pairs `a < b` of `Fin n`. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun p => p.1 < p.2)

lemma mem_pairs {p : Fin n × Fin n} : p ∈ pairs n ↔ p.1 < p.2 := by simp [pairs]

lemma card_pairs : (pairs n).card = n.choose 2 := by
  have e : (powersetCard 2 (univ : Finset (Fin n))).card = n.choose 2 := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← e]
  refine card_bij (fun p _ => {p.1, p.2}) (fun p hp => ?_) (fun p hp q hq h => ?_) (fun S hS => ?_)
  · rw [mem_powersetCard]
    exact ⟨subset_univ _, card_pair (mem_pairs.1 hp).ne⟩
  · have hp' := mem_pairs.1 hp
    have hq' := mem_pairs.1 hq
    have m1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := h ▸ by simp
    have m2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := h ▸ by simp
    have m3 : q.1 ∈ ({p.1, p.2} : Finset (Fin n)) := h.symm ▸ by simp
    simp only [mem_insert, mem_singleton, Fin.ext_iff] at m1 m2 m3
    simp only [Fin.lt_def] at hp' hq'
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hS).2
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨(x, y), mem_pairs.2 h, rfl⟩
    · exact ⟨(y, x), mem_pairs.2 h, pair_comm _ _⟩

/-- The **rank** of the crossing `ab` in the timing `t`: the number of crossings before it. -/
def rk (t : Fin n → Fin n → ℕ) (a b : Fin n) : ℕ :=
  if a = b then 0 else ((pairs n).filter (fun p => t p.1 p.2 < t a b)).card

section Rank

variable {σ : Finset (Fin n) → Bool} {t : Fin n → Fin n → ℕ}

lemma exists_sorted (ht : IsTiming σ t) {a b : Fin n} (hab : a ≠ b) :
    ∃ p ∈ pairs n, t p.1 p.2 = t a b := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨(a, b), mem_pairs.2 h, rfl⟩
  · exact ⟨(b, a), mem_pairs.2 h, ht.symm b a⟩

lemma rk_of_ne {a b : Fin n} (hab : a ≠ b) :
    rk t a b = ((pairs n).filter (fun p => t p.1 p.2 < t a b)).card := if_neg hab

lemma rk_le {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) (h : t a b ≤ t c d) :
    rk t a b ≤ rk t c d := by
  rw [rk_of_ne hab, rk_of_ne hcd]
  exact card_le_card fun p hp => by
    simp only [mem_filter] at hp ⊢
    exact ⟨hp.1, by omega⟩

lemma rk_lt (ht : IsTiming σ t) {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (h : t a b < t c d) : rk t a b < rk t c d := by
  rw [rk_of_ne hab, rk_of_ne hcd]
  obtain ⟨p, hp, hpt⟩ := exists_sorted ht hab
  apply card_lt_card
  refine ⟨fun q hq => ?_, fun hsub => ?_⟩
  · simp only [mem_filter] at hq ⊢
    exact ⟨hq.1, by omega⟩
  · have : p ∈ (pairs n).filter (fun q => t q.1 q.2 < t c d) := mem_filter.2 ⟨hp, by omega⟩
    have := (mem_filter.1 (hsub this)).2
    omega

lemma rk_lt_iff (ht : IsTiming σ t) {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    rk t a b < rk t c d ↔ t a b < t c d := by
  refine ⟨fun h => ?_, rk_lt ht hab hcd⟩
  by_contra h'
  have := rk_le hcd hab (not_lt.1 h')
  omega

/-- Compressing the times of a timing gives a timing of the same signotope. -/
theorem isTiming_rk (ht : IsTiming σ t) : IsTiming σ (rk t) where
  symm a b := by
    rcases eq_or_ne a b with rfl | hab
    · rfl
    · rw [rk_of_ne hab, rk_of_ne hab.symm, ht.symm a b]
  inj a b c d hab hcd h := by
    apply ht.inj a b c d hab hcd
    rcases lt_trichotomy (t a b) (t c d) with h' | h' | h'
    · have := rk_lt ht hab hcd h'; omega
    · exact h'
    · have := rk_lt ht hcd hab h'; omega
  mono a b c hab hbc := by
    have := ht.mono a b c hab hbc
    unfold Mono3 at this ⊢
    rw [rk_lt_iff ht hab.ne (hab.trans hbc).ne, rk_lt_iff ht (hab.trans hbc).ne hbc.ne,
      rk_lt_iff ht hbc.ne (hab.trans hbc).ne, rk_lt_iff ht (hab.trans hbc).ne hab.ne]
    exact this
  sign a b c hab hbc := by
    rw [ht.sign a b c hab hbc, decide_eq_decide]
    exact (rk_lt_iff ht hab.ne (hab.trans hbc).ne).symm

lemma rk_lt_card (ht : IsTiming σ t) {a b : Fin n} (hab : a ≠ b) : rk t a b < (pairs n).card := by
  rw [rk_of_ne hab]
  obtain ⟨p, hp, hpt⟩ := exists_sorted ht hab
  apply card_lt_card
  refine ⟨filter_subset _ _, fun hsub => ?_⟩
  have := (mem_filter.1 (hsub hp)).2
  omega

lemma rk_le_card (ht : IsTiming σ t) (a b : Fin n) : rk t a b ≤ (pairs n).card := by
  rcases eq_or_ne a b with rfl | hab
  · simp [rk]
  · exact (rk_lt_card ht hab).le

lemma exists_rk_eq (ht : IsTiming σ t) {k : ℕ} (hk : k < (pairs n).card) :
    ∃ p ∈ pairs n, rk t p.1 p.2 = k := by
  have hinj : Set.InjOn (fun p : Fin n × Fin n => rk t p.1 p.2) (pairs n) := by
    intro p hp q hq h
    have hp' := mem_pairs.1 hp
    have hq' := mem_pairs.1 hq
    rcases (isTiming_rk ht).inj _ _ _ _ hp'.ne hq'.ne h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; rw [h1, h2] at hp'; exact lt_asymm hp' hq'
  have hsub : (pairs n).image (fun p : Fin n × Fin n => rk t p.1 p.2) ⊆ range (pairs n).card := by
    intro k hk
    simp only [mem_image] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    exact mem_range.2 (rk_lt_card ht (mem_pairs.1 hp).ne)
  have he := eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj, card_range])
  have hk' : k ∈ (pairs n).image (fun p : Fin n × Fin n => rk t p.1 p.2) := by
    rw [he]; exact mem_range.2 hk
  simpa using hk'

end Rank

/-! ## The word of a compact timing -/

/-- A timing whose crossing times are exactly `0, …, N - 1`. -/
structure IsCompact (t : Fin n → Fin n → ℕ) (N : ℕ) : Prop where
  le : ∀ a b, t a b ≤ N
  lt : ∀ a b, a < b → t a b < N
  surj : ∀ k < N, ∃ a b, a < b ∧ t a b = k

/-- The word of a timing: at time `k` the level (position of the upper line) of the crossing
at time `k`. -/
noncomputable def word (t : Fin n → Fin n → ℕ) (N : ℕ) : List ℕ :=
  List.ofFn fun k : Fin N => by
    classical
    exact if h : ∃ p : Fin n × Fin n, p.1 < p.2 ∧ t p.1 p.2 = k then lev t h.choose.1 h.choose.2
      else 0

section Word

variable {σ : Finset (Fin n) → Bool} {t : Fin n → Fin n → ℕ} {N : ℕ}

lemma word_length : (word t N).length = N := List.length_ofFn

lemma word_getElem? (ht : IsTiming σ t) (hc : IsCompact t N) {a b : Fin n} (hab : a < b) :
    (word t N)[t a b]? = some (lev t a b) := by
  classical
  unfold word
  rw [List.getElem?_ofFn]
  rw [dif_pos (hc.lt a b hab)]
  simp only [Option.some.injEq]
  have h : ∃ p : Fin n × Fin n, p.1 < p.2 ∧ t p.1 p.2 = t a b := ⟨(a, b), hab, rfl⟩
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  rcases ht.inj _ _ _ _ h1.ne hab.ne h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · exfalso; rw [e1, e2] at h1; exact lt_asymm h1 hab

/-- The positions of the word are the positions of the wiring diagram of the timing. -/
theorem wpos_word (ht : IsTiming σ t) (hc : IsCompact t N) :
    ∀ s, s ≤ N → ∀ x : Fin n, wpos (word t N) s x = pos t s x
  | 0, _, x => by rw [wpos_zero, pos_zero]
  | s + 1, hs, z => by
    have ih := wpos_word ht hc s (by omega)
    obtain ⟨a, b, hab, e⟩ := hc.surj s (by omega)
    rw [wpos_succ, ← e, word_getElem? ht hc hab]
    simp only [stepAt]
    rw [← e] at ih
    rw [ih z]
    have h1 : pos t (t a b) a = lev t a b := rfl
    have h2 := pos_cross ht hab
    rcases eq_or_ne z a with rfl | hza
    · rw [h1, pos_cross_a ht hab, h2, h1]; simp [swapAt]
    rcases eq_or_ne z b with rfl | hzb
    · rw [h2, pos_cross_b ht hab, h1]; simp [swapAt]
    · rw [pos_succ_of_ne ht hab.ne hza hzb]
      apply swapAt_of_ne
      · rw [← h1]; exact fun h => hza (pos_inj ht h)
      · rw [← h1, ← h2]; exact fun h => hzb (pos_inj ht h)

theorem isAllowable_word (ht : IsTiming σ t) (hc : IsCompact t N) : IsAllowable n (word t N) where
  lt i hi := by
    obtain ⟨k, hki⟩ := List.mem_iff_getElem?.1 hi
    have hk' : k < N := by
      by_contra h
      rw [List.getElem?_eq_none (by rw [word_length]; omega)] at hki
      simp at hki
    obtain ⟨a, b, hab, rfl⟩ := hc.surj k hk'
    rw [word_getElem? ht hc hab, Option.some.injEq] at hki
    rw [← hki]
    exact lev_succ_lt ht hab
  inc s x y h := by
    have hs := moves_lt_length h
    rw [word_length] at hs
    obtain ⟨a, b, hab, rfl⟩ := hc.surj s hs
    obtain ⟨i, hi, h1, h2⟩ := h
    rw [word_getElem? ht hc hab, Option.some.injEq] at hi
    subst hi
    rw [wpos_word ht hc _ hs.le] at h1 h2
    have ea : x = a := pos_inj ht h1
    have eb : y = b := pos_inj ht (h2.trans (pos_cross ht hab).symm)
    rw [ea, eb]
    exact hab
  final x := by
    rw [word_length, wpos_word ht hc N le_rfl,
      ← pos_final (t := t) (M := N + 1) (fun a b => Nat.lt_succ_of_le (hc.le a b)) x]
    symm
    apply pos_const
    intro y hy
    have : t x y < N := by
      rcases lt_or_gt_of_ne hy with h | h
      · rw [ht.symm]; exact hc.lt y x h
      · exact hc.lt x y h
    omega

/-- The move times of the word of a compact timing are the given times. -/
theorem tw_word (ht : IsTiming σ t) (hc : IsCompact t N) {a b : Fin n} (hab : a < b) :
    tw n (word t N) a b = t a b := by
  have hw := isAllowable_word ht hc
  symm
  apply (moves_iff hw hab).1
  have hs := (hc.lt a b hab).le
  refine ⟨lev t a b, word_getElem? ht hc hab, ?_, ?_⟩
  · rw [wpos_word ht hc _ hs]; rfl
  · rw [wpos_word ht hc _ hs]; exact pos_cross ht hab

end Word

/-- **Signotope → allowable sequence** (Felsner Thm 6.16, Prop 6.19 for `r = 3`): every
3-signotope is the triangle-sign function of a simple allowable sequence. -/
theorem exists_allowable {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) :
    ∃ w, IsAllowable n w ∧ ∀ a b c : Fin n, a < b → b < c → sigW n w {a, b, c} = σ {a, b, c} := by
  obtain ⟨t, ht⟩ := exists_timing hσ
  have hr := isTiming_rk ht
  have hc : IsCompact (rk t) (pairs n).card :=
    ⟨rk_le_card ht, fun a b hab => rk_lt_card ht hab.ne, fun k hk => by
      obtain ⟨p, hp, e⟩ := exists_rk_eq ht hk
      exact ⟨p.1, p.2, mem_pairs.1 hp, e⟩⟩
  refine ⟨word (rk t) (pairs n).card, isAllowable_word hr hc, fun a b c hab hbc => ?_⟩
  rw [sigW_triple hab hbc, tw_word hr hc hab, tw_word hr hc (hab.trans hbc), hr.sign a b c hab hbc]

/-- **Felsner Thm 6.16** (simple marked arrangements given as simple allowable sequences): a map
`σ` on the 3-subsets is a 3-signotope iff it is the triangle-sign function of a simple allowable
sequence. -/
theorem isSig_iff_exists_allowable {σ : Finset (Fin n) → Bool} :
    IsSig σ ↔
      ∃ w, IsAllowable n w ∧ ∀ a b c : Fin n, a < b → b < c → sigW n w {a, b, c} = σ {a, b, c} := by
  refine ⟨exists_allowable, ?_⟩
  rintro ⟨w, hw, he⟩ x₁ x₂ x₃ x₄ h12 h23 h34
  rw [← he _ _ _ h23 h34, ← he _ _ _ (h12.trans h23) h34, ← he _ _ _ h12 (h23.trans h34),
    ← he _ _ _ h12 h23]
  exact isSig_sigW hw x₁ x₂ x₃ x₄ h12 h23 h34

/-- The number of moves of a simple allowable sequence is the number of pairs. -/
theorem length_eq_card {w : List ℕ} (hw : IsAllowable n w) : w.length = (pairs n).card := by
  have ht := isTiming_tw hw
  have hinj : Set.InjOn (fun p : Fin n × Fin n => tw n w p.1 p.2) (pairs n) := by
    intro p hp q hq h
    obtain ⟨h1, h2⟩ := tw_inj hw (mem_pairs.1 hp) (mem_pairs.1 hq) h
    exact Prod.ext h1 h2
  have hsub : (pairs n).image (fun p : Fin n × Fin n => tw n w p.1 p.2) ⊆ range w.length := by
    intro k hk
    simp only [mem_image] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    exact mem_range.2 (tw_lt_length hw (mem_pairs.1 hp))
  have hsup : range w.length ⊆ (pairs n).image (fun p : Fin n × Fin n => tw n w p.1 p.2) := by
    intro k hk
    obtain ⟨x, y, hxy, hm⟩ := exists_moves_at hw (mem_range.1 hk)
    exact mem_image.2 ⟨(x, y), mem_pairs.2 hxy, ((moves_iff hw hxy).1 hm).symm⟩
  have := card_image_of_injOn hinj
  rw [subset_antisymm hsub hsup, card_range] at this
  exact this

/-- A simple allowable sequence of `[n]` has `C(n, 2)` moves (Felsner, Section 6.1). -/
theorem length_eq_choose {w : List ℕ} (hw : IsAllowable n w) : w.length = n.choose 2 := by
  rw [length_eq_card hw, card_pairs]

end Translate.Allowable
