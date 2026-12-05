/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Translate.Counting
import Mathlib.Data.Fintype.BigOperators

/-!
# The local up/down code of an arrangement (Felsner Thm 6.6)

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Section 6.3. For a simple marked arrangement of `n` pseudolines (a 3-signotope `σ`)
and a line `p`, the local sequence of `p` lists the other lines in the order in which they cross
`p`. Felsner replaces it by the binary vector `β_p = (b^p_1, …, b^p_{n-1})` with `b^p_j = 1` iff the
`j`-th crossing of `p` is with a line of larger label; it has exactly `n - 1 - p` ones (labels `0,
…, n-1`). We store `β_p` as the set `enc σ p ⊆ {0, …, n-2}` of the positions of its ones.

* `locRank σ p q`: the position of the crossing with `q` on the line `p`, read off from `σ`
  (Felsner's local sequence `α_p`); for every timing it is the number of earlier crossings on `p`
  (`locRank_eq`).
* `enc_mem`: `enc σ ∈ bitCodes n`, the set `B(n)` of the book (`card_bitCodes`:
  `|B(n)| = ∏_p C(n-1, n-1-p)`).
* `enc_injective`: **Felsner Thm 6.6**, the code determines the arrangement. The proof uses
  `sweep_unique`: `cnt ∈ enc σ p` tells whether the next crossing of `p` is with a larger line
  (`nextUp_iff`), and the number `cnt` of crossings of `p` so far is determined by the prefix.
* `card_sigs_le_prod`: the number `B_n = (sigs n).card` of 3-signotopes on `[n]` (simple marked
  arrangements, Felsner's `B_n`) is at most `∏_p C(n-1, n-1-p)`; the estimate of this product is
  in `Translate.CountingBound`.
-/

open Finset

namespace Translate.Allowable

open Pca.Great.Sig Pca.FlipGraph.PL.FK

variable {n : ℕ}

/-! ## Order of the crossings along a line -/

lemma triple_ext {a b c x y z : Fin n} (h : ∀ u, (u = a ∨ u = b ∨ u = c) ↔ (u = x ∨ u = y ∨ u = z)) :
    ({a, b, c} : Finset (Fin n)) = {x, y, z} := by
  ext u; simp only [mem_insert, mem_singleton]; exact h u

/-- Along the line `p`, the crossing with `r` comes before the crossing with `q` iff
`r < q ↔ σ(pqr) = +`: for `x < y < z` the crossings are in the order `xy, xz, yz` if
`σ(xyz) = +` and in the reverse order otherwise. -/
lemma lt_iff_sign {σ : Finset (Fin n) → Bool} {t : Fin n → Fin n → ℕ} (ht : IsTiming σ t)
    {p q r : Fin n} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    t p r < t p q ↔ (r < q ↔ σ {p, q, r} = true) := by
  have s1 := ht.symm p q; have s2 := ht.symm p r; have s3 := ht.symm q r
  rcases lt_or_gt_of_ne hpq with h1 | h1 <;> rcases lt_or_gt_of_ne hpr with h2 | h2 <;>
    rcases lt_or_gt_of_ne hqr with h3 | h3
  · have m := ht.mono p q r h1 h3
    rw [ht.sign p q r h1 h3]
    simp only [decide_eq_true_eq, iff_false_intro (not_lt.2 h3.le), false_iff]
    all_goals (unfold Mono3 at m; omega)
  · rw [triple_ext (x := p) (y := r) (z := q) (by intro u; tauto), ht.sign p r q h2 h3]
    simp only [decide_eq_true_eq, h3, true_iff]
  · exact absurd (h1.trans h3) (lt_asymm h2)
  · have m := ht.mono r p q h2 h1
    rw [triple_ext (x := r) (y := p) (z := q) (by intro u; tauto), ht.sign r p q h2 h1]
    simp only [decide_eq_true_eq, h3, true_iff]
    all_goals (unfold Mono3 at m; omega)
  · have m := ht.mono q p r h1 h2
    rw [triple_ext (x := q) (y := p) (z := r) (by intro u; tauto), ht.sign q p r h1 h2]
    simp only [decide_eq_true_eq, iff_false_intro (not_lt.2 h3.le), false_iff]
    all_goals (unfold Mono3 at m; omega)
  · exact absurd (h3.trans h1) (lt_asymm h2)
  · have m := ht.mono q r p h3 h2
    rw [triple_ext (x := q) (y := r) (z := p) (by intro u; tauto), ht.sign q r p h3 h2]
    simp only [decide_eq_true_eq, iff_false_intro (not_lt.2 h3.le), false_iff]
    all_goals (unfold Mono3 at m; omega)
  · have m := ht.mono r q p h3 h1
    rw [triple_ext (x := r) (y := q) (z := p) (by intro u; tauto), ht.sign r q p h3 h1]
    simp only [decide_eq_true_eq, h3, true_iff]
    all_goals (unfold Mono3 at m; omega)

/-- The position (from `0`) of the crossing with `q` on the line `p` in Felsner's local sequence
`α_p`, read off from the signotope: the number of lines `r` that cross `p` before `q`
(`lt_iff_sign`). -/
def locRank (σ : Finset (Fin n) → Bool) (p q : Fin n) : ℕ :=
  (univ.filter fun r : Fin n => r ≠ p ∧ r ≠ q ∧ (r < q ↔ σ {p, q, r} = true)).card

/-- The same position for a timing `t`: the number of crossings on `p` before the one with `q`. -/
def trk (t : Fin n → Fin n → ℕ) (p q : Fin n) : ℕ :=
  (univ.filter fun r : Fin n => r ≠ p ∧ t p r < t p q).card

section Timing

variable {σ : Finset (Fin n) → Bool} {t : Fin n → Fin n → ℕ}

lemma locRank_eq (ht : IsTiming σ t) {p q : Fin n} (hpq : q ≠ p) : locRank σ p q = trk t p q := by
  unfold locRank trk
  congr 1
  apply filter_congr
  intro r _
  by_cases hrp : r = p
  · simp [hrp]
  by_cases hrq : r = q
  · simp [hrq]
  rw [← lt_iff_sign ht (Ne.symm hpq) (Ne.symm hrp) (Ne.symm hrq)]
  simp [hrp, hrq]

lemma t_ne (ht : IsTiming σ t) {p q r : Fin n} (hq : q ≠ p) (hr : r ≠ p) (hqr : q ≠ r) :
    t p q ≠ t p r := fun h => by
  rcases ht.inj p q p r hq.symm hr.symm h with ⟨-, h⟩ | ⟨h, -⟩
  · exact hqr h
  · exact hr h.symm

lemma trk_lt_of_lt {p q r : Fin n} (hq : q ≠ p) (h : t p q < t p r) : trk t p q < trk t p r := by
  unfold trk
  apply card_lt_card
  rw [ssubset_iff_of_subset (fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact ⟨hx.1, hx.2.trans h⟩)]
  exact ⟨q, by simp [hq, h], by simp⟩

lemma trk_lt_iff (ht : IsTiming σ t) {p q r : Fin n} (hq : q ≠ p) (hr : r ≠ p) :
    trk t p q < trk t p r ↔ t p q < t p r := by
  refine ⟨fun h => ?_, trk_lt_of_lt hq⟩
  by_contra h'
  rcases eq_or_lt_of_le (not_lt.1 h') with e | e
  · by_cases hqr : q = r
    · subst hqr; omega
    · exact t_ne ht hr hq (Ne.symm hqr) e
  · exact absurd (trk_lt_of_lt hr e) (by omega)

lemma trk_inj (ht : IsTiming σ t) {p q r : Fin n} (hq : q ≠ p) (hr : r ≠ p)
    (h : trk t p q = trk t p r) : q = r := by
  by_contra hqr
  rcases lt_or_gt_of_ne (t_ne ht hq hr hqr) with e | e
  · have := trk_lt_of_lt hq e; omega
  · have := trk_lt_of_lt hr e; omega

lemma trk_lt (p q : Fin n) (hq : q ≠ p) : trk t p q < n - 1 := by
  unfold trk
  have hsub : univ.filter (fun r : Fin n => r ≠ p ∧ t p r < t p q) ⊆ (univ.erase p).erase q := by
    intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    simp only [mem_erase, mem_univ, and_true]
    exact ⟨fun e => by subst e; omega, hr.1⟩
  have := card_le_card hsub
  rw [card_erase_of_mem (by simp [hq]), card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin] at this
  have : 2 ≤ n := by
    have := Fin.ext_iff.not.1 hq; have := p.isLt; have := q.isLt; omega
  omega

end Timing

/-! ## The code -/

/-- Felsner's vector `β_p` (Section 6.3), as the set of positions `j` (from `0`) at which the
crossing of `p` is with a line of larger label. -/
def enc (σ : Finset (Fin n) → Bool) (p : Fin n) : Finset ℕ :=
  (Ioi p).image (locRank σ p)

lemma enc_eq_image {σ : Finset (Fin n) → Bool} {t : Fin n → Fin n → ℕ} (ht : IsTiming σ t)
    (p : Fin n) : enc σ p = (Ioi p).image (trk t p) := by
  unfold enc
  apply image_congr
  intro q hq
  exact locRank_eq ht (ne_of_gt (mem_Ioi.1 hq))

/-- Felsner's set `B(n)`: tuples of binary vectors `β_p` of length `n - 1` with `n - 1 - p` ones. -/
def bitCodes (n : ℕ) : Finset (Fin n → Finset ℕ) :=
  Fintype.piFinset fun p : Fin n => powersetCard (n - 1 - p) (range (n - 1))

theorem card_bitCodes : (bitCodes n).card = ∏ p : Fin n, (n - 1).choose (n - 1 - p) := by
  simp [bitCodes]

/-- The code of a signotope lies in `B(n)`. -/
theorem enc_mem {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) : enc σ ∈ bitCodes n := by
  obtain ⟨t, ht⟩ := exists_timing hσ
  simp only [bitCodes, Fintype.mem_piFinset, mem_powersetCard]
  intro p
  rw [enc_eq_image ht]
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hk
    exact mem_range.2 (trk_lt p q (ne_of_gt (mem_Ioi.1 hq)))
  · rw [card_image_of_injOn (fun q hq r hr h =>
      trk_inj ht (ne_of_gt (mem_Ioi.1 hq)) (ne_of_gt (mem_Ioi.1 hr)) h), Fin.card_Ioi]

/-! ## The code determines the arrangement -/

/-- The number of crossings of `p` among the first `s` moves of `w`. -/
noncomputable def cnt (n : ℕ) (w : List ℕ) (s : ℕ) (p : Fin n) : ℕ :=
  (univ.filter fun r : Fin n => r ≠ p ∧ tw n w p r < s).card

/-- The next crossing of `p` after `s` moves is with a larger line iff the code `β_p` has a one at
position `cnt` (the state bit of the book's bit-sweep). -/
theorem nextUp_iff {σ : Finset (Fin n) → Bool} {w : List ℕ}
    (ht : IsTiming σ (tw n w)) (s : ℕ) (p : Fin n) :
    NextUp n w s p ↔ cnt n w s p ∈ enc σ p := by
  rw [enc_eq_image ht, mem_image]
  constructor
  · rintro ⟨q, hpq, hs, hmin⟩
    refine ⟨q, mem_Ioi.2 hpq, ?_⟩
    unfold trk cnt
    congr 1
    apply filter_congr
    intro r _
    refine and_congr_right fun hrp => ⟨fun h => ?_, fun h => by omega⟩
    by_contra h'
    have := hmin r hrp (by omega)
    omega
  · rintro ⟨q, hq, he⟩
    have hpq := mem_Ioi.1 hq
    have hs : s ≤ tw n w p q := by
      by_contra hlt
      have : trk (tw n w) p q < cnt n w s p := by
        unfold trk cnt
        apply card_lt_card
        rw [ssubset_iff_of_subset (fun x hx => by
          simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact ⟨hx.1, by omega⟩)]
        exact ⟨q, by simp [hpq.ne', not_le.1 hlt], by simp⟩
      omega
    refine ⟨q, hpq, hs, fun r hrp hr => ?_⟩
    by_contra hlt
    have : cnt n w s p < trk (tw n w) p q := by
      unfold trk cnt
      apply card_lt_card
      rw [ssubset_iff_of_subset (fun x hx => by
        simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact ⟨hx.1, by omega⟩)]
      exact ⟨r, by simp [hrp]; omega, by simp; omega⟩
    omega

lemma cnt_of_take {v w : List ℕ} (hv : IsAllowable n v) (hw : IsAllowable n w) {s : ℕ}
    (h : v.take s = w.take s) (p : Fin n) : cnt n v s p = cnt n w s p := by
  unfold cnt
  congr 1
  apply filter_congr
  intro r _
  exact and_congr_right fun hrp => tw_lt_iff_of_take hv hw h (Ne.symm hrp)

/-- The move times of an allowable word are a timing of every `σ` with the same signs on
3-subsets. -/
lemma isTiming_of_agree {σ : Finset (Fin n) → Bool} {w : List ℕ} (hw : IsAllowable n w)
    (h : ∀ a b c : Fin n, a < b → b < c → sigW n w {a, b, c} = σ {a, b, c}) :
    IsTiming σ (tw n w) :=
  have ht := isTiming_tw hw
  ⟨ht.symm, ht.inj, ht.mono, fun a b c hab hbc => (h a b c hab hbc).symm.trans (ht.sign a b c hab hbc)⟩

/-- Every signotope has an allowable word whose move times are a timing of it. -/
lemma exists_allowable_timing {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) :
    ∃ w, IsAllowable n w ∧ IsTiming σ (tw n w) := by
  obtain ⟨w, hw, h⟩ := exists_allowable hσ
  exact ⟨w, hw, isTiming_of_agree hw h⟩

/-- Signotopes with a common timing have the same signs on 3-subsets. -/
lemma sign_eq_of_timing {σ σ' : Finset (Fin n) → Bool} {t : Fin n → Fin n → ℕ}
    (ht : IsTiming σ t) (ht' : IsTiming σ' t) {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    σ {a, b, c} = σ' {a, b, c} := by
  rw [ht.sign a b c hab hbc, ht'.sign a b c hab hbc]

/-- **Felsner Thm 6.6**: the map `σ ↦ (β_p)_p` from simple marked arrangements of `n`
pseudolines (3-signotopes) to `B(n)` is injective. -/
theorem enc_injective {σ σ' : Finset (Fin n) → Bool} (hσ : IsSig σ) (hσ' : IsSig σ')
    (h : enc σ = enc σ') {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    σ {a, b, c} = σ' {a, b, c} := by
  obtain ⟨w, hw, ht⟩ := exists_allowable_timing hσ
  obtain ⟨w', hw', ht'⟩ := exists_allowable_timing hσ'
  let S : List ℕ → Prop := fun v => IsAllowable n v ∧ enc (sigW n v) = enc σ
  have hencW : ∀ {v τ}, IsAllowable n v → IsTiming τ (tw n v) → enc (sigW n v) = enc τ :=
    fun hv ht => funext fun p => by rw [enc_eq_image (isTiming_tw hv), enc_eq_image ht]
  have hS : S w := ⟨hw, hencW hw ht⟩
  have hS' : S w' := ⟨hw', (hencW hw' ht').trans h.symm⟩
  have key := sweep_unique S (fun v hv => hv.1)
    (fun v v' hv hc => ⟨isAllowable_of_comm hc hv.1, by rw [sigW_eq_of_comm hc hv.1]; exact hv.2⟩)
    (fun v v' s hv hv' hs p => by
      rw [nextUp_iff (isTiming_tw hv.1), nextUp_iff (isTiming_tw hv'.1), hv.2, hv'.2,
        cnt_of_take hv.1 hv'.1 hs])
    hS hS'
  have he := (sigW_eq_of_reflTransGen hw' key).2
  rw [← sign_eq_of_timing (isTiming_tw hw) ht hab hbc,
    ← sign_eq_of_timing (isTiming_tw hw') ht' hab hbc, he]

/-! ## Counting -/

/-- Every 3-subset is `{a, b, c}` with `a < b < c`. -/
lemma exists_sorted3 {S : Finset (Fin n)} (hS : S.card = 3) :
    ∃ a b c : Fin n, a < b ∧ b < c ∧ S = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hS
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact ⟨x, y, z, h1, h3, rfl⟩
  · exact ⟨x, z, y, h2, h3, triple_ext (by intro u; tauto)⟩
  · exact absurd (h1.trans h3) (lt_asymm h2)
  · exact ⟨z, x, y, h2, h1, triple_ext (by intro u; tauto)⟩
  · exact ⟨y, x, z, h1, h2, triple_ext (by intro u; tauto)⟩
  · exact absurd (h3.trans h1) (lt_asymm h2)
  · exact ⟨y, z, x, h3, h2, triple_ext (by intro u; tauto)⟩
  · exact ⟨z, y, x, h3, h1, triple_ext (by intro u; tauto)⟩

/-- The 3-signotopes on `[n]`, normalized to `false` outside the 3-subsets; their number is
Felsner's `B_n`, the number of simple marked arrangements of `n` pseudolines (Thm 6.3, 6.16). -/
noncomputable def sigs (n : ℕ) : Finset (Finset (Fin n) → Bool) := by
  classical
  exact univ.filter fun σ => IsSig σ ∧ ∀ S : Finset (Fin n), S.card ≠ 3 → σ S = false

lemma mem_sigs {σ : Finset (Fin n) → Bool} :
    σ ∈ sigs n ↔ IsSig σ ∧ ∀ S : Finset (Fin n), S.card ≠ 3 → σ S = false := by
  classical
  unfold sigs; simp

/-- Two normalized signotopes with the same signs on sorted triples are equal. -/
lemma eq_of_mem_sigs {σ σ' : Finset (Fin n) → Bool} (hσ : σ ∈ sigs n) (hσ' : σ' ∈ sigs n)
    (h : ∀ a b c : Fin n, a < b → b < c → σ {a, b, c} = σ' {a, b, c}) : σ = σ' := by
  funext S
  by_cases hS : S.card = 3
  · obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted3 hS
    exact h a b c hab hbc
  · rw [(mem_sigs.1 hσ).2 S hS, (mem_sigs.1 hσ').2 S hS]

/-- **Felsner Thm 6.7**, first step: `B_n ≤ |B(n)| = ∏_{p} C(n-1, n-1-p)`. -/
theorem card_sigs_le_prod : (sigs n).card ≤ ∏ p : Fin n, (n - 1).choose (n - 1 - p) := by
  rw [← card_bitCodes]
  refine card_le_card_of_injOn enc (fun σ hσ => enc_mem (mem_sigs.1 hσ).1) ?_
  intro σ hσ σ' hσ' h
  exact eq_of_mem_sigs hσ hσ' fun a b c hab hbc =>
    enc_injective (mem_sigs.1 hσ).1 (mem_sigs.1 hσ').1 h hab hbc

end Translate.Allowable
