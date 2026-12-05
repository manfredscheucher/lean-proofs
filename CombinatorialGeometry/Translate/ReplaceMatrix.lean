/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Translate.BitCode
import Mathlib.Data.Finset.Max

/-!
# Replace matrices (Felsner Lemma 6.8) and the back-cross bound

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Section 6.3. A **replace matrix** is a binary `n × n` matrix `M` with

1. row sums `∑_q M p q = n - 1 - p` (labels `0, …, n-1`; the book's `n - i` for labels
   `1, …, n`),
2. `M p q ≥ M q p` for `p < q`.

For a simple marked arrangement, `M p p` is the first bit of Felsner's vector `β_p` and, for
`q ≠ p`, `M p q` is the bit of the crossing of `p` that follows its crossing with `q` (`0` if
`q` is the last line crossing `p`). Condition 2 says that there is no *immediate back-cross*.

* `repl_isReplace`, `repl_injective`: **Felsner Lemma 6.8**, `σ ↦ repl σ` is an injective map from
  3-signotopes to replace matrices. Injectivity again uses `sweep_unique`: the next direction of
  `p` is `M p p` before its first crossing and `M p q` after a crossing with `q`.
* `card_replaceMatrices_le`: there are at most `2^n 3^{C(n,2)}` replace matrices (the diagonal
  and, for `p < q`, a pair `(M p q, M q p) ≠ (0, 1)`), hence `card_sigs_le_backCross`:
  `B_n ≤ 2^n 3^{C(n,2)}`, the book's bound from sequences of replace pairs without immediate
  back-crosses (before Lemma 6.8).

Felsner Thm 6.9 (`R_n ≤ 2^{0.69 n²}`) is stated in the book without proof (it refers to Felsner,
*On the number of arrangements of pseudolines*, Discrete Comput. Geom. 18 (1997)); it is not
formalized here.
-/

open Finset

namespace Translate.Allowable

open Pca.Great.Sig Pca.FlipGraph.PL.FK

variable {n : ℕ}

/-- Felsner's replace matrix of `σ` (Lemma 6.8): on the diagonal the first bit of `β_p`, at
`(p, q)` the bit of the crossing of `p` after the one with `q` (`false` if there is none). -/
def repl (σ : Finset (Fin n) → Bool) (p q : Fin n) : Bool :=
  if q = p then decide (0 ∈ enc σ p) else decide (locRank σ p q + 1 ∈ enc σ p)

/-- Felsner's replace matrices: row sums `n - 1 - p` and `M p q ≥ M q p` for `p < q`. -/
def IsReplace (M : Fin n → Fin n → Bool) : Prop :=
  (∀ p : Fin n, (univ.filter fun q => M p q = true).card = n - 1 - p) ∧
    ∀ p q : Fin n, p < q → M q p = true → M p q = true

/-- The set of replace matrices; its size is Felsner's `R_n`. -/
noncomputable def replaceMatrices (n : ℕ) : Finset (Fin n → Fin n → Bool) := by
  classical
  exact univ.filter IsReplace

lemma mem_replaceMatrices {M : Fin n → Fin n → Bool} : M ∈ replaceMatrices n ↔ IsReplace M := by
  classical
  unfold replaceMatrices; simp

section Timing

variable {σ : Finset (Fin n) → Bool} {t : Fin n → Fin n → ℕ}

/-- Every position `k < n - 1` on the line `p` is the position of some crossing. -/
lemma exists_trk_eq (ht : IsTiming σ t) (p : Fin n) {k : ℕ} (hk : k < n - 1) :
    ∃ q, q ≠ p ∧ trk t p q = k := by
  have hinj : Set.InjOn (trk t p) (univ.erase p : Finset (Fin n)) := fun q hq r hr h =>
    trk_inj ht (ne_of_mem_erase hq) (ne_of_mem_erase hr) h
  have hsub : (univ.erase p).image (trk t p) ⊆ range (n - 1) := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hk
    exact mem_range.2 (trk_lt p q (ne_of_mem_erase hq))
  have he := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injOn hinj, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      card_range])
  have : k ∈ (univ.erase p).image (trk t p) := he ▸ mem_range.2 hk
  obtain ⟨q, hq, e⟩ := mem_image.1 this
  exact ⟨q, ne_of_mem_erase hq, e⟩

lemma repl_eq (ht : IsTiming σ t) {p q : Fin n} (hq : q ≠ p) :
    repl σ p q = decide (trk t p q + 1 ∈ (Ioi p).image (trk t p)) := by
  rw [repl, if_neg hq, locRank_eq ht hq, enc_eq_image ht]

lemma repl_self (ht : IsTiming σ t) (p : Fin n) :
    repl σ p p = decide (0 ∈ (Ioi p).image (trk t p)) := by
  rw [repl, if_pos rfl, enc_eq_image ht]

/-- The rows of `repl σ` have `n - 1 - p` ones. -/
lemma card_repl_row (ht : IsTiming σ t) (p : Fin n) :
    (univ.filter fun q => repl σ p q = true).card = n - 1 - p := by
  set E := (Ioi p).image (trk t p) with hE
  have hEsub : ∀ e ∈ E, e < n - 1 := fun e he => by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 he
    exact trk_lt p q (ne_of_gt (mem_Ioi.1 hq))
  have hEcard : E.card = n - 1 - p := by
    rw [hE, card_image_of_injOn (fun q hq r hr h =>
      trk_inj ht (ne_of_gt (mem_Ioi.1 hq)) (ne_of_gt (mem_Ioi.1 hr)) h), Fin.card_Ioi]
  rw [← card_filter_add_card_filter_not (fun q => q = p), filter_filter, filter_filter]
  have h1 : (univ.filter fun q => repl σ p q = true ∧ q = p).card = if 0 ∈ E then 1 else 0 := by
    split_ifs with h0
    · rw [card_eq_one]; refine ⟨p, ?_⟩
      ext q; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; rw [repl_self ht]; simpa [hE] using h0
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro q - ⟨h, rfl⟩
      rw [repl_self ht] at h; exact h0 (by simpa [hE] using h)
  have h2 : (univ.filter fun q => repl σ p q = true ∧ ¬ q = p).card = (E.erase 0).card := by
    have hinj : Set.InjOn (fun q => trk t p q + 1)
        (univ.filter fun q => repl σ p q = true ∧ ¬ q = p : Finset (Fin n)) := by
      intro q hq r hr h
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq hr
      exact trk_inj ht hq.2 hr.2 (by simpa using h)
    rw [← card_image_of_injOn hinj]
    congr 1
    ext e
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨q, ⟨hq, hqp⟩, rfl⟩
      rw [repl_eq ht hqp] at hq
      exact ⟨by omega, by simpa [hE] using hq⟩
    · rintro ⟨he0, he⟩
      have := hEsub e he
      obtain ⟨q, hqp, hq⟩ := exists_trk_eq ht p (show e - 1 < n - 1 by omega)
      refine ⟨q, ⟨?_, hqp⟩, by omega⟩
      rw [repl_eq ht hqp, hq, show e - 1 + 1 = e by omega]
      simpa [hE] using he
  rw [h1, h2]
  split_ifs with h0
  · rw [card_erase_of_mem h0]
    have : 0 < E.card := card_pos.2 ⟨0, h0⟩
    omega
  · rw [erase_eq_of_notMem h0]; omega

/-- No immediate back-cross: for `p < q`, if the crossing of `q` after the one with `p` is with a
larger line, then so is the crossing of `p` after the one with `q`. -/
lemma repl_le (ht : IsTiming σ t) {p q : Fin n} (hpq : p < q) (h : repl σ q p = true) :
    repl σ p q = true := by
  rw [repl_eq ht hpq.ne] at h
  rw [repl_eq ht hpq.ne']
  simp only [decide_eq_true_eq, mem_image, mem_Ioi] at h ⊢
  obtain ⟨r, hqr, hr⟩ := h
  have hrp : r ≠ p := (hpq.trans hqr).ne'
  have s1 := ht.symm p q; have s2 := ht.symm p r; have s3 := ht.symm q r
  have hqpr : t q p < t q r := (trk_lt_iff ht hpq.ne hqr.ne').1 (by omega)
  have m := ht.mono p q r hpq hqr
  unfold Mono3 at m
  have hpr : t p q < t p r := by omega
  have hk : trk t p q + 1 < n - 1 := by
    have := trk_lt_of_lt hpq.ne' hpr
    have := trk_lt (t := t) p r hrp
    omega
  obtain ⟨r', hr'p, hr'⟩ := exists_trk_eq ht p hk
  have h1 : t p q < t p r' := (trk_lt_iff ht hpq.ne' hr'p).1 (by omega)
  have h2 : t p r' ≤ t p r := by
    by_contra h'
    have := trk_lt_of_lt hrp (not_le.1 h')
    have := (trk_lt_iff ht hpq.ne' hrp).2 hpr
    omega
  refine ⟨r', ?_, hr'⟩
  rcases lt_or_gt_of_ne hr'p with hlt | hlt
  · exfalso
    have m' := ht.mono r' p q hlt hpq
    unfold Mono3 at m'
    have s4 := ht.symm r' p; have s5 := ht.symm r' q
    have h3 : t q p < t q r' := by omega
    have h4 : t q r' < t q r := by omega
    have a1 := (trk_lt_iff ht hpq.ne (hlt.trans hpq).ne).2 h3
    have a2 := (trk_lt_iff ht (hlt.trans hpq).ne hqr.ne').2 h4
    omega
  · exact hlt

end Timing

/-- Replace matrices of signotopes with a common timing agree. -/
lemma repl_congr {σ σ' : Finset (Fin n) → Bool} {t : Fin n → Fin n → ℕ} (ht : IsTiming σ t)
    (ht' : IsTiming σ' t) : repl σ = repl σ' := by
  funext p q
  by_cases hq : q = p
  · subst hq; rw [repl_self ht, repl_self ht']
  · rw [repl_eq ht hq, repl_eq ht' hq]

/-- The replace matrix of a signotope is a replace matrix (first half of **Felsner Lemma 6.8**). -/
theorem repl_isReplace {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) : IsReplace (repl σ) := by
  obtain ⟨t, ht⟩ := exists_timing hσ
  exact ⟨card_repl_row ht, fun p q hpq h => repl_le ht hpq h⟩

/-! ## The replace matrix determines the arrangement -/

section Sweep

variable {v w : List ℕ}

/-- If `p` has crossed some line before time `s`, the last one, `q`, is at position `cnt - 1`. -/
lemma exists_last (hw : IsAllowable n w) {s : ℕ} {p : Fin n} (hc : 0 < cnt n w s p) :
    ∃ q, q ≠ p ∧ tw n w p q < s ∧ trk (tw n w) p q + 1 = cnt n w s p := by
  have ht := isTiming_tw hw
  set A := univ.filter fun r : Fin n => r ≠ p ∧ tw n w p r < s with hA
  have hne : A.Nonempty := card_pos.1 hc
  obtain ⟨q, hqA, hmax⟩ := exists_max_image A (tw n w p) hne
  have hq := (mem_filter.1 hqA).2
  refine ⟨q, hq.1, hq.2, ?_⟩
  have he : univ.filter (fun r : Fin n => r ≠ p ∧ tw n w p r < tw n w p q) = A.erase q := by
    ext r
    simp only [hA, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨hrp, hlt⟩
      exact ⟨fun e => by subst e; omega, hrp, hlt.trans hq.2⟩
    · rintro ⟨hrq, hrp, hrs⟩
      exact ⟨hrp, lt_of_le_of_ne (hmax r (by simp [hA, hrp, hrs])) (t_ne ht hrp hq.1 hrq)⟩
  unfold trk
  rw [he, card_erase_of_mem hqA]
  have hcA : cnt n w s p = A.card := by rw [hA]; rfl
  omega

/-- Two words with a common prefix of length `s` agree on the crossings of `p` before `s`, and on
their positions on `p`. -/
lemma trk_eq_of_take (hv : IsAllowable n v) (hw : IsAllowable n w) {s : ℕ}
    (h : v.take s = w.take s) {p q : Fin n} (hqp : q ≠ p) (hq : tw n v p q < s) :
    tw n w p q < s ∧ trk (tw n w) p q = trk (tw n v) p q := by
  have e := tw_eq_of_take hv hw h (Ne.symm hqp) hq
  refine ⟨e ▸ hq, ?_⟩
  unfold trk
  congr 1
  apply filter_congr
  intro r _
  refine and_congr_right fun hrp => ?_
  rw [← e]
  by_cases hr : tw n v p r < s
  · rw [tw_eq_of_take hv hw h (Ne.symm hrp) hr]
  · have hr' := (tw_lt_iff_of_take hv hw h (Ne.symm hrp)).not.1 hr
    omega

/-- The next direction of `p` from the replace matrix: `M p p` before the first crossing of `p`,
`M p q` after its crossing with `q`. -/
lemma nextUp_iff_repl (hw : IsAllowable n w) (s : ℕ) (p : Fin n) :
    (cnt n w s p = 0 → (NextUp n w s p ↔ repl (sigW n w) p p = true)) ∧
      ∀ q, q ≠ p → trk (tw n w) p q + 1 = cnt n w s p →
        (NextUp n w s p ↔ repl (sigW n w) p q = true) := by
  have ht := isTiming_tw hw
  refine ⟨fun h0 => ?_, fun q hq he => ?_⟩
  · rw [nextUp_iff ht, h0, repl, if_pos rfl]; simp
  · rw [nextUp_iff ht, repl, if_neg hq, locRank_eq ht hq, he]; simp

end Sweep

/-- **Felsner Lemma 6.8** (injectivity): the replace matrix determines the simple marked
arrangement. -/
theorem repl_injective {σ σ' : Finset (Fin n) → Bool} (hσ : IsSig σ) (hσ' : IsSig σ')
    (h : repl σ = repl σ') {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    σ {a, b, c} = σ' {a, b, c} := by
  obtain ⟨w, hw, ht⟩ := exists_allowable_timing hσ
  obtain ⟨w', hw', ht'⟩ := exists_allowable_timing hσ'
  let S : List ℕ → Prop := fun v => IsAllowable n v ∧ repl (sigW n v) = repl σ
  have hS : S w := ⟨hw, repl_congr (isTiming_tw hw) ht⟩
  have hS' : S w' := ⟨hw', (repl_congr (isTiming_tw hw') ht').trans h.symm⟩
  have hdet : ∀ v v' s, S v → S v' → v.take s = v'.take s →
      ∀ p : Fin n, NextUp n v s p ↔ NextUp n v' s p := by
    intro v v' s hv hv' hs p
    have hc := cnt_of_take hv.1 hv'.1 hs p
    by_cases h0 : cnt n v s p = 0
    · rw [(nextUp_iff_repl hv.1 s p).1 h0, (nextUp_iff_repl hv'.1 s p).1 (hc ▸ h0), hv.2, hv'.2]
    · obtain ⟨q, hqp, hq, he⟩ := exists_last hv.1 (Nat.pos_of_ne_zero h0)
      obtain ⟨-, he'⟩ := trk_eq_of_take hv.1 hv'.1 hs hqp hq
      rw [(nextUp_iff_repl hv.1 s p).2 q hqp he,
        (nextUp_iff_repl hv'.1 s p).2 q hqp (by rw [he', he, hc]), hv.2, hv'.2]
  have key := sweep_unique S (fun v hv => hv.1)
    (fun v v' hv hc => ⟨isAllowable_of_comm hc hv.1, by rw [sigW_eq_of_comm hc hv.1]; exact hv.2⟩)
    hdet hS hS'
  have he := (sigW_eq_of_reflTransGen hw' key).2
  rw [← sign_eq_of_timing (isTiming_tw hw) ht hab hbc,
    ← sign_eq_of_timing (isTiming_tw hw') ht' hab hbc, he]

/-! ## Counting -/

/-- `B_n ≤ R_n`. -/
theorem card_sigs_le_replace : (sigs n).card ≤ (replaceMatrices n).card := by
  refine card_le_card_of_injOn repl
    (fun σ hσ => mem_replaceMatrices.2 (repl_isReplace (mem_sigs.1 hσ).1)) ?_
  intro σ hσ σ' hσ' h
  exact eq_of_mem_sigs hσ hσ' fun a b c hab hbc =>
    repl_injective (mem_sigs.1 hσ).1 (mem_sigs.1 hσ').1 h hab hbc

/-- The code of a replace matrix: its diagonal and, for `p < q`, the pair `(M p q, M q p)`, which
by condition 2 is one of three. -/
def replCode (M : Fin n → Fin n → Bool) :
    (Fin n → Bool) × ({x // x ∈ pairs n} → Fin 3) :=
  (fun p => M p p, fun x => if M x.1.2 x.1.1 then 2 else if M x.1.1 x.1.2 then 1 else 0)

/-- There are at most `2^n 3^{C(n,2)}` replace matrices. -/
theorem card_replaceMatrices_le : (replaceMatrices n).card ≤ 2 ^ n * 3 ^ n.choose 2 := by
  classical
  have hcard : (univ : Finset ((Fin n → Bool) × ({x // x ∈ pairs n} → Fin 3))).card =
      2 ^ n * 3 ^ n.choose 2 := by
    simp [card_pairs]
  rw [← hcard]
  refine card_le_card_of_injOn replCode (fun _ _ => mem_univ _) ?_
  intro M hM M' hM' h
  have hM := (mem_replaceMatrices.1 hM).2
  have hM' := (mem_replaceMatrices.1 hM').2
  simp only [replCode, Prod.mk.injEq] at h
  obtain ⟨hd, hp⟩ := h
  have key : ∀ p q : Fin n, p < q → M p q = M' p q ∧ M q p = M' q p := by
    intro p q hpq
    have e := congrFun hp ⟨(p, q), mem_pairs.2 hpq⟩
    have i1 := hM p q hpq; have i2 := hM' p q hpq
    simp only at e
    cases h1 : M p q <;> cases h2 : M q p <;> cases h3 : M' p q <;> cases h4 : M' q p <;>
      simp_all
  funext p q
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · exact (key p q hpq).1
  · exact congrFun hd p
  · exact (key q p hpq).2

/-- The bound from replace pairs without immediate back-crosses (Felsner, Section 6.3, before
Lemma 6.8): `B_n ≤ 2^n 3^{C(n,2)} = 2^{(log₂ 3 / 2) n² + O(n)}`. -/
theorem card_sigs_le_backCross : (sigs n).card ≤ 2 ^ n * 3 ^ n.choose 2 :=
  card_sigs_le_replace.trans card_replaceMatrices_le

end Translate.Allowable
