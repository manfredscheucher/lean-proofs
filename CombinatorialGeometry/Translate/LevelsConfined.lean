/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Translate.LevelsLower

/-!
# Removing confined transpositions; the lower bound for `≤ k`-edges

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Section 4.3.

* **Felsner Lemma 4.14** (`exists_noConf`): every simple allowable sequence can be replaced by one
  with the same number of critical transpositions and without confined transpositions. If the
  first confined transposition (at time `s`) swaps two `a`'s, they are the adjacent lines `p` and
  `p + 1`; deleting the move and appending the transposition at position `n - 2 - p` gives the
  allowable sequence in which `p` and `p + 1` follow each other's paths after time `s`
  (`isAllowable_surg`). Confined transpositions of `c`'s are handled by the mirror image
  (`mir`, positions `i ↦ n - 2 - i`), which exchanges the roles of `a`'s and `c`'s.
* **Felsner Thm 4.16** (Lovász, Vesztergombi, Wagner, Welzl, *Convex quadrilaterals and
  k-sets*, Contemp. Math. 342 (2004); independently Ábrego and Fernández-Merchant, *A lower bound
  for the rectilinear crossing number*, Graphs Combin. 21 (2005)): a simple allowable sequence of
  `[n]`, `2k < n`, has at least `3 C(k+1, 2)` transpositions at the `k` outermost positions on
  either side (`three_mul_choose_le_countP`). In signotope language (`card_le_kEdges`): a simple
  arrangement of `n` pseudolines (dually, an abstract order type of `n` points) has at least
  `3 C(k+1, 2)` pairs that are `j`-edges for some `j < k`.

The bound is tight for `k ≤ n / 3` (Felsner, Figure 4.8). For larger `k` stronger bounds are known
(Aichholzer, García, Orden, Ramos, *New lower bounds for the number of (≤ k)-edges and the
rectilinear crossing number of K_n*, DCG 38 (2007); Ábrego, Cetina, Fernández-Merchant, Leaños,
Salazar, *On ≤ k-edges, crossings, and halving lines of geometric drawings of K_n*, DCG 48 (2012));
they are not formalized here.
-/

open Finset

namespace Translate.Allowable

open Pca.Great.Sig Pca.FlipGraph.PL.FK

variable {n : ℕ} {w : List ℕ}

open Classical in
/-- The number of confined transpositions (both moved lines confined to `R`). -/
noncomputable def nconf (n : ℕ) (w : List ℕ) (R : ℕ → Prop) : ℕ :=
  ((range w.length).filter fun t =>
    ∃ p q, p < n ∧ q < n ∧ Moves w t p q ∧ Conf w R t p ∧ Conf w R t q).card

lemma noConf_of_nconf {R : ℕ → Prop} (h : nconf n w R = 0) : NoConf n w R := by
  classical
  intro t p q hp hq hm h1 h2
  unfold nconf at h
  rw [card_eq_zero, filter_eq_empty_iff] at h
  exact h (mem_range.2 (moves_lt_length hm)) ⟨p, q, hp, hq, hm, h1, h2⟩

/-! ## The surgery of Lemma 4.14 -/

/-- Delete the move `s` and append the move `m`. -/
def surg (w : List ℕ) (s m : ℕ) : List ℕ := w.eraseIdx s ++ [m]

section Surg

variable {s m : ℕ}

lemma length_surg (hs : s < w.length) : (surg w s m).length = w.length := by
  simp only [surg, List.length_append, List.length_eraseIdx, if_pos hs, List.length_singleton]
  omega

lemma getElem?_surg_lt {t : ℕ} (hts : t < s) (hs : s < w.length) : (surg w s m)[t]? = w[t]? := by
  unfold surg
  rw [List.getElem?_append_left (by rw [List.length_eraseIdx, if_pos hs]; omega),
    List.getElem?_eraseIdx_of_lt hts]

lemma getElem?_surg_ge {t : ℕ} (hts : s ≤ t) (ht : t + 1 < w.length) :
    (surg w s m)[t]? = w[t + 1]? := by
  unfold surg
  rw [List.getElem?_append_left (by rw [List.length_eraseIdx, if_pos (by omega)]; omega),
    List.getElem?_eraseIdx_of_ge hts]

lemma getElem?_surg_last (hs : s < w.length) : (surg w s m)[w.length - 1]? = some m := by
  unfold surg
  rw [List.getElem?_append_right (by rw [List.length_eraseIdx, if_pos hs])]
  rw [List.length_eraseIdx, if_pos hs, Nat.sub_self]
  rfl

lemma wpos_surg_le (hs : s < w.length) (r : ℕ) : ∀ t, t ≤ s → wpos (surg w s m) t r = wpos w t r
  | 0, _ => rfl
  | t + 1, ht => by
    rw [wpos_succ, wpos_succ, getElem?_surg_lt (by omega) hs, wpos_surg_le hs r t (by omega)]

/-- After the deleted move, the lines `p` and `p + 1` follow each other's paths. -/
lemma wpos_surg_ge {p i : ℕ} (hs : s < w.length) (hi : w[s]? = some i) (h1 : wpos w s p = i)
    (h2 : wpos w s (p + 1) = i + 1) (r : ℕ) :
    ∀ d, s + d + 1 ≤ w.length → wpos (surg w s m) (s + d) r = wpos w (s + d + 1) (swapAt p r)
  | 0, _ => by
    rw [Nat.add_zero, wpos_surg_le hs r s le_rfl, wpos_succ, hi]
    simp only [stepAt]
    rcases eq_or_ne r p with rfl | hrp
    · rw [show swapAt r r = r + 1 by simp [swapAt], h2, h1]; simp [swapAt]
    rcases eq_or_ne r (p + 1) with rfl | hrp'
    · rw [show swapAt p (p + 1) = p by simp [swapAt], h1, h2]; simp [swapAt]
    · rw [swapAt_of_ne hrp hrp', swapAt_of_ne (fun e => hrp (wpos_inj (e.trans h1.symm)))
        (fun e => hrp' (wpos_inj (e.trans h2.symm)))]
  | d + 1, hd => by
    rw [← add_assoc, wpos_succ, getElem?_surg_ge (by omega) (by omega),
      wpos_surg_ge hs hi h1 h2 r d (by omega), ← wpos_succ]

lemma wpos_surg_final (hw : IsAllowable n w) {p i : ℕ} (hs : s < w.length) (hi : w[s]? = some i)
    (h1 : wpos w s p = i) (h2 : wpos w s (p + 1) = i + 1) (hp : p + 1 < n) {r : ℕ} (hr : r < n) :
    wpos (surg w s (n - 2 - p)) (w.length - 1) r = n - 1 - swapAt p r := by
  have e := wpos_surg_ge (m := n - 2 - p) hs hi h1 h2 r (w.length - 1 - s) (by omega)
  rw [show s + (w.length - 1 - s) = w.length - 1 by omega,
    show w.length - 1 + 1 = w.length by omega] at e
  have hr' : swapAt p r < n := by unfold swapAt; split_ifs <;> omega
  rw [e]
  exact hw.final ⟨_, hr'⟩

lemma isAllowable_surg (hw : IsAllowable n w) {p i : ℕ} (hs : s < w.length)
    (hi : w[s]? = some i) (h1 : wpos w s p = i) (h2 : wpos w s (p + 1) = i + 1) (hp : p + 1 < n) :
    IsAllowable n (surg w s (n - 2 - p)) := by
  have hlen := length_surg (m := n - 2 - p) hs
  have hfin : ∀ r, r < n → wpos (surg w s (n - 2 - p)) (w.length - 1) r = n - 1 - swapAt p r :=
    fun r hr => wpos_surg_final hw hs hi h1 h2 hp hr
  have hsw : ∀ r, r < n → swapAt p r < n := fun r hr => by unfold swapAt; split_ifs <;> omega
  refine ⟨fun j hj => ?_, fun t x y hm => ?_, fun x => ?_⟩
  · rcases List.mem_append.1 hj with h | h
    · exact hw.lt j (List.mem_of_mem_eraseIdx h)
    · rw [List.mem_singleton.1 h]; omega
  · have htl : t < w.length := hlen ▸ moves_lt_length hm
    obtain ⟨j, hj, e1, e2⟩ := hm
    rcases Nat.lt_or_ge t s with hts | hts
    · rw [getElem?_surg_lt hts hs] at hj
      rw [wpos_surg_le hs _ t hts.le] at e1 e2
      exact hw.inc t x y ⟨j, hj, e1, e2⟩
    rcases Nat.lt_or_ge (t + 1) w.length with ht1 | ht1
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
      rw [getElem?_surg_ge hts ht1] at hj
      rw [wpos_surg_ge hs hi h1 h2 _ d (by omega)] at e1 e2
      have hx := hsw x x.isLt
      have hy := hsw y y.isLt
      have hm' : Moves w (s + d + 1) ((⟨_, hx⟩ : Fin n) : ℕ) ((⟨_, hy⟩ : Fin n) : ℕ) :=
        ⟨j, hj, e1, e2⟩
      have hlt := hw.inc _ _ _ hm'
      rw [Fin.mk_lt_mk] at hlt
      have hne : ¬ ((x : ℕ) = p + 1 ∧ (y : ℕ) = p) := by
        rintro ⟨ex, ey⟩
        have hpq : (⟨p, by omega⟩ : Fin n) < ⟨p + 1, hp⟩ := by rw [Fin.mk_lt_mk]; omega
        have m0 : Moves w s ((⟨p, by omega⟩ : Fin n) : ℕ) ((⟨p + 1, hp⟩ : Fin n) : ℕ) :=
          ⟨i, hi, h1, h2⟩
        have m1 : Moves w (s + d + 1) ((⟨p, by omega⟩ : Fin n) : ℕ)
            ((⟨p + 1, hp⟩ : Fin n) : ℕ) := by
          have := hm'
          simp only [ex, ey, swapAt, if_true] at this
          simpa [swapAt] using this
        have := moves_unique hw hpq m0 m1
        omega
      rw [Fin.lt_def]
      unfold swapAt at hlt
      split_ifs at hlt <;> omega
    · have ht : t = w.length - 1 := by omega
      subst ht
      rw [getElem?_surg_last hs, Option.some.injEq] at hj
      rw [hfin x x.isLt] at e1
      rw [hfin y y.isLt] at e2
      rw [Fin.lt_def]
      have := hsw x x.isLt
      have := hsw y y.isLt
      unfold swapAt at e1 e2
      split_ifs at e1 e2 <;> omega
  · have e := hfin x x.isLt
    rw [show w.length - 1 = (surg w s (n - 2 - p)).length - 1 by omega] at e
    rw [show (surg w s (n - 2 - p)).length = (surg w s (n - 2 - p)).length - 1 + 1 by omega,
      wpos_succ, show (surg w s (n - 2 - p)).length - 1 = w.length - 1 by omega,
      getElem?_surg_last hs]
    rw [show (surg w s (n - 2 - p)).length - 1 = w.length - 1 by omega] at e
    rw [e]
    simp only [stepAt]
    have := x.isLt
    unfold swapAt
    split_ifs <;> omega

lemma countP_surg {P : ℕ → Bool} (hs : s < w.length) (h1 : P w[s] = true) (h2 : P m = true) :
    (surg w s m).countP P = w.countP P := by
  conv_rhs => rw [← List.take_append_drop s w, List.drop_eq_getElem_cons hs]
  simp only [surg, List.eraseIdx_eq_take_drop_succ, List.countP_append, List.countP_cons, h1, h2,
    List.countP_nil, if_true]
  omega

/-- Confinement is carried over to the surgery: after time `s`, the line `r` of `surg` follows the
line `swapAt p r` of `w`. -/
lemma conf_surg {R : ℕ → Prop} {p i : ℕ} (hs : s < w.length) (hi : w[s]? = some i)
    (h1 : wpos w s p = i) (h2 : wpos w s (p + 1) = i + 1)
    (hR : Conf w R s p ↔ Conf w R s (p + 1)) {d r : ℕ} (hd : s + d + 1 ≤ w.length)
    (hc : Conf (surg w s m) R (s + d) r) : Conf w R (s + d + 1) (swapAt p r) := by
  intro t' ht'
  rcases Nat.lt_or_ge s t' with hst | hst
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hst
    have := hc (s + e) (by omega)
    rwa [wpos_surg_ge hs hi h1 h2 r e (by omega)] at this
  · have hcs : Conf w R s r := fun t'' ht'' => by
      have := hc t'' (by omega)
      rwa [wpos_surg_le hs r t'' ht''] at this
    rcases eq_or_ne r p with rfl | hrp
    · rw [show swapAt r r = r + 1 by simp [swapAt]]
      exact hR.1 hcs t' hst
    rcases eq_or_ne r (p + 1) with rfl | hrp'
    · rw [show swapAt p (p + 1) = p by simp [swapAt]]
      exact hR.2 hcs t' hst
    · rw [swapAt_of_ne hrp hrp']
      exact hcs t' hst

open Classical in
/-- The surgery does not create confined transpositions; it removes the one at `s` if that one is
confined. -/
lemma nconf_surg_le (hw : IsAllowable n w) {R : ℕ → Prop} {p i : ℕ} (hs : s < w.length)
    (hi : w[s]? = some i) (h1 : wpos w s p = i) (h2 : wpos w s (p + 1) = i + 1) (hp : p + 1 < n)
    (hR : Conf w R s p ↔ Conf w R s (p + 1))
    (hlast : ¬ Conf (surg w s (n - 2 - p)) R (w.length - 1) p) :
    nconf n (surg w s (n - 2 - p)) R + (if Conf w R s p then 1 else 0) ≤ nconf n w R := by
  classical
  have hlen := length_surg (m := n - 2 - p) hs
  have hA := isAllowable_surg hw hs hi h1 h2 hp
  unfold nconf
  set T := (range w.length).filter fun t =>
    ∃ p q, p < n ∧ q < n ∧ Moves w t p q ∧ Conf w R t p ∧ Conf w R t q
  have hsw : ∀ r, r < n → swapAt p r < n := fun r hr => by unfold swapAt; split_ifs <;> omega
  have key : ((range (surg w s (n - 2 - p)).length).filter fun t => ∃ a b, a < n ∧ b < n ∧
      Moves (surg w s (n - 2 - p)) t a b ∧ Conf (surg w s (n - 2 - p)) R t a ∧
      Conf (surg w s (n - 2 - p)) R t b).card ≤ (T.erase s).card := by
    refine card_le_card_of_injOn (fun t => if t < s then t else t + 1) (fun t ht => ?_)
      (fun t ht t' ht' e => ?_)
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ht
      obtain ⟨htl, a, b, ha, hb, hm, ca, cb⟩ := ht
      rw [hlen] at htl
      simp only [coe_erase, Set.mem_sdiff, Set.mem_singleton_iff, mem_coe]
      rcases Nat.lt_or_ge t s with hts | hts
      · rw [if_pos hts]
        refine ⟨?_, hts.ne⟩
        simp only [T, mem_filter, mem_range]
        refine ⟨by omega, a, b, ha, hb, ?_, fun t' h => ?_, fun t' h => ?_⟩
        · obtain ⟨j, hj, e1, e2⟩ := hm
          rw [getElem?_surg_lt hts hs] at hj
          rw [wpos_surg_le hs _ t hts.le] at e1 e2
          exact ⟨j, hj, e1, e2⟩
        · have := ca t' h; rwa [wpos_surg_le hs _ t' (by omega)] at this
        · have := cb t' h; rwa [wpos_surg_le hs _ t' (by omega)] at this
      · rw [if_neg (not_lt.2 hts)]
        refine ⟨?_, by omega⟩
        rcases Nat.lt_or_ge (t + 1) w.length with ht1 | ht1
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
          simp only [T, mem_filter, mem_range]
          refine ⟨ht1, swapAt p a, swapAt p b, hsw a ha, hsw b hb, ?_,
            conf_surg hs hi h1 h2 hR (by omega) ca, conf_surg hs hi h1 h2 hR (by omega) cb⟩
          obtain ⟨j, hj, e1, e2⟩ := hm
          rw [getElem?_surg_ge hts ht1] at hj
          rw [wpos_surg_ge hs hi h1 h2 _ d (by omega)] at e1 e2
          exact ⟨j, hj, e1, e2⟩
        · exfalso
          have ht : t = w.length - 1 := by omega
          subst ht
          obtain ⟨j, hj, e1, e2⟩ := hm
          rw [getElem?_surg_last hs, Option.some.injEq] at hj
          rw [wpos_surg_final hw hs hi h1 h2 hp ha] at e1
          rw [wpos_surg_final hw hs hi h1 h2 hp hb] at e2
          have hap : a = p := by unfold swapAt at e1; split_ifs at e1 <;> omega
          exact hlast (hap ▸ ca)
    · simp only at e
      split_ifs at e <;> omega
  split_ifs with hc
  · have hsT : s ∈ T := by
      simp only [T, mem_filter, mem_range]
      have hp' : p < n := by omega
      exact ⟨hs, p, p + 1, hp', hp, ⟨i, hi, h1, h2⟩, hc, hR.1 hc⟩
    rw [card_erase_of_mem hsT] at key
    have : 0 < T.card := card_pos.2 ⟨s, hsT⟩
    omega
  · exact key.trans (card_erase_le)

end Surg

/-! ## The first confined transposition swaps adjacent lines -/

/-- If some transposition is confined to the top `k` positions, the first one swaps two adjacent
lines `p`, `p + 1` (Felsner, proof of Lemma 4.14). -/
lemma exists_first_conf (hw : IsAllowable n w) {k : ℕ}
    (h : ∃ t p q, p < n ∧ q < n ∧ Moves w t p q ∧ Conf w (· < k) t p ∧ Conf w (· < k) t q) :
    ∃ s p i, p + 1 < n ∧ w[s]? = some i ∧ wpos w s p = i ∧ wpos w s (p + 1) = i + 1 ∧
      Conf w (· < k) s p ∧ Conf w (· < k) s (p + 1) := by
  classical
  obtain ⟨p, q, hp, hq, hm, cp, cq⟩ := Nat.find_spec h
  have hmin : ∀ t < Nat.find h, ∀ p q, p < n → q < n → Moves w t p q → Conf w (· < k) t p →
      Conf w (· < k) t q → False := fun t ht p q hp hq hm cp cq =>
    Nat.find_min h ht ⟨p, q, hp, hq, hm, cp, cq⟩
  set s := Nat.find h
  have hpq : p < q := hw.inc s ⟨p, hp⟩ ⟨q, hq⟩ hm
  obtain ⟨i, hi, e1, e2⟩ := hm
  have hq1 : q = p + 1 := by
    by_contra hne
    have hz : p + 1 < q := by omega
    have hzn : p + 1 < n := by omega
    have hzq : (⟨p + 1, hzn⟩ : Fin n) < ⟨q, hq⟩ := by rw [Fin.mk_lt_mk]; omega
    have hpz : (⟨p, hp⟩ : Fin n) < ⟨p + 1, hzn⟩ := by rw [Fin.mk_lt_mk]; omega
    -- before the swap of `p + 1` and `q`, the line `p + 1` is above the confined line `q`
    have above : ∀ t' ≤ tw n w ⟨p + 1, hzn⟩ ⟨q, hq⟩, t' ≤ s → wpos w t' (p + 1) < k := by
      intro t' h1 h2
      have h3 : ¬ wpos w t' q < wpos w t' (p + 1) := (inv_iff_tw hw hzq t').not.2 (by omega)
      have hne : wpos w t' (p + 1) ≠ wpos w t' q := fun e => by have := wpos_inj e; omega
      have h4 : wpos w t' q < k := cq t' h2
      omega
    rcases Nat.lt_or_ge (tw n w ⟨p + 1, hzn⟩ ⟨q, hq⟩) s with hts | hts
    · exact hmin _ hts (p + 1) q hzn hq (moves_tw hw hzq)
        (fun t' h' => above t' h' (by omega)) (fun t' h' => cq t' (by omega))
    · have cz : Conf w (· < k) s (p + 1) := fun t' h' => above t' (by omega) h'
      have hzs : wpos w s (p + 1) < wpos w s p := by
        have h3 : ¬ wpos w s q < wpos w s (p + 1) := (inv_iff_tw hw hzq s).not.2 (by omega)
        have h4 : wpos w s (p + 1) ≠ wpos w s q := fun e => by have := wpos_inj e; omega
        have h5 : wpos w s (p + 1) ≠ wpos w s p := fun e => by have := wpos_inj e; omega
        omega
      have ht := (inv_iff_tw hw hpz s).1 hzs
      exact hmin _ ht p (p + 1) hp hzn (moves_tw hw hpz)
        (fun t' h' => cp t' (by omega)) (fun t' h' => cz t' (by omega))
  subst hq1
  exact ⟨s, p, i, hq, hi, e1, e2, cp, cq⟩

/-! ## The mirror image -/

/-- The mirror image of a word: positions `i ↦ n - 2 - i` (the arrangement turned upside down). -/
def mir (n : ℕ) (w : List ℕ) : List ℕ := w.map fun i => n - 2 - i

lemma wpos_mir (hw : ∀ i ∈ w, i + 1 < n) {r : ℕ} (hr : r < n) :
    ∀ t, wpos (mir n w) t (n - 1 - r) = n - 1 - wpos w t r
  | 0 => rfl
  | t + 1 => by
    have ih := wpos_mir hw hr t
    have hP := wpos_lt hw hr t
    rw [wpos_succ, wpos_succ, ih, mir, List.getElem?_map]
    cases h : w[t]? with
    | none => rfl
    | some i =>
      have := hw i (List.mem_of_getElem? h)
      simp only [Option.map_some, stepAt, swapAt]
      split_ifs <;> omega

lemma wpos_mir' (hw : ∀ i ∈ w, i + 1 < n) {r : ℕ} (hr : r < n) (t : ℕ) :
    wpos (mir n w) t r = n - 1 - wpos w t (n - 1 - r) := by
  have := wpos_mir hw (show n - 1 - r < n by omega) t
  rwa [show n - 1 - (n - 1 - r) = r by omega] at this

lemma moves_mir (hw : ∀ i ∈ w, i + 1 < n) {t a b : ℕ} (ha : a < n) (hb : b < n)
    (h : Moves (mir n w) t a b) : Moves w t (n - 1 - b) (n - 1 - a) := by
  obtain ⟨j, hj, e1, e2⟩ := h
  rw [mir, List.getElem?_map] at hj
  cases h' : w[t]? with
  | none => rw [h'] at hj; cases hj
  | some i =>
    rw [h', Option.map_some, Option.some.injEq] at hj
    have hi := hw i (List.mem_of_getElem? h')
    rw [wpos_mir' hw ha] at e1
    rw [wpos_mir' hw hb] at e2
    have h1 := wpos_lt hw (show n - 1 - a < n by omega) t
    have h2 := wpos_lt hw (show n - 1 - b < n by omega) t
    exact ⟨i, h', by omega, by omega⟩

lemma isAllowable_mir (hw : IsAllowable n w) : IsAllowable n (mir n w) := by
  refine ⟨fun j hj => ?_, fun t x y hm => ?_, fun x => ?_⟩
  · simp only [mir, List.mem_map] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    have := hw.lt i hi
    omega
  · have hm' := moves_mir hw.lt x.isLt y.isLt hm
    have := hw.inc t ⟨n - 1 - y, by omega⟩ ⟨n - 1 - x, by omega⟩ hm'
    rw [Fin.mk_lt_mk] at this
    rw [Fin.lt_def]
    have := x.isLt
    have := y.isLt
    omega
  · rw [show (mir n w).length = w.length by simp [mir], wpos_mir' hw.lt x.isLt,
      hw.final ⟨n - 1 - x, by omega⟩, Fin.val_mk]
    have := x.isLt
    omega

lemma countP_mir (hw : IsAllowable n w) (k : ℕ) :
    (mir n w).countP (crit n k) = w.countP (crit n k) := by
  rw [mir, List.countP_map]
  refine List.countP_congr fun i hi => ?_
  have := hw.lt i hi
  simp only [Function.comp_apply, crit, decide_eq_true_eq]
  omega

lemma conf_mir (hw : ∀ i ∈ w, i + 1 < n) {R R' : ℕ → Prop} (hRR : ∀ x < n, R' (n - 1 - x) ↔ R x)
    {t a : ℕ} (ha : a < n) : Conf (mir n w) R' t a ↔ Conf w R t (n - 1 - a) := by
  unfold Conf
  refine forall₂_congr fun t' _ => ?_
  rw [wpos_mir' hw ha]
  exact hRR _ (wpos_lt hw (by omega) t')

lemma nconf_mir (hw : IsAllowable n w) {R R' : ℕ → Prop} (hRR : ∀ x < n, R' (n - 1 - x) ↔ R x) :
    nconf n (mir n w) R' = nconf n w R := by
  classical
  unfold nconf
  rw [show (mir n w).length = w.length by simp [mir]]
  congr 1
  refine filter_congr fun t _ => ⟨?_, ?_⟩
  · rintro ⟨a, b, ha, hb, hm, ca, cb⟩
    exact ⟨n - 1 - b, n - 1 - a, by omega, by omega, moves_mir hw.lt ha hb hm,
      (conf_mir hw.lt hRR hb).1 cb, (conf_mir hw.lt hRR ha).1 ca⟩
  · rintro ⟨a, b, ha, hb, hm, ca, cb⟩
    have hmm : Moves (mir n w) t (n - 1 - b) (n - 1 - a) := by
      obtain ⟨j, hj, e1, e2⟩ := hm
      have hj' := hw.lt j (List.mem_of_getElem? hj)
      refine ⟨n - 2 - j, ?_, ?_, ?_⟩
      · rw [mir, List.getElem?_map, hj]; rfl
      · rw [wpos_mir' hw.lt (by omega), show n - 1 - (n - 1 - b) = b by omega, e2]
        have := wpos_lt hw.lt hb t
        omega
      · rw [wpos_mir' hw.lt (by omega), show n - 1 - (n - 1 - a) = a by omega, e1]
        have := wpos_lt hw.lt ha t
        omega
    refine ⟨n - 1 - b, n - 1 - a, by omega, by omega, hmm, ?_, ?_⟩
    · rw [conf_mir hw.lt hRR (by omega), show n - 1 - (n - 1 - b) = b by omega]; exact cb
    · rw [conf_mir hw.lt hRR (by omega), show n - 1 - (n - 1 - a) = a by omega]; exact ca

/-! ## Lemma 4.14 -/

/-- One surgery step: a confined transposition among the `a`'s can be removed without changing the
number of critical transpositions and without creating confined transpositions. -/
lemma surg_step (hw : IsAllowable n w) {k : ℕ} (hk : 2 * k < n) (h : 0 < nconf n w (· < k)) :
    ∃ v, IsAllowable n v ∧ v.countP (crit n k) = w.countP (crit n k) ∧
      nconf n v (· < k) < nconf n w (· < k) ∧ nconf n v (n - k ≤ ·) ≤ nconf n w (n - k ≤ ·) := by
  classical
  have hex : ∃ t p q, p < n ∧ q < n ∧ Moves w t p q ∧ Conf w (· < k) t p ∧ Conf w (· < k) t q := by
    unfold nconf at h
    obtain ⟨t, ht⟩ := card_pos.1 h
    exact ⟨t, (mem_filter.1 ht).2⟩
  obtain ⟨s, p, i, hp, hi, h1, h2, cp, cq⟩ := exists_first_conf hw hex
  have hs := lt_length_of_getElem? hi
  have hpk : p + 1 < k := by have := cq 0 (Nat.zero_le _); exact this
  have hA := isAllowable_surg hw hs hi h1 h2 hp
  refine ⟨_, hA, countP_surg hs ?_ ?_, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem hs, Option.some.injEq] at hi
    have := cp s le_rfl
    simp only [crit, decide_eq_true_eq]
    simp only at this
    omega
  · simp only [crit, decide_eq_true_eq]; omega
  · have := nconf_surg_le hw (R := (· < k)) hs hi h1 h2 hp ⟨fun _ => cq, fun _ => cp⟩ (by
      intro hc
      have := hc (w.length - 1) le_rfl
      simp only at this
      rw [wpos_surg_final hw hs hi h1 h2 hp (by omega)] at this
      simp [swapAt] at this
      omega)
    rw [if_pos cp] at this
    omega
  · have hnc : ∀ r, r < k → ¬ Conf w (n - k ≤ ·) s r := fun r hr hc => by
      have := hc 0 (Nat.zero_le _); simp only [wpos_zero] at this; omega
    have := nconf_surg_le hw (R := (n - k ≤ ·)) hs hi h1 h2 hp
      ⟨fun hc => absurd hc (hnc p (by omega)), fun hc => absurd hc (hnc (p + 1) hpk)⟩ (by
      intro hc
      have := hc 0 (Nat.zero_le _)
      simp only [wpos_zero] at this
      omega)
    omega

/-- **Felsner Lemma 4.14**: every simple allowable sequence of `[n]` (`2k < n`) can be replaced by
one with the same number of critical transpositions and without confined transpositions. -/
theorem exists_noConf (hw : IsAllowable n w) {k : ℕ} (hk : 2 * k < n) :
    ∃ v, IsAllowable n v ∧ v.countP (crit n k) = w.countP (crit n k) ∧
      NoConf n v (· < k) ∧ NoConf n v (n - k ≤ ·) := by
  induction hN : nconf n w (· < k) + nconf n w (n - k ≤ ·) using Nat.strong_induction_on
    generalizing w with
  | _ N ih =>
    by_cases hA : nconf n w (· < k) = 0
    · by_cases hC : nconf n w (n - k ≤ ·) = 0
      · exact ⟨w, hw, rfl, noConf_of_nconf hA, noConf_of_nconf hC⟩
      · have hRR1 : ∀ x < n, (n - 1 - x < k) ↔ (n - k ≤ x) := fun x hx => by omega
        have hRR2 : ∀ x < n, (n - k ≤ n - 1 - x) ↔ (x < k) := fun x hx => by omega
        have hm := isAllowable_mir hw
        have e1 := nconf_mir hw (R := (n - k ≤ ·)) (R' := (· < k)) hRR1
        have e2 := nconf_mir hw (R := (· < k)) (R' := (n - k ≤ ·)) hRR2
        obtain ⟨v, hv, hcv, h1, h2⟩ := surg_step hm hk (by omega)
        obtain ⟨u, hu, hcu, hnA, hnC⟩ := ih _ (by omega) hv rfl
        exact ⟨u, hu, by rw [hcu, hcv, countP_mir hw], hnA, hnC⟩
    · obtain ⟨v, hv, hcv, h1, h2⟩ := surg_step hw hk (by omega)
      obtain ⟨u, hu, hcu, hnA, hnC⟩ := ih _ (by omega) hv rfl
      exact ⟨u, hu, by rw [hcu, hcv], hnA, hnC⟩

/-! ## Theorem 4.16 -/

/-- **Felsner Thm 4.16** (Lovász–Vesztergombi–Wagner–Welzl): a simple allowable sequence of `[n]`
with `2k < n` contains at least `3 C(k+1, 2)` transpositions at the positions
`(1,2), …, (k,k+1), (n-k,n-k+1), …, (n-1,n)` (here 0-based: letters `i < k` or `i ≥ n - 1 - k`). -/
theorem three_mul_choose_le_countP (hw : IsAllowable n w) {k : ℕ} (hk : 2 * k < n) :
    3 * (k + 1).choose 2 ≤ w.countP (crit n k) := by
  obtain ⟨v, hv, hc, hA, hC⟩ := exists_noConf hw hk
  rw [← hc]
  exact three_mul_choose_le_of_noConf hv hk hA hC

/-- Counting letters of an allowable word is counting pairs by the position of their swap. -/
lemma countP_eq_card_pairs (hw : IsAllowable n w) (P : ℕ → Bool) :
    w.countP P = ((pairs n).filter fun p => w[tw n w p.1 p.2]?.any P).card := by
  rw [countP_eq_card]
  symm
  refine card_bij (fun p _ => tw n w p.1 p.2) (fun p hp => ?_) (fun p hp q hq e => ?_)
    (fun s hs => ?_)
  · rw [mem_filter] at hp ⊢
    exact ⟨mem_range.2 (tw_lt_length hw (mem_pairs.1 hp.1)), hp.2⟩
  · obtain ⟨e1, e2⟩ := tw_inj hw (mem_pairs.1 (mem_filter.1 hp).1) (mem_pairs.1 (mem_filter.1 hq).1) e
    exact Prod.ext e1 e2
  · rw [mem_filter, mem_range] at hs
    obtain ⟨x, y, hxy, hm⟩ := exists_moves_at hw hs.1
    have e := (moves_iff hw hxy).1 hm
    refine ⟨(x, y), ?_, e.symm⟩
    rw [mem_filter]
    exact ⟨mem_pairs.2 hxy, by rw [← e]; exact hs.2⟩

/-- **Felsner Thm 4.16, signotope form** (the `≤ k`-edge bound `E_{k-1} ≥ 3 C(k+1, 2)` of
Lovász–Vesztergombi–Wagner–Welzl and Ábrego–Fernández-Merchant): in a simple arrangement of `n`
pseudolines given by a 3-signotope `σ` (dually: an abstract order type of `n` points), at least
`3 C(k+1, 2)` pairs `a < b` are `j`-edges for some `j < k` (`2k < n`). The book's `E_{k-1}` counts
directed edges with at most `k - 1` points on the left; since `2k < n`, a pair has at most one
such direction, so the two counts agree (see `IsJEdge`). -/
theorem card_le_kEdges {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) {k : ℕ} (hk : 2 * k < n) :
    3 * (k + 1).choose 2 ≤
      ((pairs n).filter fun p => min (lvl σ p.1 p.2) (lvl σ p.2 p.1) < k).card := by
  classical
  obtain ⟨w, hw, -, hl⟩ := exists_allowable_lvl hσ
  have h := three_mul_choose_le_countP hw hk
  rw [countP_eq_card_pairs hw] at h
  refine h.trans_eq (congrArg card (filter_congr fun p hp => ?_))
  have hpq := mem_pairs.1 hp
  rw [hl _ _ hpq]
  have e := lvl_add_lvl σ hpq.ne
  simp only [Option.any_some, crit, decide_eq_true_eq]
  omega

end Translate.Allowable
