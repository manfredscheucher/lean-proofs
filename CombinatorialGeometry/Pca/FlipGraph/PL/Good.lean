/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# Good sets of triangles (FROS Lemmas 15, 16 and section 3.2.1)

FROS = Y. Alves Radtke, S. Felsner, J. Obenaus, S. Roch, M. Scheucher, B. Vogtenhuber, *Flip Graph
Connectivity for Arrangements of Pseudolines and Pseudocircles*, https://arxiv.org/abs/2310.19711.

FROS section 3.2: "A set `T` of triples of `[n]` is good if for every assignment `α : T → {+,-}`
there exists a shellable arrangement `S_α` such that in `S_α` the orientation of the triple of
pseudolines corresponding to `t ∈ T` is `α(t)`." (`IsGood`, with the shellable signotopes
`shellSig p ε`.)

FROS Lemma 16: a sequence of triangles `t₁, …, t_k` with distinct lines `ℓ_τ(i)` such that the first
triple of the sequence involving `ℓ_τ(i)` is `t_i` is good; the shelling sequence starts with
`ℓ_τ(k), …, ℓ_τ(1)`. Here (`HasPrivate`, `isGood_of_hasPrivate`) the invariant is a key `p` in which
the private element `q t` of every `t ∈ T` is the first element of `t`.

FROS Lemma 15 gives `k ≥ n/3`; FROS section 3.2.1 ("`n ≥ 24`") gives `k ≥ 3n/7` from the components
of the triangle-line incidence graph `H_A` with no components with 3 or 5 lines. The argument for 5
lines there (a star arrangement and a flip) is only sketched. Here (`exists_good`) a weaker bound
`5k ≥ 2n` is proved with components with 3 lines only, which suffices for `n ≥ 24` with the
counting in `Pca/FlipGraph/PL/Count.lean`: the sequence is built greedily, a new triangle is taken
from the fliples meeting the visited lines `V` and an unvisited line if there is one (`V` is not
closed, at most 2 new lines), otherwise any fliple through an unvisited line (3 new lines). After
such a fresh triangle `V` is never closed, otherwise its 3 lines lie in one fliple only, are
extreme (`isExtreme_of_unique`) and contradict a fourth line (`no_three_extreme`; FROS: "Hence, all
the crossings are in the triangle `t` which requires `n = 3`"). So `5k - 2|V|` never drops below
`-1`, and is `≥ 0` when `V` is closed, in particular at the end.
-/
import Pca.FlipGraph.PL.Sweep

open Finset Function Pca.Great.Sig

namespace Pca.FlipGraph.PL

variable {n : ℕ}

/-- A set `T` of triples is **good** (FROS section 3.2): every sign assignment on `T` is that of a
shellable signotope. -/
def IsGood (T : Finset (Finset (Fin n))) : Prop :=
  ∀ α : Finset (Fin n) → Bool, ∃ (p : Fin n → ℕ) (ε : Fin n → Bool), Injective p ∧
    ∀ t ∈ T, shellSig p ε t = α t

/-- Private elements `q t` of the triples `t ∈ T` (FROS Lemma 16): distinct, and `q t` is the first
element of `t` for the key `p`. -/
def HasPrivate (T : Finset (Finset (Fin n))) (q : Finset (Fin n) → Fin n) (p : Fin n → ℕ) : Prop :=
  Injective p ∧ Set.InjOn q T ∧ ∀ t ∈ T, q t ∈ t ∧ ∀ y ∈ t, y ≠ q t → p (q t) < p y

/-- **FROS Lemma 16**: triples with private elements form a good set. -/
theorem isGood_of_hasPrivate {T : Finset (Finset (Fin n))} {q : Finset (Fin n) → Fin n}
    {p : Fin n → ℕ} (h3 : ∀ t ∈ T, t.card = 3) (h : HasPrivate T q p) : IsGood T := by
  classical
  obtain ⟨hp, hq, hfirst⟩ := h
  intro α
  let ε : Fin n → Bool := fun x =>
    if hx : ∃ t ∈ T, q t = x then α hx.choose ^^ decide (IsMid x hx.choose) else false
  refine ⟨p, ε, hp, fun t ht => ?_⟩
  rw [shellSig_eq ε (h3 t ht) (hfirst t ht).1 (hfirst t ht).2]
  have hx : ∃ t' ∈ T, q t' = q t := ⟨t, ht, rfl⟩
  have hc : hx.choose = t := hq hx.choose_spec.1 ht hx.choose_spec.2
  simp only [ε, extVal, dif_pos hx, hc]
  cases α t <;> cases decide (IsMid (q t) t) <;> rfl

/-- Adding a triple `t` with a new private element `ℓ ∉ V`, shelled first. -/
theorem HasPrivate.insert {T : Finset (Finset (Fin n))} {q : Finset (Fin n) → Fin n}
    {p : Fin n → ℕ} (h : HasPrivate T q p) {t : Finset (Fin n)} {ℓ : Fin n} (hℓ : ℓ ∈ t)
    (hV : ℓ ∉ T.biUnion id) :
    HasPrivate (insert t T) (update q t ℓ) (fun x => if x = ℓ then 0 else p x + 1) := by
  classical
  obtain ⟨hp, hq, hfirst⟩ := h
  have hℓT : ∀ u ∈ T, ℓ ∉ u := fun u hu hℓu => hV (mem_biUnion.2 ⟨u, hu, hℓu⟩)
  have htT : t ∉ T := fun ht => hℓT t ht hℓ
  have hqu : ∀ u ∈ T, update q t ℓ u = q u := fun u hu =>
    update_of_ne (fun h : u = t => htT (h ▸ hu)) _ _
  refine ⟨fun x y hxy => ?_, ?_, ?_⟩
  · simp only at hxy
    by_cases h1 : x = ℓ <;> by_cases h2 : y = ℓ
    · rw [h1, h2]
    · rw [if_pos h1, if_neg h2] at hxy; omega
    · rw [if_neg h1, if_pos h2] at hxy; omega
    · rw [if_neg h1, if_neg h2] at hxy; exact hp (by omega)
  · intro u hu u' hu' huu
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hu hu'
    rcases hu with rfl | hu <;> rcases hu' with rfl | hu'
    · rfl
    · rw [update_self, hqu u' hu'] at huu
      exact absurd (huu ▸ (hfirst u' hu').1) (hℓT u' hu')
    · rw [update_self, hqu u hu] at huu
      exact absurd (huu.symm ▸ (hfirst u hu).1) (hℓT u hu)
    · rw [hqu u hu, hqu u' hu'] at huu
      exact hq hu hu' huu
  · intro u hu
    rcases mem_insert.1 hu with rfl | hu
    · rw [update_self]
      refine ⟨hℓ, fun y _ hy => ?_⟩
      simp [hy]
    · rw [hqu u hu]
      obtain ⟨h1, h2⟩ := hfirst u hu
      have hne : q u ≠ ℓ := fun h => hℓT u hu (h ▸ h1)
      refine ⟨h1, fun y hy hyq => ?_⟩
      have hyℓ : y ≠ ℓ := fun h => hℓT u hu (h ▸ hy)
      simp only [hne, hyℓ, if_false]
      have := h2 y hy hyq
      omega

section Greedy

variable {σ : Finset (Fin n) → Bool}

/-- The visited elements `V` are **closed**: no fliple meets `V` and its complement. -/
def Closed (σ : Finset (Fin n) → Bool) (V : Finset (Fin n)) : Prop :=
  ∀ t, IsFliple σ t → t ⊆ V ∨ Disjoint t V

/-- After a fresh fliple `t` (disjoint from the closed set `V`), `V ∪ t` is not closed
(`n ≥ 4`). -/
theorem not_closed_fresh (hσ : IsSig σ) (hn : 4 ≤ n) {V t : Finset (Fin n)} (hV : Closed σ V)
    (ht : IsFliple σ t) (htV : Disjoint t V) : ¬ Closed σ (t ∪ V) := by
  intro hc
  have uniq : ∀ x ∈ t, ∃ d, IsExtreme σ x d := by
    intro x hx
    have only : ∀ u, IsFliple σ u → x ∈ u → u = t := by
      intro u hu hxu
      have hxV : x ∉ V := fun h => disjoint_left.1 htV hx h
      have h1 : u ⊆ t ∪ V := (hc u hu).resolve_right fun h =>
        disjoint_left.1 h hxu (mem_union_left _ hx)
      have h2 : Disjoint u V := (hV u hu).resolve_left fun h => hxV (h hxu)
      have h3 : u ⊆ t := fun y hy => (mem_union.1 (h1 hy)).resolve_right
        (disjoint_left.1 h2 hy)
      exact eq_of_subset_of_card_le h3 (by rw [ht.1, hu.1])
    exact isExtreme_of_unique hσ fun X Y hX hxX hY hxY => (only X hX hxX).trans (only Y hY hxY).symm
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted ht.1
  obtain ⟨x, hx⟩ : ∃ x : Fin n, x ∉ ({a, b, c} : Finset (Fin n)) := by
    by_contra h
    push Not at h
    have : (univ : Finset (Fin n)) ⊆ {a, b, c} := fun x _ => h x
    have := card_le_card this
    rw [card_univ, Fintype.card_fin, ht.1] at this
    omega
  simp only [mem_insert, mem_singleton, not_or] at hx
  obtain ⟨da, ha⟩ := uniq a (by simp)
  obtain ⟨db, hb⟩ := uniq b (by simp)
  obtain ⟨dc, hc'⟩ := uniq c (by simp)
  exact no_three_extreme hab hbc ha hb hc' hx.1 hx.2.1 hx.2.2

/-- The greedy invariant: `T` fliples with private elements, and `5|T| - 2|V| ≥ 0`, or `≥ -1`
while `V` is not closed. -/
def GreedyInv (σ : Finset (Fin n) → Bool) (T : Finset (Finset (Fin n))) : Prop :=
  (∀ t ∈ T, IsFliple σ t) ∧ (∃ q p, HasPrivate T q p) ∧
    (2 * (T.biUnion id).card ≤ 5 * T.card ∨
      (2 * (T.biUnion id).card ≤ 5 * T.card + 1 ∧ ¬ Closed σ (T.biUnion id)))

lemma biUnion_insert_id (T : Finset (Finset (Fin n))) (t : Finset (Fin n)) :
    (insert t T).biUnion id = t ∪ T.biUnion id := by
  rw [biUnion_insert]; rfl

/-- One greedy step: if `V ≠ univ`, the invariant holds for a larger `V`. -/
theorem greedy_step (hσ : IsSig σ) (hn : 4 ≤ n) {T : Finset (Finset (Fin n))}
    (h : GreedyInv σ T) (hV : (T.biUnion id) ≠ univ) :
    ∃ T', GreedyInv σ T' ∧ (T.biUnion id).card < (T'.biUnion id).card := by
  classical
  obtain ⟨hT, ⟨q, p, hpriv⟩, hΦ⟩ := h
  set V := T.biUnion id with hVdef
  by_cases hc : Closed σ V
  · -- fresh fliple through an unvisited element
    have hΦ' : 2 * V.card ≤ 5 * T.card := hΦ.resolve_right fun h => h.2 hc
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ ∉ V := by
      by_contra h; push Not at h; exact hV (eq_univ_of_forall h)
    obtain ⟨t, ht, hℓt⟩ := exists_fliple_mem hσ (by omega) ℓ
    have htV : Disjoint t V := (hc t ht).resolve_left fun h => hℓ (h hℓt)
    have htT : t ∉ T := fun h => hℓ (mem_biUnion.2 ⟨t, h, hℓt⟩)
    refine ⟨insert t T, ⟨fun u hu => ?_, ⟨_, _, hpriv.insert hℓt hℓ⟩, Or.inr ⟨?_, ?_⟩⟩, ?_⟩
    · rcases mem_insert.1 hu with rfl | hu
      · exact ht
      · exact hT u hu
    · rw [biUnion_insert_id, card_union_of_disjoint htV, card_insert_of_notMem htT, ht.1]
      omega
    · rw [biUnion_insert_id]; exact not_closed_fresh hσ hn hc ht htV
    · rw [biUnion_insert_id, card_union_of_disjoint htV, ht.1]; omega
  · -- a fliple meeting `V` and its complement
    unfold Closed at hc
    push Not at hc
    obtain ⟨t, ht, htV, htV'⟩ := hc
    obtain ⟨ℓ, hℓt, hℓ⟩ := not_subset.1 htV
    obtain ⟨z, hzt, hzV⟩ := not_disjoint_iff.1 htV'
    have htT : t ∉ T := fun h => hℓ (mem_biUnion.2 ⟨t, h, hℓt⟩)
    have hinter : 1 ≤ (t ∩ V).card := card_pos.2 ⟨z, mem_inter.2 ⟨hzt, hzV⟩⟩
    have hu := card_union_add_card_inter t V
    have hgt : V.card < (t ∪ V).card :=
      card_lt_card ⟨subset_union_right, fun h => hℓ (h (mem_union_left _ hℓt))⟩
    have hΦ' : 2 * V.card ≤ 5 * T.card + 1 := by rcases hΦ with h | h <;> omega
    refine ⟨insert t T, ⟨fun u hu => ?_, ⟨_, _, hpriv.insert hℓt hℓ⟩, Or.inl ?_⟩, ?_⟩
    · rcases mem_insert.1 hu with rfl | hu
      · exact ht
      · exact hT u hu
    · rw [biUnion_insert_id, ← hVdef, card_insert_of_notMem htT]
      rw [ht.1] at hu
      omega
    · rw [biUnion_insert_id, ← hVdef]; exact hgt

/-- **Good set of fliples** (FROS Lemmas 15, 16, section 3.2.1, weaker bound): every signotope on
`n ≥ 4` elements has a good set of `k` fliples with `5k ≥ 2n`. -/
theorem exists_good (hσ : IsSig σ) (hn : 4 ≤ n) :
    ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, IsFliple σ t) ∧ IsGood T ∧ 2 * n ≤ 5 * T.card := by
  classical
  have key : ∀ m : ℕ, ∀ T : Finset (Finset (Fin n)), GreedyInv σ T →
      n - (T.biUnion id).card ≤ m → ∃ T' : Finset (Finset (Fin n)), GreedyInv σ T' ∧
        T'.biUnion id = univ := by
    intro m
    induction m with
    | zero =>
      intro T h hm
      refine ⟨T, h, eq_of_subset_of_card_le (subset_univ _) ?_⟩
      rw [card_univ, Fintype.card_fin]; omega
    | succ m ih =>
      intro T h hm
      by_cases hV : T.biUnion id = univ
      · exact ⟨T, h, hV⟩
      obtain ⟨T', h', hlt⟩ := greedy_step hσ hn h hV
      exact ih T' h' (by omega)
  have h0 : GreedyInv σ (∅ : Finset (Finset (Fin n))) :=
    ⟨by simp, ⟨fun _ => ⟨0, by omega⟩, Fin.val, Fin.val_injective, by simp, by simp⟩,
      Or.inl (by simp)⟩
  obtain ⟨T, ⟨hT, ⟨q, p, hpriv⟩, hΦ⟩, hV⟩ := key n ∅ h0 (by simp)
  have hclosed : Closed σ (T.biUnion id) := fun t _ => Or.inl (hV ▸ subset_univ t)
  have hΦ' := hΦ.resolve_right fun h => h.2 hclosed
  rw [hV, card_univ, Fintype.card_fin] at hΦ'
  exact ⟨T, hT, isGood_of_hasPrivate (fun t ht => (hT t ht).1) hpriv, hΦ'⟩

end Greedy

end Pca.FlipGraph.PL
