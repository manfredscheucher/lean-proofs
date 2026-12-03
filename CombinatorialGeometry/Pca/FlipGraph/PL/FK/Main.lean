/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# Felsner–Kriegel: at least `n - 2` triangles

S. Felsner, K. Kriegel, *Triangles in Euclidean arrangements*, Discrete Comput. Geom. 22 (1999),
429–438, Theorem 2(1) / Proposition 2.1 (also S. Felsner, *Geometric Graphs and Arrangements*,
Vieweg 2004, Theorem 5.15): every simple arrangement of `n` pseudolines in the Euclidean plane has at
least `n - 2` triangles. In the signotope model (BFS = Bergold, Felsner, Scheucher,
https://arxiv.org/abs/2303.04079, section 1.2) triangles are fliples: `felsner_kriegel`.

Proof (FK's double count in a sweep, `doc/pca/flipgraph.md`): fix a timing
(`Pca/FlipGraph/PL/FK/Time.lean`). The `n (n - 2)` bounded edges are charged to crossings
(`sum_charge`, FK Lemma 5). Group the crossings by level: consecutive crossings of a level bound a
face, which receives at most `2` charges, a triangle `3` (`face_charge`, FK Lemma 6), and the first
and last crossings of a level have no outer charge (`cL_first`, `cR_last`). Every level
`0, …, n - 2` is used, so `n (n - 2) ≤ 2 (C(n,2) - (n - 1)) + #triangles` (FK: Euler's formula
`#bounded faces = C(n-1, 2)`). A triangle face is a fliple (`isFliple_of_adj`): its crossings are
consecutive on its three lines, so the 4-packets through it still have at most one sign change after
the flip (`packet₁` … `packet₄`, a check on the six crossing times).
-/
import Pca.FlipGraph.PL.FK.Face
import Pca.FlipGraph.PL.Local
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset Function Pca.Great.Sig

namespace Pca.FlipGraph.PL.FK

variable {n : ℕ} {σ : Finset (Fin n) → Bool} {t : Fin n → Fin n → ℕ}

/-! ## Triangles are fliples -/

/-- On the line `x`, the crossings with `y` and `z` are consecutive. -/
def Adj (t : Fin n → Fin n → ℕ) (x y z : Fin n) : Prop :=
  ∀ w, w ≠ x → ¬ (t x y < t x w ∧ t x w < t x z) ∧ ¬ (t x z < t x w ∧ t x w < t x y)

lemma Adj.swap {x y z : Fin n} (h : Adj t x y z) : Adj t x z y :=
  fun w hw => ⟨(h w hw).2, (h w hw).1⟩

lemma Cons.adj {x y z : Fin n} (h : Cons t x y z) : Adj t x y z :=
  fun w hw => ⟨h.gap hw, fun h' => by have := h.lt; omega⟩

/-- Close a goal about a 4-packet given by crossing times (`decide` or `omega`). -/
macro "packet_tac" e₁:term:max e₂:term:max e₃:term:max e₄:term:max : tactic =>
  `(tactic| (by_cases c₁ : $e₁ <;> by_cases c₂ : $e₂ <;> by_cases c₃ : $e₃ <;>
    by_cases c₄ : $e₄ <;>
    simp only [c₁, c₂, c₃, c₄, decide_true, decide_false, Bool.not_true, Bool.not_false] <;>
    first | decide | omega))

section Packets

variable (ht : IsTiming σ t) {x₁ x₂ x₃ x₄ : Fin n} (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄)
include ht h12 h23 h34

lemma packet₁ (ha : Adj t x₂ x₃ x₄) (hb : Adj t x₃ x₂ x₄) (hc : Adj t x₄ x₂ x₃) :
    AtMostOneChange [!σ {x₂, x₃, x₄}, σ {x₁, x₃, x₄}, σ {x₁, x₂, x₄}, σ {x₁, x₂, x₃}] := by
  rw [ht.sign _ _ _ h23 h34, ht.sign _ _ _ (h12.trans h23) h34,
    ht.sign _ _ _ h12 (h23.trans h34), ht.sign _ _ _ h12 h23]
  have m1 := ht.mono _ _ _ h23 h34
  have m2 := ht.mono _ _ _ (h12.trans h23) h34
  have m3 := ht.mono _ _ _ h12 (h23.trans h34)
  have m4 := ht.mono _ _ _ h12 h23
  unfold Mono3 at m1 m2 m3 m4
  have a1 := ha x₁ h12.ne
  have a2 := hb x₁ (h12.trans h23).ne
  have a3 := hc x₁ (h12.trans (h23.trans h34)).ne
  simp only [ht.symm x₃ x₁, ht.symm x₄ x₁, ht.symm x₃ x₂, ht.symm x₄ x₂, ht.symm x₄ x₃] at a1 a2 a3
  packet_tac (t x₂ x₃ < t x₂ x₄) (t x₁ x₃ < t x₁ x₄) (t x₁ x₂ < t x₁ x₄) (t x₁ x₂ < t x₁ x₃)

lemma packet₂ (ha : Adj t x₁ x₃ x₄) (hb : Adj t x₃ x₁ x₄) (hc : Adj t x₄ x₁ x₃) :
    AtMostOneChange [σ {x₂, x₃, x₄}, !σ {x₁, x₃, x₄}, σ {x₁, x₂, x₄}, σ {x₁, x₂, x₃}] := by
  rw [ht.sign _ _ _ h23 h34, ht.sign _ _ _ (h12.trans h23) h34,
    ht.sign _ _ _ h12 (h23.trans h34), ht.sign _ _ _ h12 h23]
  have m1 := ht.mono _ _ _ h23 h34
  have m2 := ht.mono _ _ _ (h12.trans h23) h34
  have m3 := ht.mono _ _ _ h12 (h23.trans h34)
  have m4 := ht.mono _ _ _ h12 h23
  unfold Mono3 at m1 m2 m3 m4
  have a1 := ha x₂ h12.ne'
  have a2 := hb x₂ h23.ne
  have a3 := hc x₂ (h23.trans h34).ne
  simp only [ht.symm x₄ x₁, ht.symm x₄ x₂, ht.symm x₄ x₃] at a1 a2 a3
  packet_tac (t x₂ x₃ < t x₂ x₄) (t x₁ x₃ < t x₁ x₄) (t x₁ x₂ < t x₁ x₄) (t x₁ x₂ < t x₁ x₃)

lemma packet₃ (ha : Adj t x₁ x₂ x₄) (hb : Adj t x₂ x₁ x₄) (hc : Adj t x₄ x₁ x₂) :
    AtMostOneChange [σ {x₂, x₃, x₄}, σ {x₁, x₃, x₄}, !σ {x₁, x₂, x₄}, σ {x₁, x₂, x₃}] := by
  rw [ht.sign _ _ _ h23 h34, ht.sign _ _ _ (h12.trans h23) h34,
    ht.sign _ _ _ h12 (h23.trans h34), ht.sign _ _ _ h12 h23]
  have m1 := ht.mono _ _ _ h23 h34
  have m2 := ht.mono _ _ _ (h12.trans h23) h34
  have m3 := ht.mono _ _ _ h12 (h23.trans h34)
  have m4 := ht.mono _ _ _ h12 h23
  unfold Mono3 at m1 m2 m3 m4
  have a1 := ha x₃ (h12.trans h23).ne'
  have a2 := hb x₃ h23.ne'
  have a3 := hc x₃ h34.ne
  simp only [ht.symm x₂ x₁] at a1 a2 a3
  packet_tac (t x₂ x₃ < t x₂ x₄) (t x₁ x₃ < t x₁ x₄) (t x₁ x₂ < t x₁ x₄) (t x₁ x₂ < t x₁ x₃)

lemma packet₄ (ha : Adj t x₁ x₂ x₃) (hb : Adj t x₂ x₁ x₃) (hc : Adj t x₃ x₁ x₂) :
    AtMostOneChange [σ {x₂, x₃, x₄}, σ {x₁, x₃, x₄}, σ {x₁, x₂, x₄}, !σ {x₁, x₂, x₃}] := by
  rw [ht.sign _ _ _ h23 h34, ht.sign _ _ _ (h12.trans h23) h34,
    ht.sign _ _ _ h12 (h23.trans h34), ht.sign _ _ _ h12 h23]
  have m1 := ht.mono _ _ _ h23 h34
  have m2 := ht.mono _ _ _ (h12.trans h23) h34
  have m3 := ht.mono _ _ _ h12 (h23.trans h34)
  have m4 := ht.mono _ _ _ h12 h23
  unfold Mono3 at m1 m2 m3 m4
  have a1 := ha x₄ (h12.trans (h23.trans h34)).ne'
  have a2 := hb x₄ (h23.trans h34).ne'
  have a3 := hc x₄ h34.ne'
  simp only [ht.symm x₂ x₁, ht.symm x₃ x₁, ht.symm x₃ x₂] at a1 a2 a3
  packet_tac (t x₂ x₃ < t x₂ x₄) (t x₁ x₃ < t x₁ x₄) (t x₁ x₂ < t x₁ x₄) (t x₁ x₂ < t x₁ x₃)

end Packets

/-- A triple whose crossings are consecutive on each of its lines can be flipped: the flipped
signs satisfy the 4-packet condition (`packet₁` … `packet₄`). -/
theorem isSig_flip (ht : IsTiming σ t) {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (ha : Adj t a b c) (hb : Adj t b a c) (hc : Adj t c a b) :
    IsSig (update σ {a, b, c} (!σ {a, b, c})) := by
  have hσ : IsSig σ := isSig_of_mono ht.mono ht.sign
  intro x₁ x₂ x₃ x₄ h12 h23 h34
  have eqT : ∀ p q r : Fin n, p < q → q < r →
      (({p, q, r} : Finset (Fin n)) = {a, b, c} ↔ p = a ∧ q = b ∧ r = c) := fun p q r h1 h2 =>
    ⟨fun h => key_sorted_eq Fin.val_injective h1 h2 hab hbc h, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  simp only [update_apply, eqT _ _ _ h23 h34, eqT _ _ _ (h12.trans h23) h34,
    eqT _ _ _ h12 (h23.trans h34), eqT _ _ _ h12 h23]
  have v12 := Fin.lt_def.1 h12
  have v23 := Fin.lt_def.1 h23
  have v34 := Fin.lt_def.1 h34
  by_cases e1 : x₂ = a ∧ x₃ = b ∧ x₄ = c
  · obtain ⟨rfl, rfl, rfl⟩ := e1
    rw [if_pos ⟨rfl, rfl, rfl⟩, if_neg (by rintro ⟨h, -⟩; exact h12.ne h),
      if_neg (by rintro ⟨h, -⟩; exact h12.ne h), if_neg (by rintro ⟨h, -⟩; exact h12.ne h)]
    exact packet₁ ht h12 h23 h34 ha hb hc
  by_cases e2 : x₁ = a ∧ x₃ = b ∧ x₄ = c
  · obtain ⟨rfl, rfl, rfl⟩ := e2
    rw [if_neg (by rintro ⟨h, -⟩; exact h12.ne' h), if_pos ⟨rfl, rfl, rfl⟩,
      if_neg (by rintro ⟨-, h, -⟩; exact h23.ne h), if_neg (by rintro ⟨-, h, -⟩; exact h23.ne h)]
    exact packet₂ ht h12 h23 h34 ha hb hc
  by_cases e3 : x₁ = a ∧ x₂ = b ∧ x₄ = c
  · obtain ⟨rfl, rfl, rfl⟩ := e3
    rw [if_neg (by rintro ⟨h, -⟩; exact h12.ne' h), if_neg (by rintro ⟨-, h, -⟩; exact h23.ne' h),
      if_pos ⟨rfl, rfl, rfl⟩, if_neg (by rintro ⟨-, -, h⟩; exact h34.ne h)]
    exact packet₃ ht h12 h23 h34 ha hb hc
  by_cases e4 : x₁ = a ∧ x₂ = b ∧ x₃ = c
  · obtain ⟨rfl, rfl, rfl⟩ := e4
    rw [if_neg (by rintro ⟨h, -⟩; exact h12.ne' h), if_neg (by rintro ⟨-, h, -⟩; exact h23.ne' h),
      if_neg (by rintro ⟨-, -, h⟩; exact h34.ne' h), if_pos ⟨rfl, rfl, rfl⟩]
    exact packet₄ ht h12 h23 h34 ha hb hc
  rw [if_neg e1, if_neg e2, if_neg e3, if_neg e4]
  exact hσ x₁ x₂ x₃ x₄ h12 h23 h34

/-- A triple whose crossings are consecutive on each of its lines is a fliple. -/
theorem isFliple_of_adj (ht : IsTiming σ t) {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hx : Adj t x y z) (hy : Adj t y x z) (hz : Adj t z x y) :
    IsFliple σ {x, y, z} := by
  have hσ : IsSig σ := isSig_of_mono ht.mono ht.sign
  have key : ∀ a b c : Fin n, a < b → b < c → Adj t a b c → Adj t b a c → Adj t c a b →
      IsFliple σ {a, b, c} := fun a b c hab hbc ha hb hc =>
    ⟨card_three hab hbc, hσ, isSig_flip ht hab hbc ha hb hc⟩
  have e : ∀ a b c : Fin n, ({x, y, z} : Finset (Fin n)) = {a, b, c} →
      IsFliple σ {a, b, c} → IsFliple σ {x, y, z} := fun a b c h h' => h ▸ h'
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hxz with h3 | h3
  · exact key x y z h1 h2 hx hy hz
  · exact absurd (h1.trans h2) (not_lt.2 h3.le)
  · exact e x z y (by ext; simp; tauto) (key x z y h3 h2 hx.swap hz hy)
  · exact e z x y (by ext; simp; tauto) (key z x y h3 h1 hz hx.swap hy.swap)
  · exact e y x z (by ext; simp; tauto) (key y x z h1 h3 hy hx hz.swap)
  · exact e y z x (by ext; simp; tauto) (key y z x h2 h3 hy.swap hz.swap hx)
  · exact absurd (h2.trans h1) (not_lt.2 h3.le)
  · exact e z y x (by ext; simp; tauto) (key z y x h2 h1 hz.swap hy.swap hx.swap)

/-! ## Counting -/

/-- The time of a crossing. -/
def tkey (t : Fin n → Fin n → ℕ) (p : Fin n × Fin n) : ℕ := t p.1 p.2

/-- The crossings of level `i`. -/
def levSet (t : Fin n → Fin n → ℕ) (i : ℕ) : Finset (Fin n × Fin n) :=
  (prs n).filter (fun p => lev t p.1 p.2 = i)

lemma mem_prs {p : Fin n × Fin n} : p ∈ prs n ↔ p.1 < p.2 := by simp [prs]

lemma mem_levSet {i : ℕ} {p : Fin n × Fin n} : p ∈ levSet t i ↔ p.1 < p.2 ∧ lev t p.1 p.2 = i := by
  simp [levSet, prs]

lemma injOn_tkey (ht : IsTiming σ t) : Set.InjOn (tkey t) (prs n : Set (Fin n × Fin n)) := by
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
  rw [mem_coe, mem_prs] at hp hq
  simp only [tkey] at h hp hq
  rcases ht.inj a b c d hp.ne hq.ne h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd (hp.trans hq) (lt_irrefl _)

lemma injOn_levSet (ht : IsTiming σ t) (i : ℕ) :
    Set.InjOn (tkey t) (levSet t i : Set (Fin n × Fin n)) :=
  (injOn_tkey ht).mono (coe_subset.2 (filter_subset _ _))

/-- Consecutive crossings of a level bound a face. -/
lemma succIn_face {i : ℕ} {P Q U L : Fin n} (h : SuccIn (levSet t i) (tkey t) (P, Q) (U, L)) :
    IsFace t i P Q U L := by
  obtain ⟨hp, hq, hlt, hgap⟩ := h
  rw [mem_levSet] at hp hq
  refine ⟨hp.1, hq.1, hp.2, hq.2, hlt, fun a b hab h1 h2 hl => hgap (a, b) ?_ ⟨h1, h2⟩⟩
  exact mem_levSet.2 ⟨hab, hl⟩

open Classical in
/-- The crossing `p` starts a triangle face. -/
noncomputable def triInd (t : Fin n → Fin n → ℕ) (p : Fin n × Fin n) : ℕ :=
  if ∃ q : Fin n × Fin n, SuccIn (levSet t (lev t p.1 p.2)) (tkey t) p q ∧
    FaceTri t p.1 p.2 q.1 q.2 then 1 else 0

/-- Summed over one level: `Σ (cR + cL) ≤ 2 (#level - 1) + #triangles`. -/
lemma level_bound (ht : IsTiming σ t) {i : ℕ} (hi : i + 1 < n) :
    ∑ p ∈ levSet t i, (cR t p + cL t p) + 2 ≤
      2 * (levSet t i).card + ∑ p ∈ levSet t i, triInd t p := by
  obtain ⟨a, b, hab, hl⟩ := exists_lev ht hi
  refine sum_le_succ (cR t) (cL t) (triInd t) ⟨(a, b), mem_levSet.2 ⟨hab, hl⟩⟩
    (injOn_levSet ht i) ?_ ?_ ?_
  · rintro ⟨P, Q⟩ ⟨U, L⟩ h
    have hf := succIn_face h
    rcases face_charge ht hf with h' | ⟨h', htri⟩
    · omega
    · have : triInd t (P, Q) = 1 := by
        unfold triInd
        rw [if_pos]
        refine ⟨(U, L), ?_, htri⟩
        simp only
        rw [hf.lev₁]
        exact h
      omega
  · rintro ⟨U, L⟩ hm hmin
    have hm' := mem_levSet.1 hm
    refine cL_first ht hm'.1 fun c d hcd h1 h2 => ?_
    have := hmin (c, d) (mem_levSet.2 ⟨hcd, h2.trans hm'.2⟩)
    simp only [tkey] at this
    omega
  · rintro ⟨P, Q⟩ hm hmax
    have hm' := mem_levSet.1 hm
    refine cR_last ht hm'.1 fun c d hcd h1 h2 => ?_
    have := hmax (c, d) (mem_levSet.2 ⟨hcd, h2.trans hm'.2⟩)
    simp only [tkey] at this
    omega

/-- **FK's double count**: `n (n - 2) + 2 (n - 1) ≤ n (n - 1) + #triangles`. -/
theorem count_tri (ht : IsTiming σ t) :
    n * (n - 2) + 2 * (n - 1) ≤ n * (n - 1) + ∑ p ∈ prs n, triInd t p := by
  have hmaps : ∀ p ∈ prs n, lev t p.1 p.2 ∈ range (n - 1) := fun p hp => by
    have := lev_succ_lt ht (mem_prs.1 hp)
    exact mem_range.2 (by omega)
  have hfib : ∀ f : Fin n × Fin n → ℕ,
      ∑ i ∈ range (n - 1), ∑ p ∈ levSet t i, f p = ∑ p ∈ prs n, f p :=
    fun f => sum_fiberwise_of_maps_to hmaps f
  have hcard : (prs n).card = ∑ i ∈ range (n - 1), (levSet t i).card :=
    card_eq_sum_card_fiberwise hmaps
  have h1 := sum_charge ht
  have h2 : ∑ i ∈ range (n - 1), (∑ p ∈ levSet t i, (cR t p + cL t p) + 2) ≤
      ∑ i ∈ range (n - 1), (2 * (levSet t i).card + ∑ p ∈ levSet t i, triInd t p) :=
    sum_le_sum fun i hi => level_bound ht (by have := mem_range.1 hi; omega)
  rw [sum_add_distrib, sum_add_distrib, hfib, hfib, ← mul_sum, ← hcard, sum_const, card_range,
    Nat.nsmul_eq_mul] at h2
  have h3 := two_mul_card_prs (n := n)
  omega

/-- A triangle face gives a fliple through `p` in which `p` is the earliest crossing. -/
lemma exists_fliple_of_tri (ht : IsTiming σ t) {p : Fin n × Fin n} (hp : p ∈ prs n)
    (h : ∃ q : Fin n × Fin n, SuccIn (levSet t (lev t p.1 p.2)) (tkey t) p q ∧
      FaceTri t p.1 p.2 q.1 q.2) :
    ∃ F, IsFliple σ F ∧ p.1 ∈ F ∧ p.2 ∈ F ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → t p.1 p.2 ≤ t x y := by
  obtain ⟨P, Q⟩ := p
  obtain ⟨⟨U, L⟩, -, htri⟩ := h
  have hPQ : P < Q := mem_prs.1 hp
  simp only at htri ⊢
  have tri : ∀ R : Fin n, P ≠ R → Q ≠ R → t P Q ≤ t P R → t P Q ≤ t Q R →
      ∀ x ∈ ({P, Q, R} : Finset (Fin n)), ∀ y ∈ ({P, Q, R} : Finset (Fin n)), x ≠ y →
        t P Q ≤ t x y := by
    intro R _ _ h1 h2 x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hxy ⊢ <;>
      first | exact absurd rfl hxy | exact le_rfl | exact h1 | exact h2 |
        exact (ht.symm _ _).le | exact h1.trans_eq (ht.symm _ _) | exact h2.trans_eq (ht.symm _ _)
  rcases htri with ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩
  · refine ⟨{P, Q, L}, isFliple_of_adj ht hPQ.ne h1.ne₂.symm h3.ne₂.symm h1.adj h3.adj h2.adj,
      by simp, by simp, tri L h1.ne₂.symm h3.ne₂.symm h1.lt.le ?_⟩
    have := h3.lt
    rw [ht.symm Q P] at this
    exact this.le
  · refine ⟨{P, Q, U}, isFliple_of_adj ht hPQ.ne h3.ne₂.symm h1.ne₂.symm h3.adj h1.adj
      h2.adj.swap, by simp, by simp, tri U h3.ne₂.symm h1.ne₂.symm h3.lt.le ?_⟩
    have := h1.lt
    rw [ht.symm Q P] at this
    exact this.le

end Pca.FlipGraph.PL.FK

namespace Pca.FlipGraph.PL

open FK

/-- **Felsner–Kriegel** (FK Theorem 2(1)): every simple Euclidean arrangement of `n`
pseudolines has at least `n - 2` triangles. In the signotope model: at least `n - 2` fliples. -/
theorem felsner_kriegel {n : ℕ} (σ : Finset (Fin n) → Bool) (hσ : IsSig σ) :
    ∃ F : Finset (Finset (Fin n)), n - 2 ≤ F.card ∧ ∀ T ∈ F, IsFliple σ T := by
  classical
  obtain ⟨t, ht⟩ := exists_timing hσ
  let Tri : Fin n × Fin n → Prop := fun p => ∃ q : Fin n × Fin n,
    SuccIn (levSet t (lev t p.1 p.2)) (tkey t) p q ∧ FaceTri t p.1 p.2 q.1 q.2
  let S := (prs n).filter Tri
  have hS : ∀ p ∈ S, ∃ F, IsFliple σ F ∧ p.1 ∈ F ∧ p.2 ∈ F ∧
      ∀ x ∈ F, ∀ y ∈ F, x ≠ y → t p.1 p.2 ≤ t x y := fun p hp =>
    exists_fliple_of_tri ht (mem_filter.1 hp).1 (mem_filter.1 hp).2
  let f : Fin n × Fin n → Finset (Fin n) := fun p =>
    if hp : p ∈ S then Classical.choose (hS p hp) else ∅
  have hf : ∀ p (hp : p ∈ S), f p = Classical.choose (hS p hp) := fun p hp => dif_pos hp
  have hinj : Set.InjOn f S := by
    intro p hp q hq hpq
    have sp := Classical.choose_spec (hS p hp)
    have sq := Classical.choose_spec (hS q hq)
    rw [← hf p hp] at sp
    rw [← hf q hq, ← hpq] at sq
    have hp' := mem_prs.1 (mem_filter.1 hp).1
    have hq' := mem_prs.1 (mem_filter.1 hq).1
    have e1 := sp.2.2.2 q.1 sq.2.1 q.2 sq.2.2.1 hq'.ne
    have e2 := sq.2.2.2 p.1 sp.2.1 p.2 sp.2.2.1 hp'.ne
    exact injOn_tkey ht (mem_filter.1 hp).1 (mem_filter.1 hq).1 (le_antisymm e1 e2)
  refine ⟨S.image f, ?_, fun T hT => ?_⟩
  · rw [card_image_of_injOn hinj]
    have hc := count_tri ht
    have hsum : ∑ p ∈ prs n, triInd t p = S.card := by
      rw [card_filter]
      rfl
    rw [hsum] at hc
    rcases Nat.lt_or_ge n 2 with hn | hn
    · omega
    · have : n * (n - 1) = n * (n - 2) + n := by
        rw [← mul_add_one]
        congr 1
        omega
      omega
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hT
    rw [hf p hp]
    exact (Classical.choose_spec (hS p hp)).1

end Pca.FlipGraph.PL
