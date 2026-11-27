/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# Local tools for signotopes: flips, extreme elements, shellable signotopes

FROS = Y. Alves Radtke, S. Felsner, J. Obenaus, S. Roch, M. Scheucher, B. Vogtenhuber, *Flip Graph
Connectivity for Arrangements of Pseudolines and Pseudocircles*, https://arxiv.org/abs/2310.19711.

* `flipAt σ T`: the sign of `T` changed (a triangle flip if `T` is a fliple).
* `IsMid e T`, `extVal d e T`: the sign of a triple containing an extreme element `e` (all
  crossings above `e` if `d`, below otherwise), see `shellSign`. `IsExtreme σ e d`.
* `amoc_ext`: in a 4-packet, if the three triples through `f` have the signs of an extreme `f`,
  the fourth sign is arbitrary.
* `isSig_flip_flip`: fliples sharing at most one element can be flipped one after the other.
* `shellSig p ε`: the shellable signotope with shelling key `p` and directions `ε`.
* `no_three_extreme`: three elements cannot all be extreme if there is a fourth.
-/
import Pca.FlipGraph.PL.Defs
import Pca.Great.Sig_Twist
import Mathlib.Tactic.Linarith

open Finset Function Pca.Great.Sig

namespace Pca.FlipGraph.PL

variable {n : ℕ}

/-- The sign of `T` changed. -/
def flipAt (σ : Finset (Fin n) → Bool) (T : Finset (Fin n)) : Finset (Fin n) → Bool :=
  update σ T (!σ T)

lemma flipAt_self (σ : Finset (Fin n) → Bool) (T : Finset (Fin n)) : flipAt σ T T = !σ T := by
  simp [flipAt]

lemma flipAt_ne (σ : Finset (Fin n) → Bool) {T Y : Finset (Fin n)} (h : Y ≠ T) :
    flipAt σ T Y = σ Y := by
  simp [flipAt, h]

lemma flipAt_flipAt (σ : Finset (Fin n) → Bool) (T : Finset (Fin n)) :
    flipAt (flipAt σ T) T = σ := by
  funext Y
  by_cases h : Y = T
  · subst h; simp [flipAt_self]
  · simp [flipAt_ne _ h]

/-- `e` is the middle element of the triple `T`. -/
def IsMid (e : Fin n) (T : Finset (Fin n)) : Prop := ∃ a ∈ T, ∃ c ∈ T, a < e ∧ e < c

instance (e : Fin n) (T : Finset (Fin n)) : Decidable (IsMid e T) := by
  unfold IsMid; infer_instance

/-- The sign of a triple `T` through an extreme element `e` (see `shellSign`): `d` unless `e` is
the middle element of `T`. -/
def extVal (d : Bool) (e : Fin n) (T : Finset (Fin n)) : Bool := d ^^ decide (IsMid e T)

/-- `e` is **extreme** in `σ` with direction `d`: all crossings of other lines are above `e` (if
`d`) resp. below `e`. -/
def IsExtreme (σ : Finset (Fin n) → Bool) (e : Fin n) (d : Bool) : Prop :=
  ∀ T : Finset (Fin n), T.card = 3 → e ∈ T → σ T = extVal d e T

section Triples

variable {a b c : Fin n}

lemma card_three (hab : a < b) (hbc : b < c) : ({a, b, c} : Finset (Fin n)).card = 3 :=
  card_eq_three.2 ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩

lemma not_isMid_left (hab : a < b) (hbc : b < c) : ¬ IsMid a {a, b, c} := by
  rintro ⟨x, hx, -, -, hxa, -⟩
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact lt_irrefl _ hxa
  · exact lt_asymm hab hxa
  · exact lt_asymm (hab.trans hbc) hxa

lemma isMid_mid (hab : a < b) (hbc : b < c) : IsMid b {a, b, c} :=
  ⟨a, by simp, c, by simp, hab, hbc⟩

lemma not_isMid_right (hab : a < b) (hbc : b < c) : ¬ IsMid c {a, b, c} := by
  rintro ⟨-, -, x, hx, -, hcx⟩
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact lt_asymm (hab.trans hbc) hcx
  · exact lt_asymm hbc hcx
  · exact lt_irrefl _ hcx

lemma extVal_left (d : Bool) (hab : a < b) (hbc : b < c) : extVal d a {a, b, c} = d := by
  simp [extVal, not_isMid_left hab hbc]

lemma extVal_mid (d : Bool) (hab : a < b) (hbc : b < c) : extVal d b {a, b, c} = !d := by
  simp [extVal, isMid_mid hab hbc]

lemma extVal_right (d : Bool) (hab : a < b) (hbc : b < c) : extVal d c {a, b, c} = d := by
  simp [extVal, not_isMid_right hab hbc]

/-- Every 3-subset is `{a, b, c}` with `a < b < c`. -/
lemma exists_sorted {T : Finset (Fin n)} (h : T.card = 3) :
    ∃ a b c : Fin n, a < b ∧ b < c ∧ T = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 h
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact ⟨x, y, z, h1, h3, rfl⟩
  · exact ⟨x, z, y, h2, h3, by ext; simp only [mem_insert, mem_singleton]; tauto⟩
  · exact absurd (h1.trans h3) (not_lt.2 h2.le)
  · exact ⟨z, x, y, h2, h1, by ext; simp only [mem_insert, mem_singleton]; tauto⟩
  · exact ⟨y, x, z, h1, h2, by ext; simp only [mem_insert, mem_singleton]; tauto⟩
  · exact absurd (h3.trans h1) (not_lt.2 h2.le)
  · exact ⟨y, z, x, h3, h2, by ext; simp only [mem_insert, mem_singleton]; tauto⟩
  · exact ⟨z, y, x, h3, h1, by ext; simp only [mem_insert, mem_singleton]; tauto⟩

/-- A 3-subset containing `e` is `{e, x, y}`. -/
lemma eq_insert_pair {T : Finset (Fin n)} {e : Fin n} (h : T.card = 3) (he : e ∈ T) :
    ∃ x y, x ≠ e ∧ y ≠ e ∧ x ≠ y ∧ T = {e, x, y} := by
  have h2 : (T.erase e).card = 2 := by rw [card_erase_of_mem he, h]
  obtain ⟨x, y, hxy, hT⟩ := card_eq_two.1 h2
  have hx : x ∈ T.erase e := by rw [hT]; simp
  have hy : y ∈ T.erase e := by rw [hT]; simp
  refine ⟨x, y, (mem_erase.1 hx).1, (mem_erase.1 hy).1, hxy, ?_⟩
  rw [← insert_erase he, hT]

/-- For `T ∋ e`, the parity of the elements of `T` below `e` says whether `e` is the middle one. -/
lemma parity_iff_isMid {T : Finset (Fin n)} {e : Fin n} (h : T.card = 3) (he : e ∈ T) :
    (T.filter (fun x => x.val < e.val)).card % 2 = 1 ↔ IsMid e T := by
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted h
  have hab' := Fin.lt_def.1 hab
  have hbc' := Fin.lt_def.1 hbc
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · have : ({e, b, c} : Finset (Fin n)).filter (fun x => x.val < e.val) = ∅ := by
      ext x; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      rintro (rfl | rfl | rfl) <;> omega
    rw [this]; simp [not_isMid_left hab hbc]
  · have : ({a, e, c} : Finset (Fin n)).filter (fun x => x.val < e.val) = {a} := by
      ext x; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩ <;> first | rfl | omega
      · rintro rfl; exact ⟨Or.inl rfl, hab'⟩
    rw [this]; simp [isMid_mid hab hbc]
  · have : ({a, b, e} : Finset (Fin n)).filter (fun x => x.val < e.val) = {a, b} := by
      ext x; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩ <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
      · rintro (rfl | rfl) <;> refine ⟨by simp, by omega⟩
    rw [this, card_pair hab.ne]; simp [not_isMid_right hab hbc]

/-- Sorted triples in a key order are equal elementwise. -/
lemma key_sorted_eq {α : Type*} [DecidableEq α] {p : α → ℕ} (hp : Injective p)
    {a b c a' b' c' : α} (h1 : p a < p b) (h2 : p b < p c) (h1' : p a' < p b')
    (h2' : p b' < p c') (h : ({a, b, c} : Finset α) = {a', b', c'}) :
    a = a' ∧ b = b' ∧ c = c' := by
  have mem : ∀ x : α, x ∈ ({a, b, c} : Finset α) → p x = p a' ∨ p x = p b' ∨ p x = p c' := by
    intro x hx
    rw [h] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  have mem' : ∀ x : α, x ∈ ({a', b', c'} : Finset α) → p x = p a ∨ p x = p b ∨ p x = p c := by
    intro x hx
    rw [← h] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  have ha := mem a (by simp)
  have hb := mem b (by simp)
  have hc := mem c (by simp)
  have ha' := mem' a' (by simp)
  have hb' := mem' b' (by simp)
  have hc' := mem' c' (by simp)
  refine ⟨hp ?_, hp ?_, hp ?_⟩ <;> omega

end Triples

/-- Signotopes stay signotopes after reversing all signs. -/
lemma isSig_not {σ : Finset (Fin n) → Bool} (h : IsSig σ) : IsSig (fun T => !σ T) := by
  intro x₁ x₂ x₃ x₄ h12 h23 h34
  apply amoc_of_not
  simpa using h x₁ x₂ x₃ x₄ h12 h23 h34

lemma flipAt_not (σ : Finset (Fin n) → Bool) (T : Finset (Fin n)) :
    flipAt (fun Y => !σ Y) T = fun Y => !flipAt σ T Y := by
  funext Y
  by_cases h : Y = T
  · subst h; simp [flipAt_self]
  · simp [flipAt_ne _ h]

/-- **4-packet with an extreme element**: if the three triples through `f` have the signs
`extVal d f`, then the signs have at most one change, whatever the fourth sign. -/
lemma amoc_ext {g : Finset (Fin n) → Bool} {d : Bool} {x₁ x₂ x₃ x₄ f : Fin n} (h12 : x₁ < x₂)
    (h23 : x₂ < x₃) (h34 : x₃ < x₄) (hf : f = x₁ ∨ f = x₂ ∨ f = x₃ ∨ f = x₄)
    (hg : ∀ Y : Finset (Fin n), f ∈ Y → (Y = {x₂, x₃, x₄} ∨ Y = {x₁, x₃, x₄} ∨ Y = {x₁, x₂, x₄} ∨
      Y = {x₁, x₂, x₃}) → g Y = extVal d f Y) :
    AtMostOneChange [g {x₂, x₃, x₄}, g {x₁, x₃, x₄}, g {x₁, x₂, x₄}, g {x₁, x₂, x₃}] := by
  rcases hf with rfl | rfl | rfl | rfl
  · rw [hg {f, x₃, x₄} (by simp) (by simp), hg {f, x₂, x₄} (by simp) (by simp),
      hg {f, x₂, x₃} (by simp) (by simp), extVal_left d (h12.trans h23) h34,
      extVal_left d h12 (h23.trans h34), extVal_left d h12 h23]
    bool_cases [g {x₂, x₃, x₄}, d]
  · rw [hg {f, x₃, x₄} (by simp) (by simp), hg {x₁, f, x₄} (by simp) (by simp),
      hg {x₁, f, x₃} (by simp) (by simp), extVal_left d h23 h34,
      extVal_mid d h12 (h23.trans h34), extVal_mid d h12 h23]
    bool_cases [g {x₁, x₃, x₄}, d]
  · rw [hg {x₂, f, x₄} (by simp) (by simp), hg {x₁, f, x₄} (by simp) (by simp),
      hg {x₁, x₂, f} (by simp) (by simp), extVal_mid d h23 h34,
      extVal_mid d (h12.trans h23) h34, extVal_right d h12 h23]
    bool_cases [g {x₁, x₂, x₄}, d]
  · rw [hg {x₂, x₃, f} (by simp) (by simp), hg {x₁, x₃, f} (by simp) (by simp),
      hg {x₁, x₂, f} (by simp) (by simp), extVal_right d h23 h34,
      extVal_right d (h12.trans h23) h34, extVal_right d h12 (h23.trans h34)]
    bool_cases [g {x₁, x₂, x₃}, d]

lemma card_four_le (x₁ x₂ x₃ x₄ : Fin n) : ({x₁, x₂, x₃, x₄} : Finset (Fin n)).card ≤ 4 := by
  have h1 := card_insert_le x₁ ({x₂, x₃, x₄} : Finset (Fin n))
  have h2 := card_insert_le x₂ ({x₃, x₄} : Finset (Fin n))
  have h3 := card_insert_le x₃ ({x₄} : Finset (Fin n))
  simp only [card_singleton] at h3
  omega

/-- **Compatible flips** (FROS Lemma 17): fliples sharing at most one element can both be
flipped. -/
lemma isSig_flip_flip {σ : Finset (Fin n) → Bool} {T T' : Finset (Fin n)} (hT : T.card = 3)
    (hT' : T'.card = 3) (hi : (T ∩ T').card ≤ 1) (h1 : IsSig (flipAt σ T))
    (h2 : IsSig (flipAt σ T')) : IsSig (flipAt (flipAt σ T) T') := by
  have hne : T ≠ T' := by rintro rfl; rw [inter_self, hT] at hi; omega
  intro x₁ x₂ x₃ x₄ h12 h23 h34
  set X : Finset (Fin n) := {x₁, x₂, x₃, x₄}
  have s1 : ({x₂, x₃, x₄} : Finset (Fin n)) ⊆ X := by intro y; simp [X]; tauto
  have s2 : ({x₁, x₃, x₄} : Finset (Fin n)) ⊆ X := by intro y; simp [X]; tauto
  have s3 : ({x₁, x₂, x₄} : Finset (Fin n)) ⊆ X := by intro y; simp [X]; tauto
  have s4 : ({x₁, x₂, x₃} : Finset (Fin n)) ⊆ X := by intro y; simp [X]; tauto
  have hnot : ¬ (T ⊆ X ∧ T' ⊆ X) := by
    rintro ⟨hTX, hT'X⟩
    have hu := card_union_add_card_inter T T'
    have h5 := card_le_card (union_subset hTX hT'X)
    have h4 : X.card ≤ 4 := card_four_le x₁ x₂ x₃ x₄
    omega
  by_cases hTX : T ⊆ X
  · have hY : ∀ Y ⊆ X, flipAt (flipAt σ T) T' Y = flipAt σ T Y := fun Y hY =>
      flipAt_ne _ (fun h => hnot ⟨hTX, h ▸ hY⟩)
    rw [hY _ s1, hY _ s2, hY _ s3, hY _ s4]
    exact h1 x₁ x₂ x₃ x₄ h12 h23 h34
  · have hY : ∀ Y ⊆ X, flipAt (flipAt σ T) T' Y = flipAt σ T' Y := by
      intro Y hY
      have hYT : Y ≠ T := fun h => hTX (h ▸ hY)
      unfold flipAt
      rw [update_apply, update_apply, update_apply, if_neg hYT, update_apply, if_neg hne.symm]
    rw [hY _ s1, hY _ s2, hY _ s3, hY _ s4]
    exact h2 x₁ x₂ x₃ x₄ h12 h23 h34

/-- Fliples sharing at most one element: the second is a fliple after flipping the first. -/
lemma isFliple_flipAt {σ : Finset (Fin n) → Bool} {T T' : Finset (Fin n)} (h : IsFliple σ T)
    (h' : IsFliple σ T') (hi : (T ∩ T').card ≤ 1) : IsFliple (flipAt σ T) T' :=
  ⟨h'.1, h.2.2, isSig_flip_flip h.1 h'.1 hi h.2.2 h'.2.2⟩

section Shell

variable (p : Fin n → ℕ) (ε : Fin n → Bool)

/-- The shellable signotope with shelling key `p` and directions `ε`: the sign of a triple is that
of its `p`-first element as an extreme element. -/
def shellSig (X : Finset (Fin n)) : Bool :=
  decide (X.card = 3 ∧ ∃ e ∈ X, (∀ y ∈ X, y ≠ e → p e < p y) ∧ extVal (ε e) e X = true)

variable {p}

lemma shellSig_eq {X : Finset (Fin n)} {e : Fin n} (hX : X.card = 3) (he : e ∈ X)
    (hfirst : ∀ y ∈ X, y ≠ e → p e < p y) : shellSig p ε X = extVal (ε e) e X := by
  have huniq : ∀ e' ∈ X, (∀ y ∈ X, y ≠ e' → p e' < p y) → e' = e := by
    intro e' he' h'
    by_contra hne
    exact lt_asymm (hfirst e' he' hne) (h' e he (Ne.symm hne))
  unfold shellSig
  cases hv : extVal (ε e) e X
  · rw [decide_eq_false_iff_not]
    rintro ⟨-, e', he', h', hv'⟩
    rw [huniq e' he' h', hv] at hv'
    exact Bool.false_ne_true hv'
  · simp only [decide_eq_true_eq]
    exact ⟨hX, e, he, hfirst, hv⟩

lemma exists_first (hp : Injective p) {X : Finset (Fin n)} (hX : X.Nonempty) :
    ∃ e ∈ X, ∀ y ∈ X, y ≠ e → p e < p y := by
  obtain ⟨e, he, hmin⟩ := exists_min_image X p hX
  exact ⟨e, he, fun y hy hne => lt_of_le_of_ne (hmin y hy) (fun h => hne (hp h).symm)⟩

lemma isSig_shellSig (hp : Injective p) : IsSig (shellSig p ε) := by
  intro x₁ x₂ x₃ x₄ h12 h23 h34
  set X : Finset (Fin n) := {x₁, x₂, x₃, x₄}
  obtain ⟨f, hfX, hf⟩ := exists_first hp (⟨x₁, by simp [X]⟩ : X.Nonempty)
  refine amoc_ext (d := ε f) h12 h23 h34 (by simpa [X] using hfX) fun Y hfY hY => ?_
  have hYX : Y ⊆ X := by
    rcases hY with rfl | rfl | rfl | rfl <;> intro y <;> simp [X] <;> tauto
  have hY3 : Y.card = 3 := by
    rcases hY with rfl | rfl | rfl | rfl
    · exact card_three h23 h34
    · exact card_three (h12.trans h23) h34
    · exact card_three h12 (h23.trans h34)
    · exact card_three h12 h23
  exact shellSig_eq ε hY3 hfY fun y hy hne => hf y (hYX hy) hne

lemma isShellable_shellSig (hp : Injective p) : IsShellable (shellSig p ε) := by
  refine ⟨p, ε, hp, fun a b c hab hbc => ?_⟩
  have h3 := card_three hab hbc
  have pab : p a ≠ p b := fun h => hab.ne (hp h)
  have pbc : p b ≠ p c := fun h => hbc.ne (hp h)
  have pac : p a ≠ p c := fun h => (hab.trans hbc).ne (hp h)
  have hf : ∀ e ∈ ({a, b, c} : Finset (Fin n)), p e < p a ∨ e = a → p e < p b ∨ e = b →
      p e < p c ∨ e = c → ∀ y ∈ ({a, b, c} : Finset (Fin n)), y ≠ e → p e < p y := by
    intro e _ ha hb hc y hy hne
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ha.resolve_right (Ne.symm hne)
    · exact hb.resolve_right (Ne.symm hne)
    · exact hc.resolve_right (Ne.symm hne)
  unfold shellSign
  split_ifs with h1 h2
  · rw [shellSig_eq ε h3 (by simp) (hf a (by simp) (Or.inr rfl) (Or.inl h1.1) (Or.inl h1.2)),
      extVal_left _ hab hbc]
  · rw [shellSig_eq ε h3 (by simp) (hf b (by simp) (Or.inl (by omega)) (Or.inr rfl)
      (Or.inl h2)), extVal_mid _ hab hbc]
  · rw [shellSig_eq ε h3 (by simp) (hf c (by simp) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr rfl)), extVal_right _ hab hbc]

end Shell

/-- A shellable signotope in set form: the sign of a triple is that of its first element. -/
lemma IsShellable.eq {σ : Finset (Fin n) → Bool} (h : IsShellable σ) :
    ∃ (p : Fin n → ℕ) (ε : Fin n → Bool), Injective p ∧ ∀ T : Finset (Fin n), T.card = 3 →
      ∀ e ∈ T, (∀ y ∈ T, y ≠ e → p e < p y) → σ T = extVal (ε e) e T := by
  obtain ⟨p, ε, hp, hσ⟩ := h
  refine ⟨p, ε, hp, fun T hT e he hfirst => ?_⟩
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted hT
  rw [hσ a b c hab hbc]
  unfold shellSign
  simp only [mem_insert, mem_singleton] at he
  rcases he with h | h | h <;> rw [h] at hfirst ⊢
  · rw [if_pos ⟨hfirst b (by simp) hab.ne', hfirst c (by simp) (hab.trans hbc).ne'⟩,
      extVal_left _ hab hbc]
  · have h1 := hfirst a (by simp) hab.ne
    have h2 := hfirst c (by simp) hbc.ne'
    rw [if_neg (show ¬(p a < p b ∧ p a < p c) by omega), if_pos h2, extVal_mid _ hab hbc]
  · have h1 := hfirst a (by simp) (hab.trans hbc).ne
    have h2 := hfirst b (by simp) hbc.ne
    rw [if_neg (show ¬(p a < p b ∧ p a < p c) by omega), if_neg (show ¬ p b < p c by omega),
      extVal_right _ hab hbc]

/-- **Three extreme elements** and a fourth element are impossible (FROS 3.2.1: "Hence, all the
crossings are in the triangle `t` which requires `n = 3`"). -/
lemma no_three_extreme {σ : Finset (Fin n) → Bool} {a b c x : Fin n} {da db dc : Bool}
    (hab : a < b) (hbc : b < c) (ha : IsExtreme σ a da) (hb : IsExtreme σ b db)
    (hc : IsExtreme σ c dc) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) : False := by
  have hac := hab.trans hbc
  have e1 := (ha _ (card_three hab hbc) (by simp)).symm.trans (hb _ (card_three hab hbc) (by simp))
  have e2 := (ha _ (card_three hab hbc) (by simp)).symm.trans (hc _ (card_three hab hbc) (by simp))
  rw [extVal_left _ hab hbc, extVal_mid _ hab hbc] at e1
  rw [extVal_left _ hab hbc, extVal_right _ hab hbc] at e2
  rcases lt_or_gt_of_ne hxa with h1 | h1
  · have := (ha _ (card_three h1 hac) (by simp)).symm.trans (hc _ (card_three h1 hac) (by simp))
    rw [extVal_mid _ h1 hac, extVal_right _ h1 hac] at this
    revert this e1 e2; bool_cases [da, db, dc]
  rcases lt_or_gt_of_ne hxb with h2 | h2
  · have := (ha _ (card_three h1 h2) (by simp)).symm.trans (hb _ (card_three h1 h2) (by simp))
    rw [extVal_left _ h1 h2, extVal_right _ h1 h2] at this
    revert this e1 e2; bool_cases [da, db, dc]
  rcases lt_or_gt_of_ne hxc with h3 | h3
  · have := (hb _ (card_three h2 h3) (by simp)).symm.trans (hc _ (card_three h2 h3) (by simp))
    rw [extVal_left _ h2 h3, extVal_right _ h2 h3] at this
    revert this e1 e2; bool_cases [da, db, dc]
  · have := (ha _ (card_three hac h3) (by simp)).symm.trans (hc _ (card_three hac h3) (by simp))
    rw [extVal_left _ hac h3, extVal_mid _ hac h3] at this
    revert this e1 e2; bool_cases [da, db, dc]

end Pca.FlipGraph.PL
