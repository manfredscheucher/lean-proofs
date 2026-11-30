/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# The sweeping lemma for signotopes

FROS = Y. Alves Radtke, S. Felsner, J. Obenaus, S. Roch, M. Scheucher, B. Vogtenhuber, *Flip Graph
Connectivity for Arrangements of Pseudolines and Pseudocircles*, https://arxiv.org/abs/2310.19711.

FROS section 2 cites the sweeping lemma of Snoeyink and Hershberger (FROS Lemma 7: an arrangement
can be swept from any curve by triangle flips) and uses it for pseudolines in Lemma 12 ("we can sweep
the line `ℓ_σ(1)` upwards/downwards in `A` until all crossings lie below/above the line"), Lemma 15
("the sweeping lemma implies that there exists a triangle `t` incident to `ℓ`") and section 3.2.1
("a line which is incident to only one triangle is extremal"). Here it is proved for signotopes, in
a relative form: only the elements of a set `W` take part, the elements outside `W` are already
extreme for the triples with elements in `W`.

`sweep`: if `e ∈ W` is not extreme with direction `d` among `W`, then a fliple `X ⊆ W` through `e`
has the wrong sign (`σ X ≠ extVal d e X`), so flipping it moves `e` towards the extreme position.

Proof (not in FROS): after `e.val` rotations (`Pca.Great.Sig.twist`) the element `e` is the first
one, a triple `{e} ∪ P` has the wrong sign iff its twisted sign is `true` (for `d = false`), and a
wrong pair `P` that is minimal for the acyclic relation `≺` of BFS section 2
(`Pca.Great.Sig.prec_irrefl`) gives a fliple. Every 4-packet `{e} ∪ P ∪ {x}` is checked in the
rotated order (`amoc_of_twist` transfers it back); for `x ∉ W` the element `x` is extreme
(`amoc_ext`). The case `d = true` follows by reversing all signs.

* `amoc_of_twist`: one 4-packet condition in the rotated order gives it in the original order.
* `sweep`, `exists_fliple_mem` (every element lies in a fliple), `isExtreme_of_unique` (an element in
  at most one fliple is extreme).
-/
import Pca.FlipGraph.PL.Local
import Mathlib.Data.Fintype.Card

open Finset Function Relation Pca.Great.Sig

namespace Pca.FlipGraph.PL

variable {n : ℕ}

section Twist

lemma card_filter_triple {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (q : Fin n → Prop) [DecidablePred q] :
    (({a, b, c} : Finset (Fin n)).filter q).card =
      (if q a then 1 else 0) + (if q b then 1 else 0) + (if q c then 1 else 0) := by
  rw [filter_insert, filter_insert, filter_singleton]
  have hb : b ∉ ({c} : Finset (Fin n)) := by simpa using hbc
  have ha : ∀ s : Finset (Fin n), s ⊆ {b, c} → a ∉ s := fun s hs h => by
    have := hs h; simp at this; tauto
  split_ifs with h1 h2 h3 h3 h2 h3 h3 <;>
    simp_all [card_insert_of_notMem]

/-- The sign of a sorted triple after `j` rotations. -/
lemma twist_sorted (j : ℕ) (g : Finset (Fin n) → Bool) {a b c : Fin n} (hab : a < b)
    (hbc : b < c) : twist j g {a, b, c} =
      (g {a, b, c} ^^ (decide (a.val < j) ^^ decide (b.val < j) ^^ decide (c.val < j))) := by
  unfold twist
  rw [card_filter_triple hab.ne (hab.trans hbc).ne hbc.ne]
  by_cases h1 : a.val < j <;> by_cases h2 : b.val < j <;> by_cases h3 : c.val < j <;>
    simp [h1, h2, h3]

lemma triple_eq₁ (a b c : Fin n) : ({b, c, a} : Finset (Fin n)) = {a, b, c} := by
  ext; simp; tauto

lemma triple_eq₂ (a b c : Fin n) : ({c, a, b} : Finset (Fin n)) = {a, b, c} := by
  ext; simp; tauto

/-- **One 4-packet under rotation**: the signotope condition of the rotated signs on the 4-set in
the rotated order (`key n j`) gives the condition of the original signs in the original order
(the 4-packet part of BFS Lemma 2.1). -/
lemma amoc_of_twist (g : Finset (Fin n) → Bool) (j : ℕ) {x₁ x₂ x₃ x₄ : Fin n} (h12 : x₁ < x₂)
    (h23 : x₂ < x₃) (h34 : x₃ < x₄)
    (H : ∀ y₁ y₂ y₃ y₄ : Fin n, key n j y₁ < key n j y₂ → key n j y₂ < key n j y₃ →
      key n j y₃ < key n j y₄ → ({y₁, y₂, y₃, y₄} : Finset (Fin n)) = {x₁, x₂, x₃, x₄} →
      AtMostOneChange [twist j g {y₂, y₃, y₄}, twist j g {y₁, y₃, y₄}, twist j g {y₁, y₂, y₄},
        twist j g {y₁, y₂, y₃}]) :
    AtMostOneChange [g {x₂, x₃, x₄}, g {x₁, x₃, x₄}, g {x₁, x₂, x₄}, g {x₁, x₂, x₃}] := by
  have v12 := Fin.lt_def.1 h12
  have v23 := Fin.lt_def.1 h23
  have v34 := Fin.lt_def.1 h34
  have v4 := x₄.isLt
  have h13 := h12.trans h23
  have h24 := h23.trans h34
  by_cases c1 : x₁.val < j
  · by_cases c2 : x₂.val < j
    · by_cases c3 : x₃.val < j
      · by_cases c4 : x₄.val < j
        · -- all four rotated: same order, all signs reversed
          have := H x₁ x₂ x₃ x₄ (by simp [key, c1, c2]; omega) (by simp [key, c2, c3]; omega)
            (by simp [key, c3, c4]; omega) rfl
          rw [twist_sorted j g h23 h34, twist_sorted j g h13 h34, twist_sorted j g h12 h24,
            twist_sorted j g h12 h23] at this
          simp only [c1, c2, c3, c4, decide_true] at this
          revert this
          bool_cases [g {x₂, x₃, x₄}, g {x₁, x₃, x₄}, g {x₁, x₂, x₄}, g {x₁, x₂, x₃}]
        · have := H x₄ x₁ x₂ x₃ (by simp [key, c1, c4]; omega) (by simp [key, c1, c2]; omega)
            (by simp [key, c2, c3]; omega) (by ext; simp; tauto)
          rw [triple_eq₂ x₂ x₃ x₄, triple_eq₂ x₁ x₃ x₄, triple_eq₂ x₁ x₂ x₄,
            twist_sorted j g h23 h34, twist_sorted j g h13 h34, twist_sorted j g h12 h24,
            twist_sorted j g h12 h23] at this
          simp only [c1, c2, c3, c4, decide_true, decide_false] at this
          revert this
          bool_cases [g {x₂, x₃, x₄}, g {x₁, x₃, x₄}, g {x₁, x₂, x₄}, g {x₁, x₂, x₃}]
      · have := H x₃ x₄ x₁ x₂ (by simp [key, c3, show ¬ x₄.val < j by omega]; omega)
          (by simp [key, c1, show ¬ x₄.val < j by omega]; omega) (by simp [key, c1, c2]; omega)
          (by ext; simp; tauto)
        rw [triple_eq₂ x₁ x₂ x₄, triple_eq₂ x₁ x₂ x₃, triple_eq₁ x₂ x₃ x₄, triple_eq₁ x₁ x₃ x₄,
          twist_sorted j g h23 h34, twist_sorted j g h13 h34, twist_sorted j g h12 h24,
          twist_sorted j g h12 h23] at this
        simp only [c1, c2, c3, show ¬ x₄.val < j by omega, decide_true, decide_false] at this
        revert this
        bool_cases [g {x₂, x₃, x₄}, g {x₁, x₃, x₄}, g {x₁, x₂, x₄}, g {x₁, x₂, x₃}]
    · have := H x₂ x₃ x₄ x₁ (by simpa [key, c2, show ¬ x₃.val < j by omega] using v23)
        (by simp [key, show ¬ x₃.val < j by omega, show ¬ x₄.val < j by omega]; omega)
        (by simp [key, c1, show ¬ x₄.val < j by omega]; omega) (by ext; simp; tauto)
      rw [triple_eq₁ x₁ x₃ x₄, triple_eq₁ x₁ x₂ x₄, triple_eq₁ x₁ x₂ x₃,
        twist_sorted j g h23 h34, twist_sorted j g h13 h34, twist_sorted j g h12 h24,
        twist_sorted j g h12 h23] at this
      simp only [c1, c2, show ¬ x₃.val < j by omega, show ¬ x₄.val < j by omega, decide_true,
        decide_false] at this
      revert this
      bool_cases [g {x₂, x₃, x₄}, g {x₁, x₃, x₄}, g {x₁, x₂, x₄}, g {x₁, x₂, x₃}]
  · have := H x₁ x₂ x₃ x₄ (by simp [key, c1, show ¬ x₂.val < j by omega]; omega)
      (by simp [key, show ¬ x₂.val < j by omega, show ¬ x₃.val < j by omega]; omega)
      (by simp [key, show ¬ x₃.val < j by omega, show ¬ x₄.val < j by omega]; omega) rfl
    rw [twist_sorted j g h23 h34, twist_sorted j g h13 h34, twist_sorted j g h12 h24,
      twist_sorted j g h12 h23] at this
    simpa [c1, show ¬ x₂.val < j by omega, show ¬ x₃.val < j by omega,
      show ¬ x₄.val < j by omega] using this

lemma twist_flipAt (j : ℕ) (σ : Finset (Fin n) → Bool) (X : Finset (Fin n)) :
    twist j (flipAt σ X) = flipAt (twist j σ) X := by
  funext Y
  by_cases h : Y = X
  · subst h; simp [twist, flipAt_self]
  · simp [twist, flipAt_ne _ h]

/-- The sign of a triple through `e` after `e.val` rotations: reversed iff `e` is the middle
element. -/
lemma twist_mem {σ : Finset (Fin n) → Bool} {e : Fin n} {X : Finset (Fin n)} (hX : X.card = 3)
    (he : e ∈ X) : twist e.val σ X = (σ X ^^ decide (IsMid e X)) := by
  unfold twist
  rw [decide_eq_decide.2 (parity_iff_isMid hX he)]

end Twist

section Packet

lemma ne_of_mem_notMem {A B : Finset (Fin n)} {z : Fin n} (h : z ∈ A) (h' : z ∉ B) : A ≠ B :=
  fun hAB => h' (hAB ▸ h)

lemma card_four {x₁ x₂ x₃ x₄ : Fin n} (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄) :
    ({x₁, x₂, x₃, x₄} : Finset (Fin n)).card = 4 := by
  have v12 := Fin.lt_def.1 h12
  have v23 := Fin.lt_def.1 h23
  have v34 := Fin.lt_def.1 h34
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair h34.ne]
  · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h23.ne, (h23.trans h34).ne⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne⟩

/-- A 2-subset of a 3-set `{a, b, c}`. -/
lemma pair_of_subset_triple {a b c : Fin n} {P : Finset (Fin n)} (hP : P ⊆ {a, b, c})
    (h2 : P.card = 2) : P = {a, b} ∨ P = {b, c} ∨ P = {a, c} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 h2
  have hu := hP (by simp : u ∈ ({u, v} : Finset (Fin n)))
  have hv := hP (by simp : v ∈ ({u, v} : Finset (Fin n)))
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact absurd rfl huv | simp [pair_comm]

/-- The Boolean core of the 4-packet check, flipping the last sign. -/
lemma amoc_flip₃ {s₀ s₁ s₂ s₃ : Bool} (h : AtMostOneChange [s₀, s₁, s₂, s₃]) (hw : s₃ = true)
    (h₂ : s₀ = false → s₂ = false) (h₁ : s₀ = false → s₁ = false) :
    AtMostOneChange [s₀, s₁, s₂, !s₃] := by
  revert h hw h₂ h₁; bool_cases [s₀, s₁, s₂, s₃]

/-- The Boolean core of the 4-packet check, flipping the second sign. -/
lemma amoc_flip₁ {s₀ s₁ s₂ s₃ : Bool} (h : AtMostOneChange [s₀, s₁, s₂, s₃]) (hw : s₁ = true)
    (h₂ : s₀ = true → s₂ = false) (h₃ : s₀ = true → s₃ = false) :
    AtMostOneChange [s₀, !s₁, s₂, s₃] := by
  revert h hw h₂ h₃; bool_cases [s₀, s₁, s₂, s₃]

/-- The Boolean core of the 4-packet check, flipping the third sign. -/
lemma amoc_flip₂ {s₀ s₁ s₂ s₃ : Bool} (h : AtMostOneChange [s₀, s₁, s₂, s₃]) (hw : s₂ = true)
    (h₃ : s₀ = true → s₃ = false) (h₁ : s₀ = false → s₁ = false) :
    AtMostOneChange [s₀, s₁, !s₂, s₃] := by
  revert h hw h₃ h₁; bool_cases [s₀, s₁, s₂, s₃]

/-- **The 4-packet of a minimal wrong pair** (in an order with first element `e`, `d = false`):
if `{e} ∪ P` has sign `+` and no pair `Q ≺ P` of `{a, b, c}` has sign `+` with `e`, then `{e} ∪ P`
can be flipped in the 4-packet `{e, a, b, c}`. -/
lemma packet_min {p : Fin n → ℕ} {τ : Finset (Fin n) → Bool} (hτ : IsSigOrd p τ) {e a b c : Fin n}
    (hea : p e < p a) (hab : p a < p b) (hbc : p b < p c) {P : Finset (Fin n)}
    (hP : P = {a, b} ∨ P = {b, c} ∨ P = {a, c}) (hw : τ (insert e P) = true)
    (hmin : ∀ Q : Finset (Fin n), (Q = {a, b} ∨ Q = {b, c} ∨ Q = {a, c}) → Step p τ Q P →
      τ (insert e Q) = false) :
    AtMostOneChange [flipAt τ (insert e P) {a, b, c}, flipAt τ (insert e P) {e, b, c},
      flipAt τ (insert e P) {e, a, c}, flipAt τ (insert e P) {e, a, b}] := by
  have h := hτ e a b c hea hab hbc
  have nea : e ≠ a := ne_of_key_lt hea
  have neb : e ≠ b := ne_of_key_lt (hea.trans hab)
  have nec : e ≠ c := ne_of_key_lt (hea.trans (hab.trans hbc))
  have nab : a ≠ b := ne_of_key_lt hab
  have nac : a ≠ c := ne_of_key_lt (hab.trans hbc)
  have nbc : b ≠ c := ne_of_key_lt hbc
  rcases hP with rfl | rfl | rfl
  · have q₂ := hmin {a, c} (Or.inr (Or.inr rfl))
    have q₁ := hmin {b, c} (Or.inr (Or.inl rfl))
    rw [flipAt_ne _ (ne_of_mem_notMem (z := c) (by simp) (by simp [nec.symm, nac.symm, nbc.symm])),
      flipAt_ne _ (ne_of_mem_notMem (z := c) (by simp) (by simp [nec.symm, nac.symm, nbc.symm])),
      flipAt_ne _ (ne_of_mem_notMem (z := c) (by simp) (by simp [nec.symm, nac.symm, nbc.symm])),
      flipAt_self]
    exact amoc_flip₃ h hw
      (fun hs => q₂ ⟨a, b, c, hab, hbc, Or.inr ⟨hs, Or.inl ⟨rfl, rfl⟩⟩⟩)
      (fun hs => q₁ ⟨a, b, c, hab, hbc, Or.inr ⟨hs, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩)
  · have q₂ := hmin {a, c} (Or.inr (Or.inr rfl))
    have q₃ := hmin {a, b} (Or.inl rfl)
    rw [flipAt_ne _ (ne_of_mem_notMem (z := a) (by simp) (by simp [nea.symm, nab, nac])),
      flipAt_self,
      flipAt_ne _ (ne_of_mem_notMem (z := a) (by simp) (by simp [nea.symm, nab, nac])),
      flipAt_ne _ (ne_of_mem_notMem (z := a) (by simp) (by simp [nea.symm, nab, nac]))]
    exact amoc_flip₁ h hw
      (fun hs => q₂ ⟨a, b, c, hab, hbc, Or.inl ⟨hs, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩)
      (fun hs => q₃ ⟨a, b, c, hab, hbc, Or.inl ⟨hs, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩)
  · have q₃ := hmin {a, b} (Or.inl rfl)
    have q₁ := hmin {b, c} (Or.inr (Or.inl rfl))
    rw [flipAt_ne _ (ne_of_mem_notMem (z := b) (by simp) (by simp [neb.symm, nab.symm, nbc])),
      flipAt_ne _ (ne_of_mem_notMem (z := b) (by simp) (by simp [neb.symm, nab.symm, nbc])),
      flipAt_self,
      flipAt_ne _ (ne_of_mem_notMem (z := b) (by simp) (by simp [neb.symm, nab.symm, nbc]))]
    exact amoc_flip₂ h hw
      (fun hs => q₃ ⟨a, b, c, hab, hbc, Or.inl ⟨hs, Or.inl ⟨rfl, rfl⟩⟩⟩)
      (fun hs => q₁ ⟨a, b, c, hab, hbc, Or.inr ⟨hs, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩)

end Packet

section Sweep

/-- A triple through `e` has the wrong sign for `d = false` iff its sign is `+` after `e.val`
rotations. -/
lemma wrong_iff {σ : Finset (Fin n) → Bool} {e : Fin n} {X : Finset (Fin n)} (hX : X.card = 3)
    (he : e ∈ X) : σ X ≠ extVal false e X ↔ twist e.val σ X = true := by
  rw [twist_mem hX he]
  unfold extVal
  cases σ X <;> cases decide (IsMid e X) <;> simp

/-- **Sweeping lemma** (relative form, direction `d = false`). -/
theorem sweep_false {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) {W : Finset (Fin n)} {e : Fin n}
    (hout : ∀ x ∉ W, ∃ dx : Bool, ∀ T : Finset (Fin n), T.card = 3 → x ∈ T → T.erase x ⊆ W →
      σ T = extVal dx x T)
    (hw : ∃ X : Finset (Fin n), X.card = 3 ∧ e ∈ X ∧ X ⊆ W ∧ σ X ≠ extVal false e X) :
    ∃ X, IsFliple σ X ∧ e ∈ X ∧ X ⊆ W ∧ σ X ≠ extVal false e X := by
  classical
  have hτ : IsSigOrd (key n e.val) (twist e.val σ) := isSigOrd_twist hσ e.val e.isLt.le
  have hfirst : IsFirst (key n e.val) e := (isRot_twist σ e.isLt).first
  have : IsTrans (Finset (Fin n)) (Prec (key n e.val) (twist e.val σ)) :=
    ⟨fun _ _ _ => TransGen.trans⟩
  have : Std.Irrefl (Prec (key n e.val) (twist e.val σ)) := ⟨prec_irrefl hσ e.isLt.le⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl (Prec (key n e.val) (twist e.val σ))
  obtain ⟨X₀, hX₀, heX₀, hX₀W, hX₀w⟩ := hw
  have heW : e ∈ W := hX₀W heX₀
  let C : Set (Finset (Fin n)) :=
    {P | P.card = 2 ∧ P ⊆ W ∧ e ∉ P ∧ twist e.val σ (insert e P) = true}
  have hne : C.Nonempty := by
    refine ⟨X₀.erase e, ?_, (erase_subset _ _).trans hX₀W, notMem_erase _ _, ?_⟩
    · rw [card_erase_of_mem heX₀, hX₀]
    · rw [insert_erase heX₀]; exact (wrong_iff hX₀ heX₀).1 hX₀w
  obtain ⟨P, ⟨hP2, hPW, heP, hPw⟩, hmin⟩ := wf.has_min C hne
  have hX3 : (insert e P).card = 3 := by rw [card_insert_of_notMem heP, hP2]
  have hXW : insert e P ⊆ W := insert_subset heW hPW
  refine ⟨insert e P, ⟨hX3, hσ, ?_⟩, mem_insert_self _ _, hXW,
    (wrong_iff hX3 (mem_insert_self _ _)).2 hPw⟩
  show IsSig (flipAt σ (insert e P))
  intro x₁ x₂ x₃ x₄ h12 h23 h34
  have h13 := h12.trans h23
  have h24 := h23.trans h34
  set Y : Finset (Fin n) := {x₁, x₂, x₃, x₄} with hYdef
  have s₁ : ({x₂, x₃, x₄} : Finset (Fin n)) ⊆ Y := by intro y; simp [Y]; tauto
  have s₂ : ({x₁, x₃, x₄} : Finset (Fin n)) ⊆ Y := by intro y; simp [Y]; tauto
  have s₃ : ({x₁, x₂, x₄} : Finset (Fin n)) ⊆ Y := by intro y; simp [Y]; tauto
  have s₄ : ({x₁, x₂, x₃} : Finset (Fin n)) ⊆ Y := by intro y; simp [Y]; tauto
  by_cases hXY : insert e P ⊆ Y
  swap
  · have hY : ∀ T ⊆ Y, flipAt σ (insert e P) T = σ T := fun T hT =>
      flipAt_ne _ (fun h => hXY (h ▸ hT))
    rw [hY _ s₁, hY _ s₂, hY _ s₃, hY _ s₄]
    exact hσ x₁ x₂ x₃ x₄ h12 h23 h34
  by_cases hYW : ∀ z ∈ Y, z ≠ e → z ∈ W
  · -- all elements in `W`: the packet in the rotated order
    apply amoc_of_twist _ e.val h12 h23 h34
    intro y₁ y₂ y₃ y₄ k12 k23 k34 hYeq
    rw [twist_flipAt]
    have heY : e ∈ ({y₁, y₂, y₃, y₄} : Finset (Fin n)) := by
      rw [hYeq]; exact hXY (mem_insert_self _ _)
    have hy₁ : y₁ = e := by
      by_contra hne
      have := hfirst y₁ hne
      simp only [mem_insert, mem_singleton] at heY
      rcases heY with h | h | h | h
      · exact hne h.symm
      · rw [← h] at k12; omega
      · rw [← h] at k23; omega
      · rw [← h] at k34; omega
    subst hy₁
    have n12 := ne_of_key_lt k12
    have n13 := ne_of_key_lt (k12.trans k23)
    have n14 := ne_of_key_lt (k12.trans (k23.trans k34))
    have hPsub : P ⊆ {y₂, y₃, y₄} := by
      intro z hz
      have hzY : z ∈ ({y₁, y₂, y₃, y₄} : Finset (Fin n)) := by
        rw [hYeq]; exact hXY (mem_insert_of_mem hz)
      simp only [mem_insert, mem_singleton] at hzY ⊢
      rcases hzY with rfl | h | h | h
      · exact absurd hz heP
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hyW : ∀ z ∈ ({y₂, y₃, y₄} : Finset (Fin n)), z ∈ W := by
      intro z hz
      have hzY : z ∈ Y := by
        rw [hYdef, ← hYeq]; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
      refine hYW z hzY ?_
      rintro rfl
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with h | h | h
      · exact n12 h
      · exact n13 h
      · exact n14 h
    refine packet_min hτ k12 k23 k34 (pair_of_subset_triple hPsub hP2) hPw fun Q hQ hstep => ?_
    by_contra hQw
    have hQsub : Q ⊆ {y₂, y₃, y₄} := by
      rcases hQ with rfl | rfl | rfl <;> intro z <;> simp <;> tauto
    have n23 := ne_of_key_lt k23
    have n34 := ne_of_key_lt k34
    have n24 := ne_of_key_lt (k23.trans k34)
    refine hmin Q ⟨?_, fun z hz => hyW z (hQsub hz), ?_, by simpa using hQw⟩ (TransGen.single hstep)
    · rcases hQ with rfl | rfl | rfl
      · exact card_pair n23
      · exact card_pair n34
      · exact card_pair n24
    · intro heQ
      have := hQsub heQ
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact n12 h
      · exact n13 h
      · exact n14 h
  · -- the fourth element `z ∉ W` is extreme
    push_neg at hYW
    obtain ⟨z, hzY, hze, hzW⟩ := hYW
    obtain ⟨dz, hdz⟩ := hout z hzW
    have hzX : z ∉ insert e P := fun h => hzW (hXW h)
    have hYz : Y ⊆ insert z (insert e P) := by
      have hsub : insert z (insert e P) ⊆ Y := insert_subset hzY hXY
      have hc : (insert z (insert e P)).card = Y.card := by
        rw [card_insert_of_notMem hzX, hX3, hYdef, card_four h12 h23 h34]
      rw [eq_of_subset_of_card_le hsub hc.ge]
    refine amoc_ext (d := dz) h12 h23 h34 (by simpa [Y] using hzY) fun T hzT hT => ?_
    have hTY : T ⊆ Y := by rcases hT with rfl | rfl | rfl | rfl <;> assumption
    have hT3 : T.card = 3 := by
      rcases hT with rfl | rfl | rfl | rfl
      · exact card_three h23 h34
      · exact card_three h13 h34
      · exact card_three h12 h24
      · exact card_three h12 h23
    rw [flipAt_ne _ (ne_of_mem_notMem hzT hzX)]
    refine hdz T hT3 hzT fun y hy => hXW ?_
    have hyT := mem_erase.1 hy
    have := hYz (hTY hyT.2)
    rw [mem_insert] at this
    exact this.resolve_left hyT.1

/-- **Sweeping lemma** (FROS section 2, Snoeyink–Hershberger; relative form): let the elements
outside `W` be extreme for all triples with two elements in `W`. If `e ∈ W` is not extreme with
direction `d` among `W`, then there is a fliple `X ⊆ W` through `e` with the wrong sign. -/
theorem sweep {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) {W : Finset (Fin n)} {e : Fin n} (d : Bool)
    (hout : ∀ x ∉ W, ∃ dx : Bool, ∀ T : Finset (Fin n), T.card = 3 → x ∈ T → T.erase x ⊆ W →
      σ T = extVal dx x T)
    (hw : ∃ X : Finset (Fin n), X.card = 3 ∧ e ∈ X ∧ X ⊆ W ∧ σ X ≠ extVal d e X) :
    ∃ X, IsFliple σ X ∧ e ∈ X ∧ X ⊆ W ∧ σ X ≠ extVal d e X := by
  cases d
  · exact sweep_false hσ hout hw
  · have hext : ∀ (b : Bool) (x : Fin n) (T : Finset (Fin n)), extVal (!b) x T = !extVal b x T :=
      fun b x T => by unfold extVal; cases b <;> simp
    have hσ' := isSig_not hσ
    obtain ⟨X, ⟨hX3, -, hXf⟩, heX, hXW, hXw⟩ := sweep_false hσ'
      (fun x hx => by
        obtain ⟨dx, hdx⟩ := hout x hx
        exact ⟨!dx, fun T hT hxT hTW => by rw [hdx T hT hxT hTW, hext]⟩)
      (by
        obtain ⟨X, hX3, heX, hXW, hXw⟩ := hw
        refine ⟨X, hX3, heX, hXW, ?_⟩
        rw [show false = !true from rfl, hext]
        simpa using hXw)
    refine ⟨X, ⟨hX3, hσ, ?_⟩, heX, hXW, ?_⟩
    · have := isSig_not hXf
      rw [show (update (fun T => !σ T) X (!!σ X)) = flipAt (fun T => !σ T) X from rfl,
        flipAt_not] at this
      simpa [flipAt] using this
    · rw [show false = !true from rfl, hext] at hXw
      simpa using hXw

lemma extVal_not (b : Bool) (x : Fin n) (T : Finset (Fin n)) : extVal (!b) x T = !extVal b x T := by
  unfold extVal; cases b <;> simp

/-- Absolute form of the sweeping lemma (`W` everything). -/
theorem sweep_univ {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) {e : Fin n} (d : Bool)
    (hw : ∃ X : Finset (Fin n), X.card = 3 ∧ e ∈ X ∧ σ X ≠ extVal d e X) :
    ∃ X, IsFliple σ X ∧ e ∈ X ∧ σ X ≠ extVal d e X := by
  obtain ⟨X, hX, heX, -, hXw⟩ := sweep (W := univ) hσ d (fun x hx => absurd (mem_univ x) hx)
    (by obtain ⟨X, h1, h2, h3⟩ := hw; exact ⟨X, h1, h2, subset_univ _, h3⟩)
  exact ⟨X, hX, heX, hXw⟩

/-- A 3-subset through a given element (`n ≥ 3`). -/
lemma exists_triple_mem (hn : 3 ≤ n) (e : Fin n) : ∃ X : Finset (Fin n), X.card = 3 ∧ e ∈ X := by
  classical
  obtain ⟨Y, hY⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)).erase e) (n := 2)
    (by rw [card_erase_of_mem (mem_univ e), card_univ, Fintype.card_fin]; omega)
  refine ⟨insert e Y, ?_, mem_insert_self _ _⟩
  rw [card_insert_of_notMem (fun h => by simpa using hY.1 h), hY.2]

/-- FROS Lemma 15 (proof): "The sweeping lemma implies that there exists a triangle `t` incident
to `ℓ`." Every element lies in a fliple (`n ≥ 3`). -/
theorem exists_fliple_mem {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) (hn : 3 ≤ n) (e : Fin n) :
    ∃ X, IsFliple σ X ∧ e ∈ X := by
  obtain ⟨X, hX, heX⟩ := exists_triple_mem hn e
  by_cases h : σ X = extVal true e X
  · obtain ⟨Y, hY, heY, -⟩ := sweep_univ hσ false ⟨X, hX, heX, by
      rw [h, show false = !true from rfl, extVal_not]; simp⟩
    exact ⟨Y, hY, heY⟩
  · obtain ⟨Y, hY, heY, -⟩ := sweep_univ hσ true ⟨X, hX, heX, h⟩
    exact ⟨Y, hY, heY⟩

/-- FROS section 3.2.1: "From the sweeping lemma we know that a line which is incident to only one
triangle is extremal." An element in at most one fliple is extreme. -/
theorem isExtreme_of_unique {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) {e : Fin n}
    (h : ∀ X Y, IsFliple σ X → e ∈ X → IsFliple σ Y → e ∈ Y → X = Y) :
    ∃ d, IsExtreme σ e d := by
  by_contra hne
  push_neg at hne
  have get : ∀ d : Bool, ∃ X, IsFliple σ X ∧ e ∈ X ∧ σ X ≠ extVal d e X := fun d => by
    have := hne d
    unfold IsExtreme at this
    push_neg at this
    obtain ⟨T, hT, heT, hTw⟩ := this
    exact sweep_univ hσ d ⟨T, hT, heT, hTw⟩
  obtain ⟨X, hX, heX, hXw⟩ := get true
  obtain ⟨Y, hY, heY, hYw⟩ := get false
  obtain rfl := h X Y hX heX hY heY
  rw [show false = !true from rfl, extVal_not] at hYw
  cases hv : σ X <;> cases hw : extVal true e X <;> simp_all

end Sweep

end Pca.FlipGraph.PL
