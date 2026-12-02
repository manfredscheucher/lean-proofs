/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Abstract rank-3 chirotopes and realizability by points

Following J. Bokowski, B. Sturmfels, *An infinite family of minor-minimal nonrealizable
3-chirotopes*, Math. Z. 200 (1989) 583–589, p. 585: a map `χ` on ordered triples with values in
`{-1, 0, +1}` is a *chirotope* (of rank 3) if it is alternating and for all `s, t₁, t₂, t₃, t₄`
the set
`{χ(s,t₁,t₂) χ(s,t₃,t₄), -χ(s,t₁,t₃) χ(s,t₂,t₄), χ(s,t₁,t₄) χ(s,t₂,t₃)}`
either contains `{-1, +1}` or equals `{0}` (the three-term Grassmann–Plücker relations).
The paper quantifies over `t₁ < t₂ < t₃ < t₄`; we quantify over all 5-tuples (stronger).

Main definitions (new core definitions):
* `GPSigns`, `IsChirotope3 χ`;
* `Realizable χ`: `χ` is the chirotope of `n` labeled points in the plane (the paper's affine
  3-chirotopes; see `_private/doc/ordertypes-minimal.md`, MN-D3);
* `Chirotope.restrict χ f`: the restriction (minor by deletion) along `f : Fin m → Fin n`.

Main results: chirotopes of points satisfy the axioms (`isChirotope3_chirotope`); a sign map
all of whose one-element deletions are realizable is a chirotope if `n ≥ 6` (paper p. 587, proof
of Lemma 1 (iii)); then every proper restriction is realizable.
-/

namespace OrderTypes

/-- Three signs either contain both `-1` and `+1`, or are all `0` (the sign condition of a
three-term Grassmann–Plücker relation, Bokowski–Sturmfels 1989, p. 585). -/
def GPSigns (s₁ s₂ s₃ : SignType) : Prop :=
  (s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0) ∨
    ((s₁ = 1 ∨ s₂ = 1 ∨ s₃ = 1) ∧ (s₁ = -1 ∨ s₂ = -1 ∨ s₃ = -1))

/-- **Chirotope of rank 3** on `n` elements (Bokowski–Sturmfels 1989, p. 585): alternating, and
the three-term Grassmann–Plücker sign condition holds. -/
def IsChirotope3 {n : ℕ} (χ : Chirotope n) : Prop :=
  (∀ a b c, χ b a c = -χ a b c) ∧ (∀ a b c, χ a c b = -χ a b c) ∧
    ∀ s t₁ t₂ t₃ t₄, GPSigns (χ s t₁ t₂ * χ s t₃ t₄) (-(χ s t₁ t₃ * χ s t₂ t₄))
      (χ s t₁ t₄ * χ s t₂ t₃)

/-- `χ` is **realizable**: it is the chirotope of `n` labeled points in the plane. -/
def Realizable {n : ℕ} (χ : Chirotope n) : Prop :=
  ∃ P : Fin n → ℝ × ℝ, chirotope P = χ

/-- The restriction of `χ` along `f` (for injective `f` a minor by deletion). -/
def Chirotope.restrict {m n : ℕ} (χ : Chirotope n) (f : Fin m → Fin n) : Chirotope m :=
  fun a b c => χ (f a) (f b) (f c)

/-! ### Orientation under permutations -/

theorem orient_swap12 (p q r : ℝ × ℝ) : orient q p r = -orient p q r := by
  rw [orient, orient, det3_swap12, Left.sign_neg]

theorem orient_swap23 (p q r : ℝ × ℝ) : orient p r q = -orient p q r := by
  rw [orient, orient, det3_swap23, Left.sign_neg]

theorem orient_rotate (p q r : ℝ × ℝ) : orient q r p = orient p q r := by
  rw [orient, orient, det3_rotate]

theorem orient_self12 (p r : ℝ × ℝ) : orient p p r = 0 := by
  simp [orient, det3_eq]

/-! ### The Grassmann–Plücker relations for points -/

/-- The three-term Grassmann–Plücker identity for `det3`. -/
theorem det3_gp (s t₁ t₂ t₃ t₄ : ℝ × ℝ) :
    det3 s t₁ t₂ * det3 s t₃ t₄ - det3 s t₁ t₃ * det3 s t₂ t₄ + det3 s t₁ t₄ * det3 s t₂ t₃ = 0 := by
  simp only [det3_eq]; ring

theorem gpSigns_of_add_eq_zero {x y z : ℝ} (h : x + y + z = 0) :
    GPSigns (SignType.sign x) (SignType.sign y) (SignType.sign z) := by
  unfold GPSigns
  rcases lt_trichotomy x 0 with hx | hx | hx <;>
  rcases lt_trichotomy y 0 with hy | hy | hy <;>
  rcases lt_trichotomy z 0 with hz | hz | hz <;>
  (first | (exfalso; linarith) | simp [hx, hy, hz, sign_pos, _root_.sign_neg])

theorem gpSigns_orient (s t₁ t₂ t₃ t₄ : ℝ × ℝ) :
    GPSigns (orient s t₁ t₂ * orient s t₃ t₄) (-(orient s t₁ t₃ * orient s t₂ t₄))
      (orient s t₁ t₄ * orient s t₂ t₃) := by
  have h := gpSigns_of_add_eq_zero (x := det3 s t₁ t₂ * det3 s t₃ t₄)
    (y := -(det3 s t₁ t₃ * det3 s t₂ t₄)) (z := det3 s t₁ t₄ * det3 s t₂ t₃)
    (by linear_combination det3_gp s t₁ t₂ t₃ t₄)
  simpa only [orient, sign_mul, Left.sign_neg] using h

/-- Chirotopes of points satisfy the axioms. -/
theorem isChirotope3_chirotope {n : ℕ} (P : Fin n → ℝ × ℝ) : IsChirotope3 (chirotope P) :=
  ⟨fun _ _ _ => orient_swap12 _ _ _, fun _ _ _ => orient_swap23 _ _ _,
    fun _ _ _ _ _ => gpSigns_orient _ _ _ _ _⟩

/-! ### Local realizability -/

/-- `P` realizes `χ` on all triples avoiding `k`. -/
def RealizesExcept {n : ℕ} (P : Fin n → ℝ × ℝ) (χ : Chirotope n) (k : Fin n) : Prop :=
  ∀ a b c, a ≠ k → b ≠ k → c ≠ k → orient (P a) (P b) (P c) = χ a b c

/-- Some element avoids a given finite set of at most `5` elements when `n ≥ 6`. -/
theorem exists_not_mem_of_card {n : ℕ} (S : Finset (Fin n)) (hS : S.card < n) :
    ∃ k, k ∉ S := by
  by_contra h
  push Not at h
  have : (Finset.univ : Finset (Fin n)) ⊆ S := fun k _ => h k
  have := Finset.card_le_card this
  simp at this
  omega

/-- A sign map all of whose one-element deletions are realizable is a chirotope, for `n ≥ 6`
(Bokowski–Sturmfels 1989, p. 587, proof of Lemma 1 (iii)). -/
theorem isChirotope3_of_deletions {n : ℕ} (hn : 6 ≤ n) (χ : Chirotope n)
    (h : ∀ k, ∃ P, RealizesExcept P χ k) : IsChirotope3 χ := by
  refine ⟨fun a b c => ?_, fun a b c => ?_, fun s t₁ t₂ t₃ t₄ => ?_⟩
  · obtain ⟨k, hk⟩ := exists_not_mem_of_card {a, b, c} (lt_of_le_of_lt Finset.card_le_three
      (by omega))
    obtain ⟨P, hP⟩ := h k
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨ha, hb, hc⟩ := hk
    rw [← hP a b c (Ne.symm ha) (Ne.symm hb) (Ne.symm hc),
      ← hP b a c (Ne.symm hb) (Ne.symm ha) (Ne.symm hc), orient_swap12]
  · obtain ⟨k, hk⟩ := exists_not_mem_of_card {a, b, c} (lt_of_le_of_lt Finset.card_le_three
      (by omega))
    obtain ⟨P, hP⟩ := h k
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨ha, hb, hc⟩ := hk
    rw [← hP a b c (Ne.symm ha) (Ne.symm hb) (Ne.symm hc),
      ← hP a c b (Ne.symm ha) (Ne.symm hc) (Ne.symm hb), orient_swap23]
  · have c1 := Finset.card_insert_le s {t₁, t₂, t₃, t₄}
    have c2 := Finset.card_insert_le t₁ {t₂, t₃, t₄}
    have c3 := Finset.card_insert_le t₂ {t₃, t₄}
    have c4 := Finset.card_insert_le t₃ {t₄}
    rw [Finset.card_singleton] at c4
    obtain ⟨k, hk⟩ := exists_not_mem_of_card {s, t₁, t₂, t₃, t₄} (by omega)
    obtain ⟨P, hP⟩ := h k
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨hs, h₁, h₂, h₃, h₄⟩ := hk
    have e : ∀ x y z, x ≠ k → y ≠ k → z ≠ k → χ x y z = orient (P x) (P y) (P z) :=
      fun x y z hx hy hz => (hP x y z hx hy hz).symm
    rw [e s t₁ t₂ (Ne.symm hs) (Ne.symm h₁) (Ne.symm h₂), e s t₃ t₄ (Ne.symm hs) (Ne.symm h₃)
      (Ne.symm h₄), e s t₁ t₃ (Ne.symm hs) (Ne.symm h₁) (Ne.symm h₃),
      e s t₂ t₄ (Ne.symm hs) (Ne.symm h₂) (Ne.symm h₄),
      e s t₁ t₄ (Ne.symm hs) (Ne.symm h₁) (Ne.symm h₄),
      e s t₂ t₃ (Ne.symm hs) (Ne.symm h₂) (Ne.symm h₃)]
    exact gpSigns_orient _ _ _ _ _

/-- If all one-element deletions are realizable, so is every proper restriction. -/
theorem realizable_restrict_of_deletions {n m : ℕ} (χ : Chirotope n)
    (h : ∀ k, ∃ P, RealizesExcept P χ k) (f : Fin m → Fin n) (hf : Function.Injective f)
    (hm : m < n) : Realizable (χ.restrict f) := by
  obtain ⟨k, hk⟩ := exists_not_mem_of_card (Finset.univ.image f)
    (by rw [Finset.card_image_of_injective _ hf]; simpa using hm)
  obtain ⟨P, hP⟩ := h k
  have hfk : ∀ a, f a ≠ k := fun a ha => hk (by simp [← ha])
  exact ⟨P ∘ f, funext fun a => funext fun b => funext fun c =>
    hP (f a) (f b) (f c) (hfk a) (hfk b) (hfk c)⟩

/-- Realizability is inherited by restrictions. -/
theorem Realizable.restrict {n m : ℕ} {χ : Chirotope n} (h : Realizable χ) (f : Fin m → Fin n) :
    Realizable (χ.restrict f) := by
  obtain ⟨P, rfl⟩ := h
  exact ⟨P ∘ f, rfl⟩

end OrderTypes
