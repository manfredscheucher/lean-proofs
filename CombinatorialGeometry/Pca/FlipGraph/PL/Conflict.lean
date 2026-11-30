/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# A triangle conflicts with at most three other triangles (FROS Lemma 17)

FROS = Y. Alves Radtke, S. Felsner, J. Obenaus, S. Roch, M. Scheucher, B. Vogtenhuber, *Flip Graph
Connectivity for Arrangements of Pseudolines and Pseudocircles*, https://arxiv.org/abs/2310.19711.

FROS Lemma 17: "A triangle `t` of an arrangement `A` is incompatible with at most three other
triangles of `A`." Proof in FROS: "Two distinct triangles of an arrangement are compatible if after
flipping the first of them the second is still a triangle, i.e., if they share no vertex. A
triangle can share a vertex with at most three other triangles" (with a figure).

In the signotope model two fliples are compatible if they share at most one element
(`isSig_flip_flip`); they **conflict** if they share two elements (the vertex where these two lines
cross). Proof here (not from FROS): along a line `f` the crossings are linearly ordered
(`LineRel`, after rotating `f` to the first position); for a fliple `{f, i, k}` the crossings with
`i` and `k` are consecutive along `f` (`not_between`). So at most two fliples contain a given pair
`{f, i}` (`three_fliples_pair`), and a fliple conflicts with at most one other fliple per pair of
its elements (`card_conflicts_le`).
-/
import Pca.FlipGraph.PL.Sweep

open Finset Function Relation Pca.Great.Sig

namespace Pca.FlipGraph.PL

variable {n : ℕ}

section Between

variable {p : Fin n → ℕ} {τ : Finset (Fin n) → Bool} {f i k x : Fin n}

/-- The rotated-order core of `not_between`, for the sorted order `a < b < c` of `i, x, k`. -/
lemma between_contra {s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃ : Bool} (h₁ : AtMostOneChange [s₀, s₁, s₂, s₃])
    (h₂ : AtMostOneChange [t₀, t₁, t₂, t₃])
    (H : (t₀ = s₀ ∧ t₁ = s₁ ∧ t₂ = !s₂ ∧ t₃ = s₃ ∧ s₁ = s₃) ∨
      (t₀ = s₀ ∧ t₁ = !s₁ ∧ t₂ = s₂ ∧ t₃ = s₃ ∧ s₂ = true ∧ s₃ = false) ∨
      (t₀ = s₀ ∧ t₁ = s₁ ∧ t₂ = s₂ ∧ t₃ = !s₃ ∧ s₁ = true ∧ s₂ = false) ∨
      (t₀ = s₀ ∧ t₁ = !s₁ ∧ t₂ = s₂ ∧ t₃ = s₃ ∧ s₂ = false ∧ s₃ = true) ∨
      (t₀ = s₀ ∧ t₁ = s₁ ∧ t₂ = s₂ ∧ t₃ = !s₃ ∧ s₁ = false ∧ s₂ = true)) : False := by
  revert h₁ h₂ H
  bool_cases [s₀, s₁, s₂, s₃, t₀, t₁, t₂, t₃]

lemma flipAt_eq_of_eq {g : Finset (Fin n) → Bool} {X Y : Finset (Fin n)} (h : Y = X) :
    flipAt g X Y = !g Y := by
  subst h; exact flipAt_self g Y

lemma flipAt_eq_of_notMem {g : Finset (Fin n) → Bool} {X Y : Finset (Fin n)} {z : Fin n}
    (hz : z ∈ Y) (hz' : z ∉ X) : flipAt g X Y = g Y :=
  flipAt_ne g (fun h => hz' (h ▸ hz))

/-- **Consecutive crossings** (rotated order, `f` first): if `{f, i, k}` can be flipped, no crossing
with a third line `x` lies between the crossings with `i` and `k` on `f`. -/
lemma not_between_ord (hp : Injective p) (hf : IsFirst p f) (h₁ : IsSigOrd p τ)
    {X : Finset (Fin n)} (h₂ : IsSigOrd p (flipAt τ X)) (hX : X = {f, i, k}) (hik : i ≠ k)
    (hxi : x ≠ i) (hxk : x ≠ k) (r₁ : LineRel p τ f i x) (r₂ : LineRel p τ f x k) : False := by
  obtain ⟨hif, hxf, r₁⟩ := r₁
  obtain ⟨-, hkf, r₂⟩ := r₂
  have pfi := hf i hif
  have pfx := hf x hxf
  have pfk := hf k hkf
  have xX : x ∉ X := by rw [hX]; simp [hxf, hxi, hxk]
  rcases r₁ with ⟨o₁, s₁⟩ | ⟨o₁, s₁⟩ <;> rcases r₂ with ⟨o₂, s₂⟩ | ⟨o₂, s₂⟩
  · -- i < x < k
    have a := h₁ f i x k pfi o₁ o₂
    have b := h₂ f i x k pfi o₁ o₂
    rw [flipAt_eq_of_notMem (z := x) (by simp) xX, flipAt_eq_of_notMem (z := x) (by simp) xX,
      flipAt_eq_of_eq (by rw [hX]), flipAt_eq_of_notMem (z := x) (by simp) xX] at b
    exact between_contra a b (Or.inl ⟨rfl, rfl, rfl, rfl, s₂.trans s₁.symm⟩)
  · rcases lt_or_gt_of_ne (hp.ne hik) with o₃ | o₃
    · -- i < k < x
      have a := h₁ f i k x pfi o₃ o₂
      have b := h₂ f i k x pfi o₃ o₂
      rw [flipAt_eq_of_notMem (z := x) (by simp) xX, flipAt_eq_of_notMem (z := x) (by simp) xX,
        flipAt_eq_of_notMem (z := x) (by simp) xX, flipAt_eq_of_eq (by rw [hX])] at b
      exact between_contra a b (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, s₂, s₁⟩))))
    · -- k < i < x
      have a := h₁ f k i x pfk o₃ o₁
      have b := h₂ f k i x pfk o₃ o₁
      rw [flipAt_eq_of_notMem (z := x) (by simp) xX, flipAt_eq_of_notMem (z := x) (by simp) xX,
        flipAt_eq_of_notMem (z := x) (by simp) xX,
        flipAt_eq_of_eq (by rw [hX, pair_comm])] at b
      exact between_contra a b (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, s₁, s₂⟩)))
  · rcases lt_or_gt_of_ne (hp.ne hik) with o₃ | o₃
    · -- x < i < k
      have a := h₁ f x i k pfx o₁ o₃
      have b := h₂ f x i k pfx o₁ o₃
      rw [flipAt_eq_of_notMem (z := x) (by simp) xX, flipAt_eq_of_eq (by rw [hX]),
        flipAt_eq_of_notMem (z := x) (by simp) xX, flipAt_eq_of_notMem (z := x) (by simp) xX] at b
      exact between_contra a b (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, s₂, s₁⟩))
    · -- x < k < i
      have a := h₁ f x k i pfx o₂ o₃
      have b := h₂ f x k i pfx o₂ o₃
      rw [flipAt_eq_of_notMem (z := x) (by simp) xX, flipAt_eq_of_eq (by rw [hX, pair_comm]),
        flipAt_eq_of_notMem (z := x) (by simp) xX, flipAt_eq_of_notMem (z := x) (by simp) xX] at b
      exact between_contra a b (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, s₁, s₂⟩))))
  · -- k < x < i
    have a := h₁ f k x i pfk o₂ o₁
    have b := h₂ f k x i pfk o₂ o₁
    rw [flipAt_eq_of_notMem (z := x) (by simp) xX, flipAt_eq_of_notMem (z := x) (by simp) xX,
      flipAt_eq_of_eq (by rw [hX, pair_comm]), flipAt_eq_of_notMem (z := x) (by simp) xX] at b
    exact between_contra a b (Or.inl ⟨rfl, rfl, rfl, rfl, s₁.trans s₂.symm⟩)

lemma lineRel_total (hp : Injective p) {x y : Fin n} (hx : x ≠ f) (hy : y ≠ f) (hxy : x ≠ y) :
    LineRel p τ f x y ∨ LineRel p τ f y x := by
  rcases lt_or_gt_of_ne (hp.ne hxy) with h | h
  · cases hs : τ {f, x, y}
    · exact Or.inr ⟨hy, hx, Or.inr ⟨h, hs⟩⟩
    · exact Or.inl ⟨hx, hy, Or.inl ⟨h, hs⟩⟩
  · cases hs : τ {f, y, x}
    · exact Or.inl ⟨hx, hy, Or.inr ⟨h, hs⟩⟩
    · exact Or.inr ⟨hy, hx, Or.inl ⟨h, hs⟩⟩

end Between

section Pair

variable {σ : Finset (Fin n) → Bool}

/-- A fliple of `σ` can be flipped in the rotated order with its element `a` first. -/
lemma isSigOrd_flip {X : Finset (Fin n)} (hX : IsFliple σ X) (a : Fin n) :
    IsSigOrd (key n a.val) (flipAt (twist a.val σ) X) := by
  rw [← twist_flipAt]
  exact isSigOrd_twist hX.2.2 a.val a.isLt.le

/-- Two fliples `{a, b, c}`, `{a, b, c'}` have their crossings with `a` on different sides of the
crossing of `a` and `b`, along `a`. -/
lemma not_same_side (hσ : IsSig σ) {a b c c' : Fin n} (hca : c ≠ a) (hcb : c ≠ b)
    (hca' : c' ≠ a) (hcb' : c' ≠ b) (hcc' : c ≠ c') (h : IsFliple σ {a, b, c})
    (h' : IsFliple σ {a, b, c'}) (d : Bool)
    (r : if d then LineRel (key n a.val) (twist a.val σ) a b c
      else LineRel (key n a.val) (twist a.val σ) a c b)
    (r' : if d then LineRel (key n a.val) (twist a.val σ) a b c'
      else LineRel (key n a.val) (twist a.val σ) a c' b) : False := by
  have hp := key_injective (n := n) a.val
  have hf : IsFirst (key n a.val) a := (isRot_twist σ a.isLt).first
  have h₁ := isSigOrd_twist hσ a.val a.isLt.le
  rcases lineRel_total (τ := twist a.val σ) hp hca hca' hcc' with o | o
  · cases d
    · -- c ≺ c' ≺ b: `c'` between `c` and `b`
      exact not_between_ord hp hf h₁ (isSigOrd_flip h a) (by rw [pair_comm]) hcb hcc'.symm hcb'
        o r'
    · -- b ≺ c ≺ c': `c` between `b` and `c'`
      exact not_between_ord hp hf h₁ (isSigOrd_flip h' a) rfl hcb'.symm hcb hcc' r o
  · cases d
    · exact not_between_ord hp hf h₁ (isSigOrd_flip h' a) (by rw [pair_comm]) hcb' hcc' hcb o r
    · exact not_between_ord hp hf h₁ (isSigOrd_flip h a) rfl hcb.symm hcb' hcc'.symm r' o

/-- **At most two fliples contain a pair** `{a, b}`. -/
theorem three_fliples_pair (hσ : IsSig σ) {a b c₁ c₂ c₃ : Fin n} (hab : a ≠ b) (h1a : c₁ ≠ a)
    (h1b : c₁ ≠ b) (h2a : c₂ ≠ a) (h2b : c₂ ≠ b) (h3a : c₃ ≠ a) (h3b : c₃ ≠ b) (h12 : c₁ ≠ c₂)
    (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) (f₁ : IsFliple σ {a, b, c₁}) (f₂ : IsFliple σ {a, b, c₂})
    (f₃ : IsFliple σ {a, b, c₃}) : False := by
  have hp := key_injective (n := n) a.val
  have dir : ∀ c : Fin n, c ≠ a → c ≠ b → ∃ d : Bool,
      if d then LineRel (key n a.val) (twist a.val σ) a b c
      else LineRel (key n a.val) (twist a.val σ) a c b := fun c hca hcb => by
    rcases lineRel_total (τ := twist a.val σ) hp (Ne.symm hab) hca (Ne.symm hcb) with o | o
    · exact ⟨true, o⟩
    · exact ⟨false, o⟩
  obtain ⟨d₁, r₁⟩ := dir c₁ h1a h1b
  obtain ⟨d₂, r₂⟩ := dir c₂ h2a h2b
  obtain ⟨d₃, r₃⟩ := dir c₃ h3a h3b
  by_cases e12 : d₁ = d₂
  · subst e12; exact not_same_side hσ h1a h1b h2a h2b h12 f₁ f₂ d₁ r₁ r₂
  by_cases e13 : d₁ = d₃
  · subst e13; exact not_same_side hσ h1a h1b h3a h3b h13 f₁ f₃ d₁ r₁ r₃
  have e23 : d₂ = d₃ := by revert e12 e13; cases d₁ <;> cases d₂ <;> cases d₃ <;> simp
  subst e23; exact not_same_side hσ h2a h2b h3a h3b h23 f₂ f₃ d₂ r₂ r₃

/-- A 3-set containing a 2-set `Q` is `Q` plus one element. -/
lemma exists_eq_insert {u Q : Finset (Fin n)} (hu : u.card = 3) (hQ : Q.card = 2) (hQu : Q ⊆ u) :
    ∃ c, c ∉ Q ∧ u = insert c Q := by
  have h1 : (u \ Q).card = 1 := by rw [card_sdiff_of_subset hQu, hu, hQ]
  obtain ⟨c, hc⟩ := card_eq_one.1 h1
  have hcu : c ∈ u \ Q := by rw [hc]; simp
  refine ⟨c, (mem_sdiff.1 hcu).2, ?_⟩
  ext z
  simp only [mem_insert]
  constructor
  · intro hz
    by_cases hzQ : z ∈ Q
    · exact Or.inr hzQ
    · have : z ∈ u \ Q := mem_sdiff.2 ⟨hz, hzQ⟩
      rw [hc, mem_singleton] at this
      exact Or.inl this
  · rintro (rfl | hz)
    · exact (mem_sdiff.1 hcu).1
    · exact hQu hz

/-- **FROS Lemma 17**: a fliple `t` conflicts with (shares two elements with) at most three other
fliples. -/
theorem card_conflicts_le (hσ : IsSig σ) {t : Finset (Fin n)} (ht : IsFliple σ t)
    (F : Finset (Finset (Fin n))) (hF : ∀ u ∈ F, IsFliple σ u) :
    (F.filter (fun u => u ≠ t ∧ 2 ≤ (t ∩ u).card)).card ≤ 3 := by
  have ht3 := ht.1
  have two : ∀ u ∈ F.filter (fun u => u ≠ t ∧ 2 ≤ (t ∩ u).card), (t ∩ u).card = 2 := by
    intro u hu
    obtain ⟨huF, hne, h2⟩ := mem_filter.1 hu
    have hle : (t ∩ u).card ≤ 3 := ht3 ▸ card_le_card inter_subset_left
    by_contra h
    have h3 : (t ∩ u).card = 3 := by omega
    have htu : t ∩ u = t := eq_of_subset_of_card_le inter_subset_left (by omega)
    have : t ⊆ u := htu ▸ inter_subset_right
    exact hne (eq_of_subset_of_card_le this (by rw [(hF u huF).1, ht3])).symm
  calc (F.filter (fun u => u ≠ t ∧ 2 ≤ (t ∩ u).card)).card
      ≤ (t.powersetCard 2).card := by
        refine card_le_card_of_injOn (fun u => t ∩ u)
          (fun u hu => mem_powersetCard.2 ⟨inter_subset_left, two u hu⟩) ?_
        intro u hu u' hu' heq
        simp only at heq
        by_contra hne
        have hQ := two u hu
        obtain ⟨a, b, hab, hQab⟩ := card_eq_two.1 hQ
        have hu3 := (hF u (mem_filter.1 hu).1).1
        have hu3' := (hF u' (mem_filter.1 hu').1).1
        obtain ⟨c, hcQ, hcu⟩ := exists_eq_insert hu3 hQ inter_subset_right
        obtain ⟨c', hcQ', hcu'⟩ := exists_eq_insert hu3' (heq ▸ hQ) inter_subset_right
        obtain ⟨c₀, hcQ₀, hct⟩ := exists_eq_insert ht3 hQ inter_subset_left
        rw [← heq] at hcQ' hcu'
        have hct' : c ∉ t := fun h => hcQ (mem_inter.2 ⟨h, hcu ▸ mem_insert_self _ _⟩)
        have hct'' : c' ∉ t := fun h => by
          have : c' ∈ t ∩ u' := mem_inter.2 ⟨h, by rw [hcu']; exact mem_insert_self _ _⟩
          rw [← heq] at this
          exact hcQ' this
        have hc₀t : c₀ ∈ t := hct ▸ mem_insert_self _ _
        rw [hQab] at hcQ hcQ' hcQ₀ hcu hcu' hct
        simp only [mem_insert, mem_singleton, not_or] at hcQ hcQ' hcQ₀
        have e : ∀ x : Fin n, (insert x {a, b} : Finset (Fin n)) = {a, b, x} := fun x => by
          ext; simp; tauto
        have f₁ := hF u (mem_filter.1 hu).1
        have f₂ := hF u' (mem_filter.1 hu').1
        rw [hcu, e] at f₁
        rw [hcu', e] at f₂
        rw [hct, e] at ht
        refine three_fliples_pair hσ hab hcQ.1 hcQ.2 hcQ'.1 hcQ'.2 hcQ₀.1 hcQ₀.2 ?_
          (fun h => hct' (h ▸ hc₀t)) (fun h => hct'' (h ▸ hc₀t)) f₁ f₂ ht
        rintro rfl
        exact hne (hcu.trans hcu'.symm)
    _ = 3 := by rw [card_powersetCard, ht3]; rfl

end Pair

end Pca.FlipGraph.PL
