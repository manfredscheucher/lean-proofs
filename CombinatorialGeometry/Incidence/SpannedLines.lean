/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.Combinatorics.Configuration
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Lines spanned by a finite point set

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Theorem 5.10 and Lemma 5.12.

For a finite set `S` of points in an affine space over a field `k` (for example the plane `ℝ²`),
`spannedLines k S` is the set of lines through two points of `S`.

* `card_le_card_spannedLines`: **Felsner Thm 5.10** (de Bruijn–Erdős, Indag. Math. 10 (1948)): `n`
  points not all on a line span at least `n` lines. The points and the spanned lines form a
  nondegenerate configuration with a line through any two points (`Configuration.HasLines`), so
  this is Mathlib's combinatorial de Bruijn–Erdős theorem `Configuration.HasLines.card_le`. The
  book's proof (by Sylvester–Gallai) is not needed; the statement holds over every field.
* `card_spannedLines_ge`: **Felsner Lemma 5.12**: if a spanned line `ℓ` contains `n - s` of the
  points, then there are at least `s (n - s) - C(s, 2) + 1` spanned lines (stated without
  subtraction).
-/

namespace Incidence

open Finset

variable (k : Type*) {V P : Type*} [Field k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- The lines through two points of `S`. -/
noncomputable def spannedLines (S : Finset P) : Finset (AffineSubspace k P) := by
  classical
  exact S.offDiag.image fun p => line[k, p.1, p.2]

variable {k}

lemma mem_spannedLines {S : Finset P} {l : AffineSubspace k P} :
    l ∈ spannedLines k S ↔ ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ l = line[k, p, q] := by
  classical
  simp only [spannedLines, mem_image, mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨hp, hq, hpq⟩, rfl⟩; exact ⟨p, hp, q, hq, hpq, rfl⟩
  · rintro ⟨p, hp, q, hq, hpq, rfl⟩; exact ⟨p, q, ⟨hp, hq, hpq⟩, rfl⟩

/-- A line is spanned by any two of its points. -/
lemma line_eq_of_mem {a b p q : P} (hpq : p ≠ q) (hp : p ∈ line[k, a, b])
    (hq : q ∈ line[k, a, b]) : line[k, a, b] = line[k, p, q] := by
  refine le_antisymm (fun x hx => ?_) (affineSpan_pair_le_of_mem_of_mem hp hq)
  have hc := collinear_insert_insert_insert_of_mem_affineSpan_pair hp hq hx
  exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq

/-- Two lines through the same two distinct points are equal. -/
lemma eq_of_mem_of_mem {a b c d p q : P} (hpq : p ≠ q) (hp : p ∈ line[k, a, b])
    (hq : q ∈ line[k, a, b]) (hp' : p ∈ line[k, c, d]) (hq' : q ∈ line[k, c, d]) :
    line[k, a, b] = line[k, c, d] :=
  (line_eq_of_mem hpq hp hq).trans (line_eq_of_mem hpq hp' hq').symm

/-- A set contained in a line is collinear. -/
lemma collinear_of_subset_line {s : Set P} {p q : P} (h : ∀ x ∈ s, x ∈ line[k, p, q]) :
    Collinear k s := by
  refine (collinear_iff_exists_forall_eq_smul_vadd s).2 ⟨p, q -ᵥ p, fun x hx => ?_⟩
  have hx' := h x hx
  rw [← vsub_vadd x p, vadd_left_mem_affineSpan_pair] at hx'
  obtain ⟨r, hr⟩ := hx'
  exact ⟨r, by rw [hr, vsub_vadd]⟩

/-- Incidence between the points of `S` and the spanned lines. -/
instance instMembership (S : Finset P) : Membership S (spannedLines k S) :=
  ⟨fun l p => (p : P) ∈ (l : AffineSubspace k P)⟩

/-- Points not all on a line and the lines they span form a configuration with a line through any
two points. -/
@[instance_reducible]
noncomputable def hasLines (S : Finset P) (hS : ¬ Collinear k (S : Set P)) :
    Configuration.HasLines S (spannedLines k S) where
  exists_point := by
    rintro ⟨l, hl⟩
    obtain ⟨p, -, q, -, -, rfl⟩ := mem_spannedLines.1 hl
    by_contra h
    push Not at h
    exact hS (collinear_of_subset_line fun x hx => h ⟨x, hx⟩)
  exists_line := by
    rintro ⟨p, hp⟩
    obtain ⟨q, hq, hqp⟩ : ∃ q ∈ S, q ≠ p := by
      by_contra h
      push Not at h
      exact hS ((collinear_singleton k p).subset fun x hx => by simp [h x hx])
    obtain ⟨r, hr, hrl⟩ : ∃ r ∈ S, r ∉ line[k, p, q] := by
      by_contra h
      push Not at h
      exact hS (collinear_of_subset_line h)
    have hqr : q ≠ r := fun e => hrl (e ▸ right_mem_affineSpan_pair k p q)
    refine ⟨⟨line[k, q, r], mem_spannedLines.2 ⟨q, hq, r, hr, hqr, rfl⟩⟩, fun hpl => hrl ?_⟩
    have : line[k, q, r] = line[k, p, q] :=
      eq_of_mem_of_mem (Ne.symm hqp) hpl (left_mem_affineSpan_pair k q r)
        (left_mem_affineSpan_pair k p q) (right_mem_affineSpan_pair k p q)
    exact this ▸ right_mem_affineSpan_pair k q r
  eq_or_eq := fun {p₁ p₂ l₁ l₂} h₁ h₂ h₃ h₄ => by
    by_cases hp : (p₁ : P) = p₂
    · exact Or.inl (Subtype.ext hp)
    right
    obtain ⟨l₁, hl₁⟩ := l₁
    obtain ⟨l₂, hl₂⟩ := l₂
    obtain ⟨a, -, b, -, -, rfl⟩ := mem_spannedLines.1 hl₁
    obtain ⟨c, -, d, -, -, rfl⟩ := mem_spannedLines.1 hl₂
    exact Subtype.ext (eq_of_mem_of_mem hp h₁ h₂ h₃ h₄)
  mkLine := fun {p q} h => ⟨line[k, (p : P), q],
    mem_spannedLines.2 ⟨p, p.2, q, q.2, fun e => h (Subtype.ext e), rfl⟩⟩
  mkLine_ax := fun _ => ⟨left_mem_affineSpan_pair k _ _, right_mem_affineSpan_pair k _ _⟩

/-- **Felsner Thm 5.10** (de Bruijn–Erdős 1948): `n` points of an affine space, not all on a line,
span at least `n` lines. -/
theorem card_le_card_spannedLines (S : Finset P) (hS : ¬ Collinear k (S : Set P)) :
    S.card ≤ (spannedLines k S).card := by
  let := hasLines S hS
  have := Configuration.HasLines.card_le S (spannedLines k S)
  simpa only [Fintype.card_coe] using this

lemma le_one_add_choose_two (m : ℕ) : m ≤ 1 + m.choose 2 := by
  rw [Nat.choose_two_right]
  rcases Nat.lt_or_ge m 2 with h | h
  · omega
  · have h2 : (m - 1) * 2 ≤ m * (m - 1) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ h
    have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2 h2
    omega

open Classical in
/-- **Felsner Lemma 5.12**: if a spanned line `ℓ` contains the points `A ⊆ S` and `B = S \ ℓ`
(`|A| = n - s`, `|B| = s`), then `S` spans at least `s (n - s) - C(s, 2) + 1` lines. -/
theorem card_spannedLines_ge (S : Finset P) {ℓ : AffineSubspace k P}
    (hℓ : ℓ ∈ spannedLines k S) :
    (S.filter (· ∉ ℓ)).card * (S.filter (· ∈ ℓ)).card + 1 ≤
      (spannedLines k S).card + (S.filter (· ∉ ℓ)).card.choose 2 := by
  classical
  set A := S.filter (· ∈ ℓ)
  set B := S.filter (· ∉ ℓ)
  obtain ⟨a₀, -, b₀, -, -, rfl⟩ := mem_spannedLines.1 hℓ
  set D := A ×ˢ B
  let f : P × P → AffineSubspace k P := fun x => line[k, x.1, x.2]
  have hne : ∀ x ∈ D, x.1 ≠ x.2 := fun x hx e => by
    simp only [D, A, B, mem_product, mem_filter] at hx
    exact hx.2.2 (e ▸ hx.1.2)
  -- each line meets `ℓ` in one point, so its fibre has at most `|M ∩ B|` elements
  have hfib : ∀ M ∈ D.image f, (D.filter (f · = M)).card ≤ (B.filter (· ∈ M)).card := by
    intro M _
    refine card_le_card_of_injOn Prod.snd (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    · simp only [coe_filter, D, mem_product] at hx
      simp only [coe_filter, Set.mem_ofPred_eq]
      exact ⟨hx.1.2, hx.2 ▸ right_mem_affineSpan_pair k _ _⟩
    · simp only [coe_filter, D, mem_product, A, B, mem_filter] at hx hy
      obtain ⟨⟨⟨-, hxa⟩, -, hxb⟩, hfx⟩ := hx
      obtain ⟨⟨⟨-, hya⟩, -, -⟩, hfy⟩ := hy
      refine Prod.ext ?_ hxy
      by_contra h
      have h2 : y.1 ∈ line[k, x.1, x.2] := by
        rw [show line[k, x.1, x.2] = M from hfx, ← hfy]; exact left_mem_affineSpan_pair k _ _
      have e := eq_of_mem_of_mem h hxa hya (left_mem_affineSpan_pair k _ _) h2
      exact hxb (e ▸ right_mem_affineSpan_pair k _ _)
  -- pairs of `B` on a common line are counted at most once
  have hpairs : ∑ M ∈ D.image f, ((B.filter (· ∈ M)).card).choose 2 ≤ B.card.choose 2 := by
    rw [← card_powersetCard 2 B]
    simp_rw [← card_powersetCard 2 (B.filter _)]
    rw [← card_biUnion]
    · refine card_le_card fun T hT => ?_
      simp only [mem_biUnion, mem_powersetCard] at hT
      obtain ⟨M, -, hTM, hT2⟩ := hT
      exact mem_powersetCard.2 ⟨hTM.trans (filter_subset _ _), hT2⟩
    · intro M hM M' hM' hMM'
      simp only [Function.onFun]
      rw [disjoint_left]
      intro T hT hT'
      rw [mem_powersetCard] at hT hT'
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hT.2
      obtain ⟨u, -, rfl⟩ := mem_image.1 hM
      obtain ⟨v, -, rfl⟩ := mem_image.1 hM'
      have mx : x ∈ ({x, y} : Finset P) := mem_insert_self x {y}
      have my : y ∈ ({x, y} : Finset P) := mem_insert_of_mem (mem_singleton_self y)
      have hx := (mem_filter.1 (hT.1 mx)).2
      have hy := (mem_filter.1 (hT.1 my)).2
      have hx' := (mem_filter.1 (hT'.1 mx)).2
      have hy' := (mem_filter.1 (hT'.1 my)).2
      exact hMM' (eq_of_mem_of_mem hxy hx hy hx' hy')
  -- the lines `ab` are spanned and differ from `ℓ`
  have himg : D.image f ⊆ (spannedLines k S).erase (line[k, a₀, b₀]) := by
    intro M hM
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hM
    have hx' := hx
    simp only [D, A, B, mem_product, mem_filter] at hx'
    refine mem_erase.2 ⟨fun e => hx'.2.2 ?_, mem_spannedLines.2 ⟨x.1, hx'.1.1, x.2, hx'.2.1,
      hne x hx, rfl⟩⟩
    rw [← e]
    exact right_mem_affineSpan_pair k _ _
  have hcard := card_le_card himg
  rw [card_erase_of_mem hℓ] at hcard
  have hD : D.card ≤ (D.image f).card + B.card.choose 2 := by
    rw [card_eq_sum_card_image f D]
    calc ∑ M ∈ D.image f, (D.filter (f · = M)).card
        ≤ ∑ M ∈ D.image f, (1 + ((B.filter (· ∈ M)).card).choose 2) :=
          sum_le_sum fun M hM => (hfib M hM).trans (le_one_add_choose_two _)
      _ = (D.image f).card + ∑ M ∈ D.image f, ((B.filter (· ∈ M)).card).choose 2 := by
          rw [sum_add_distrib, card_eq_sum_ones]
      _ ≤ _ := by omega
  have hDc : D.card = B.card * A.card := by rw [card_product, mul_comm]
  have hpos := card_pos.2 ⟨_, hℓ⟩
  omega

end Incidence
