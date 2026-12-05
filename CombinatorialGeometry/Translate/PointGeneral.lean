/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Translate.PointSig
import ErdosSzekeres.Points

/-!
# Convex quadrilaterals in point sets in general position

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Proposition 4.9 and Theorem 4.10.

`Translate.PointSig` proves Felsner Thm 4.10 for point sets labeled by increasing `x`-coordinate.
Here the labeling assumption is removed: every point set in general position can be relabeled
along a direction `x + t y` on which the points have distinct values
(`ErdosSzekeres.exists_lin_injective`), its orientations then form a 3-signotope
(`isSig_ptSig_lin`), and the number of 4-subsets in convex position does not depend on the
labeling (`card_convex_comp_perm`).

* `four_mul_card_convex_ge`: **Felsner Thm 4.10** (exact form of Ábrego–Fernández-Merchant) for
  every point set in general position.
* `one_le_numConvex`, `exists_convex_four`: **Felsner Prop 4.9**, among five points in general
  position (or five elements of a 3-signotope) four are in convex position (E. Klein, the starting
  point of P. Erdős, G. Szekeres, *A combinatorial problem in geometry*, Compositio Math. 2
  (1935)). Obtained from Thm 4.10, which gives `4 □ ≥ 4` at `n = 5`; the book's direct proof
  (convex hull case analysis) is not needed.
-/

open Finset OrderTypes

namespace Translate.Allowable

open Pca.Great.Sig ErdosSzekeres

variable {n : ℕ}

/-- **Felsner Prop 4.9 for signotopes**: a 3-signotope on at least five elements has a 4-set in
convex position. -/
theorem one_le_numConvex {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) (hn : 5 ≤ n) :
    1 ≤ numConvex σ := by
  have h := four_mul_numConvex_ge hσ
  have : 4 ≤ (n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 2 ≤ n / 2 by omega)
      (show 2 ≤ (n - 1) / 2 by omega)) (show 1 ≤ (n - 2) / 2 by omega))
      (show 1 ≤ (n - 3) / 2 by omega)
  omega

/-- Convex position of a subset does not depend on the labeling. -/
lemma convexIndependent_map_iff (P : Fin n → ℝ × ℝ) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) :
    ConvexIndependent ℝ (fun y : S.map σ.toEmbedding => P y) ↔
      ConvexIndependent ℝ (fun x : S => P (σ x)) := by
  let e : S ≃ S.map σ.toEmbedding :=
    Equiv.subtypeEquiv σ fun a => by simp
  have he : (fun y : S.map σ.toEmbedding => P y) ∘ e = fun x : S => P (σ x) := rfl
  constructor
  · intro h
    rw [← he]
    exact h.comp_embedding e.toEmbedding
  · intro h
    have : (fun y : S.map σ.toEmbedding => P y) = (fun x : S => P (σ x)) ∘ e.symm := by
      rw [← he]; funext y; simp
    rw [this]
    exact h.comp_embedding e.symm.toEmbedding

open Classical in
/-- The number of 4-subsets in convex position does not depend on the labeling. -/
lemma card_convex_comp_perm (P : Fin n → ℝ × ℝ) (σ : Equiv.Perm (Fin n)) :
    ((univ.powersetCard 4).filter fun S : Finset (Fin n) =>
        ConvexIndependent ℝ (fun x : S => (P ∘ σ) x)).card =
      ((univ.powersetCard 4).filter fun S : Finset (Fin n) =>
        ConvexIndependent ℝ (fun x : S => P x)).card := by
  refine card_bij' (fun S _ => S.map σ.toEmbedding) (fun S _ => S.map σ.symm.toEmbedding)
    ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, card_map] at hS ⊢
    exact ⟨hS.1, (convexIndependent_map_iff P σ S).2 hS.2⟩
  · intro S hS
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, card_map] at hS ⊢
    refine ⟨hS.1, ?_⟩
    have hS' : (S.map σ.symm.toEmbedding).map σ.toEmbedding = S := by ext; simp
    have := (convexIndependent_map_iff P σ (S.map σ.symm.toEmbedding)).1
    rw [hS'] at this
    exact this hS.2
  · intro S _; ext; simp
  · intro S _; ext; simp

open Classical in
/-- **Felsner Thm 4.10 for point sets in general position** (exact form, Ábrego–Fernández-Merchant,
Graphs Combin. 21 (2005); Lovász, Vesztergombi, Wagner, Welzl, Contemp. Math. 342 (2004)): `n`
points in general position in the plane have at least
`¼ ⌊n/2⌋⌊(n-1)/2⌋⌊(n-2)/2⌋⌊(n-3)/2⌋` 4-subsets in convex position. The book's `(3/8) C(n,4)` is
only the leading term (false as printed for `n = 5`, see `Translate.LevelsQuad`). -/
theorem four_mul_card_convex_ge {P : Fin n → ℝ × ℝ} (hnd : Nondegenerate P) :
    (n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) ≤
      4 * ((univ.powersetCard 4).filter fun S : Finset (Fin n) =>
        ConvexIndependent ℝ (fun x : S => P x)).card := by
  rcases lt_or_ge n 3 with hn | hn
  · have : (n - 3) / 2 = 0 := by omega
    simp [this]
  obtain ⟨t, ht⟩ := exists_lin_injective (injective_of_nondegenerate hnd hn)
  set σ := Tuple.sort fun i => lin t (P i)
  have hmono : StrictMono fun i => lin t (P (σ i)) :=
    (Tuple.monotone_sort _).strictMono_of_injective (ht.comp σ.injective)
  have hnd' : Nondegenerate (P ∘ σ) := fun a b c hab hac hbc =>
    hnd _ _ _ (σ.injective.ne hab) (σ.injective.ne hac) (σ.injective.ne hbc)
  rw [← card_convex_comp_perm P σ, ← numConvex_ptSig hnd']
  exact four_mul_numConvex_ge (isSig_ptSig_lin t hmono hnd')

/-- **Felsner Prop 4.9**: among `n ≥ 5` points in general position in the plane there are four in
convex position. -/
theorem exists_convex_four {P : Fin n → ℝ × ℝ} (hnd : Nondegenerate P) (hn : 5 ≤ n) :
    ∃ S : Finset (Fin n), S.card = 4 ∧ ConvexIndependent ℝ (fun x : S => P x) := by
  classical
  have h := four_mul_card_convex_ge hnd
  have : 4 ≤ (n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 2 ≤ n / 2 by omega)
      (show 2 ≤ (n - 1) / 2 by omega)) (show 1 ≤ (n - 2) / 2 by omega))
      (show 1 ≤ (n - 3) / 2 by omega)
  obtain ⟨S, hS⟩ : ((univ.powersetCard 4).filter fun S : Finset (Fin n) =>
      ConvexIndependent ℝ (fun x : S => P x)).Nonempty := by
    rw [← card_pos]; omega
  simp only [mem_filter, mem_powersetCard] at hS
  exact ⟨S, hS.1.2, hS.2⟩

/-! ## Felsner Lemma 4.11 and Thm 4.16 for point sets in general position -/

open Classical in
/-- The number of points strictly to the right of the directed line from `P a` to `P b`. -/
noncomputable def numRight (P : Fin n → ℝ × ℝ) (a b : Fin n) : ℕ :=
  (univ.filter fun z => det3 (P a) (P b) (P z) < 0).card

lemma numRight_swap (P : Fin n → ℝ × ℝ) (a b : Fin n) :
    numRight P b a = (univ.filter fun z => 0 < det3 (P a) (P b) (P z)).card := by
  classical
  unfold numRight
  congr 1
  refine filter_congr fun z _ => ?_
  have : det3 (P b) (P a) (P z) = -det3 (P a) (P b) (P z) := by simp only [det3_eq]; ring
  rw [this, neg_lt_zero]

lemma numRight_comp (P : Fin n → ℝ × ℝ) (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    numRight (P ∘ σ) a b = numRight P (σ a) (σ b) := by
  classical
  unfold numRight
  have : (univ.filter fun z => det3 ((P ∘ σ) a) ((P ∘ σ) b) ((P ∘ σ) z) < 0) =
      (univ.filter fun z => det3 (P (σ a)) (P (σ b)) (P z) < 0).map σ.symm.toEmbedding := by
    ext z; simp
  rw [this, card_map]

/-- Sums over the pairs `a < b` of a symmetric function do not depend on the labeling. -/
lemma sum_pairs_perm (f : Fin n → Fin n → ℕ) (hf : ∀ a b, f a b = f b a)
    (σ : Equiv.Perm (Fin n)) :
    ∑ p ∈ pairs n, f (σ p.1) (σ p.2) = ∑ p ∈ pairs n, f p.1 p.2 := by
  let i : Equiv.Perm (Fin n) → Fin n × Fin n → Fin n × Fin n := fun τ p =>
    if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1)
  have mem : ∀ τ : Equiv.Perm (Fin n), ∀ p ∈ pairs n, i τ p ∈ pairs n := fun τ p hp => by
    have hne : τ p.1 ≠ τ p.2 := τ.injective.ne (mem_pairs.1 hp).ne
    simp only [i]
    split_ifs with h
    · exact mem_pairs.2 h
    · exact mem_pairs.2 (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hne))
  have inv : ∀ τ : Equiv.Perm (Fin n), ∀ p ∈ pairs n, i τ.symm (i τ p) = p := fun τ p hp => by
    have hp' := mem_pairs.1 hp
    simp only [i]
    split_ifs with h1 h2 h2 <;> simp_all [lt_asymm]
  refine sum_nbij' (i σ) (i σ.symm) (mem σ) (mem σ.symm) (inv σ)
    (fun p hp => by simpa using inv σ.symm p hp) fun p _ => ?_
  simp only [i]
  split_ifs
  · rfl
  · exact hf _ _

/-- Relabeling a point set in general position (`n ≥ 3`) along a direction `x + t y` on which
the points have distinct values. -/
lemma exists_relabel {P : Fin n → ℝ × ℝ} (hnd : Nondegenerate P) (hn : 3 ≤ n) :
    ∃ (t : ℝ) (σ : Equiv.Perm (Fin n)), StrictMono (fun i => lin t ((P ∘ σ) i)) ∧
      Nondegenerate (P ∘ σ) := by
  obtain ⟨t, ht⟩ := exists_lin_injective (injective_of_nondegenerate hnd hn)
  refine ⟨t, Tuple.sort fun i => lin t (P i), (Tuple.monotone_sort _).strictMono_of_injective
    (ht.comp (Tuple.sort _).injective), fun a b c hab hac hbc => hnd _ _ _
    ((Tuple.sort _).injective.ne hab) ((Tuple.sort _).injective.ne hac)
    ((Tuple.sort _).injective.ne hbc)⟩

open Classical in
/-- **Felsner Lemma 4.11 for point sets in general position**, in the equivalent double-counting
form of its proof (`Z = 6 C(n,4) - 2□`; the book's displayed formula is `four_mul_numConvex_add`):
the number `□` of 4-subsets in convex position plus
`Σ_{a<b} (points right of ab) · (points left of ab)` is `3 C(n,4)`. -/
theorem card_convex_add_sum {P : Fin n → ℝ × ℝ} (hnd : Nondegenerate P) :
    ((univ.powersetCard 4).filter fun S : Finset (Fin n) =>
        ConvexIndependent ℝ (fun x : S => P x)).card +
      ∑ p ∈ pairs n, (univ.filter fun z => det3 (P p.1) (P p.2) (P z) < 0).card *
        (univ.filter fun z => 0 < det3 (P p.1) (P p.2) (P z)).card = 3 * n.choose 4 := by
  have e : ∀ p : Fin n × Fin n, (univ.filter fun z => det3 (P p.1) (P p.2) (P z) < 0).card *
      (univ.filter fun z => 0 < det3 (P p.1) (P p.2) (P z)).card =
        numRight P p.1 p.2 * numRight P p.2 p.1 := fun p => by rw [numRight_swap P p.1 p.2]; rfl
  rw [sum_congr rfl fun p _ => e p]
  rcases lt_or_ge n 3 with hn | hn
  · have hz : ∀ p ∈ pairs n, numRight P p.1 p.2 = 0 := fun p hp => by
      have := mem_pairs.1 hp
      unfold numRight
      rw [card_eq_zero, filter_eq_empty_iff]
      intro z _
      have hz : z = p.1 ∨ z = p.2 := by
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
        obtain ⟨z, hz⟩ := z
        simp only [Fin.mk.injEq, Fin.mk_lt_mk] at this ⊢
        omega
      have h0 : det3 (P p.1) (P p.2) (P z) = 0 := by
        rcases hz with rfl | rfl <;> simp only [det3_eq] <;> ring
      simp [h0]
    rw [sum_eq_zero fun p hp => by rw [hz p hp, zero_mul], Nat.choose_eq_zero_of_lt (by omega),
      powersetCard_eq_empty.2 (by simp only [card_univ, Fintype.card_fin]; omega)]
    simp
  obtain ⟨t, σ, hmono, hnd'⟩ := exists_relabel hnd hn
  have h1 := numConvex_add_sum_lvl_mul (isSig_ptSig_lin t hmono hnd')
  rw [numConvex_ptSig hnd', card_convex_comp_perm P σ] at h1
  rw [← h1, ← sum_pairs_perm (fun a b => numRight P a b * numRight P b a)
    (fun a b => mul_comm _ _) σ]
  refine congrArg _ (sum_congr rfl fun p _ => ?_)
  have e1 : lvl (ptSig (P ∘ σ)) p.1 p.2 = numRight P (σ p.1) (σ p.2) := by
    rw [lvl_ptSig hnd', ← numRight_comp, numRight]
  have e2 : lvl (ptSig (P ∘ σ)) p.2 p.1 = numRight P (σ p.2) (σ p.1) := by
    rw [lvl_ptSig_swap hnd', ← numRight_comp, numRight_swap (P ∘ σ) p.1 p.2]
  rw [e1, e2]

open Classical in
/-- **Felsner Thm 4.16 for point sets in general position** (the `≤ k`-edge bound of
Lovász–Vesztergombi–Wagner–Welzl and Ábrego–Fernández-Merchant): for `n` points in general
position and `2k < n`, at least `3 C(k+1, 2)` pairs `{a, b}` have fewer than `k` points on one
side of the line through `P a` and `P b`. -/
theorem card_le_kEdges_general {P : Fin n → ℝ × ℝ} (hnd : Nondegenerate P) {k : ℕ}
    (hk : 2 * k < n) :
    3 * (k + 1).choose 2 ≤ ((pairs n).filter fun p =>
      min (univ.filter fun z => det3 (P p.1) (P p.2) (P z) < 0).card
        (univ.filter fun z => 0 < det3 (P p.1) (P p.2) (P z)).card < k).card := by
  have e : ((pairs n).filter fun p =>
      min (univ.filter fun z => det3 (P p.1) (P p.2) (P z) < 0).card
        (univ.filter fun z => 0 < det3 (P p.1) (P p.2) (P z)).card < k) =
      (pairs n).filter fun p => min (numRight P p.1 p.2) (numRight P p.2 p.1) < k :=
    filter_congr fun p _ => by rw [numRight_swap P p.1 p.2]; rfl
  rw [e]
  rcases lt_or_ge n 3 with hn | hn
  · obtain rfl : k = 0 := by omega
    simp
  obtain ⟨t, σ, hmono, hnd'⟩ := exists_relabel hnd hn
  refine (card_le_kEdges (isSig_ptSig_lin t hmono hnd') hk).trans_eq ?_
  rw [card_filter, card_filter]
  rw [← sum_pairs_perm (fun a b => if min (numRight P a b) (numRight P b a) < k then 1 else 0)
    (fun a b => by rw [min_comm]) σ]
  refine sum_congr rfl fun p _ => ?_
  rw [lvl_ptSig hnd', lvl_ptSig_swap hnd', ← numRight_swap]
  change (if min (numRight (P ∘ σ) p.1 p.2) (numRight (P ∘ σ) p.2 p.1) < k then 1 else 0) = _
  rw [numRight_comp, numRight_comp]

end Translate.Allowable
