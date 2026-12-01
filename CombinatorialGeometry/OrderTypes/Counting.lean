/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Counting order types by placing points into alive boxes

The counting step of the proof of Theorem 1 of M. Scheucher, *Many Order Types on Integer Grids
of Polynomial Size*, https://arxiv.org/abs/2007.15334, Section 2 ("Placing the remaining
points"), in an abstract form.

Given a non-degenerate *frame* of `k₀` grid points and a family of `T` *boxes* (finite sets of
grid points, at least `M > 0` points each) such that two different boxes are separated by a line
through two frame points, the remaining `n - k₀` points are placed one by one into *alive*
boxes, i.e. boxes containing a point on none of the lines through two already placed points.
If every line through two points meets the union of the boxes in at most `W` points, at most
`n² W / M` boxes are dead, and different choices of boxes give different chirotopes. So if
`K M + n² W ≤ T M`, there are at least `K^{n-k₀}` order types (`card_gridOrderTypes_ge`).

(The paper counts `C(n,2)` lines; we use the cruder bound `n²`.)
-/

open Finset

namespace OrderTypes

/-- A point of the integer grid `{0, …, N-1}²`. -/
def InGrid (N : ℕ) (z : ℤ × ℤ) : Prop := 0 ≤ z.1 ∧ z.1 < N ∧ 0 ≤ z.2 ∧ z.2 < N

/-- The chirotope of the first `n` points of `P`, computed with `detZ`. -/
def chiZ (n : ℕ) (P : ℕ → ℤ × ℤ) : Chirotope n :=
  fun a b c => SignType.sign (detZ (P a) (P b) (P c))

/-- A non-degenerate grid configuration of `n` integer points is a grid order type. -/
theorem chiZ_mem_gridOrderTypes {n N : ℕ} (P : ℕ → ℤ × ℤ) (hg : ∀ i < n, InGrid N (P i))
    (hnd : ∀ a < n, ∀ b < n, ∀ c < n, a ≠ b → a ≠ c → b ≠ c → detZ (P a) (P b) (P c) ≠ 0) :
    chiZ n P ∈ gridOrderTypes n N := by
  classical
  let G : Fin n → Fin N × Fin N := fun i =>
    (⟨(P i).1.toNat, by obtain ⟨_, _, _, _⟩ := hg i i.2; omega⟩,
      ⟨(P i).2.toNat, by obtain ⟨_, _, _, _⟩ := hg i i.2; omega⟩)
  have hG : gridPoint ∘ G = fun i : Fin n => castZ (P i) := by
    funext i
    obtain ⟨_, _, _, _⟩ := hg i i.2
    simp only [Function.comp, gridPoint, G, castZ, Prod.mk.injEq]
    constructor <;> norm_cast <;> omega
  have hchi : chirotope (gridPoint ∘ G) = chiZ n P := by
    funext a b c; rw [hG]; exact orient_castZ _ _ _
  simp only [gridOrderTypes, mem_image, mem_filter, mem_univ, true_and]
  refine ⟨G, ?_, hchi⟩
  intro a b c hab hac hbc
  rw [hG]; simp only
  rw [orient_castZ, Ne, sign_eq_zero_iff]
  exact hnd a a.2 b b.2 c c.2 (Fin.val_ne_of_ne hab) (Fin.val_ne_of_ne hac) (Fin.val_ne_of_ne hbc)

/-- The data of the counting lemma. -/
structure BoxSystem (N k₀ : ℕ) (ι : Type*) [Fintype ι] where
  /-- the frame -/
  F : ℕ → ℤ × ℤ
  /-- the boxes -/
  box : ι → Finset (ℤ × ℤ)
  frame_grid : ∀ i < k₀, InGrid N (F i)
  frame_nondeg : ∀ a < k₀, ∀ b < k₀, ∀ c < k₀, a ≠ b → a ≠ c → b ≠ c → detZ (F a) (F b) (F c) ≠ 0
  three_le : 3 ≤ k₀
  box_grid : ∀ i, ∀ z ∈ box i, InGrid N z
  sep : ∀ i j, i ≠ j → ∃ a < k₀, ∃ b < k₀, ∀ z ∈ box i, ∀ z' ∈ box j,
    SignType.sign (detZ (F a) (F b) z) ≠ SignType.sign (detZ (F a) (F b) z')

namespace BoxSystem

variable {N k₀ : ℕ} {ι : Type*} [Fintype ι] (S : BoxSystem N k₀ ι)

theorem box_disjoint {i j : ι} (h : i ≠ j) : Disjoint (S.box i) (S.box j) := by
  rw [Finset.disjoint_left]
  intro z hi hj
  obtain ⟨a, -, b, -, hs⟩ := S.sep i j h
  exact hs z hi z hj rfl

/-- `P` is a good configuration of `k` points: in the grid, non-degenerate, extending the
frame. -/
structure Good (k : ℕ) (P : ℕ → ℤ × ℤ) : Prop where
  grid : ∀ i < k, InGrid N (P i)
  nondeg : ∀ a < k, ∀ b < k, ∀ c < k, a ≠ b → a ≠ c → b ≠ c → detZ (P a) (P b) (P c) ≠ 0
  frame : ∀ i < k₀, P i = S.F i

open Classical in
/-- The chirotopes of the good `n`-point completions of the first `k` points of `P`. -/
noncomputable def comp (n k : ℕ) (P : ℕ → ℤ × ℤ) : Finset (Chirotope n) :=
  univ.filter fun χ => ∃ P', S.Good n P' ∧ (∀ i < k, P' i = P i) ∧ χ = chiZ n P'

theorem detZ_ne_zero_of_update {k : ℕ} {P : ℕ → ℤ × ℤ} (hP : S.Good k P) {z : ℤ × ℤ}
    (hz : ∀ a < k, ∀ b < k, a ≠ b → detZ (P a) (P b) z ≠ 0) :
    ∀ a < k + 1, ∀ b < k + 1, ∀ c < k + 1, a ≠ b → a ≠ c → b ≠ c →
      detZ (Function.update P k z a) (Function.update P k z b) (Function.update P k z c) ≠ 0 := by
  intro a ha b hb c hc hab hac hbc
  by_cases hak : a = k
  · subst hak
    have hb' : b < a := by omega
    have hc' : c < a := by omega
    simp only [Function.update_self, Function.update_of_ne (Nat.ne_of_lt hb'),
      Function.update_of_ne (Nat.ne_of_lt hc')]
    rw [← detZ_rotate]; exact hz b hb' c hc' hbc
  by_cases hbk : b = k
  · subst hbk
    have ha' : a < b := by omega
    have hc' : c < b := by omega
    simp only [Function.update_self, Function.update_of_ne (Nat.ne_of_lt ha'),
      Function.update_of_ne (Nat.ne_of_lt hc')]
    rw [detZ_rotate (P c) (P a) z]; exact hz c hc' a ha' (Ne.symm hac)
  by_cases hck : c = k
  · subst hck
    have ha' : a < c := by omega
    have hb' : b < c := by omega
    simp only [Function.update_self, Function.update_of_ne (Nat.ne_of_lt ha'),
      Function.update_of_ne (Nat.ne_of_lt hb')]
    exact hz a ha' b hb' hab
  simp only [Function.update_of_ne hak, Function.update_of_ne hbk, Function.update_of_ne hck]
  exact hP.nondeg a (by omega) b (by omega) c (by omega) hab hac hbc

/-- Points with different labels of a good configuration are different. -/
theorem Good.ne {k : ℕ} {P : ℕ → ℤ × ℤ} (hP : S.Good k P) (hk : 3 ≤ k) {a b : ℕ} (ha : a < k)
    (hb : b < k) (hab : a ≠ b) : P a ≠ P b := by
  intro h
  obtain ⟨c, hc, hca, hcb⟩ : ∃ c < k, c ≠ a ∧ c ≠ b := by
    by_cases h0 : 0 ≠ a ∧ 0 ≠ b
    · exact ⟨0, by omega, h0.1, h0.2⟩
    by_cases h1 : 1 ≠ a ∧ 1 ≠ b
    · exact ⟨1, by omega, h1.1, h1.2⟩
    exact ⟨2, by omega, by omega, by omega⟩
  apply hP.nondeg a ha b hb c hc hab (Ne.symm hca) (Ne.symm hcb)
  rw [h]; unfold detZ; ring

/-- At least `K` boxes are alive. -/
theorem card_alive {n k K M W : ℕ} (hM : 0 < M) (hk : k ≤ n) {P : ℕ → ℤ × ℤ}
    (hP : S.Good k P) (hk3 : 3 ≤ k) (hsize : ∀ i, M ≤ (S.box i).card)
    (hline : ∀ u v : ℤ × ℤ, u ≠ v →
      ((univ.biUnion S.box).filter fun z => detZ u v z = 0).card ≤ W)
    (hcount : K * M + n ^ 2 * W ≤ Fintype.card ι * M) :
    K ≤ (univ.filter fun i => ∃ z ∈ S.box i,
      ∀ a < k, ∀ b < k, a ≠ b → detZ (P a) (P b) z ≠ 0).card := by
  classical
  set p : ι → Prop := fun i => ∃ z ∈ S.box i, ∀ a < k, ∀ b < k, a ≠ b → detZ (P a) (P b) z ≠ 0
  set A := univ.filter p
  set D := univ.filter fun i => ¬ p i
  set pairs := (range k ×ˢ range k).filter fun ab : ℕ × ℕ => ab.1 ≠ ab.2
  set L := fun ab : ℕ × ℕ => (univ.biUnion S.box).filter fun z => detZ (P ab.1) (P ab.2) z = 0
  -- dead boxes are covered by the lines
  have hcover : D.biUnion S.box ⊆ pairs.biUnion L := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_biUnion.1 hz
    have hiA : ¬ p i := (mem_filter.1 hi).2
    simp only [p, not_exists, not_and, not_forall, not_not] at hiA
    obtain ⟨a, ha, b, hb, hab, h0⟩ := hiA z hzi
    exact mem_biUnion.2 ⟨(a, b), by simp [pairs, ha, hb, hab],
      mem_filter.2 ⟨mem_biUnion.2 ⟨i, mem_univ _, hzi⟩, h0⟩⟩
  have hD : D.card * M ≤ n ^ 2 * W := by
    calc D.card * M ≤ ∑ i ∈ D, (S.box i).card := by
          have := card_nsmul_le_sum D (fun i => (S.box i).card) M fun i _ => hsize i
          rwa [smul_eq_mul] at this
      _ = (D.biUnion S.box).card := (card_biUnion fun i _ j _ h => S.box_disjoint h).symm
      _ ≤ (pairs.biUnion L).card := card_le_card hcover
      _ ≤ ∑ ab ∈ pairs, (L ab).card := card_biUnion_le
      _ ≤ ∑ _ab ∈ pairs, W := sum_le_sum fun ab hab => by
          simp only [pairs, mem_filter, mem_product, mem_range] at hab
          exact hline _ _ (hP.ne S hk3 hab.1.1 hab.1.2 hab.2)
      _ = pairs.card * W := by rw [sum_const, smul_eq_mul]
      _ ≤ n ^ 2 * W := by
          gcongr
          calc pairs.card ≤ (range k ×ˢ range k).card := card_filter_le _ _
            _ = k * k := by simp
            _ ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hk
  have hAD : A.card + D.card = Fintype.card ι := by
    rw [← card_univ]; exact card_filter_add_card_filter_not p
  have : K * M ≤ A.card * M := by
    rw [← hAD, add_mul] at hcount; linarith
  exact Nat.le_of_mul_le_mul_right this hM

/-- The main counting statement, by induction on the number of points still to be placed. -/
theorem le_card_comp {n K M W : ℕ} (hM : 0 < M) (hsize : ∀ i, M ≤ (S.box i).card)
    (hline : ∀ u v : ℤ × ℤ, u ≠ v →
      ((univ.biUnion S.box).filter fun z => detZ u v z = 0).card ≤ W)
    (hcount : K * M + n ^ 2 * W ≤ Fintype.card ι * M) :
    ∀ j, ∀ P, k₀ + j ≤ n → S.Good (n - j) P → K ^ j ≤ (S.comp n (n - j) P).card := by
  classical
  intro j
  induction j with
  | zero =>
    intro P _ hP
    simp only [pow_zero, Nat.sub_zero, one_le_card]
    exact ⟨chiZ n P, mem_filter.2 ⟨mem_univ _, P, hP, fun _ _ => rfl, rfl⟩⟩
  | succ j ih =>
    intro P hj hP
    set k := n - (j + 1) with hk
    have hk1 : n - j = k + 1 := by omega
    have hk0 : k₀ ≤ k := by omega
    have hk3 : 3 ≤ k := le_trans S.three_le hk0
    set A := univ.filter fun i => ∃ z ∈ S.box i,
      ∀ a < k, ∀ b < k, a ≠ b → detZ (P a) (P b) z ≠ 0
    have hA : K ≤ A.card := S.card_alive hM (by omega) hP hk3 hsize hline hcount
    have hz : ∀ i ∈ A, ∃ z ∈ S.box i, ∀ a < k, ∀ b < k, a ≠ b → detZ (P a) (P b) z ≠ 0 :=
      fun i hi => (mem_filter.1 hi).2
    choose! z hzbox hzline using hz
    set Pi := fun i => Function.update P k (z i)
    have hgood : ∀ i ∈ A, S.Good (k + 1) (Pi i) := by
      intro i hi
      refine ⟨fun a ha => ?_, S.detZ_ne_zero_of_update hP (hzline i hi), fun a ha => ?_⟩
      · by_cases hak : a = k
        · subst hak; simp only [Pi, Function.update_self]; exact S.box_grid i _ (hzbox i hi)
        · simp only [Pi, Function.update_of_ne hak]; exact hP.grid a (by omega)
      · simp only [Pi, Function.update_of_ne (show a ≠ k by omega)]; exact hP.frame a ha
    have hsub : A.biUnion (fun i => S.comp n (k + 1) (Pi i)) ⊆ S.comp n k P := by
      intro χ hχ
      obtain ⟨i, -, hχ⟩ := mem_biUnion.1 hχ
      obtain ⟨P', hP', hagree, rfl⟩ := (mem_filter.1 hχ).2
      refine mem_filter.2 ⟨mem_univ _, P', hP', fun a ha => ?_, rfl⟩
      rw [hagree a (by omega)]; simp only [Pi, Function.update_of_ne (show a ≠ k by omega)]
    have hdisj : ∀ i ∈ A, ∀ i' ∈ A, i ≠ i' →
        Disjoint (S.comp n (k + 1) (Pi i)) (S.comp n (k + 1) (Pi i')) := by
      intro i hi i' hi' hne
      rw [Finset.disjoint_left]
      intro χ h1 h2
      obtain ⟨P1, hP1, hag1, rfl⟩ := (mem_filter.1 h1).2
      obtain ⟨P2, hP2, hag2, he⟩ := (mem_filter.1 h2).2
      obtain ⟨a, ha, b, hb, hs⟩ := S.sep i i' hne
      have hkn : k < n := by omega
      have := congrFun (congrFun (congrFun he ⟨a, by omega⟩) ⟨b, by omega⟩) ⟨k, hkn⟩
      simp only [chiZ] at this
      rw [hP1.frame a ha, hP1.frame b hb, hP2.frame a ha, hP2.frame b hb, hag1 k (by omega),
        hag2 k (by omega)] at this
      simp only [Pi, Function.update_self] at this
      exact hs _ (hzbox i hi) _ (hzbox i' hi') this
    calc K ^ (j + 1) = K * K ^ j := by ring
      _ ≤ A.card * K ^ j := Nat.mul_le_mul_right _ hA
      _ = ∑ _i ∈ A, K ^ j := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ A, (S.comp n (k + 1) (Pi i)).card := sum_le_sum fun i hi => by
          have := ih (Pi i) (by omega) (by rw [hk1]; exact hgood i hi)
          rwa [hk1] at this
      _ = (A.biUnion fun i => S.comp n (k + 1) (Pi i)).card := (card_biUnion hdisj).symm
      _ ≤ (S.comp n k P).card := card_le_card hsub

/-- **Counting lemma.** At least `K^{n-k₀}` non-degenerate order types of `n` points on the grid
`{0, …, N-1}²`. -/
theorem card_gridOrderTypes_ge {n K M W : ℕ} (hn : k₀ ≤ n) (hM : 0 < M)
    (hsize : ∀ i, M ≤ (S.box i).card)
    (hline : ∀ u v : ℤ × ℤ, u ≠ v →
      ((univ.biUnion S.box).filter fun z => detZ u v z = 0).card ≤ W)
    (hcount : K * M + n ^ 2 * W ≤ Fintype.card ι * M) :
    K ^ (n - k₀) ≤ (gridOrderTypes n N).card := by
  classical
  have hF : S.Good k₀ S.F := ⟨S.frame_grid, S.frame_nondeg, fun _ _ => rfl⟩
  have h := S.le_card_comp hM hsize hline hcount (n - k₀) S.F (by omega)
    (by rw [show n - (n - k₀) = k₀ by omega]; exact hF)
  refine h.trans (card_le_card fun χ hχ => ?_)
  obtain ⟨P', hP', -, rfl⟩ := (mem_filter.1 hχ).2
  exact chiZ_mem_gridOrderTypes P' hP'.grid hP'.nondeg

end BoxSystem

end OrderTypes
