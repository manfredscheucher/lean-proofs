/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Pca.TriMin.InsSize

/-!
# Inserting a curve: an index API and the triangle count

For an insertion `W.ins` along a walk `W` (`Pca/Great/Ins_Base.lean`) we name the darts by
natural indices taken mod `K`: `Pn k`, `Qn k` (the new curve, forward and backward), `Un k`,
`Vn k` (the two halves of the crossed segment at the new crossing `k`), `Tn k = inl (t k)` and
`Sn k = inl (α (t k))` (the old darts of the crossed segment). The lemmas below give `σ`, `α`, `φ`,
the curves and the cell labels of these darts.

`p3_ins` counts the triangles after an insertion into a digon-free arrangement: away from a set
`J` of indices the visited cell is split off by a thin quadrilateral, and at the indices of `J` one
of the two pieces is a triangle. This is used for the construction of Felsner, Roch, Scheucher,
*Arrangements of Pseudocircles: On Digons and Triangles*, https://arxiv.org/abs/2208.12110.
-/

open Equiv Finset

namespace Pca.Great.InsWalk

variable {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
variable {A : Arrangement n D} {K : ℕ} (W : InsWalk A K)

theorem K_pos (W : InsWalk A K) : 0 < K := by have := W.three_le; omega

/-! ## Indices mod `K` -/

/-- The index `k mod K`. -/
def fk (k : ℕ) : Fin K := ⟨k % K, Nat.mod_lt _ W.K_pos⟩

theorem fk_val (k : ℕ) : (W.fk k : ℕ) = k % K := rfl

theorem fk_of_lt {k : ℕ} (h : k < K) : (W.fk k : ℕ) = k := Nat.mod_eq_of_lt h

theorem fk_inj {a b : ℕ} (ha : a < K) (hb : b < K) : W.fk a = W.fk b ↔ a = b := by
  rw [Fin.ext_iff, W.fk_of_lt ha, W.fk_of_lt hb]

theorem fk_K : W.fk K = W.fk 0 := by
  apply Fin.ext; simp [fk_val]

theorem fk_fin (i : Fin K) : W.fk i.val = i := Fin.ext (W.fk_of_lt i.isLt)

theorem nx_fk (k : ℕ) : W.nx (W.fk k) = W.fk (k + 1) := by
  apply Fin.ext
  rw [W.nx_val, fk_val, fk_val, ← Nat.mod_add_mod]
  have := Nat.mod_lt k W.K_pos
  split_ifs with h1
  · rw [h1, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (show k % K + 1 < K by omega)]

theorem pv_fk (k : ℕ) : W.pv (W.fk (k + 1)) = W.fk k := by
  rw [← W.nx_fk, W.pv_nx]

/-! ## Named darts of `W.ins` -/

/-- The new curve at the crossing `k`, forward. -/
def Pn (k : ℕ) : D ⊕ (Fin K × Fin 4) := .inr (W.fk k, 2)
/-- The new curve at the crossing `k`, backward. -/
def Qn (k : ℕ) : D ⊕ (Fin K × Fin 4) := .inr (W.fk k, 3)
/-- The crossed curve at the crossing `k`, back to the start of `t k`. -/
def Un (k : ℕ) : D ⊕ (Fin K × Fin 4) := .inr (W.fk k, 0)
/-- The crossed curve at the crossing `k`, on to the end of `t k`. -/
def Vn (k : ℕ) : D ⊕ (Fin K × Fin 4) := .inr (W.fk k, 1)
/-- The crossed dart `t k`, now ending at the crossing `k`. -/
def Tn (k : ℕ) : D ⊕ (Fin K × Fin 4) := .inl (W.t (W.fk k))
/-- The reverse of the crossed dart, now ending at the crossing `k`. -/
def Sn (k : ℕ) : D ⊕ (Fin K × Fin 4) := .inl (A.α (W.t (W.fk k)))

theorem α_Pn (k : ℕ) : W.ins.α (W.Pn k) = W.Qn (k + 1) := by
  rw [ins_α, α'_apply, Pn, αfun_p, nx_fk]; rfl
theorem α_Qn (k : ℕ) : W.ins.α (W.Qn (k + 1)) = W.Pn k := by
  rw [ins_α, α'_apply, Qn, αfun_q, pv_fk]; rfl
theorem α_Un (k : ℕ) : W.ins.α (W.Un k) = W.Tn k := W.αfun_u _
theorem α_Tn (k : ℕ) : W.ins.α (W.Tn k) = W.Un k := W.αfun_t _
theorem α_Vn (k : ℕ) : W.ins.α (W.Vn k) = W.Sn k := W.αfun_v _
theorem α_Sn (k : ℕ) : W.ins.α (W.Sn k) = W.Vn k := W.αfun_αt _

theorem σ_Pn (k : ℕ) : W.ins.σ (W.Pn k) = W.Un k := rfl
theorem σ_Un (k : ℕ) : W.ins.σ (W.Un k) = W.Qn k := rfl
theorem σ_Qn (k : ℕ) : W.ins.σ (W.Qn k) = W.Vn k := rfl
theorem σ_Vn (k : ℕ) : W.ins.σ (W.Vn k) = W.Pn k := rfl
theorem σ_inl (d : D) : W.ins.σ (.inl d) = .inl (A.σ d) := rfl

theorem φ_Pn (k : ℕ) : W.ins.φ (W.Pn k) = W.Vn (k + 1) := by
  show W.φ' _ = _; rw [Pn, φ'_p, nx_fk]; rfl
theorem φ_Vn (k : ℕ) : W.ins.φ (W.Vn k) = .inl (A.φ (W.t (W.fk k))) := W.φ'_v _
theorem φ_Sn (k : ℕ) : W.ins.φ (W.Sn k) = W.Pn k := W.φ'_αt _
theorem φ_Qn (k : ℕ) : W.ins.φ (W.Qn (k + 1)) = W.Un k := by
  show W.φ' _ = _; rw [Qn, φ'_q, pv_fk]; rfl
theorem φ_Un (k : ℕ) : W.ins.φ (W.Un k) = .inl (A.φ (A.α (W.t (W.fk k)))) := W.φ'_u _
theorem φ_Tn (k : ℕ) : W.ins.φ (W.Tn k) = W.Qn k := W.φ'_t _

theorem not_hit_iff_free {d : D} : ¬ W.Hit d ↔ W.Free d := by
  constructor
  · intro h; exact ⟨fun i hi => h (Or.inl ⟨i, hi⟩), fun i hi => h (Or.inr ⟨i, hi⟩)⟩
  · rintro ⟨h1, h2⟩ (⟨i, hi⟩ | ⟨i, hi⟩); exacts [h1 i hi, h2 i hi]

theorem α_inl {d : D} (h : ¬ W.Hit d) : W.ins.α (.inl d) = .inl (A.α d) :=
  W.α'_free ((W.not_hit_iff_free).1 h)
theorem φ_inl {d : D} (h : ¬ W.Hit d) : W.ins.φ (.inl d) = .inl (A.φ d) := W.φ'_inl_free h

theorem curve_Pn (k : ℕ) : W.ins.curve (W.Pn k) = Fin.last n := by simp [ins_curve, curve', Pn]
theorem curve_Qn (k : ℕ) : W.ins.curve (W.Qn k) = Fin.last n := by simp [ins_curve, curve', Qn]
theorem curve_Un (k : ℕ) :
    W.ins.curve (W.Un k) = Fin.castSucc (A.curve (W.t (W.fk k))) := by
  simp [ins_curve, curve', Un]
theorem curve_Vn (k : ℕ) :
    W.ins.curve (W.Vn k) = Fin.castSucc (A.curve (W.t (W.fk k))) := by
  simp [ins_curve, curve', Vn]
theorem curve_Tn (k : ℕ) :
    W.ins.curve (W.Tn k) = Fin.castSucc (A.curve (W.t (W.fk k))) := rfl
theorem curve_Sn (k : ℕ) :
    W.ins.curve (W.Sn k) = Fin.castSucc (A.curve (W.t (W.fk k))) := by
  show Fin.castSucc _ = _; rw [A.isArrangement.curve_α]
theorem curve_inl (d : D) : W.ins.curve (.inl d) = Fin.castSucc (A.curve d) := rfl

/-! ## Cells and labels -/

theorem cellOf_eq_iff_Λ {x y : D ⊕ (Fin K × Fin 4)} :
    W.ins.cellOf x = W.ins.cellOf y ↔ W.Λ x = W.Λ y := by
  rw [← cellLabel_mk, ← cellLabel_mk]
  exact (W.cellLabel_bijective.1.eq_iff).symm

theorem Λ_Pn (k : ℕ) : W.Λ (W.Pn k) = .inr (W.fk k) := rfl
theorem Λ_Qn (k : ℕ) : W.Λ (W.Qn k) = .inl (A.cellOf (W.t (W.fk k))) := rfl
theorem Λ_Un (k : ℕ) : W.Λ (W.Un k) = .inl (A.cellOf (W.t (W.fk (k + 1)))) := by
  rw [Un, Λ_u, nx_fk]
theorem Λ_Vn (k : ℕ) : W.Λ (W.Vn (k + 1)) = .inr (W.fk k) := by
  rw [Vn, Λ_v, pv_fk]
theorem Λ_Tn (k : ℕ) : W.Λ (W.Tn k) = .inl (A.cellOf (W.t (W.fk k))) := by
  rw [Tn, W.Λ_hit (firstHit_self (Or.inl ⟨_, rfl⟩)), lab_t]
theorem Λ_Sn (k : ℕ) : W.Λ (W.Sn k) = .inr (W.fk k) := by
  rw [Sn, W.Λ_hit (firstHit_self (Or.inr ⟨_, rfl⟩)), lab_αt]
theorem Λ_unvisited {d : D} (h : W.Unvisited d) : W.Λ (.inl d) = .inl (A.cellOf d) :=
  W.Λ_nohit (fun ⟨j, hj⟩ => W.not_hit_of_unvisited h j hj)

theorem unvisited_iff {d : D} : W.Unvisited d ↔ ∀ i, A.cellOf d ≠ A.cellOf (W.t i) := Iff.rfl

/-- Two old darts in different cells stay in different cells. -/
theorem cellOf_inl_ne {d e : D} (h : A.cellOf d ≠ A.cellOf e) :
    W.ins.cellOf (.inl d) ≠ W.ins.cellOf (.inl e) := by
  intro he
  have hp : ∀ x : D, (W.Λ (.inl x) = .inl (A.cellOf x)) ∨
      ∃ j, W.Λ (.inl x) = .inr j ∧ A.cellOf (A.α (W.t j)) = A.cellOf x := by
    intro x
    classical
    by_cases hex : ∃ k : ℕ, W.Hit ((A.φ ^ k) x)
    · obtain ⟨z, hz⟩ := exists_firstHit hex
      rw [W.Λ_hit hz]
      obtain ⟨k, rfl, hP, -⟩ := hz
      have hc : A.cellOf ((A.φ ^ k) x) = A.cellOf x :=
        A.cellOf_eq_iff.2 (Perm.sameCycle_pow_left.2 (Perm.SameCycle.refl _ _))
      rcases hP with ⟨i, hi⟩ | ⟨i, hi⟩
      · left; rw [← hi, lab_t, hi, hc]
      · right; refine ⟨i, ?_, ?_⟩
        · rw [← hi, lab_αt]
        · rw [hi, hc]
    · left; exact W.Λ_nohit hex
  have hl := (W.cellOf_eq_iff_Λ).1 he
  rcases hp d with h1 | ⟨j, h1, h1'⟩ <;> rcases hp e with h2 | ⟨j', h2, h2'⟩
  · rw [h1, h2] at hl; exact h (Sum.inl_injective hl)
  · rw [h1, h2] at hl; simp at hl
  · rw [h1, h2] at hl; simp at hl
  · rw [h1, h2] at hl; cases hl; exact h (h1'.symm.trans h2')

/-! ## Gaps -/

theorem gap_pos (i : Fin K) : 1 ≤ W.gap i := by unfold gap; omega
theorem gapQ_pos (i : Fin K) : 1 ≤ W.gapQ i := by unfold gapQ; omega

theorem gap_eq_one_iff (i : Fin K) : W.gap i = 1 ↔ A.φ (W.t (W.nx i)) = A.α (W.t i) := by
  classical
  unfold gap
  rw [Nat.add_eq_right, Nat.find_eq_zero]
  rfl

theorem gap_eq_two {i : Fin K} (h1 : A.φ (W.t (W.nx i)) ≠ A.α (W.t i))
    (h2 : A.φ (A.φ (W.t (W.nx i))) = A.α (W.t i)) : W.gap i = 2 := by
  classical
  unfold gap
  have : Nat.find (W.exists_gap i) = 1 := by
    rw [Nat.find_eq_iff]
    refine ⟨by simpa using h2, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    simpa using h1
  omega

theorem gapQ_eq_one_iff (i : Fin K) :
    W.gapQ i = 1 ↔ A.φ (A.α (W.t (W.pv i))) = W.t i := by
  classical
  unfold gapQ
  rw [Nat.add_eq_right, Nat.find_eq_zero]
  rfl

theorem gapQ_eq_two {i : Fin K} (h1 : A.φ (A.α (W.t (W.pv i))) ≠ W.t i)
    (h2 : A.φ (A.φ (A.α (W.t (W.pv i)))) = W.t i) : W.gapQ i = 2 := by
  classical
  unfold gapQ
  have : Nat.find (W.exists_gapQ i) = 1 := by
    rw [Nat.find_eq_iff]
    refine ⟨by simpa using h2, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    simpa using h1
  omega

/-- The two pieces of a visited cell: `gap i + gapQ (i + 1)` is its size. -/
theorem gap_add_gapQ (i : Fin K) :
    W.gap i + W.gapQ (W.nx i) = (A.cellOf (W.t (W.nx i))).size := by
  classical
  set x := W.t (W.nx i)
  set a := Nat.find (W.exists_gap i)
  set b := Nat.find (W.exists_gapQ (W.nx i))
  have ha : (A.φ ^ a) (A.φ x) = A.α (W.t i) := Nat.find_spec (W.exists_gap i)
  have hb : (A.φ ^ b) (A.φ (A.α (W.t (W.pv (W.nx i))))) = W.t (W.nx i) :=
    Nat.find_spec (W.exists_gapQ (W.nx i))
  rw [W.pv_nx] at hb
  have hx : W.Hit x := Or.inl ⟨_, rfl⟩
  have ha' : (A.φ ^ (a + 1)) x = A.α (W.t i) := by rw [pow_succ, Perm.mul_apply, ha]
  have hb' : (A.φ ^ (b + 1)) (A.α (W.t i)) = x := by rw [pow_succ, Perm.mul_apply, hb]
  have hgap : W.gap i = a + 1 := rfl
  have hgapQ : W.gapQ (W.nx i) = b + 1 := rfl
  rw [hgap, hgapQ, A.size_cellOf]
  symm
  apply period_eq_of (by omega)
  · rw [show a + 1 + (b + 1) = (b + 1) + (a + 1) by omega, pow_add, Perm.mul_apply, ha', hb']
  · intro j hj0 hj he
    by_cases hja : j ≤ a
    · rcases Nat.lt_or_ge j (a + 1) with hjl | hjl
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [pow_succ, Perm.mul_apply] at he
        have := W.free_of_lt_gap i (j := j') (by omega)
        rw [he] at this; exact this hx
      · omega
    · by_cases hja' : j = a + 1
      · subst hja'; rw [ha'] at he; exact W.t_ne_α _ _ he.symm
      · obtain ⟨j', rfl⟩ : ∃ j', j = (j' + 1) + (a + 1) := ⟨j - a - 2, by omega⟩
        rw [pow_add, Perm.mul_apply, ha', pow_succ, Perm.mul_apply] at he
        have := W.free_of_lt_gapQ (W.nx i) (j := j') (by omega)
        rw [W.pv_nx, he] at this; exact this hx

/-! ## Digons and triangles after an insertion -/

theorem size_ne_two_of {c : A.Cell} (hp2 : A.p 2 = 0) : c.size ≠ 2 := by
  intro h
  have : c ∈ univ.filter (A.IsKCell 2) := by simp [Arrangement.IsKCell, h]
  unfold Arrangement.p at hp2
  rw [card_eq_zero] at hp2
  rw [hp2] at this; simp at this

theorem p2_ins (hp2 : A.p 2 = 0) : W.ins.p 2 = 0 := by
  rw [W.ins_p]
  have h1 : ((univ \ W.visited).filter fun c : A.Cell => c.size = 2) = ∅ := by
    rw [filter_eq_empty_iff]; intro c _; exact size_ne_two_of hp2
  have h2 : (univ.filter fun i => W.gapQ i + 2 = 2) = ∅ := by
    rw [filter_eq_empty_iff]; intro i _; have := W.gapQ_pos i; omega
  have h3 : (univ.filter fun i => W.gap i + 2 = 2) = ∅ := by
    rw [filter_eq_empty_iff]; intro i _; have := W.gap_pos i; omega
  rw [h1, h2, h3]; rfl

/-- **Triangles after an insertion.** Away from `J` one piece of the visited cell is a
quadrilateral, at the indices of `J` one piece is a triangle; then the number of triangles grows by
the number of indices of `J` whose visited cell is not a triangle. -/
theorem p3_ins (hp2 : A.p 2 = 0) (J : Finset (Fin K))
    (hthin : ∀ i ∉ J, W.gap i = 2 ∨ W.gapQ (W.nx i) = 2)
    (hJ : ∀ i ∈ J, W.gap i = 1 ∨ W.gapQ (W.nx i) = 1) :
    W.ins.p 3 = A.p 3 + (J.filter fun i => (A.cellOf (W.t (W.nx i))).size ≠ 3).card := by
  classical
  rw [W.ins_p]
  have hA : A.p 3 = ((univ \ W.visited).filter fun c : A.Cell => c.size = 3).card +
      (W.visited.filter fun c : A.Cell => c.size = 3).card := by
    unfold Arrangement.p
    rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union,
      sdiff_union_of_subset (subset_univ _)]
    rfl
  -- reindex by `nx`
  have e1 : (univ.filter fun i => W.gapQ i + 2 = 3).card =
      (univ.filter fun i => W.gapQ (W.nx i) + 2 = 3).card := by
    refine card_bij (fun i _ => W.pv i) ?_ ?_ ?_
    · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; rwa [W.nx_pv]
    · intro i _ j _ h; have := congrArg W.nx h; rwa [W.nx_pv, W.nx_pv] at this
    · intro j hj; exact ⟨W.nx j, by simpa using hj, W.pv_nx j⟩
  have e2 : (univ.filter fun i => (A.cellOf (W.t i)).size = 3).card =
      (univ.filter fun i => (A.cellOf (W.t (W.nx i))).size = 3).card := by
    refine card_bij (fun i _ => W.pv i) ?_ ?_ ?_
    · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; rwa [W.nx_pv]
    · intro i _ j _ h; have := congrArg W.nx h; rwa [W.nx_pv, W.nx_pv] at this
    · intro j hj; exact ⟨W.nx j, by simpa using hj, W.pv_nx j⟩
  -- termwise
  have key : ∀ i : Fin K, ((if W.gapQ (W.nx i) + 2 = 3 then 1 else 0) +
      (if W.gap i + 2 = 3 then 1 else 0) : ℕ) =
      (if (A.cellOf (W.t (W.nx i))).size = 3 then 1 else 0) +
        (if i ∈ J ∧ (A.cellOf (W.t (W.nx i))).size ≠ 3 then 1 else 0) := by
    intro i
    have hs := W.gap_add_gapQ i
    have h2 := size_ne_two_of (c := A.cellOf (W.t (W.nx i))) hp2
    have g1 := W.gap_pos i
    have g2 := W.gapQ_pos (W.nx i)
    by_cases hi : i ∈ J
    · have hJi := hJ i hi
      simp only [hi, true_and]
      split_ifs <;> omega
    · have := hthin i hi
      simp only [hi, false_and, if_false]
      split_ifs <;> omega
  have hJc : (univ.filter fun i => i ∈ J ∧ (A.cellOf (W.t (W.nx i))).size ≠ 3) =
      J.filter fun i => (A.cellOf (W.t (W.nx i))).size ≠ 3 := by
    ext i; simp
  have hmain : (univ.filter fun i => W.gapQ (W.nx i) + 2 = 3).card +
      (univ.filter fun i => W.gap i + 2 = 3).card =
      (univ.filter fun i => (A.cellOf (W.t (W.nx i))).size = 3).card +
        (J.filter fun i => (A.cellOf (W.t (W.nx i))).size ≠ 3).card := by
    rw [← hJc, card_filter, card_filter, card_filter, card_filter, ← sum_add_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun i _ => key i
  rw [hA, W.card_visited_filter, e1, e2]
  omega

end Pca.Great.InsWalk
