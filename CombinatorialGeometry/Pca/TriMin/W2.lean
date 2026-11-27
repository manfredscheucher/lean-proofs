/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Pca.TriMin.Lift

/-!
# The bundle construction, step 1: doubling the newest curve

Felsner, Roch, Scheucher, *Arrangements of Pseudocircles: On Digons and Triangles*,
https://arxiv.org/abs/2208.12110, Theorem 4: a curve `c` is replaced by a bundle of four curves.
Here `c` is the newest curve of `A = W0.ins` (darts `Pn k`, crossings `k < K0`), and the bundle is
built by three insertions. The first one, `W2`, doubles `c`: the second bundle curve crosses `c`
in the segments `K0 - 1` and `s1` and runs on the side of the old darts `Tn k` for `k ≤ s1` and on
the other side (crossing `Vn k`) for `k > s1`:

`t = Pn (K0 - 1), Tn 0, …, Tn s1, Qn (s1 + 1), Vn (s1 + 1), …, Vn (K0 - 1)`.

Two of the four cells at the segments `s1` and `K0 - 1` are split into a triangle and a larger
cell; all other visited cells are split off by a quadrilateral (`p3_A1`).
-/

open Equiv Finset Pca.Great Pca.Great.InsWalk

namespace Pca.TriMin

variable {D0 : Type*} [Fintype D0] [DecidableEq D0] {m : ℕ} {A0 : Arrangement m D0} {K0 : ℕ}

/-- The darts crossed by the second bundle curve. -/
def t2N (W0 : InsWalk A0 K0) (s1 : ℕ) (i : ℕ) : D0 ⊕ (Fin K0 × Fin 4) :=
  if i = 0 then W0.Pn (K0 - 1)
  else if i ≤ s1 + 1 then W0.Tn (i - 1)
  else if i = s1 + 2 then W0.Qn (s1 + 1)
  else W0.Vn (i - 2)

section

variable {W0 : InsWalk A0 K0} {s1 : ℕ}

theorem t2N_0 : t2N W0 s1 0 = W0.Pn (K0 - 1) := by simp [t2N]
theorem t2N_T {i : ℕ} (h0 : 1 ≤ i) (h : i ≤ s1 + 1) : t2N W0 s1 i = W0.Tn (i - 1) := by
  simp [t2N, show i ≠ 0 by omega, h]
theorem t2N_Q : t2N W0 s1 (s1 + 2) = W0.Qn (s1 + 1) := by simp [t2N]
theorem t2N_V {i : ℕ} (h : s1 + 3 ≤ i) : t2N W0 s1 i = W0.Vn (i - 2) := by
  simp [t2N, show i ≠ 0 by omega, show ¬ i ≤ s1 + 1 by omega, show i ≠ s1 + 2 by omega]

end

variable (W0 : InsWalk A0 K0) {s1 : ℕ} (hs : s1 + 2 ≤ K0)
include hs

theorem Qn_K0 : W0.Qn (K0 - 1 + 1) = W0.Qn 0 := by
  rw [show K0 - 1 + 1 = K0 by omega, W0.Qn_K]

theorem adj2 (i : Fin (K0 + 2)) :
    W0.ins.cellOf (W0.ins.α (t2N W0 s1 i.val)) =
      W0.ins.cellOf (t2N W0 s1 (finRotate (K0 + 2) i).val) := by
  have h3 := W0.three_le
  refine adj_of_nat W0.ins (by omega) (t2N W0 s1) (fun j hj => ?_) ?_ i
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [t2N_0, t2N_T (by omega) (by omega), W0.α_Pn, Qn_K0 W0 hs, cellOf_Tn]
    by_cases hj1 : j ≤ s1 + 1
    · rw [t2N_T hj0 hj1, W0.α_Tn, W0.cellOf_Un]
      by_cases hj2 : j ≤ s1
      · rw [t2N_T (by omega) (by omega), cellOf_Tn, show j - 1 + 1 = j + 1 - 1 by omega]
      · rw [show j = s1 + 1 by omega, t2N_Q, show s1 + 1 - 1 + 1 = s1 + 1 by omega]
    by_cases hj2 : j = s1 + 2
    · subst hj2
      rw [t2N_Q, W0.α_Qn, t2N_V (by omega), show s1 + 2 + 1 - 2 = s1 + 1 by omega,
        W0.cellOf_Vn_succ]
    · rw [t2N_V (by omega), t2N_V (by omega), W0.α_Vn, W0.cellOf_Sn,
        show j + 1 - 2 = (j - 2) + 1 by omega, W0.cellOf_Vn_succ]
  · rw [show K0 + 2 - 1 = K0 + 1 by omega, t2N_V (by omega), t2N_0, W0.α_Vn,
      W0.cellOf_Sn, show K0 + 1 - 2 = K0 - 1 by omega]

/-- The labels (cells of `A0` or crossings of `c`) of the cells visited by `W2`. -/
def lab2 (j : ℕ) : A0.Cell ⊕ Fin K0 :=
  if j = 0 then .inr (W0.fk (K0 - 1))
  else if j ≤ s1 + 1 then .inl (A0.cellOf (W0.t (W0.fk (j - 1))))
  else if j = s1 + 2 then .inl (A0.cellOf (W0.t (W0.fk (s1 + 1))))
  else .inr (W0.fk (j - 3))

omit hs in
theorem Λ_t2N (j : ℕ) : W0.Λ (t2N W0 s1 j) = lab2 W0 (s1 := s1) j := by
  unfold t2N lab2
  split_ifs with h0 h1 h2
  · rfl
  · exact W0.Λ_Tn _
  · rfl
  · rw [show j - 2 = (j - 3) + 1 by omega, W0.Λ_Vn]

theorem lab2_inj {a b : ℕ} (ha : a < K0 + 2) (hb : b < K0 + 2)
    (h : lab2 W0 (s1 := s1) a = lab2 W0 (s1 := s1) b) : a = b := by
  have hc : ∀ x y : ℕ, x < K0 → y < K0 →
      A0.cellOf (W0.t (W0.fk x)) = A0.cellOf (W0.t (W0.fk y)) → x = y :=
    fun x y hx hy he => (W0.fk_inj hx hy).1 (W0.cell_inj he)
  unfold lab2 at h
  split_ifs at h with h0 h1 h2 h0' h1' h2' h0' h1' h2' h0' h1' h2' <;>
    simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at h <;>
    first
    | omega
    | (have := (W0.fk_inj (by omega) (by omega)).1 h; omega)
    | (have := hc _ _ (by omega) (by omega) h; omega)

/-- **The doubling walk** of the newest curve. -/
noncomputable def W2 : InsWalk W0.ins (K0 + 2) where
  t i := t2N W0 s1 i.val
  three_le := by omega
  adj := adj2 W0 hs
  cell_inj := by
    intro a b h
    have h' := (W0.cellOf_eq_iff_Λ).1 h
    simp only [Λ_t2N] at h'
    exact Fin.ext (lab2_inj W0 hs a.isLt b.isLt h')
  twice := by
    intro e
    have h3 := W0.three_le
    refine twice_of_lift W0 (fun i => t2N W0 s1 i.val)
      (fun k => ⟨if k.val ≤ s1 then k.val + 1 else k.val + 2, by split_ifs <;> omega⟩)
      ?_ ?_ ⟨0, by omega⟩ ⟨s1 + 2, by omega⟩ (by simp) ?_ ?_ ?_ e
    · intro a b h
      simp only [Fin.mk.injEq] at h
      exact Fin.ext (by split_ifs at h <;> omega)
    · intro k
      simp only
      split_ifs with hk
      · rw [t2N_T (by omega) (by omega), W0.curve_Tn, Nat.add_sub_cancel, W0.fk_fin]
      · rw [t2N_V (by omega), W0.curve_Vn, Nat.add_sub_cancel, W0.fk_fin]
    · simp only; rw [t2N_0]; exact W0.curve_Pn _
    · simp only; rw [t2N_Q]; exact W0.curve_Qn _
    · intro j hja hjb
      have hja' : j.val ≠ 0 := fun h => hja (Fin.ext h)
      have hjb' : j.val ≠ s1 + 2 := fun h => hjb (Fin.ext h)
      by_cases hj : j.val ≤ s1 + 1
      · exact ⟨⟨j.val - 1, by omega⟩, Fin.ext (by simp only; rw [if_pos (by omega)]; omega)⟩
      · exact ⟨⟨j.val - 2, by omega⟩, Fin.ext (by simp only; rw [if_neg (by omega)]; omega)⟩

theorem W2_t (i : Fin (K0 + 2)) : (W2 W0 hs).t i = t2N W0 s1 i.val := rfl

theorem W2_t_nat (j : ℕ) (hj : j < K0 + 2) : (W2 W0 hs).t ((W2 W0 hs).fk j) = t2N W0 s1 j := by
  rw [W2_t, (W2 W0 hs).fk_of_lt hj]

/-! ## The crossed darts of `W2` -/

theorem hit2 {x : D0 ⊕ (Fin K0 × Fin 4)} (h : (W2 W0 hs).Hit x) :
    x = W0.Pn (K0 - 1) ∨ x = W0.Qn 0 ∨ x = W0.Qn (s1 + 1) ∨ x = W0.Pn s1 ∨
      (∃ k ≤ s1, x = W0.Tn k ∨ x = W0.Un k) ∨
      ∃ k, s1 + 1 ≤ k ∧ k < K0 ∧ (x = W0.Vn k ∨ x = W0.Sn k) := by
  have h3 := W0.three_le
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rw [W2_t] <;> have hi := i.isLt
  · by_cases h0 : i.val = 0
    · rw [h0, t2N_0]; left; rfl
    by_cases h1 : i.val ≤ s1 + 1
    · rw [t2N_T (by omega) h1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i.val - 1, by omega, Or.inl rfl⟩))))
    by_cases h2 : i.val = s1 + 2
    · rw [h2, t2N_Q]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [t2N_V (by omega)]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i.val - 2, by omega, by omega, Or.inl rfl⟩))))
  · by_cases h0 : i.val = 0
    · rw [h0, t2N_0, W0.α_Pn, Qn_K0 W0 hs]; exact Or.inr (Or.inl rfl)
    by_cases h1 : i.val ≤ s1 + 1
    · rw [t2N_T (by omega) h1, W0.α_Tn]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i.val - 1, by omega, Or.inr rfl⟩))))
    by_cases h2 : i.val = s1 + 2
    · rw [h2, t2N_Q, W0.α_Qn]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [t2N_V (by omega), W0.α_Vn]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i.val - 2, by omega, by omega, Or.inr rfl⟩))))

theorem nh2_P {k : ℕ} (hk : k < s1) : ¬ (W2 W0 hs).Hit (W0.Pn k) := by
  intro h
  rcases hit2 W0 hs h with h | h | h | h | ⟨k', -, h | h⟩ | ⟨k', -, -, h | h⟩ <;>
    simp only [Pn, Qn, Un, Vn, Tn, Sn, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    first
    | (simp at h; done)
    | exact absurd (W0.fk_eq h (by omega) (by omega)) (by omega)
    | exact absurd (W0.fk_eq h.1 (by omega) (by omega)) (by omega)

theorem nh2_V {k : ℕ} (hk : k ≤ s1) : ¬ (W2 W0 hs).Hit (W0.Vn k) := by
  intro h
  rcases hit2 W0 hs h with h | h | h | h | ⟨k', -, h | h⟩ | ⟨k', h1, h2, h | h⟩ <;>
    simp only [Pn, Qn, Un, Vn, Tn, Sn, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    first
    | (simp at h; done)
    | exact absurd (W0.fk_eq h (by omega) (by omega)) (by omega)
    | exact absurd (W0.fk_eq h.1 (by omega) (by omega)) (by omega)

theorem nh2_S {k : ℕ} (hk : k ≤ s1) : ¬ (W2 W0 hs).Hit (W0.Sn k) := by
  have h3 := W0.three_le
  intro h
  rcases hit2 W0 hs h with h | h | h | h | ⟨k', -, h | h⟩ | ⟨k', h1, h2, h | h⟩ <;>
    simp only [Pn, Qn, Un, Vn, Tn, Sn, Sum.inl.injEq, reduceCtorEq] at h
  · exact W0.t_ne_α _ _ h.symm
  · exact absurd (W0.fk_eq (W0.αt_inj h) (by omega) (by omega)) (by omega)

/-! ## The cells of `A1 = W2.ins` -/

/-- The four indices where a triangle is cut off. -/
noncomputable def J2 : Finset (Fin (K0 + 2)) :=
  {(W2 W0 hs).fk 0, (W2 W0 hs).fk (s1 + 1), (W2 W0 hs).fk (s1 + 2), (W2 W0 hs).fk (K0 + 1)}

theorem mem_J2 (i : Fin (K0 + 2)) :
    i ∈ J2 W0 hs ↔ i.val = 0 ∨ i.val = s1 + 1 ∨ i.val = s1 + 2 ∨ i.val = K0 + 1 := by
  have h3 := W0.three_le
  simp only [J2, mem_insert, mem_singleton, Fin.ext_iff,
    (W2 W0 hs).fk_of_lt (show 0 < K0 + 2 by omega), (W2 W0 hs).fk_of_lt (show s1 + 1 < K0 + 2 by omega),
    (W2 W0 hs).fk_of_lt (show s1 + 2 < K0 + 2 by omega),
    (W2 W0 hs).fk_of_lt (show K0 + 1 < K0 + 2 by omega)]

theorem nx2_val (i : Fin (K0 + 2)) :
    ((W2 W0 hs).nx i).val = if i.val + 1 = K0 + 2 then 0 else i.val + 1 := finRotate_val i

theorem thin2 (i : Fin (K0 + 2)) (hi : i ∉ J2 W0 hs) :
    (W2 W0 hs).gap i = 2 ∨ (W2 W0 hs).gapQ ((W2 W0 hs).nx i) = 2 := by
  rw [mem_J2] at hi
  have hv := nx2_val W0 hs i
  have hlt := i.isLt
  by_cases h1 : i.val ≤ s1
  · left
    refine gap_two_of_Tn W0 (W2 W0 hs) (k := i.val - 1) ?_ ?_
    · rw [W2_t, t2N_T (by omega) (by omega)]
    · rw [W2_t, hv, if_neg (by omega), t2N_T (by omega) (by omega),
        show i.val + 1 - 1 = i.val - 1 + 1 by omega]
  · right
    have hpv : (W2 W0 hs).pv ((W2 W0 hs).nx i) = i := (W2 W0 hs).pv_nx i
    apply gapQ_eq_two <;> rw [hpv, W2_t, W2_t, hv, if_neg (by omega), t2N_V (by omega),
      t2N_V (by omega), W0.α_Vn, W0.φ_Sn]
    · simp [Pn, Vn]
    · rw [W0.φ_Pn, show i.val + 1 - 2 = i.val - 2 + 1 by omega]

theorem tri2 (i : Fin (K0 + 2)) (hi : i ∈ J2 W0 hs) :
    (W2 W0 hs).gap i = 1 ∨ (W2 W0 hs).gapQ ((W2 W0 hs).nx i) = 1 := by
  rw [mem_J2] at hi
  have hv := nx2_val W0 hs i
  have hpv : (W2 W0 hs).pv ((W2 W0 hs).nx i) = i := (W2 W0 hs).pv_nx i
  have h3 := W0.three_le
  rcases hi with h | h | h | h
  · left; rw [gap_eq_one_iff, W2_t, W2_t, hv, h, if_neg (by omega), t2N_0,
      t2N_T (by omega) (by omega), W0.φ_Tn, W0.α_Pn, Qn_K0 W0 hs]
  · left; rw [gap_eq_one_iff, W2_t, W2_t, hv, h, if_neg (by omega), t2N_Q,
      t2N_T (by omega) (by omega), W0.φ_Qn, show s1 + 1 - 1 = s1 by omega, W0.α_Tn]
  · right; rw [gapQ_eq_one_iff, hpv, W2_t, W2_t, hv, h, if_neg (by omega), t2N_Q,
      t2N_V (by omega), W0.α_Qn, W0.φ_Pn, show s1 + 2 + 1 - 2 = s1 + 1 by omega]
  · right; rw [gapQ_eq_one_iff, hpv, W2_t, W2_t, hv, h, if_pos (by omega), t2N_0,
      t2N_V (by omega), W0.α_Vn, W0.φ_Sn, show K0 + 1 - 2 = K0 - 1 by omega]

/-- An indicator: `0` for a triangle, `1` otherwise. -/
def nt (x : ℕ) : ℕ := if x = 3 then 0 else 1

omit hs in
theorem ite_ne_three (x : ℕ) : (if x ≠ 3 then 1 else 0) = nt x := by
  unfold nt; split_ifs <;> omega

theorem sum_J2 (g : Fin (K0 + 2) → ℕ) : ∑ i ∈ J2 W0 hs, g i = g ((W2 W0 hs).fk 0) +
    g ((W2 W0 hs).fk (s1 + 1)) + g ((W2 W0 hs).fk (s1 + 2)) + g ((W2 W0 hs).fk (K0 + 1)) := by
  have h3 := W0.three_le
  have e : ∀ a b : ℕ, a < K0 + 2 → b < K0 + 2 → a ≠ b → (W2 W0 hs).fk a ≠ (W2 W0 hs).fk b :=
    fun a b ha hb hab h => hab (((W2 W0 hs).fk_inj ha hb).1 h)
  rw [J2, sum_insert, sum_insert, sum_pair (e _ _ (by omega) (by omega) (by omega))]
  · ring
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨e _ _ (by omega) (by omega) (by omega), e _ _ (by omega) (by omega) (by omega)⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨e _ _ (by omega) (by omega) (by omega), e _ _ (by omega) (by omega) (by omega),
      e _ _ (by omega) (by omega) (by omega)⟩

/-- **The triangles of `A1`.** -/
theorem p3_A1 (hp2 : W0.ins.p 2 = 0) :
    (W2 W0 hs).ins.p 3 = W0.ins.p 3 + nt (W0.qsz 0) + nt (W0.qsz (s1 + 1)) + nt (W0.psz s1) +
      nt (W0.psz (K0 - 1)) := by
  have h3 := W0.three_le
  rw [(W2 W0 hs).p3_ins hp2 (J2 W0 hs) (thin2 W0 hs) (tri2 W0 hs), card_filter, sum_J2]
  have hc : ∀ j, j < K0 + 2 → (W2 W0 hs).t ((W2 W0 hs).nx ((W2 W0 hs).fk j)) =
      t2N W0 s1 (if j + 1 = K0 + 2 then 0 else j + 1) := by
    intro j hj; rw [W2_t, nx2_val, (W2 W0 hs).fk_of_lt hj]
  simp only [ite_ne_three]
  rw [hc 0 (by omega), hc (s1 + 1) (by omega), hc (s1 + 2) (by omega), hc (K0 + 1) (by omega),
    if_neg (show ¬ (0 + 1 = K0 + 2) by omega), if_neg (show ¬ (s1 + 1 + 1 = K0 + 2) by omega),
    if_neg (show ¬ (s1 + 2 + 1 = K0 + 2) by omega), if_pos (show K0 + 1 + 1 = K0 + 2 by omega),
    t2N_T (by omega) (by omega), show s1 + 1 + 1 = s1 + 2 by omega, t2N_Q, t2N_V (by omega),
    t2N_0, cellOf_Tn, show s1 + 2 + 1 - 2 = s1 + 1 by omega, W0.cellOf_Vn_succ]
  simp only [qsz, psz, Nat.sub_self]
  ring

/-! ## Facts used by the later steps -/

theorem W2_Tn {i : ℕ} (hi : i < K0 + 2) : (W2 W0 hs).Tn i = .inl (t2N W0 s1 i) := by
  rw [Tn, W2_t_nat W0 hs i hi]

theorem t2N_cases {i : ℕ} (hi : 1 ≤ i) (hi' : i < K0 + 2) :
    (∃ k ≤ s1, t2N W0 s1 i = W0.Tn k) ∨ t2N W0 s1 i = W0.Qn (s1 + 1) ∨
      ∃ k, s1 + 1 ≤ k ∧ k < K0 ∧ t2N W0 s1 i = W0.Vn k := by
  by_cases h1 : i ≤ s1 + 1
  · exact Or.inl ⟨i - 1, by omega, t2N_T hi h1⟩
  by_cases h2 : i = s1 + 2
  · subst h2; exact Or.inr (Or.inl t2N_Q)
  · exact Or.inr (Or.inr ⟨i - 2, by omega, by omega, t2N_V (by omega)⟩)

theorem lab2_ne_inr {κ i : ℕ} (hκ : κ < s1) (hi : i < K0 + 2) :
    lab2 W0 (s1 := s1) i ≠ .inr (W0.fk κ) := by
  unfold lab2
  split_ifs with h0 h1 h2 <;> simp only [Sum.inr.injEq, reduceCtorEq, ne_eq, not_false_eq_true]
  · intro h; have := W0.fk_eq h (by omega) (by omega); omega
  · intro h; have := W0.fk_eq h (by omega) (by omega); omega

theorem unvis2 {x : D0 ⊕ (Fin K0 × Fin 4)} (h : ∀ j < K0 + 2, W0.Λ x ≠ lab2 W0 (s1 := s1) j) :
    (W2 W0 hs).Unvisited x :=
  unvisited_of_Λ W0 (W2 W0 hs) fun i => by rw [W2_t, Λ_t2N]; exact h _ i.isLt

theorem unvis2_P {k : ℕ} (hk : k < s1) : (W2 W0 hs).Unvisited (W0.Pn k) :=
  unvis2 W0 hs fun j hj => by rw [W0.Λ_Pn]; exact (lab2_ne_inr W0 hs hk hj).symm

theorem unvis2_V {k : ℕ} (hk : k < s1) : (W2 W0 hs).Unvisited (W0.Vn (k + 1)) :=
  unvis2 W0 hs fun j hj => by rw [W0.Λ_Vn]; exact (lab2_ne_inr W0 hs hk hj).symm

end Pca.TriMin
