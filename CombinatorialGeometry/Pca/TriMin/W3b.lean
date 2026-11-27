/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Pca.TriMin.W3

/-!
# The bundle construction, step 2: the cells of `A2`

The crossed darts of the third bundle curve `W3` (`hit3`), the thin quadrilaterals and the two
triangles it cuts off, and the number of triangles of `A2 = W3.ins` (`p3_A2`). Construction of
Felsner, Roch, Scheucher, https://arxiv.org/abs/2208.12110, Theorem 4.
-/

open Equiv Finset Pca.Great Pca.Great.InsWalk

namespace Pca.TriMin

variable {D0 : Type*} [Fintype D0] [DecidableEq D0] {m : ℕ} {A0 : Arrangement m D0} {K0 : ℕ}
variable (W0 : InsWalk A0 K0) {s1 : ℕ} (hs : s1 + 2 ≤ K0) {s3 : ℕ} (h31 : s3 < s1)
include hs h31

theorem α_W2Qn0 : (W2 W0 hs).ins.α ((W2 W0 hs).Qn 0) = (W2 W0 hs).Pn (K0 + 1) := by
  have hq : (W2 W0 hs).Qn 0 = (W2 W0 hs).Qn (K0 + 1 + 1) := (W2 W0 hs).Qn_K.symm
  rw [hq, (W2 W0 hs).α_Qn]

omit h31 in
theorem α_P_lift {k : ℕ} (hk : k < s1) :
    (W2 W0 hs).ins.α (.inl (W0.Pn k)) = .inl (W0.Qn (k + 1)) := by
  rw [(W2 W0 hs).α_inl (nh2_P W0 hs hk), W0.α_Pn]

omit h31 in
theorem α_V_lift {k : ℕ} (hk : k ≤ s1) :
    (W2 W0 hs).ins.α (.inl (W0.Vn k)) = .inl (W0.Sn k) := by
  rw [(W2 W0 hs).α_inl (nh2_V W0 hs hk), W0.α_Vn]

theorem hit3 {x : (D0 ⊕ (Fin K0 × Fin 4)) ⊕ (Fin (K0 + 2) × Fin 4)} (h : (W3 W0 hs h31).Hit x) :
    x = .inl (W0.Pn s3) ∨ x = .inl (W0.Qn (s3 + 1)) ∨ x = (W2 W0 hs).Pn (s3 + 1) ∨
      x = (W2 W0 hs).Qn (s3 + 2) ∨
      (∃ i, s3 + 2 ≤ i ∧ i ≤ K0 + 1 ∧ (x = (W2 W0 hs).Tn i ∨ x = (W2 W0 hs).Un i)) ∨
      x = (W2 W0 hs).Qn 0 ∨ x = (W2 W0 hs).Pn (K0 + 1) ∨
      ∃ k ≤ s3, (x = .inl (W0.Vn k) ∨ x = .inl (W0.Sn k)) := by
  have h3 := W0.three_le
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rw [W3_t] <;> have hi := i.isLt
  · by_cases h0 : i.val = 0
    · rw [h0, t3N_0]; left; rfl
    by_cases h1 : i.val = 1
    · rw [h1, t3N_1]; right; right; left; rfl
    by_cases hD : i.val + s3 ≤ K0 + 1
    · rw [t3N_D W0 hs (by omega) hD]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by omega, hD, Or.inl rfl⟩))))
    by_cases hQ : i.val + s3 = K0 + 2
    · rw [t3N_Q W0 hs h31 hQ]; right; right; right; right; right; left; rfl
    · rw [t3N_C W0 hs h31 (by omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, by omega, Or.inl rfl⟩))))))
  · by_cases h0 : i.val = 0
    · rw [h0, t3N_0, α_P_lift W0 hs h31]; right; left; rfl
    by_cases h1 : i.val = 1
    · rw [h1, t3N_1, (W2 W0 hs).α_Pn]; right; right; right; left; rfl
    by_cases hD : i.val + s3 ≤ K0 + 1
    · rw [t3N_D W0 hs (by omega) hD, (W2 W0 hs).α_Tn]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by omega, hD, Or.inr rfl⟩))))
    by_cases hQ : i.val + s3 = K0 + 2
    · rw [t3N_Q W0 hs h31 hQ, α_W2Qn0 W0 hs h31]
      right; right; right; right; right; right; left; rfl
    · rw [t3N_C W0 hs h31 (by omega), α_V_lift W0 hs (by omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, by omega, Or.inr rfl⟩))))))

/-- The darts `t2N i` for `i ≥ 1` are old darts `Tn`, or new darts of `W0` other than `Pn`. -/
theorem t2N_ne_P {i k : ℕ} (hi : 1 ≤ i) (hi' : i < K0 + 2) : t2N W0 s1 i ≠ W0.Pn k := by
  rcases t2N_cases W0 hs hi hi' with ⟨k', -, h⟩ | h | ⟨k', -, -, h⟩ <;> rw [h] <;>
    simp [Tn, Pn, Qn, Vn]

theorem t2N_ne_V {i k : ℕ} (hi : 1 ≤ i) (hi' : i < K0 + 2) (hk : k ≤ s1) :
    t2N W0 s1 i ≠ W0.Vn k := by
  rcases t2N_cases W0 hs hi hi' with ⟨k', -, h⟩ | h | ⟨k', h1, h2, h⟩ <;> rw [h] <;>
    simp only [Tn, Qn, Vn, ne_eq, reduceCtorEq, not_false_eq_true, Sum.inr.injEq,
      Prod.mk.injEq]
  · simp
  · intro h'; have := W0.fk_eq h'.1 h2 (by omega); omega

theorem t2N_ne_S {i k : ℕ} (hi : 1 ≤ i) (hi' : i < K0 + 2) : t2N W0 s1 i ≠ W0.Sn k := by
  rcases t2N_cases W0 hs hi hi' with ⟨k', -, h⟩ | h | ⟨k', -, -, h⟩ <;> rw [h]
  · exact W0.Tn_ne_Sn _ _
  · simp [Qn, Sn]
  · simp [Vn, Sn]

theorem nh3_P {k : ℕ} (hk : k < s1) (hk3 : k ≠ s3) :
    ¬ (W3 W0 hs h31).Hit (.inl (W0.Pn k)) := by
  intro h
  rcases hit3 W0 hs h31 h with h | h | h | h | ⟨i, hi1, hi2, h | h⟩ | h | h | ⟨k', -, h | h⟩
  · simp only [Sum.inl.injEq, Pn, Sum.inr.injEq, Prod.mk.injEq] at h
    exact hk3 (W0.fk_eq h.1 (by omega) (by omega))
  all_goals first
    | (simp [Pn, Qn, Un, Vn, Sn] at h; done)
    | (rw [W2_Tn W0 hs (by omega), Sum.inl.injEq] at h
       exact t2N_ne_P W0 hs h31 (by omega) (by omega) h.symm)

theorem nh3_V {k : ℕ} (hk : s3 < k) (hk' : k ≤ s1) :
    ¬ (W3 W0 hs h31).Hit (.inl (W0.Vn k)) := by
  intro h
  rcases hit3 W0 hs h31 h with h | h | h | h | ⟨i, hi1, hi2, h | h⟩ | h | h | ⟨k', hk'', h | h⟩
  all_goals first
    | (simp [Pn, Qn, Un, Vn, Sn] at h; done)
    | (rw [W2_Tn W0 hs (by omega), Sum.inl.injEq] at h
       exact t2N_ne_V W0 hs h31 (by omega) (by omega) hk' h.symm)
    | (simp only [Sum.inl.injEq, Vn, Sum.inr.injEq, Prod.mk.injEq] at h
       have := W0.fk_eq h.1 (by omega) (by omega); omega)

theorem nh3_S {k : ℕ} (hk : s3 < k) (hk' : k < K0) :
    ¬ (W3 W0 hs h31).Hit (.inl (W0.Sn k)) := by
  intro h
  rcases hit3 W0 hs h31 h with h | h | h | h | ⟨i, hi1, hi2, h | h⟩ | h | h | ⟨k', hk'', h | h⟩
  all_goals first
    | (simp [Pn, Qn, Un, Vn, Sn] at h; done)
    | (rw [W2_Tn W0 hs (by omega), Sum.inl.injEq] at h
       exact t2N_ne_S W0 hs h31 (by omega) (by omega) h.symm)
    | (rw [Sum.inl.injEq] at h
       have := (W0.Sn_inj (by omega) (by omega)).1 h; omega)

theorem nh3_W2P {i : ℕ} (hi : i < K0 + 2) (h1 : i ≠ s3 + 1) (h2 : i ≠ K0 + 1) :
    ¬ (W3 W0 hs h31).Hit ((W2 W0 hs).Pn i) := by
  have h3 := W0.three_le
  intro h
  rcases hit3 W0 hs h31 h with h | h | h | h | ⟨i', hi1, hi2, h | h⟩ | h | h | ⟨k', hk'', h | h⟩ <;>
    simp only [Pn, Qn, Un, Tn, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    first
    | (simp at h; done)
    | exact absurd ((W2 W0 hs).fk_eq h (by omega) (by omega)) (by omega)
    | exact absurd ((W2 W0 hs).fk_eq h.1 (by omega) (by omega)) (by omega)

theorem nh3_W2V (i : ℕ) : ¬ (W3 W0 hs h31).Hit ((W2 W0 hs).Vn i) := by
  intro h
  rcases hit3 W0 hs h31 h with h | h | h | h | ⟨i', hi1, hi2, h | h⟩ | h | h | ⟨k', hk'', h | h⟩ <;>
    simp [Pn, Qn, Un, Vn, Tn] at h

/-! ## The cells of `A2 = W3.ins` -/

/-- The two indices where a triangle is cut off. -/
noncomputable def J3 : Finset (Fin (K0 + 4)) :=
  {(W3 W0 hs h31).fk 1, (W3 W0 hs h31).fk (K0 + 3)}

theorem mem_J3 (i : Fin (K0 + 4)) : i ∈ J3 W0 hs h31 ↔ i.val = 1 ∨ i.val = K0 + 3 := by
  simp only [J3, mem_insert, mem_singleton, Fin.ext_iff,
    (W3 W0 hs h31).fk_of_lt (show 1 < K0 + 4 by omega),
    (W3 W0 hs h31).fk_of_lt (show K0 + 3 < K0 + 4 by omega)]

theorem thin3 (i : Fin (K0 + 4)) (hi : i ∉ J3 W0 hs h31) :
    (W3 W0 hs h31).gap i = 2 ∨ (W3 W0 hs h31).gapQ ((W3 W0 hs h31).nx i) = 2 := by
  rw [mem_J3] at hi
  have h3 := W0.three_le
  have hv : ((W3 W0 hs h31).nx i).val = if i.val + 1 = K0 + 4 then 0 else i.val + 1 :=
    finRotate_val i
  have hpv : (W3 W0 hs h31).pv ((W3 W0 hs h31).nx i) = i := (W3 W0 hs h31).pv_nx i
  have hlt := i.isLt
  rw [if_neg (by omega)] at hv
  by_cases h0 : i.val = 0
  · left
    apply gap_eq_two <;> rw [W3_t, W3_t, hv, h0, zero_add, t3N_0, t3N_1, α_P_lift W0 hs h31,
      (W2 W0 hs).φ_Pn]
    · simp [Vn]
    · rw [(W2 W0 hs).φ_Vn, W2_t_nat W0 hs _ (by omega), t2N_succ_φ W0 (s1 := s1) (by omega)]
  by_cases hD : i.val + s3 ≤ K0
  · left
    exact gap_two_of_Tn (W2 W0 hs) (W3 W0 hs h31) (k := i.val + s3)
      (by rw [W3_t, t3N_D W0 hs (by omega) (by omega)])
      (by rw [W3_t, hv, t3N_D W0 hs (by omega) (by omega), show i.val + 1 + s3 = i.val + s3 + 1
        by omega])
  right
  by_cases hD' : i.val + s3 = K0 + 1
  · apply gapQ_eq_two <;> rw [hpv, W3_t, W3_t, hv, t3N_D W0 hs (by omega) (by omega),
      t3N_Q W0 hs h31 (by omega), (W2 W0 hs).α_Tn, (W2 W0 hs).φ_Un, W2_t_nat W0 hs _ (by omega),
      hD', t2N_V (by omega), show K0 + 1 - 2 = K0 - 1 by omega, W0.α_Vn, W0.φ_Sn]
    · simp [Pn, Qn]
    · rw [show (Sum.inl (W0.Pn (K0 - 1)) : (D0 ⊕ (Fin K0 × Fin 4)) ⊕ (Fin (K0 + 2) × Fin 4)) =
        (W2 W0 hs).Tn 0 by rw [W2_Tn W0 hs (by omega), t2N_0], (W2 W0 hs).φ_Tn]
  by_cases hQ : i.val + s3 = K0 + 2
  · have hf : (W2 W0 hs).fk (K0 + 1 + 1) = (W2 W0 hs).fk 0 := (W2 W0 hs).fk_K
    apply gapQ_eq_two <;> rw [hpv, W3_t, W3_t, hv, t3N_Q W0 hs h31 hQ, t3N_C W0 hs h31 (by omega),
      α_W2Qn0 W0 hs h31, (W2 W0 hs).φ_Pn]
    · simp [Vn]
    · rw [(W2 W0 hs).φ_Vn, hf, W2_t_nat W0 hs 0 (by omega), φ_t2N_0 W0 (s1 := s1),
        show i.val + 1 + s3 - (K0 + 3) = 0 by omega]
  · apply gapQ_eq_two <;> rw [hpv, W3_t, W3_t, hv, t3N_C W0 hs h31 (by omega),
      t3N_C W0 hs h31 (by omega), α_V_lift W0 hs (by omega),
      (W2 W0 hs).φ_inl (nh2_S W0 hs (by omega)), W0.φ_Sn]
    · simp [Pn, Vn]
    · rw [(W2 W0 hs).φ_inl (nh2_P W0 hs (by omega)), W0.φ_Pn,
        show i.val + 1 + s3 - (K0 + 3) = i.val + s3 - (K0 + 3) + 1 by omega]

theorem tri3 (i : Fin (K0 + 4)) (hi : i ∈ J3 W0 hs h31) :
    (W3 W0 hs h31).gap i = 1 ∨ (W3 W0 hs h31).gapQ ((W3 W0 hs h31).nx i) = 1 := by
  rw [mem_J3] at hi
  have h3 := W0.three_le
  have hv : ((W3 W0 hs h31).nx i).val = if i.val + 1 = K0 + 4 then 0 else i.val + 1 :=
    finRotate_val i
  have hpv : (W3 W0 hs h31).pv ((W3 W0 hs h31).nx i) = i := (W3 W0 hs h31).pv_nx i
  rcases hi with h | h
  · left
    rw [gap_eq_one_iff, W3_t, W3_t, hv, h, if_neg (by omega), t3N_1,
      t3N_D W0 hs (by omega) (by omega), (W2 W0 hs).φ_Tn, (W2 W0 hs).α_Pn,
      show 1 + 1 + s3 = s3 + 1 + 1 by omega]
  · right
    rw [gapQ_eq_one_iff, hpv, W3_t, W3_t, hv, h, if_pos (by omega), t3N_C W0 hs h31 (by omega),
      t3N_0, show K0 + 3 + s3 - (K0 + 3) = s3 by omega, α_V_lift W0 hs (by omega),
      (W2 W0 hs).φ_inl (nh2_S W0 hs (by omega)), W0.φ_Sn]

omit h31 in
theorem size_A1_unvisited {k : ℕ} (hk : k < s1) :
    ((W2 W0 hs).ins.cellOf (.inl (W0.Pn k))).size = W0.psz k :=
  (W2 W0 hs).size_unvisited (unvis2_P W0 hs hk)

omit h31 in
/-- Along the old darts of `W2` (indices `1 ≤ i ≤ s1`) the cells left of the second curve have
the size of the cells left of `c`. -/
theorem qsz_W2 {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ s1) :
    (W2 W0 hs).qsz (i + 1) = W0.qsz i := by
  have h3 := W0.three_le
  have := qsz_of_Tn W0 (W2 W0 hs) (i := (W2 W0 hs).fk i) (k := i - 1)
    (by rw [W2_t, (W2 W0 hs).fk_of_lt (by omega), t2N_T (by omega) (by omega)])
    (by rw [W2_t, (W2 W0 hs).nx_fk, (W2 W0 hs).fk_of_lt (by omega), t2N_T (by omega) (by omega),
      show i + 1 - 1 = i - 1 + 1 by omega])
  rwa [(W2 W0 hs).fk_of_lt (by omega), show i - 1 + 1 = i by omega] at this

/-- **The triangles of `A2`.** -/
theorem p3_A2 (hp2 : W0.ins.p 2 = 0) :
    (W3 W0 hs h31).ins.p 3 = (W2 W0 hs).ins.p 3 + nt (W0.qsz (s3 + 1)) + nt (W0.psz s3) := by
  have h3 := W0.three_le
  have hp2' := (W2 W0 hs).p2_ins hp2
  rw [(W3 W0 hs h31).p3_ins hp2' (J3 W0 hs h31) (thin3 W0 hs h31) (tri3 W0 hs h31), card_filter,
    J3, sum_pair (fun h => by have := (W3 W0 hs h31).fk_eq h (by omega) (by omega); omega)]
  simp only [ite_ne_three]
  have hf : (W3 W0 hs h31).fk (K0 + 3 + 1) = (W3 W0 hs h31).fk 0 := (W3 W0 hs h31).fk_K
  rw [(W3 W0 hs h31).nx_fk, (W3 W0 hs h31).nx_fk, hf, W3_t_nat W0 hs h31 _ (by omega), W3_t_nat W0 hs h31 _ (by omega),
    t3N_0, t3N_D W0 hs (by omega) (by omega), cellOf_Tn, size_A1_unvisited W0 hs h31,
    show 1 + 1 + s3 = (s3 + 1) + 1 by omega]
  have := qsz_W2 W0 hs (i := s3 + 1) (by omega) (by omega)
  unfold qsz at this
  rw [this]
  unfold qsz
  ring

end Pca.TriMin
