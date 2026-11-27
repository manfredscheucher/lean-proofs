/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Pca.TriMin.W4

/-!
# The bundle construction, step 3: the cells of `A3`

The thin quadrilaterals and the two triangles cut off by the fourth bundle curve, the number of
triangles of `A3 = W4.ins` (`p3_A3`), and the cells along the fourth curve at the positions of the
next round (`W4_psz_s1` …). Construction of Felsner, Roch, Scheucher,
https://arxiv.org/abs/2208.12110, Theorem 4.
-/

open Equiv Finset Pca.Great Pca.Great.InsWalk

namespace Pca.TriMin

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

variable {D0 : Type*} [Fintype D0] [DecidableEq D0] {m : ℕ} {A0 : Arrangement m D0} {K0 : ℕ}
variable (W0 : InsWalk A0 K0) {s1 : ℕ} (hs : s1 + 2 ≤ K0) {s3 : ℕ} (h31 : s3 < s1) {s4 : ℕ}
  (h34 : s3 < s4) (h41 : s4 < s1)
include hs h31 h34 h41

/-- The fourth curve, for short. -/
local notation "𝒲" => W4 W0 hs h31 h34 h41

theorem nx4_val (i : Fin (K0 + 6)) :
    ((𝒲).nx i).val = if i.val + 1 = K0 + 6 then 0 else i.val + 1 := finRotate_val i

theorem φ_A2_W2P :
    (W3 W0 hs h31).ins.φ (.inl ((W2 W0 hs).Pn (s4 + 1))) = .inl ((W2 W0 hs).Vn (s4 + 1 + 1)) := by
  rw [(W3 W0 hs h31).φ_inl (nh3_W2P W0 hs h31 (by omega) (by omega) (by omega)), (W2 W0 hs).φ_Pn]

theorem φ_A2_W2V :
    (W3 W0 hs h31).ins.φ (.inl ((W2 W0 hs).Vn (s4 + 1 + 1))) = .inl (.inl (W0.Qn (s4 + 1))) := by
  have h3 := W0.three_le
  rw [(W3 W0 hs h31).φ_inl (nh3_W2V W0 hs h31 _), (W2 W0 hs).φ_Vn, W2_t_nat W0 hs _ (by omega),
    t2N_succ_φ W0 (s1 := s1) (k := s4 + 1) (by omega)]

theorem φ_A1_t3N_j4 :
    (W2 W0 hs).ins.φ ((W3 W0 hs h31).t ((W3 W0 hs h31).fk (s4 + 1 - s3 + 1))) =
      (W2 W0 hs).Qn (s4 + 1 + 1) := by
  have h3 := W0.three_le
  rw [W3_t_nat W0 hs h31 _ (by omega), t3N_D W0 hs (by omega) (by omega),
    show s4 + 1 - s3 + 1 + s3 = s4 + 1 + 1 by omega, (W2 W0 hs).φ_Tn]

theorem W3Tn0 : (W3 W0 hs h31).Tn 0 = .inl (.inl (W0.Pn s3)) := by
  rw [Tn, W3_t_nat W0 hs h31 0 (by omega), t3N_0]

theorem φ_A2_W3U :
    (W3 W0 hs h31).ins.φ ((W3 W0 hs h31).Un (K0 + 3)) = .inl (.inl (W0.Pn s3)) := by
  have h3 := W0.three_le
  rw [(W3 W0 hs h31).φ_Un, W3_t_nat W0 hs h31 _ (by omega), t3N_C W0 hs h31 (by omega),
    show K0 + 3 + s3 - (K0 + 3) = s3 by omega, α_V_lift W0 hs (by omega),
    (W2 W0 hs).φ_inl (nh2_S W0 hs (by omega)), W0.φ_Sn]

theorem α_W3Qn0 : (W3 W0 hs h31).ins.α ((W3 W0 hs h31).Qn 0) = (W3 W0 hs h31).Pn (K0 + 3) := by
  have hq : (W3 W0 hs h31).Qn 0 = (W3 W0 hs h31).Qn (K0 + 3 + 1) := (W3 W0 hs h31).Qn_K.symm
  rw [hq, (W3 W0 hs h31).α_Qn]

theorem φ_W3Qn0 : (W3 W0 hs h31).ins.φ ((W3 W0 hs h31).Qn 0) = (W3 W0 hs h31).Un (K0 + 3) := by
  have hq : (W3 W0 hs h31).Qn 0 = (W3 W0 hs h31).Qn (K0 + 3 + 1) := (W3 W0 hs h31).Qn_K.symm
  rw [hq, (W3 W0 hs h31).φ_Qn]

/-- The index of the last old dart of the third curve crossed by the fourth curve. -/
theorem gap4_last : (𝒲).gap ((𝒲).fk (K0 + 4 + s3 - s4)) = 1 := by
  have h3 := W0.three_le
  rw [gap_eq_one_iff, (𝒲).nx_fk, W4_t_nat W0 hs h31 h34 h41 _ (by omega),
    W4_t_nat W0 hs h31 h34 h41 _ (by omega), t4N_Q W0 hs h31 h34 h41 (by omega),
    t4N_D W0 hs h31 h34 h41 (by omega) (by omega), φ_W3Qn0 W0 hs h31 h34 h41, (W3 W0 hs h31).α_Tn,
    show K0 + 4 + s3 - s4 + s4 - s3 - 1 = K0 + 3 by omega]

theorem gapQ4_last : (𝒲).gapQ ((𝒲).fk (K0 + 4 + s3 - s4 + 1)) = 2 := by
  have h3 := W0.three_le
  apply gapQ_eq_two <;> rw [← (𝒲).nx_fk, (𝒲).pv_nx, (𝒲).nx_fk,
      W4_t_nat W0 hs h31 h34 h41 _ (by omega), W4_t_nat W0 hs h31 h34 h41 _ (by omega),
      t4N_Q W0 hs h31 h34 h41 (j := K0 + 4 + s3 - s4 + 1) (by omega),
      t4N_D W0 hs h31 h34 h41 (j := K0 + 4 + s3 - s4) (by omega) (by omega),
      show K0 + 4 + s3 - s4 + s4 - s3 - 1 = K0 + 3 by omega, (W3 W0 hs h31).α_Tn,
      φ_A2_W3U W0 hs h31 h34 h41]
  · simp [Qn]
  · rw [← W3Tn0 W0 hs h31 h34 h41, (W3 W0 hs h31).φ_Tn]

/-! ## Thin quadrilaterals and triangles -/

/-- The two indices where a triangle is cut off. -/
noncomputable def J4 : Finset (Fin (K0 + 6)) := {(𝒲).fk 2, (𝒲).fk (K0 + 5)}

theorem mem_J4 (i : Fin (K0 + 6)) : i ∈ J4 W0 hs h31 h34 h41 ↔ i.val = 2 ∨ i.val = K0 + 5 := by
  simp only [J4, mem_insert, mem_singleton, Fin.ext_iff,
    (𝒲).fk_of_lt (show 2 < K0 + 6 by omega), (𝒲).fk_of_lt (show K0 + 5 < K0 + 6 by omega)]

theorem thin4 (i : Fin (K0 + 6)) (hi : i ∉ J4 W0 hs h31 h34 h41) :
    (𝒲).gap i = 2 ∨ (𝒲).gapQ ((𝒲).nx i) = 2 := by
  rw [mem_J4] at hi
  have h3 := W0.three_le
  have hv := nx4_val W0 hs h31 h34 h41 i
  have hpv : (𝒲).pv ((𝒲).nx i) = i := (𝒲).pv_nx i
  have hlt := i.isLt
  rw [if_neg (by omega)] at hv
  by_cases h0 : i.val = 0
  · left
    apply gap_eq_two <;> rw [W4_t, W4_t, hv, h0, zero_add, t4N_0 W0 hs h31 h34 h41,
      t4N_1 W0 hs h31 h34 h41, α_A2_P W0 hs h31 h34 h41, φ_A2_W2P W0 hs h31 h34 h41]
    · simp [Vn]
    · rw [φ_A2_W2V W0 hs h31 h34 h41]
  by_cases h1 : i.val = 1
  · left
    apply gap_eq_two <;> rw [W4_t, W4_t, hv, h1, t4N_1 W0 hs h31 h34 h41,
      t4N_2 W0 hs h31 h34 h41,
      (W3 W0 hs h31).α_inl (nh3_W2P W0 hs h31 (by omega) (by omega) (by omega)),
      (W2 W0 hs).α_Pn, (W3 W0 hs h31).φ_Pn]
    · simp [Vn]
    · rw [(W3 W0 hs h31).φ_Vn, φ_A1_t3N_j4 W0 hs h31 h34 h41]
  by_cases hD : i.val + 1 + s4 ≤ K0 + 4 + s3
  · left
    exact gap_two_of_Tn (W3 W0 hs h31) (𝒲) (k := i.val + s4 - s3 - 1)
      (by rw [W4_t, t4N_D W0 hs h31 h34 h41 (by omega) (by omega)])
      (by rw [W4_t, hv, t4N_D W0 hs h31 h34 h41 (by omega) (by omega),
        show i.val + 1 + s4 - s3 - 1 = i.val + s4 - s3 - 1 + 1 by omega])
  right
  by_cases hD' : i.val + s4 = K0 + 4 + s3
  · have := gapQ4_last W0 hs h31 h34 h41
    rwa [← (𝒲).nx_fk, show K0 + 4 + s3 - s4 = i.val by omega, (𝒲).fk_fin] at this
  by_cases hQ : i.val + s4 = K0 + 5 + s3
  · apply gapQ_eq_two <;> rw [hpv, W4_t, W4_t, hv, t4N_Q W0 hs h31 h34 h41 hQ,
      t4N_C W0 hs h31 h34 h41 (by omega), α_W3Qn0 W0 hs h31 h34 h41, (W3 W0 hs h31).φ_Pn]
    · simp [Vn]
    · rw [(W3 W0 hs h31).φ_Vn, φ_A1_t3N0 W0 hs h31 h34 h41,
        show i.val + 1 + s4 - (K0 + 5) = s3 + 1 by omega]
  · apply gapQ_eq_two <;> rw [hpv, W4_t, W4_t, hv, t4N_C W0 hs h31 h34 h41 (by omega),
      t4N_C W0 hs h31 h34 h41 (by omega), α_A2_V W0 hs h31 h34 h41 (by omega) (by omega),
      φ_A2_S W0 hs h31 h34 h41 (by omega) (by omega)]
    · simp [Pn, Vn]
    · rw [φ_A2_P W0 hs h31 h34 h41 (by omega) (by omega),
        show i.val + 1 + s4 - (K0 + 5) = i.val + s4 - (K0 + 5) + 1 by omega]

theorem gap4_two : (𝒲).gap ((𝒲).fk 2) = 1 := by
  have h3 := W0.three_le
  rw [gap_eq_one_iff, (𝒲).nx_fk, W4_t_nat W0 hs h31 h34 h41 _ (by omega),
    W4_t_nat W0 hs h31 h34 h41 _ (by omega), t4N_2 W0 hs h31 h34 h41,
    t4N_D W0 hs h31 h34 h41 (by omega) (by omega), (W3 W0 hs h31).φ_Tn, (W3 W0 hs h31).α_Pn,
    show 2 + 1 + s4 - s3 - 1 = s4 + 1 - s3 + 1 by omega]

theorem gapQ4_zero : (𝒲).gapQ ((𝒲).fk 0) = 1 := by
  have h3 := W0.three_le
  have hp : (𝒲).pv ((𝒲).fk 0) = (𝒲).fk (K0 + 5) := by
    rw [show (𝒲).fk 0 = (𝒲).fk (K0 + 5 + 1) from (𝒲).fk_K.symm, (𝒲).pv_fk]
  rw [gapQ_eq_one_iff, hp, W4_t_nat W0 hs h31 h34 h41 (K0 + 5) (by omega),
    W4_t_nat W0 hs h31 h34 h41 0 (by omega), t4N_0 W0 hs h31 h34 h41,
    t4N_C W0 hs h31 h34 h41 (by omega), show K0 + 5 + s4 - (K0 + 5) = s4 by omega,
    α_A2_V W0 hs h31 h34 h41 h34 (by omega), φ_A2_S W0 hs h31 h34 h41 h34 (by omega)]

theorem tri4 (i : Fin (K0 + 6)) (hi : i ∈ J4 W0 hs h31 h34 h41) :
    (𝒲).gap i = 1 ∨ (𝒲).gapQ ((𝒲).nx i) = 1 := by
  rw [mem_J4] at hi
  have h3 := W0.three_le
  rcases hi with h | h
  · left
    have hi : i = (𝒲).fk 2 := by rw [← (𝒲).fk_fin i, h]
    rw [hi]; exact gap4_two W0 hs h31 h34 h41
  · right
    have hi : i = (𝒲).fk (K0 + 5) := by rw [← (𝒲).fk_fin i, h]
    have hf : (𝒲).fk (K0 + 5 + 1) = (𝒲).fk 0 := (𝒲).fk_K
    rw [hi, (𝒲).nx_fk, hf]; exact gapQ4_zero W0 hs h31 h34 h41

/-! ## The triangles of `A3` -/

theorem size_A2_unvisited :
    ((W3 W0 hs h31).ins.cellOf (.inl (.inl (W0.Pn s4)))).size = W0.psz s4 := by
  rw [(W3 W0 hs h31).size_unvisited (unvis3_P W0 hs h31 h34 h41)]
  exact size_A1_unvisited W0 hs h41

omit h34 h41 in
/-- Along the old darts of `W3` the cells left of the third curve have the size of the cells
left of the second curve. -/
theorem qsz_W3 {j : ℕ} (h2 : 2 ≤ j) (hD : j + 1 + s3 ≤ K0 + 1) :
    (W3 W0 hs h31).qsz (j + 1) = (W2 W0 hs).qsz (j + s3 + 1) := by
  have h3 := W0.three_le
  have := qsz_of_Tn (W2 W0 hs) (W3 W0 hs h31) (i := (W3 W0 hs h31).fk j) (k := j + s3)
    (by rw [W3_t_nat W0 hs h31 _ (by omega), t3N_D W0 hs h2 (by omega)])
    (by rw [(W3 W0 hs h31).nx_fk, W3_t_nat W0 hs h31 _ (by omega),
      t3N_D W0 hs (by omega) (by omega), show j + 1 + s3 = j + s3 + 1 by omega])
  rwa [(W3 W0 hs h31).fk_of_lt (by omega)] at this

/-- **The triangles of `A3`.** -/
theorem p3_A3 (hp2 : W0.ins.p 2 = 0) :
    (𝒲).ins.p 3 = (W3 W0 hs h31).ins.p 3 + nt (W0.qsz (s4 + 1)) + nt (W0.psz s4) := by
  have h3 := W0.three_le
  have hp2' := (W3 W0 hs h31).p2_ins ((W2 W0 hs).p2_ins hp2)
  rw [(𝒲).p3_ins hp2' (J4 W0 hs h31 h34 h41) (thin4 W0 hs h31 h34 h41) (tri4 W0 hs h31 h34 h41),
    card_filter, J4, sum_pair (fun h => by have := (𝒲).fk_eq h (by omega) (by omega); omega)]
  simp only [ite_ne_three]
  have hf : (𝒲).fk (K0 + 5 + 1) = (𝒲).fk 0 := (𝒲).fk_K
  rw [(𝒲).nx_fk, (𝒲).nx_fk, hf, W4_t_nat W0 hs h31 h34 h41 _ (by omega),
    W4_t_nat W0 hs h31 h34 h41 _ (by omega), t4N_0 W0 hs h31 h34 h41,
    t4N_D W0 hs h31 h34 h41 (by omega) (by omega), cellOf_Tn, size_A2_unvisited W0 hs h31 h34 h41,
    show 2 + 1 + s4 - s3 - 1 = (s4 + 1 - s3) + 1 by omega]
  have e1 := qsz_W3 W0 hs h31 (j := s4 + 1 - s3) (by omega) (by omega)
  have e2 := qsz_W2 W0 hs (i := s4 + 1) (by omega) (by omega)
  rw [show s4 + 1 - s3 + s3 + 1 = s4 + 1 + 1 by omega, e2] at e1
  unfold qsz at e1
  rw [e1]
  unfold qsz
  ring

/-! ## The cells along the fourth curve at the positions of the next round -/

theorem W4_psz_s1 : (𝒲).psz (K0 + 4 + s3 - s4) = 3 := by
  rw [psz_eq, gap4_last]

theorem W4_qsz_s1 : (𝒲).qsz (K0 + 4 + s3 - s4 + 1) ≠ 3 := by
  rw [qsz_eq, gapQ4_last]; omega

omit hs h31 h34 h41 in
theorem size_ge_three {B : Type*} [Fintype B] [DecidableEq B] {n' K' : ℕ}
    {A' : Arrangement n' B} (W' : InsWalk A' K') (hp2 : A'.p 2 = 0) (i : Fin K') :
    3 ≤ (A'.cellOf (W'.t (W'.nx i))).size := by
  have h1 := W'.gap_add_gapQ i
  have h2 := size_ne_two_of (c := A'.cellOf (W'.t (W'.nx i))) hp2
  have := W'.gap_pos i
  have := W'.gapQ_pos (W'.nx i)
  omega

theorem W4_psz_s2 (hp2 : W0.ins.p 2 = 0) : (𝒲).psz (K0 + 6 - 1) ≠ 3 := by
  have hp2' := (W3 W0 hs h31).p2_ins ((W2 W0 hs).p2_ins hp2)
  have h1 := (𝒲).gap_add_gapQ ((𝒲).fk (K0 + 5))
  have h2 := size_ge_three (𝒲) hp2' ((𝒲).fk (K0 + 5))
  have hf : (𝒲).nx ((𝒲).fk (K0 + 5)) = (𝒲).fk 0 := by rw [(𝒲).nx_fk]; exact (𝒲).fk_K
  rw [hf, gapQ4_zero] at h1
  rw [hf] at h2
  rw [psz_eq, show K0 + 6 - 1 = K0 + 5 by omega]
  omega

theorem W4_qsz_s2 : (𝒲).qsz 0 = 3 := by
  rw [qsz_eq, gapQ4_zero]

theorem W4_psz_s3 : (𝒲).psz 2 = 3 := by
  rw [psz_eq, gap4_two]

theorem W4_qsz_s3 (hp2 : W0.ins.p 2 = 0) : (𝒲).qsz (2 + 1) ≠ 3 := by
  have hp2' := (W3 W0 hs h31).p2_ins ((W2 W0 hs).p2_ins hp2)
  have h1 := (𝒲).gap_add_gapQ ((𝒲).fk 2)
  have h2 := size_ge_three (𝒲) hp2' ((𝒲).fk 2)
  rw [gap4_two, (𝒲).nx_fk] at h1
  rw [(𝒲).nx_fk] at h2
  rw [qsz_eq]
  omega

omit h31 h34 h41 in
theorem gapQ2_s1 : (W2 W0 hs).gapQ ((W2 W0 hs).fk (s1 + 3)) = 1 := by
  have h3 := W0.three_le
  rw [gapQ_eq_one_iff, (W2 W0 hs).pv_fk, W2_t_nat W0 hs _ (by omega),
    W2_t_nat W0 hs _ (by omega), t2N_Q, t2N_V (by omega), W0.α_Qn, W0.φ_Pn,
    show s1 + 3 - 2 = s1 + 1 by omega]

theorem W4_qsz_s4 : (𝒲).qsz (s1 + 3 - s4 + 1) = 3 := by
  have h3 := W0.three_le
  have e4 := qsz_of_Tn (W3 W0 hs h31) (𝒲) (i := (𝒲).fk (s1 + 3 - s4)) (k := s1 + 2 - s3)
    (by rw [W4_t_nat W0 hs h31 h34 h41 _ (by omega), t4N_D W0 hs h31 h34 h41 (by omega) (by omega),
      show s1 + 3 - s4 + s4 - s3 - 1 = s1 + 2 - s3 by omega])
    (by rw [(𝒲).nx_fk, W4_t_nat W0 hs h31 h34 h41 _ (by omega),
      t4N_D W0 hs h31 h34 h41 (by omega) (by omega),
      show s1 + 3 - s4 + 1 + s4 - s3 - 1 = s1 + 2 - s3 + 1 by omega])
  rw [(𝒲).fk_of_lt (by omega)] at e4
  have e3 := qsz_W3 W0 hs h31 (j := s1 + 2 - s3) (by omega) (by omega)
  rw [show s1 + 2 - s3 + s3 + 1 = s1 + 3 by omega] at e3
  rw [e4, e3, qsz_eq, gapQ2_s1 W0 hs]

theorem W4_psz_s4 : (𝒲).psz (s1 + 3 - s4) ≠ 3 := by
  have h3 := W0.three_le
  have := gap_two_of_Tn (W3 W0 hs h31) (𝒲) (i := (𝒲).fk (s1 + 3 - s4)) (k := s1 + 2 - s3)
    (by rw [W4_t_nat W0 hs h31 h34 h41 _ (by omega), t4N_D W0 hs h31 h34 h41 (by omega) (by omega),
      show s1 + 3 - s4 + s4 - s3 - 1 = s1 + 2 - s3 by omega])
    (by rw [(𝒲).nx_fk, W4_t_nat W0 hs h31 h34 h41 _ (by omega),
      t4N_D W0 hs h31 h34 h41 (by omega) (by omega),
      show s1 + 3 - s4 + 1 + s4 - s3 - 1 = s1 + 2 - s3 + 1 by omega])
  rw [psz_eq, this]; omega

end Pca.TriMin
