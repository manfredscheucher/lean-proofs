/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Pca.TriMin.W2

/-!
# The bundle construction, step 2: the third bundle curve

Felsner, Roch, Scheucher, *Arrangements of Pseudocircles: On Digons and Triangles*,
https://arxiv.org/abs/2208.12110, Theorem 4. In `A1 = W2.ins` the third bundle curve crosses `c`
and the second curve in the segment `s3` (`s3 < s1`), runs along the second curve on the side of
its old darts (`Tn i` of `W2`, `i ≥ s3 + 2`), crosses the second curve once more next to its
crossing with `c` in the segment `K0 - 1`, and runs along `c` on the other side back to `s3`:

`t = inl (Pn s3), Pn (s3 + 1), Tn (s3 + 2), …, Tn (K0 + 1), Qn 0, inl (Vn 0), …, inl (Vn s3)`

(the darts `Pn`, `Tn`, `Qn` of `W2`, the darts `Pn`, `Vn` of `W0`). One cell at the segment `s3`
on each side of the bundle is split into a triangle and a larger cell (`p3_A2`).
-/

open Equiv Finset Pca.Great Pca.Great.InsWalk

namespace Pca.TriMin

variable {D0 : Type*} [Fintype D0] [DecidableEq D0] {m : ℕ} {A0 : Arrangement m D0} {K0 : ℕ}
variable (W0 : InsWalk A0 K0) {s1 : ℕ} (hs : s1 + 2 ≤ K0) (s3 : ℕ)

/-- The darts crossed by the third bundle curve. -/
noncomputable def t3N (j : ℕ) : (D0 ⊕ (Fin K0 × Fin 4)) ⊕ (Fin (K0 + 2) × Fin 4) :=
  if j = 0 then .inl (W0.Pn s3)
  else if j = 1 then (W2 W0 hs).Pn (s3 + 1)
  else if j + s3 ≤ K0 + 1 then (W2 W0 hs).Tn (j + s3)
  else if j + s3 = K0 + 2 then (W2 W0 hs).Qn 0
  else .inl (W0.Vn (j + s3 - (K0 + 3)))

variable {s3}

theorem t3N_0 : t3N W0 hs s3 0 = .inl (W0.Pn s3) := by simp [t3N]
theorem t3N_1 : t3N W0 hs s3 1 = (W2 W0 hs).Pn (s3 + 1) := by simp [t3N]
theorem t3N_D {j : ℕ} (h2 : 2 ≤ j) (h : j + s3 ≤ K0 + 1) :
    t3N W0 hs s3 j = (W2 W0 hs).Tn (j + s3) := by
  simp [t3N, show j ≠ 0 by omega, show j ≠ 1 by omega, h]
variable (h31 : s3 < s1)
include h31

theorem t3N_Q {j : ℕ} (h : j + s3 = K0 + 2) : t3N W0 hs s3 j = (W2 W0 hs).Qn 0 := by
  have := W0.three_le
  simp [t3N, show j ≠ 0 by omega, show j ≠ 1 by omega, show ¬ j + s3 ≤ K0 + 1 by omega, h]
theorem t3N_C {j : ℕ} (h : K0 + 3 ≤ j + s3) :
    t3N W0 hs s3 j = .inl (W0.Vn (j + s3 - (K0 + 3))) := by
  have := W0.three_le
  simp [t3N, show j ≠ 0 by omega, show j ≠ 1 by omega, show ¬ j + s3 ≤ K0 + 1 by omega,
    show j + s3 ≠ K0 + 2 by omega]

omit h31 in
theorem t2N_succ_φ {k : ℕ} (hk : k ≤ s1) :
    W0.ins.φ (t2N W0 s1 (k + 1)) = W0.Qn k := by
  rw [t2N_T (by omega) (by omega), Nat.add_sub_cancel, W0.φ_Tn]

omit h31 in
theorem φ_t2N_0 : W0.ins.φ (t2N W0 s1 0) = W0.Vn 0 := by
  have := W0.three_le
  rw [t2N_0, W0.φ_Pn, show K0 - 1 + 1 = K0 by omega, W0.Vn_K]


theorem cellOf_W2Pn_succ :
    (W2 W0 hs).ins.cellOf ((W2 W0 hs).Pn (s3 + 1)) =
      (W2 W0 hs).ins.cellOf (.inl (W0.Qn (s3 + 1))) := by
  have := W0.three_le
  rw [← (W2 W0 hs).cellOf_inl_φt, W2_t_nat W0 hs _ (by omega), t2N_succ_φ W0 (s1 := s1) (by omega)]

theorem adj3 (i : Fin (K0 + 4)) :
    (W2 W0 hs).ins.cellOf ((W2 W0 hs).ins.α (t3N W0 hs s3 i.val)) =
      (W2 W0 hs).ins.cellOf (t3N W0 hs s3 (finRotate (K0 + 4) i).val) := by
  have h3 := W0.three_le
  refine adj_of_nat _ (by omega) (t3N W0 hs s3) (fun j hj => ?_) ?_ i
  · rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · interval_cases j
      · rw [t3N_0, t3N_1, (W2 W0 hs).α_inl (nh2_P W0 hs h31), W0.α_Pn,
          cellOf_W2Pn_succ W0 hs h31]
      · rw [t3N_1, t3N_D W0 hs (by omega) (by omega), (W2 W0 hs).α_Pn,
          show 1 + 1 + s3 = s3 + 1 + 1 by omega, cellOf_Tn]
    by_cases hD : j + s3 ≤ K0
    · rw [t3N_D W0 hs hj2 (by omega), t3N_D W0 hs (by omega) (by omega), (W2 W0 hs).α_Tn,
        (W2 W0 hs).cellOf_Un, cellOf_Tn, show j + 1 + s3 = j + s3 + 1 by omega]
    by_cases hD' : j + s3 = K0 + 1
    · have hq : (W2 W0 hs).Qn (K0 + 1 + 1) = (W2 W0 hs).Qn 0 := (W2 W0 hs).Qn_K
      rw [t3N_D W0 hs hj2 (by omega), t3N_Q W0 hs h31 (by omega), (W2 W0 hs).α_Tn,
        (W2 W0 hs).cellOf_Un, hD', hq]
    by_cases hQ : j + s3 = K0 + 2
    · have hq : (W2 W0 hs).Qn 0 = (W2 W0 hs).Qn (K0 + 1 + 1) := (W2 W0 hs).Qn_K.symm
      have hf : (W2 W0 hs).fk (K0 + 1 + 1) = (W2 W0 hs).fk 0 := (W2 W0 hs).fk_K
      rw [t3N_Q W0 hs h31 hQ, t3N_C W0 hs h31 (by omega), show j + 1 + s3 - (K0 + 3) = 0 by omega,
        hq, (W2 W0 hs).α_Qn, ← (W2 W0 hs).cellOf_inl_φt, hf, W2_t_nat W0 hs 0 (by omega),
        φ_t2N_0 W0 (s1 := s1)]
    · rw [t3N_C W0 hs h31 (by omega), t3N_C W0 hs h31 (by omega),
        (W2 W0 hs).α_inl (nh2_V W0 hs (by omega)), W0.α_Vn,
        ← (W2 W0 hs).ins.cellOf_φ, (W2 W0 hs).φ_inl (nh2_S W0 hs (by omega)), W0.φ_Sn,
        ← (W2 W0 hs).ins.cellOf_φ, (W2 W0 hs).φ_inl (nh2_P W0 hs (by omega)), W0.φ_Pn,
        show j + 1 + s3 - (K0 + 3) = j + s3 - (K0 + 3) + 1 by omega]
  · rw [show K0 + 4 - 1 = K0 + 3 by omega, t3N_C W0 hs h31 (by omega), t3N_0,
      show K0 + 3 + s3 - (K0 + 3) = s3 by omega, (W2 W0 hs).α_inl (nh2_V W0 hs (by omega)),
      W0.α_Vn, ← (W2 W0 hs).ins.cellOf_φ, (W2 W0 hs).φ_inl (nh2_S W0 hs (by omega)), W0.φ_Sn]

/-! ## The cells visited by `W3` -/

/-- The labels of the cells visited by `W3`, through the labels of `W2` and `W0`. -/
noncomputable def lab3 (j : ℕ) : (A0.Cell ⊕ Fin K0) ⊕ Fin (K0 + 2) :=
  if j = 0 then .inl (.inr (W0.fk s3))
  else if j = 1 then .inr ((W2 W0 hs).fk (s3 + 1))
  else if j + s3 ≤ K0 + 1 then .inl (lab2 W0 (s1 := s1) (j + s3))
  else if j + s3 = K0 + 2 then .inl (lab2 W0 (s1 := s1) 0)
  else if j + s3 = K0 + 3 then .inr ((W2 W0 hs).fk (K0 + 1))
  else .inl (.inr (W0.fk (j + s3 - (K0 + 4))))

/-- The label of a cell of `A1` through two insertions. -/
noncomputable def L2 (x : (D0 ⊕ (Fin K0 × Fin 4)) ⊕ (Fin (K0 + 2) × Fin 4)) :
    (A0.Cell ⊕ Fin K0) ⊕ Fin (K0 + 2) :=
  Sum.map W0.cellLabel id ((W2 W0 hs).Λ x)

omit h31 in
theorem L2_eq {x y : (D0 ⊕ (Fin K0 × Fin 4)) ⊕ (Fin (K0 + 2) × Fin 4)}
    (h : (W2 W0 hs).ins.cellOf x = (W2 W0 hs).ins.cellOf y) : L2 W0 hs x = L2 W0 hs y := by
  unfold L2; rw [(W2 W0 hs).cellOf_eq_iff_Λ.1 h]

omit h31 in
theorem L2_unvisited {x : D0 ⊕ (Fin K0 × Fin 4)} (h : (W2 W0 hs).Unvisited x) :
    L2 W0 hs (.inl x) = .inl (W0.Λ x) := by
  unfold L2; rw [(W2 W0 hs).Λ_unvisited h]; rfl

omit h31 in
theorem L2_Tn {i : ℕ} (hi : i < K0 + 2) :
    L2 W0 hs ((W2 W0 hs).Tn i) = .inl (lab2 W0 (s1 := s1) i) := by
  unfold L2; rw [(W2 W0 hs).Λ_Tn, W2_t_nat W0 hs i hi]; simp only [Sum.map_inl]
  rw [← Λ_t2N]; rfl

theorem L2_t3N (j : ℕ) (hj : j < K0 + 4) : L2 W0 hs (t3N W0 hs s3 j) = lab3 W0 hs (s3 := s3) j := by
  have h3 := W0.three_le
  unfold lab3
  split_ifs with h0 h1 h2 h4 h5
  · subst h0; rw [t3N_0, L2_unvisited W0 hs (unvis2_P W0 hs h31), W0.Λ_Pn]
  · subst h1; rw [t3N_1]; rfl
  · rw [t3N_D W0 hs (by omega) h2, L2_Tn W0 hs (by omega)]
  · rw [t3N_Q W0 hs h31 h4, ← L2_Tn W0 hs (i := 0) (by omega)]
    apply L2_eq; rw [cellOf_Tn]
  · rw [t3N_C W0 hs h31 (by omega), show j + s3 - (K0 + 3) = 0 by omega]
    unfold L2
    have hf : (W2 W0 hs).fk (K0 + 1 + 1) = (W2 W0 hs).fk 0 := (W2 W0 hs).fk_K
    rw [show (Sum.inl (W0.Vn 0) : (D0 ⊕ (Fin K0 × Fin 4)) ⊕ (Fin (K0 + 2) × Fin 4)) =
      .inl (W0.ins.φ ((W2 W0 hs).t ((W2 W0 hs).fk (K0 + 1 + 1)))) by
      rw [hf, W2_t_nat W0 hs 0 (by omega), φ_t2N_0 W0 (s1 := s1)], (W2 W0 hs).Λ_inl_φt]
    rfl
  · rw [t3N_C W0 hs h31 (by omega), show j + s3 - (K0 + 3) = (j + s3 - (K0 + 4)) + 1 by omega,
      L2_unvisited W0 hs (unvis2_V W0 hs (by omega)), W0.Λ_Vn]

theorem lab3_inj {a b : ℕ} (ha : a < K0 + 4) (hb : b < K0 + 4)
    (h : lab3 W0 hs (s3 := s3) a = lab3 W0 hs (s3 := s3) b) : a = b := by
  have h3 := W0.three_le
  have e2 : ∀ x y : ℕ, x < K0 + 2 → y < K0 + 2 → (W2 W0 hs).fk x = (W2 W0 hs).fk y → x = y :=
    fun x y hx hy h => (W2 W0 hs).fk_eq h hx hy
  have e0 : ∀ x y : ℕ, x < K0 → y < K0 → W0.fk x = W0.fk y → x = y :=
    fun x y hx hy h => W0.fk_eq h hx hy
  have l2 : ∀ x y : ℕ, x < K0 + 2 → y < K0 + 2 → lab2 W0 (s1 := s1) x = lab2 W0 (s1 := s1) y →
      x = y := fun x y hx hy h => lab2_inj W0 hs hx hy h
  have l2' : ∀ κ x : ℕ, κ < s1 → x < K0 + 2 → lab2 W0 (s1 := s1) x = .inr (W0.fk κ) → False :=
    fun κ x hκ hx h => lab2_ne_inr W0 hs hκ hx h
  unfold lab3 at h
  split_ifs at h <;>
    simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at h <;>
    first
    | omega
    | (have := e2 _ _ (by omega) (by omega) h; omega)
    | (have := e0 _ _ (by omega) (by omega) h; omega)
    | (have := l2 _ _ (by omega) (by omega) h; omega)
    | exact (l2' _ _ (by omega) (by omega) h).elim
    | exact (l2' _ _ (by omega) (by omega) h.symm).elim

/-- **The third bundle curve.** -/
noncomputable def W3 : InsWalk (W2 W0 hs).ins (K0 + 4) where
  t i := t3N W0 hs s3 i.val
  three_le := by omega
  adj := adj3 W0 hs h31
  cell_inj := by
    intro a b h
    have h' := L2_eq W0 hs h
    simp only [L2_t3N W0 hs h31 _ a.isLt, L2_t3N W0 hs h31 _ b.isLt] at h'
    exact Fin.ext (lab3_inj W0 hs h31 a.isLt b.isLt h')
  twice := by
    intro e
    have h3 := W0.three_le
    refine twice_of_lift (W2 W0 hs) (fun i => t3N W0 hs s3 i.val)
      (fun i => ⟨if i.val = 0 then 0 else if i.val ≤ s3 + 1 then K0 + 2 - s3 + i.val
        else i.val - s3, by split_ifs <;> omega⟩)
      ?_ ?_ ⟨1, by omega⟩ ⟨K0 + 2 - s3, by omega⟩ (by simp; omega) ?_ ?_ ?_ e
    · intro a b h
      simp only [Fin.mk.injEq] at h
      exact Fin.ext (by split_ifs at h <;> omega)
    · intro i
      have hi := i.isLt
      simp only [W2_t, Fin.val_mk]
      split_ifs with h0 h1
      · rw [t3N_0, h0, t2N_0, curve_inl, W0.curve_Pn, W0.curve_Pn]
      · rw [t3N_C W0 hs h31 (by omega), t2N_T (s1 := s1) (by omega) (by omega), curve_inl,
          W0.curve_Vn,
          W0.curve_Tn, show K0 + 2 - s3 + i.val + s3 - (K0 + 3) = i.val - 1 by omega]
      · rw [t3N_D W0 hs (by omega) (by omega), show i.val - s3 + s3 = i.val by omega,
          W2_Tn W0 hs hi, curve_inl]
    · simp only; rw [t3N_1]; exact (W2 W0 hs).curve_Pn _
    · simp only; rw [t3N_Q W0 hs h31 (by omega)]; exact (W2 W0 hs).curve_Qn _
    · intro j hja hjb
      have hja' : j.val ≠ 1 := fun h => hja (Fin.ext h)
      have hjb' : j.val ≠ K0 + 2 - s3 := fun h => hjb (Fin.ext h)
      have hj := j.isLt
      by_cases h0 : j.val = 0
      · exact ⟨⟨0, by omega⟩, Fin.ext (by simp; omega)⟩
      by_cases hD : j.val + s3 ≤ K0 + 1
      · exact ⟨⟨j.val + s3, by omega⟩, Fin.ext (by
          simp only; rw [if_neg (by omega), if_neg (by omega)]; omega)⟩
      · exact ⟨⟨j.val + s3 - (K0 + 2), by omega⟩, Fin.ext (by
          simp only; rw [if_neg (by omega), if_pos (by omega)]; omega)⟩

theorem W3_t (i : Fin (K0 + 4)) : (W3 W0 hs h31).t i = t3N W0 hs s3 i.val := rfl

theorem W3_t_nat (j : ℕ) (hj : j < K0 + 4) :
    (W3 W0 hs h31).t ((W3 W0 hs h31).fk j) = t3N W0 hs s3 j := by
  rw [W3_t, (W3 W0 hs h31).fk_of_lt hj]

end Pca.TriMin
