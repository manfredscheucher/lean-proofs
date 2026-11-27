/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Pca.TriMin.W3b

/-!
# The bundle construction, step 3: the fourth bundle curve

Felsner, Roch, Scheucher, *Arrangements of Pseudocircles: On Digons and Triangles*,
https://arxiv.org/abs/2208.12110, Theorem 4. In `A2 = W3.ins` the fourth bundle curve crosses `c`,
the second and the third curve in the segment `s4` (`s3 < s4 < s1`), runs along the third curve
on the side of its old darts, crosses the third curve next to its crossing with `c` in the segment
`s3`, and runs along `c` on the other side back to `s4`:

`t = inl (inl (Pn s4)), inl (Pn (s4 + 1)), Pn (s4 + 1 - s3), Tn (s4 + 2 - s3), …, Tn (K0 + 3),`
`Qn 0, inl (inl (Vn (s3 + 1))), …, inl (inl (Vn s4))`.

After this step `c` is replaced by a bundle of four curves, the newest of which is the fourth.
-/

open Equiv Finset Pca.Great Pca.Great.InsWalk

namespace Pca.TriMin

variable {D0 : Type*} [Fintype D0] [DecidableEq D0] {m : ℕ} {A0 : Arrangement m D0} {K0 : ℕ}
variable (W0 : InsWalk A0 K0) {s1 : ℕ} (hs : s1 + 2 ≤ K0) {s3 : ℕ} (h31 : s3 < s1)

/-! ## Labels through two and three insertions -/

theorem lab3_ne {κ j : ℕ} (hκ : s3 < κ) (hκ' : κ < s1) (hj : j < K0 + 4) :
    lab3 W0 hs (s3 := s3) j ≠ .inl (.inr (W0.fk κ)) := by
  have h3 := W0.three_le
  unfold lab3
  split_ifs <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ne_eq,
    not_false_eq_true]
  · intro h; have := W0.fk_eq h (by omega) (by omega); omega
  · exact lab2_ne_inr W0 hs hκ' (by omega)
  · exact lab2_ne_inr W0 hs hκ' (by omega)
  · intro h; have := W0.fk_eq h (by omega) (by omega); omega

include h31 in
theorem lab3_ne_inr {y j : ℕ} (h1 : y ≠ s3 + 1) (h2 : y ≠ K0 + 1) (hy : y < K0 + 2) :
    lab3 W0 hs (s3 := s3) j ≠ .inr ((W2 W0 hs).fk y) := by
  have h3 := W0.three_le
  unfold lab3
  split_ifs <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ne_eq,
    not_false_eq_true]
  · intro h; have := (W2 W0 hs).fk_eq h (by omega) hy; omega
  · intro h; have := (W2 W0 hs).fk_eq h (by omega) hy; omega

/-- The label of a cell of `A1` through two insertions. -/
noncomputable def L2c (c : (W2 W0 hs).ins.Cell) : (A0.Cell ⊕ Fin K0) ⊕ Fin (K0 + 2) :=
  Sum.map W0.cellLabel id ((W2 W0 hs).cellLabel c)

theorem L2_eq_L2c (x : (D0 ⊕ (Fin K0 × Fin 4)) ⊕ (Fin (K0 + 2) × Fin 4)) :
    L2 W0 hs x = L2c W0 hs ((W2 W0 hs).ins.cellOf x) := rfl

include h31

theorem unvis3 {x : (D0 ⊕ (Fin K0 × Fin 4)) ⊕ (Fin (K0 + 2) × Fin 4)}
    (h : ∀ j < K0 + 4, L2 W0 hs x ≠ lab3 W0 hs (s3 := s3) j) : (W3 W0 hs h31).Unvisited x :=
  fun i hi => h i.val i.isLt (by rw [← L2_t3N W0 hs h31 _ i.isLt]; exact L2_eq W0 hs hi)

omit h31 in
theorem L2_W2Pn (k : ℕ) : L2 W0 hs ((W2 W0 hs).Pn k) = .inr ((W2 W0 hs).fk k) := rfl

theorem unvis3_P {k : ℕ} (hk : s3 < k) (hk' : k < s1) :
    (W3 W0 hs h31).Unvisited (.inl (W0.Pn k)) := by
  refine unvis3 W0 hs h31 fun j hj => ?_
  rw [L2_unvisited W0 hs (unvis2_P W0 hs hk'), W0.Λ_Pn]
  exact (lab3_ne W0 hs hk hk' hj).symm

theorem unvis3_V {k : ℕ} (hk : s3 < k) (hk' : k < s1) :
    (W3 W0 hs h31).Unvisited (.inl (W0.Vn (k + 1))) := by
  refine unvis3 W0 hs h31 fun j hj => ?_
  rw [L2_unvisited W0 hs (unvis2_V W0 hs hk'), W0.Λ_Vn]
  exact (lab3_ne W0 hs hk hk' hj).symm

theorem unvis3_W2P {y : ℕ} (h1 : y ≠ s3 + 1) (h2 : y ≠ K0 + 1) (hy : y < K0 + 2) :
    (W3 W0 hs h31).Unvisited ((W2 W0 hs).Pn y) := by
  refine unvis3 W0 hs h31 fun j hj => ?_
  rw [L2_W2Pn]
  exact (lab3_ne_inr W0 hs h31 h1 h2 hy).symm

/-- The label of a cell of `A2` through three insertions. -/
noncomputable def L3 (x : ((D0 ⊕ (Fin K0 × Fin 4)) ⊕ (Fin (K0 + 2) × Fin 4)) ⊕
    (Fin (K0 + 4) × Fin 4)) : ((A0.Cell ⊕ Fin K0) ⊕ Fin (K0 + 2)) ⊕ Fin (K0 + 4) :=
  Sum.map (L2c W0 hs) id ((W3 W0 hs h31).Λ x)

theorem L3_eq {x y : ((D0 ⊕ (Fin K0 × Fin 4)) ⊕ (Fin (K0 + 2) × Fin 4)) ⊕
    (Fin (K0 + 4) × Fin 4)}
    (h : (W3 W0 hs h31).ins.cellOf x = (W3 W0 hs h31).ins.cellOf y) :
    L3 W0 hs h31 x = L3 W0 hs h31 y := by
  unfold L3; rw [(W3 W0 hs h31).cellOf_eq_iff_Λ.1 h]

theorem L3_unvisited {x : (D0 ⊕ (Fin K0 × Fin 4)) ⊕ (Fin (K0 + 2) × Fin 4)}
    (h : (W3 W0 hs h31).Unvisited x) : L3 W0 hs h31 (.inl x) = .inl (L2 W0 hs x) := by
  unfold L3; rw [(W3 W0 hs h31).Λ_unvisited h]; rfl

theorem L3_Tn {i : ℕ} (hi : i < K0 + 4) :
    L3 W0 hs h31 ((W3 W0 hs h31).Tn i) = .inl (lab3 W0 hs (s3 := s3) i) := by
  unfold L3; rw [(W3 W0 hs h31).Λ_Tn, W3_t_nat W0 hs h31 i hi]; simp only [Sum.map_inl]
  rw [← L2_t3N W0 hs h31 i hi]; rfl

omit h31 in
theorem φ_A1_P {k : ℕ} (hk : k < s1) :
    (W2 W0 hs).ins.φ (.inl (W0.Pn k)) = .inl (W0.Vn (k + 1)) := by
  rw [(W2 W0 hs).φ_inl (nh2_P W0 hs hk), W0.φ_Pn]

/-! ## The walk -/

variable (s4 : ℕ)

/-- The darts crossed by the fourth bundle curve. -/
noncomputable def t4N (j : ℕ) : ((D0 ⊕ (Fin K0 × Fin 4)) ⊕ (Fin (K0 + 2) × Fin 4)) ⊕
    (Fin (K0 + 4) × Fin 4) :=
  if j = 0 then .inl (.inl (W0.Pn s4))
  else if j = 1 then .inl ((W2 W0 hs).Pn (s4 + 1))
  else if j = 2 then (W3 W0 hs h31).Pn (s4 + 1 - s3)
  else if j + s4 ≤ K0 + 4 + s3 then (W3 W0 hs h31).Tn (j + s4 - s3 - 1)
  else if j + s4 = K0 + 5 + s3 then (W3 W0 hs h31).Qn 0
  else .inl (.inl (W0.Vn (j + s4 - (K0 + 5))))

variable {s4} (h34 : s3 < s4) (h41 : s4 < s1)
include h34 h41

theorem t4N_0 : t4N W0 hs h31 s4 0 = .inl (.inl (W0.Pn s4)) := by simp [t4N]
theorem t4N_1 : t4N W0 hs h31 s4 1 = .inl ((W2 W0 hs).Pn (s4 + 1)) := by simp [t4N]
theorem t4N_2 : t4N W0 hs h31 s4 2 = (W3 W0 hs h31).Pn (s4 + 1 - s3) := by simp [t4N]
theorem t4N_D {j : ℕ} (h3 : 3 ≤ j) (h : j + s4 ≤ K0 + 4 + s3) :
    t4N W0 hs h31 s4 j = (W3 W0 hs h31).Tn (j + s4 - s3 - 1) := by
  simp [t4N, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, h]
theorem t4N_Q {j : ℕ} (h : j + s4 = K0 + 5 + s3) :
    t4N W0 hs h31 s4 j = (W3 W0 hs h31).Qn 0 := by
  simp [t4N, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
    show ¬ j + s4 ≤ K0 + 4 + s3 by omega, h]
theorem t4N_C {j : ℕ} (h : K0 + 6 + s3 ≤ j + s4) :
    t4N W0 hs h31 s4 j = .inl (.inl (W0.Vn (j + s4 - (K0 + 5)))) := by
  simp [t4N, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
    show ¬ j + s4 ≤ K0 + 4 + s3 by omega, show j + s4 ≠ K0 + 5 + s3 by omega]

theorem cellOf_A2_W2P :
    (W3 W0 hs h31).ins.cellOf (.inl ((W2 W0 hs).Pn (s4 + 1))) =
      (W3 W0 hs h31).ins.cellOf (.inl (.inl (W0.Qn (s4 + 1)))) := by
  have h3 := W0.three_le
  rw [← (W3 W0 hs h31).ins.cellOf_φ,
    (W3 W0 hs h31).φ_inl (nh3_W2P W0 hs h31 (by omega) (by omega) (by omega)), (W2 W0 hs).φ_Pn,
    ← (W3 W0 hs h31).ins.cellOf_φ, (W3 W0 hs h31).φ_inl (nh3_W2V W0 hs h31 _), (W2 W0 hs).φ_Vn,
    W2_t_nat W0 hs _ (by omega), t2N_succ_φ W0 (s1 := s1) (k := s4 + 1) (by omega)]

theorem α_A2_P :
    (W3 W0 hs h31).ins.α (.inl (.inl (W0.Pn s4))) = .inl (.inl (W0.Qn (s4 + 1))) := by
  rw [(W3 W0 hs h31).α_inl (nh3_P W0 hs h31 h41 (by omega)), α_P_lift W0 hs h41]

theorem α_A2_V {k : ℕ} (hk : s3 < k) (hk' : k ≤ s1) :
    (W3 W0 hs h31).ins.α (.inl (.inl (W0.Vn k))) = .inl (.inl (W0.Sn k)) := by
  rw [(W3 W0 hs h31).α_inl (nh3_V W0 hs h31 hk hk'), α_V_lift W0 hs hk']

theorem φ_A2_S {k : ℕ} (hk : s3 < k) (hk' : k ≤ s1) :
    (W3 W0 hs h31).ins.φ (.inl (.inl (W0.Sn k))) = .inl (.inl (W0.Pn k)) := by
  have h3 := W0.three_le
  rw [(W3 W0 hs h31).φ_inl (nh3_S W0 hs h31 hk (by omega)),
    (W2 W0 hs).φ_inl (nh2_S W0 hs hk'), W0.φ_Sn]

theorem φ_A2_P {k : ℕ} (hk : s3 < k) (hk' : k < s1) :
    (W3 W0 hs h31).ins.φ (.inl (.inl (W0.Pn k))) = .inl (.inl (W0.Vn (k + 1))) := by
  rw [(W3 W0 hs h31).φ_inl (nh3_P W0 hs h31 hk' (by omega)), φ_A1_P W0 hs hk']

theorem φ_A1_t3N0 : (W2 W0 hs).ins.φ ((W3 W0 hs h31).t ((W3 W0 hs h31).fk (K0 + 3 + 1))) =
    .inl (W0.Vn (s3 + 1)) := by
  have hf : (W3 W0 hs h31).fk (K0 + 3 + 1) = (W3 W0 hs h31).fk 0 := (W3 W0 hs h31).fk_K
  rw [hf, W3_t_nat W0 hs h31 0 (by omega), t3N_0, φ_A1_P W0 hs h31]

theorem adj4 (i : Fin (K0 + 6)) :
    (W3 W0 hs h31).ins.cellOf ((W3 W0 hs h31).ins.α (t4N W0 hs h31 s4 i.val)) =
      (W3 W0 hs h31).ins.cellOf (t4N W0 hs h31 s4 (finRotate (K0 + 6) i).val) := by
  have h3 := W0.three_le
  refine adj_of_nat _ (by omega) (t4N W0 hs h31 s4) (fun j hj => ?_) ?_ i
  · rcases Nat.lt_or_ge j 3 with hj3 | hj3
    · interval_cases j
      · rw [t4N_0 W0 hs h31 h34 h41, t4N_1 W0 hs h31 h34 h41, α_A2_P W0 hs h31 h34 h41,
          cellOf_A2_W2P W0 hs h31 h34 h41]
      · rw [t4N_1 W0 hs h31 h34 h41, t4N_2 W0 hs h31 h34 h41,
          (W3 W0 hs h31).α_inl (nh3_W2P W0 hs h31 (by omega) (by omega) (by omega)),
          (W2 W0 hs).α_Pn, ← (W3 W0 hs h31).cellOf_inl_φt, W3_t_nat W0 hs h31 _ (by omega),
          t3N_D W0 hs (by omega) (by omega), show s4 + 1 - s3 + 1 + s3 = s4 + 1 + 1 by omega,
          (W2 W0 hs).φ_Tn]
      · rw [t4N_2 W0 hs h31 h34 h41, t4N_D W0 hs h31 h34 h41 (by omega) (by omega),
          (W3 W0 hs h31).α_Pn, cellOf_Tn, show 2 + 1 + s4 - s3 - 1 = s4 + 1 - s3 + 1 by omega]
    by_cases hD : j + s4 + 1 ≤ K0 + 4 + s3
    · rw [t4N_D W0 hs h31 h34 h41 hj3 (by omega), t4N_D W0 hs h31 h34 h41 (by omega) (by omega),
        (W3 W0 hs h31).α_Tn, (W3 W0 hs h31).cellOf_Un, cellOf_Tn,
        show j + 1 + s4 - s3 - 1 = j + s4 - s3 - 1 + 1 by omega]
    by_cases hD' : j + s4 = K0 + 4 + s3
    · have hq : (W3 W0 hs h31).Qn (K0 + 3 + 1) = (W3 W0 hs h31).Qn 0 := (W3 W0 hs h31).Qn_K
      rw [t4N_D W0 hs h31 h34 h41 hj3 (by omega), t4N_Q W0 hs h31 h34 h41 (by omega),
        (W3 W0 hs h31).α_Tn, (W3 W0 hs h31).cellOf_Un,
        show j + s4 - s3 - 1 + 1 = K0 + 3 + 1 by omega, hq]
    by_cases hQ : j + s4 = K0 + 5 + s3
    · have hq : (W3 W0 hs h31).Qn 0 = (W3 W0 hs h31).Qn (K0 + 3 + 1) :=
        (W3 W0 hs h31).Qn_K.symm
      rw [t4N_Q W0 hs h31 h34 h41 hQ, t4N_C W0 hs h31 h34 h41 (by omega), hq,
        (W3 W0 hs h31).α_Qn, ← (W3 W0 hs h31).cellOf_inl_φt, φ_A1_t3N0 W0 hs h31 h34 h41,
        show j + 1 + s4 - (K0 + 5) = s3 + 1 by omega]
    · rw [t4N_C W0 hs h31 h34 h41 (by omega), t4N_C W0 hs h31 h34 h41 (by omega),
        α_A2_V W0 hs h31 h34 h41 (by omega) (by omega), ← (W3 W0 hs h31).ins.cellOf_φ,
        φ_A2_S W0 hs h31 h34 h41 (by omega) (by omega), ← (W3 W0 hs h31).ins.cellOf_φ,
        φ_A2_P W0 hs h31 h34 h41 (by omega) (by omega),
        show j + 1 + s4 - (K0 + 5) = j + s4 - (K0 + 5) + 1 by omega]
  · rw [show K0 + 6 - 1 = K0 + 5 by omega, t4N_C W0 hs h31 h34 h41 (by omega),
      t4N_0 W0 hs h31 h34 h41, show K0 + 5 + s4 - (K0 + 5) = s4 by omega,
      α_A2_V W0 hs h31 h34 h41 h34 (by omega), ← (W3 W0 hs h31).ins.cellOf_φ,
      φ_A2_S W0 hs h31 h34 h41 h34 (by omega)]

/-! ## The cells visited by `W4` -/

/-- The labels of the cells visited by `W4`, through three insertions. -/
noncomputable def lab4 (j : ℕ) : ((A0.Cell ⊕ Fin K0) ⊕ Fin (K0 + 2)) ⊕ Fin (K0 + 4) :=
  if j = 0 then .inl (.inl (.inr (W0.fk s4)))
  else if j = 1 then .inl (.inr ((W2 W0 hs).fk (s4 + 1)))
  else if j = 2 then .inr ((W3 W0 hs h31).fk (s4 + 1 - s3))
  else if j + s4 ≤ K0 + 4 + s3 then .inl (lab3 W0 hs (s3 := s3) (j + s4 - s3 - 1))
  else if j + s4 = K0 + 5 + s3 then .inl (lab3 W0 hs (s3 := s3) 0)
  else if j + s4 = K0 + 6 + s3 then .inr ((W3 W0 hs h31).fk (K0 + 3))
  else .inl (.inl (.inr (W0.fk (j + s4 - (K0 + 6)))))

theorem L3_t4N (j : ℕ) (hj : j < K0 + 6) :
    L3 W0 hs h31 (t4N W0 hs h31 s4 j) = lab4 W0 hs h31 (s4 := s4) j := by
  have h3 := W0.three_le
  unfold lab4
  split_ifs with h0 h1 h2 hD hQ hC
  · subst h0
    rw [t4N_0 W0 hs h31 h34 h41, L3_unvisited W0 hs h31 (unvis3_P W0 hs h31 h34 h41),
      L2_unvisited W0 hs (unvis2_P W0 hs h41), W0.Λ_Pn]
  · subst h1
    rw [t4N_1 W0 hs h31 h34 h41,
      L3_unvisited W0 hs h31 (unvis3_W2P W0 hs h31 (by omega) (by omega) (by omega)), L2_W2Pn]
  · subst h2; rw [t4N_2 W0 hs h31 h34 h41]; rfl
  · rw [t4N_D W0 hs h31 h34 h41 (by omega) hD, L3_Tn W0 hs h31 (by omega)]
  · rw [t4N_Q W0 hs h31 h34 h41 hQ, ← L3_Tn W0 hs h31 (i := 0) (by omega)]
    apply L3_eq; rw [cellOf_Tn]
  · rw [t4N_C W0 hs h31 h34 h41 (by omega), show j + s4 - (K0 + 5) = s3 + 1 by omega,
      ← φ_A1_t3N0 W0 hs h31 h34 h41]
    unfold L3
    rw [(W3 W0 hs h31).Λ_inl_φt]; rfl
  · rw [t4N_C W0 hs h31 h34 h41 (by omega),
      show j + s4 - (K0 + 5) = (j + s4 - (K0 + 6)) + 1 by omega,
      L3_unvisited W0 hs h31 (unvis3_V W0 hs h31 (by omega) (by omega)),
      L2_unvisited W0 hs (unvis2_V W0 hs (by omega)), W0.Λ_Vn]

theorem lab4_inj {a b : ℕ} (ha : a < K0 + 6) (hb : b < K0 + 6)
    (h : lab4 W0 hs h31 (s4 := s4) a = lab4 W0 hs h31 (s4 := s4) b) : a = b := by
  have h3 := W0.three_le
  have e3 : ∀ x y : ℕ, x < K0 + 4 → y < K0 + 4 → (W3 W0 hs h31).fk x = (W3 W0 hs h31).fk y →
      x = y := fun x y hx hy h => (W3 W0 hs h31).fk_eq h hx hy
  have e2 : ∀ x y : ℕ, x < K0 + 2 → y < K0 + 2 → (W2 W0 hs).fk x = (W2 W0 hs).fk y → x = y :=
    fun x y hx hy h => (W2 W0 hs).fk_eq h hx hy
  have e0 : ∀ x y : ℕ, x < K0 → y < K0 → W0.fk x = W0.fk y → x = y :=
    fun x y hx hy h => W0.fk_eq h hx hy
  have l3 : ∀ x y : ℕ, x < K0 + 4 → y < K0 + 4 →
      lab3 W0 hs (s3 := s3) x = lab3 W0 hs (s3 := s3) y → x = y :=
    fun x y hx hy h => lab3_inj W0 hs h31 hx hy h
  have l3a : ∀ κ x : ℕ, s3 < κ → κ < s1 → x < K0 + 4 →
      lab3 W0 hs (s3 := s3) x = .inl (.inr (W0.fk κ)) → False :=
    fun κ x hκ hκ' hx h => lab3_ne W0 hs hκ hκ' hx h
  have l3b : ∀ x : ℕ, x < K0 + 4 →
      lab3 W0 hs (s3 := s3) x = .inr ((W2 W0 hs).fk (s4 + 1)) → False :=
    fun x hx h => lab3_ne_inr W0 hs h31 (j := x) (by omega) (by omega) (by omega) h
  unfold lab4 at h
  split_ifs at h <;>
    simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at h <;>
    first
    | omega
    | (have := e3 _ _ (by omega) (by omega) h; omega)
    | (have := e2 _ _ (by omega) (by omega) h; omega)
    | (have := e0 _ _ (by omega) (by omega) h; omega)
    | (have := l3 _ _ (by omega) (by omega) h; omega)
    | exact (l3a _ _ (by omega) (by omega) (by omega) h).elim
    | exact (l3a _ _ (by omega) (by omega) (by omega) h.symm).elim
    | exact (l3b _ (by omega) h).elim
    | exact (l3b _ (by omega) h.symm).elim

/-- **The fourth bundle curve.** -/
noncomputable def W4 : InsWalk (W3 W0 hs h31).ins (K0 + 6) where
  t i := t4N W0 hs h31 s4 i.val
  three_le := by omega
  adj := adj4 W0 hs h31 h34 h41
  cell_inj := by
    intro a b h
    have h' := L3_eq W0 hs h31 h
    simp only [L3_t4N W0 hs h31 h34 h41 _ a.isLt, L3_t4N W0 hs h31 h34 h41 _ b.isLt] at h'
    exact Fin.ext (lab4_inj W0 hs h31 h34 h41 a.isLt b.isLt h')
  twice := by
    intro e
    have h3 := W0.three_le
    refine twice_of_lift (W3 W0 hs h31) (fun i => t4N W0 hs h31 s4 i.val)
      (fun i => ⟨if i.val ≤ 1 then i.val else if i.val + s3 ≤ s4 + 1 then K0 + 4 - s4 + s3 + i.val
        else i.val + s3 + 1 - s4, by split_ifs <;> omega⟩)
      ?_ ?_ ⟨2, by omega⟩ ⟨K0 + 5 + s3 - s4, by omega⟩ (by simp; omega) ?_ ?_ ?_ e
    · intro a b h
      simp only [Fin.mk.injEq] at h
      exact Fin.ext (by split_ifs at h <;> omega)
    · intro i
      have hi := i.isLt
      simp only [W3_t, Fin.val_mk]
      split_ifs with h0 h1
      · rcases Nat.lt_or_ge i.val 1 with h0' | h0'
        · rw [show i.val = 0 by omega, t4N_0 W0 hs h31 h34 h41, t3N_0]
          simp only [curve_inl, W0.curve_Pn]
        · rw [show i.val = 1 by omega, t4N_1 W0 hs h31 h34 h41, t3N_1, curve_inl,
            (W2 W0 hs).curve_Pn, (W2 W0 hs).curve_Pn]
      · rw [t4N_C W0 hs h31 h34 h41 (by omega), t3N_D W0 hs (by omega) (by omega),
          W2_Tn W0 hs (by omega), t2N_T (s1 := s1) (by omega) (by omega), curve_inl, curve_inl,
          curve_inl, W0.curve_Vn, W0.curve_Tn,
          show K0 + 4 - s4 + s3 + i.val + s4 - (K0 + 5) = i.val + s3 - 1 by omega]
      · rw [t4N_D W0 hs h31 h34 h41 (by omega) (by omega),
          show i.val + s3 + 1 - s4 + s4 - s3 - 1 = i.val by omega, Tn, curve_inl,
          (W3 W0 hs h31).fk_fin]
        rfl
    · simp only; rw [t4N_2 W0 hs h31 h34 h41]; exact (W3 W0 hs h31).curve_Pn _
    · simp only; rw [t4N_Q W0 hs h31 h34 h41 (by omega)]; exact (W3 W0 hs h31).curve_Qn _
    · intro j hja hjb
      have hja' : j.val ≠ 2 := fun h => hja (Fin.ext h)
      have hjb' : j.val ≠ K0 + 5 + s3 - s4 := fun h => hjb (Fin.ext h)
      have hj := j.isLt
      by_cases h0 : j.val ≤ 1
      · exact ⟨⟨j.val, by omega⟩, Fin.ext (by simp only; rw [if_pos h0])⟩
      by_cases hD : j.val + s4 ≤ K0 + 4 + s3
      · exact ⟨⟨j.val + s4 - s3 - 1, by omega⟩, Fin.ext (by
          simp only; rw [if_neg (by omega), if_neg (by omega)]; omega)⟩
      · exact ⟨⟨j.val + s4 - s3 - (K0 + 4), by omega⟩, Fin.ext (by
          simp only; rw [if_neg (by omega), if_pos (by omega)]; omega)⟩

theorem W4_t (i : Fin (K0 + 6)) : (W4 W0 hs h31 h34 h41).t i = t4N W0 hs h31 s4 i.val := rfl

theorem W4_t_nat (j : ℕ) (hj : j < K0 + 6) :
    (W4 W0 hs h31 h34 h41).t ((W4 W0 hs h31 h34 h41).fk j) = t4N W0 hs h31 s4 j := by
  rw [W4_t, (W4 W0 hs h31 h34 h41).fk_of_lt hj]

end Pca.TriMin
