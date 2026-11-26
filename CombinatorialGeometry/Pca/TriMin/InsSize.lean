/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Pca.Great.Ins_Arr

/-!
# Inserting a new curve: the sizes of the cells

For an insertion `W.ins` along a walk `W` (`Pca/Great/Ins_Base.lean`), every visited cell
`c i = cellOf (t i)` of `A` splits into two cells, and all other cells keep their size:

* the cell of `p i = inr (i, 2)` (label `inr i`) has size `gap i + 2`, where `gap i` is the
  number of `φ`-steps from `t (i + 1)` to `α (t i)` in the cell `c (i + 1)`,
* the cell of `q i = inr (i, 3)` (label `inl (c i)`) has size `gapQ i + 2`, where `gapQ i` is
  the number of `φ`-steps from `α (t (i - 1))` to `t i` in `c i`,
* the cell of `inl d` for an unvisited cell of `d` has the size of that cell.

`ins_p` counts the `k`-cells of `W.ins` from these sizes.
-/

open Equiv Finset

namespace Pca.Great

variable {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}

theorem period_eq_of {f : Perm D} {d : D} {m : ℕ} (hm : 0 < m) (h : (f ^ m) d = d)
    (hmin : ∀ j, 0 < j → j < m → (f ^ j) d ≠ d) : period f d = m := by
  unfold period
  rw [Nat.find_eq_iff]
  refine ⟨⟨hm, by rw [← Perm.iterate_eq_pow] at h; exact h⟩, fun j hj ⟨hj0, hjd⟩ => ?_⟩
  exact hmin j hj0 hj (by rw [← Perm.iterate_eq_pow]; exact hjd)

theorem size_mk_eq (f : Perm D) (d : D) : (Orbit.mk f d).size = period f d :=
  card_orbitFinset f d

namespace InsWalk

variable {A : Arrangement n D} {K : ℕ} (W : InsWalk A K)

theorem exists_gap (i : Fin K) : ∃ k, (A.φ ^ k) (A.φ (W.t (W.nx i))) = A.α (W.t i) := by
  obtain ⟨k, hk, -, -⟩ := W.two_hits' (W.nx i)
  rw [W.pv_nx] at hk
  exact ⟨k, hk⟩

theorem exists_gapQ (i : Fin K) : ∃ k, (A.φ ^ k) (A.φ (A.α (W.t (W.pv i)))) = W.t i := by
  obtain ⟨k, hk, -, -⟩ := W.two_hits i
  exact ⟨k, hk⟩

open Classical in
/-- The number of `φ`-steps from `t (i + 1)` to `α (t i)`. -/
noncomputable def gap (i : Fin K) : ℕ := Nat.find (W.exists_gap i) + 1

open Classical in
/-- The number of `φ`-steps from `α (t (i - 1))` to `t i`. -/
noncomputable def gapQ (i : Fin K) : ℕ := Nat.find (W.exists_gapQ i) + 1

theorem free_of_lt_gap (i : Fin K) {j : ℕ} (hj : j < Nat.find (W.exists_gap i)) :
    ¬ W.Hit ((A.φ ^ j) (A.φ (W.t (W.nx i)))) := by
  obtain ⟨k, hk, -, hmin⟩ := W.two_hits' (W.nx i)
  rw [W.pv_nx] at hk
  exact hmin j (lt_of_lt_of_le hj (Nat.find_min' _ hk))

theorem free_of_lt_gapQ (i : Fin K) {j : ℕ} (hj : j < Nat.find (W.exists_gapQ i)) :
    ¬ W.Hit ((A.φ ^ j) (A.φ (A.α (W.t (W.pv i))))) := by
  obtain ⟨k, hk, -, hmin⟩ := W.two_hits i
  exact hmin j (lt_of_lt_of_le hj (Nat.find_min' _ hk))

theorem φ'_inl_free {d : D} (h : ¬ W.Hit d) : W.φ' (.inl d) = .inl (A.φ d) := by
  have h1 : ∀ i, W.t i ≠ d := fun i hi => h (Or.inl ⟨i, hi⟩)
  have h2 : ∀ i, A.α (W.t i) ≠ d := fun i hi => h (Or.inr ⟨i, hi⟩)
  rw [φ'_apply, W.α'_free ⟨h1, h2⟩, W.σ'_inl]; rfl

/-- Along a stretch without hits, `φ'` follows `φ`. -/
theorem φ'_pow_inl {d : D} {m : ℕ} (h : ∀ j < m, ¬ W.Hit ((A.φ ^ j) d)) :
    (W.φ' ^ m) (.inl d) = .inl ((A.φ ^ m) d) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, ih (fun j hj => h j (by omega)), W.φ'_inl_free (h m (by omega)),
      pow_succ', Perm.mul_apply]

theorem φ'_p (i : Fin K) : W.φ' (.inr (i, 2)) = .inr (W.nx i, 1) := by
  show W.σ' (W.αfun (.inr (i, 2))) = _
  rw [W.αfun_p, W.σ'_inr]; rfl

theorem φ'_v (i : Fin K) : W.φ' (.inr (i, 1)) = .inl (A.φ (W.t i)) := by
  show W.σ' (W.αfun (.inr (i, 1))) = _
  rw [W.αfun_v, W.σ'_inl, A.φ_apply]

theorem φ'_αt (i : Fin K) : W.φ' (.inl (A.α (W.t i))) = .inr (i, 2) := by
  rw [φ'_apply, α'_apply, W.αfun_αt, W.σ'_inr]; rfl

theorem φ'_q (i : Fin K) : W.φ' (.inr (i, 3)) = .inr (W.pv i, 0) := by
  show W.σ' (W.αfun (.inr (i, 3))) = _
  rw [W.αfun_q, W.σ'_inr]; rfl

theorem φ'_u (i : Fin K) : W.φ' (.inr (i, 0)) = .inl (A.φ (A.α (W.t i))) := by
  show W.σ' (W.αfun (.inr (i, 0))) = _
  rw [W.αfun_u, W.σ'_inl, A.φ_apply, A.isArrangement.α_α]

theorem φ'_t (i : Fin K) : W.φ' (.inl (W.t i)) = .inr (i, 3) := by
  rw [φ'_apply, α'_apply, W.αfun_t, W.σ'_inr]; rfl

theorem period_p (i : Fin K) : period W.φ' (.inr (i, 2)) = W.gap i + 2 := by
  set N := Nat.find (W.exists_gap i)
  have hN : (A.φ ^ N) (A.φ (W.t (W.nx i))) = A.α (W.t i) := Nat.find_spec (W.exists_gap i)
  have key : ∀ j ≤ N, (W.φ' ^ (j + 2)) (.inr (i, 2)) =
      .inl ((A.φ ^ j) (A.φ (W.t (W.nx i)))) := by
    intro j hj
    rw [show j + 2 = j + 1 + 1 by omega, pow_add, Perm.mul_apply, pow_add, Perm.mul_apply,
      pow_one, W.φ'_p, W.φ'_v]
    exact W.φ'_pow_inl (fun j' hj' => W.free_of_lt_gap i (by omega))
  apply period_eq_of (by unfold gap; omega)
  · rw [show W.gap i + 2 = (N + 2) + 1 by unfold gap; omega, pow_succ', Perm.mul_apply,
      key N le_rfl, hN, W.φ'_αt]
  · intro j hj0 hj
    rcases j with _ | _ | j
    · omega
    · rw [pow_one, W.φ'_p]; simp
    · rw [key j (by unfold gap at hj; omega)]; simp

theorem period_q (i : Fin K) : period W.φ' (.inr (i, 3)) = W.gapQ i + 2 := by
  set N := Nat.find (W.exists_gapQ i)
  have hN : (A.φ ^ N) (A.φ (A.α (W.t (W.pv i)))) = W.t i := Nat.find_spec (W.exists_gapQ i)
  have key : ∀ j ≤ N, (W.φ' ^ (j + 2)) (.inr (i, 3)) =
      .inl ((A.φ ^ j) (A.φ (A.α (W.t (W.pv i))))) := by
    intro j hj
    rw [show j + 2 = j + 1 + 1 by omega, pow_add, Perm.mul_apply, pow_add, Perm.mul_apply,
      pow_one, W.φ'_q, W.φ'_u]
    exact W.φ'_pow_inl (fun j' hj' => W.free_of_lt_gapQ i (by omega))
  apply period_eq_of (by unfold gapQ; omega)
  · rw [show W.gapQ i + 2 = (N + 2) + 1 by unfold gapQ; omega, pow_succ', Perm.mul_apply,
      key N le_rfl, hN, W.φ'_t]
  · intro j hj0 hj
    rcases j with _ | _ | j
    · omega
    · rw [pow_one, W.φ'_q]; simp
    · rw [key j (by unfold gapQ at hj; omega)]; simp

/-- The cell of `d` is not visited by the walk. -/
def Unvisited (d : D) : Prop := ∀ i, A.cellOf d ≠ A.cellOf (W.t i)

theorem not_hit_of_unvisited {d : D} (h : W.Unvisited d) (j : ℕ) : ¬ W.Hit ((A.φ ^ j) d) := by
  have hc : A.cellOf ((A.φ ^ j) d) = A.cellOf d :=
    A.cellOf_eq_iff.2 (Perm.sameCycle_pow_left.2 (Perm.SameCycle.refl _ _))
  rintro (⟨i, hi⟩ | ⟨i, hi⟩)
  · exact h i (by rw [← hc, hi])
  · exact h (W.nx i) (by rw [← W.adj, ← hc, hi])

theorem period_inl_unvisited {d : D} (h : W.Unvisited d) : period W.φ' (.inl d) = period A.φ d := by
  have key : ∀ m, (W.φ' ^ m) (.inl d) = .inl ((A.φ ^ m) d) :=
    fun m => W.φ'_pow_inl (fun j _ => W.not_hit_of_unvisited h j)
  apply period_eq_of (period_pos A.φ d)
  · rw [key, ← Perm.iterate_eq_pow, iterate_period]
  · intro j hj0 hj he
    rw [key] at he
    have he' : (A.φ^[j]) d = d := by rw [Perm.iterate_eq_pow]; exact Sum.inl_injective he
    exact Nat.find_min (exists_iterate_eq A.φ d) hj ⟨hj0, he'⟩

/-! ## The cells of `W.ins` and their labels -/

theorem Λ_sameCycle {a b : D ⊕ (Fin K × Fin 4)} (h : W.φ'.SameCycle a b) : W.Λ a = W.Λ b := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, W.Λ_φ']
    exact ih (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _))

/-- The label of a cell of `W.ins`. -/
noncomputable def cellLabel : W.ins.Cell → A.Cell ⊕ Fin K :=
  Quotient.lift W.Λ fun _ _ h => W.Λ_sameCycle h

theorem cellLabel_mk (x : D ⊕ (Fin K × Fin 4)) : W.cellLabel (W.ins.cellOf x) = W.Λ x := rfl

theorem card_cells_ins : Fintype.card W.ins.Cell = Fintype.card A.Cell + K := by
  have hA := A.isArrangement.euler
  have hW := W.ins.isArrangement.euler
  have hV := W.card_V'
  have hE := W.card_E'
  change (Fintype.card (Orbit A.σ) : ℤ) - Fintype.card (Orbit A.α) +
    Fintype.card (Orbit A.φ) = 2 at hA
  change (Fintype.card (Orbit W.σ') : ℤ) - Fintype.card (Orbit W.α') +
    Fintype.card (Orbit (W.σ' * W.α')) = 2 at hW
  change Fintype.card (Orbit (W.σ' * W.α')) = Fintype.card (Orbit A.φ) + K
  push_cast [hV, hE] at hW
  omega

theorem cellLabel_bijective : Function.Bijective W.cellLabel := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := W.Λ_surj y
    exact ⟨W.ins.cellOf x, hx⟩
  · rw [card_cells_ins, Fintype.card_sum, Fintype.card_fin]

/-- The cells of `W.ins` are labelled by the old cells and the walk indices. -/
noncomputable def cellEquiv : W.ins.Cell ≃ A.Cell ⊕ Fin K :=
  Equiv.ofBijective _ W.cellLabel_bijective

theorem cellEquiv_symm_inr (i : Fin K) :
    W.cellEquiv.symm (.inr i) = W.ins.cellOf (.inr (i, 2)) := by
  rw [Equiv.symm_apply_eq]; rfl

theorem cellEquiv_symm_visited (i : Fin K) :
    W.cellEquiv.symm (.inl (A.cellOf (W.t i))) = W.ins.cellOf (.inr (i, 3)) := by
  rw [Equiv.symm_apply_eq]; rfl

theorem cellEquiv_symm_unvisited {d : D} (h : W.Unvisited d) :
    W.cellEquiv.symm (.inl (A.cellOf d)) = W.ins.cellOf (.inl d) := by
  rw [Equiv.symm_apply_eq]
  show _ = W.Λ (.inl d)
  rw [W.Λ_nohit (fun ⟨j, hj⟩ => W.not_hit_of_unvisited h j hj)]

theorem size_p (i : Fin K) : (W.ins.cellOf (.inr (i, 2))).size = W.gap i + 2 := by
  rw [Arrangement.cellOf, size_mk_eq]; exact W.period_p i

theorem size_q (i : Fin K) : (W.ins.cellOf (.inr (i, 3))).size = W.gapQ i + 2 := by
  rw [Arrangement.cellOf, size_mk_eq]; exact W.period_q i

theorem size_unvisited {d : D} (h : W.Unvisited d) :
    (W.ins.cellOf (.inl d)).size = (A.cellOf d).size := by
  rw [Arrangement.cellOf, Arrangement.cellOf, size_mk_eq, size_mk_eq]; exact W.period_inl_unvisited h

/-- The visited cells. -/
def visited : Finset A.Cell := univ.image fun i => A.cellOf (W.t i)

theorem mem_visited {c : A.Cell} : c ∈ W.visited ↔ ∃ i, A.cellOf (W.t i) = c := by
  simp [visited]

theorem card_visited_filter (P : A.Cell → Prop) [DecidablePred P] :
    (W.visited.filter P).card = (univ.filter fun i => P (A.cellOf (W.t i))).card := by
  rw [visited, filter_image, card_image_of_injective _ W.cell_inj]

/-- **The `k`-cells after an insertion.** -/
theorem ins_p (k : ℕ) : W.ins.p k =
    ((univ \ W.visited).filter fun c : A.Cell => c.size = k).card +
      (univ.filter fun i => W.gapQ i + 2 = k).card +
      (univ.filter fun i => W.gap i + 2 = k).card := by
  classical
  have h1 : W.ins.p k = (univ.filter fun ℓ : A.Cell ⊕ Fin K =>
      (W.cellEquiv.symm ℓ).size = k).card := by
    unfold Arrangement.p
    exact Finset.card_equiv W.cellEquiv (fun f => by simp [Arrangement.IsKCell])
  have hsplit : (univ.filter fun ℓ : A.Cell ⊕ Fin K => (W.cellEquiv.symm ℓ).size = k) =
      (univ.filter fun c : A.Cell => (W.cellEquiv.symm (.inl c)).size = k).disjSum
        (univ.filter fun i : Fin K => (W.cellEquiv.symm (.inr i)).size = k) := by
    ext ℓ; rcases ℓ with c | i <;> simp
  rw [h1, hsplit, card_disjSum]
  have hinr : (univ.filter fun i : Fin K => (W.cellEquiv.symm (.inr i)).size = k) =
      univ.filter fun i => W.gap i + 2 = k := by
    ext i; simp [cellEquiv_symm_inr, size_p]
  have hinl : (univ.filter fun c : A.Cell => (W.cellEquiv.symm (.inl c)).size = k) =
      ((univ \ W.visited).filter fun c : A.Cell => c.size = k) ∪
        (W.visited.filter fun c => (W.cellEquiv.symm (.inl c)).size = k) := by
    ext c
    by_cases hv : c ∈ W.visited
    · simp [hv]
    · obtain ⟨d, rfl⟩ := Orbit.exists_mk c
      have hd : W.Unvisited d := fun i hi => hv (W.mem_visited.2 ⟨i, hi.symm⟩)
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff, hv, not_false_eq_true,
        and_true, false_and, or_false]
      change (W.cellEquiv.symm (.inl (A.cellOf d))).size = k ↔ (A.cellOf d).size = k
      rw [W.cellEquiv_symm_unvisited hd, W.size_unvisited hd]
  have hvis : (univ.filter fun i => (W.cellEquiv.symm (.inl (A.cellOf (W.t i)))).size = k) =
      univ.filter fun i => W.gapQ i + 2 = k := by
    ext i; simp [cellEquiv_symm_visited, size_q]
  rw [hinr, hinl, card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint),
    W.card_visited_filter, hvis]

end InsWalk

end Pca.Great
