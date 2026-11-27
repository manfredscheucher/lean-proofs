/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Pca.TriMin.Lift
import Pca.Great.Dbl_Twice

/-!
# The start of the construction: two curves and the Krupp arrangement

The arrangement of two pseudocircles (`two`, 8 darts, checked by the kernel) and its doubling, the
Krupp arrangement of three curves with 8 triangles (`krupp = kruppWalk.ins`). In the Krupp
arrangement every cell along the newest curve is a triangle. This is the start of the
construction of Felsner, Roch, Scheucher, *Arrangements of Pseudocircles: On Digons and
Triangles*, https://arxiv.org/abs/2208.12110, Theorem 4 (the arrangement `N_6^Δ` is the Krupp
arrangement with one curve replaced by a bundle of four curves).
-/

open Equiv Finset Pca.Great Pca.Great.InsWalk

namespace Pca.TriMin

/-- A table on `Fin 8`. -/
def tab8 (l : List ℕ) (i : Fin 8) : Fin 8 := ⟨l.getD i.val 0 % 8, Nat.mod_lt _ (by norm_num)⟩

/-- The rotation of the two-curve arrangement. -/
def σ8 : Perm (Fin 8) :=
  ⟨tab8 [1, 2, 3, 0, 5, 6, 7, 4], tab8 [3, 0, 1, 2, 7, 4, 5, 6], by decide +kernel,
    by decide +kernel⟩

/-- The reverse darts of the two-curve arrangement. -/
def α8 : Perm (Fin 8) :=
  ⟨tab8 [7, 6, 5, 4, 3, 2, 1, 0], tab8 [7, 6, 5, 4, 3, 2, 1, 0], by decide +kernel,
    by decide +kernel⟩

/-- The curves of the two-curve arrangement. -/
def c8 (i : Fin 8) : Fin 2 := ⟨[1, 0, 1, 0, 0, 1, 0, 1].getD i.val 0 % 2, Nat.mod_lt _ (by norm_num)⟩

theorem sameCycle_of_pow {f : Perm (Fin 8)} {a b : Fin 8} (h : ∃ k : Fin 8, (f ^ (k : ℕ)) a = b) :
    f.SameCycle a b := by
  obtain ⟨k, hk⟩ := h
  exact ⟨(k : ℕ), by rw [zpow_natCast]; exact hk⟩

theorem period_of_four {f : Perm (Fin 8)} {d : Fin 8}
    (h : (f ^ 4) d = d ∧ (f ^ 1) d ≠ d ∧ (f ^ 2) d ≠ d ∧ (f ^ 3) d ≠ d) : period f d = 4 := by
  refine period_eq_of (by norm_num) h.1 fun j hj0 hj => ?_
  interval_cases j
  exacts [h.2.1, h.2.2.1, h.2.2.2]

theorem period_of_two {f : Perm (Fin 8)} {d : Fin 8} (h : (f ^ 2) d = d ∧ (f ^ 1) d ≠ d) :
    period f d = 2 := by
  refine period_eq_of (by norm_num) h.1 fun j hj0 hj => ?_
  interval_cases j
  exact h.2

theorem σ8_facts : ∀ d : Fin 8,
    (σ8 ^ 4) d = d ∧ (σ8 ^ 1) d ≠ d ∧ (σ8 ^ 2) d ≠ d ∧ (σ8 ^ 3) d ≠ d := by decide +kernel

theorem φ8_facts : ∀ d : Fin 8, ((σ8 * α8) ^ 2) d = d ∧ ((σ8 * α8) ^ 1) d ≠ d := by
  decide +kernel

theorem orbitList_σ8 (d : Fin 8) :
    orbitList σ8 d = (List.range 4).map fun i => (σ8^[i]) d := by
  rw [orbitList, period_of_four (σ8_facts d)]

theorem crossingCurves_σ8 (d : Fin 8) :
    crossingCurves σ8 c8 (Orbit.mk σ8 d) = univ := by
  rw [crossingCurves, Orbit.darts_mk, orbitFinset, orbitList_σ8]
  revert d; decide +kernel

theorem card_orbit_σ8 : Fintype.card (Orbit σ8) = 2 := by
  have h := card_eq_sum_size σ8
  have hs : ∀ o : Orbit σ8, o.size = 4 := fun o => by
    obtain ⟨d, rfl⟩ := o.exists_mk
    rw [Orbit.size, Orbit.darts_mk, card_orbitFinset, period_of_four (σ8_facts d)]
  rw [sum_congr rfl fun o _ => hs o, sum_const, card_univ, smul_eq_mul, Fintype.card_fin] at h
  omega

theorem card_orbit_α8 : Fintype.card (Orbit α8) = 4 := by
  have := MapFacts.card_eq_two_mul_card_orbit α8 (by decide +kernel) (by decide +kernel)
  rw [Fintype.card_fin] at this
  omega

theorem size_φ8 (o : Orbit (σ8 * α8)) : o.size = 2 := by
  obtain ⟨d, rfl⟩ := o.exists_mk
  rw [Orbit.size, Orbit.darts_mk, card_orbitFinset, period_of_two (φ8_facts d)]

theorem card_orbit_φ8 : Fintype.card (Orbit (σ8 * α8)) = 4 := by
  have h := card_eq_sum_size (σ8 * α8)
  rw [sum_congr rfl fun o _ => size_φ8 o, sum_const, card_univ, smul_eq_mul,
    Fintype.card_fin] at h
  omega

theorem isArrangement_two : IsArrangement 2 σ8 α8 c8 where
  card_crossing d := by rw [card_orbitFinset]; exact period_of_four (σ8_facts d)
  α_ne := by decide +kernel
  α_α := by decide +kernel
  curve_α := by decide +kernel
  curve_σ := by decide +kernel
  curve_σσ := by decide +kernel
  straight d e h := by
    have key : ∀ d e : Fin 8, c8 d = c8 e →
        (∃ k : Fin 8, (straightPerm σ8 α8 ^ (k : ℕ)) d = e) ∨
          ∃ k : Fin 8, (straightPerm σ8 α8 ^ (k : ℕ)) d = σ8 (σ8 e) := by decide +kernel
    rcases key d e h with h' | h'
    · exact Or.inl (sameCycle_of_pow h')
    · exact Or.inr (sameCycle_of_pow h')
  intersecting c c' h := by
    have hcc : ({c, c'} : Finset (Fin 2)) = univ := by
      revert c c'; decide
    have : (univ.filter fun x : Orbit σ8 => crossingCurves σ8 c8 x = {c, c'}) = univ := by
      ext x
      obtain ⟨d, rfl⟩ := x.exists_mk
      simp only [mem_filter, mem_univ, true_and, iff_true, hcc]
      exact crossingCurves_σ8 d
    rw [this, card_univ, card_orbit_σ8]
  euler := by rw [card_orbit_σ8, card_orbit_α8, card_orbit_φ8]; norm_num

/-- The arrangement of two pseudocircles. -/
def two : Arrangement 2 (Fin 8) := ⟨σ8, α8, c8, isArrangement_two⟩

theorem two_isGreat : two.IsGreat := by
  intro a b c hab hac hbc
  exfalso
  revert a b c; decide

/-- The doubling walk of the curve of the dart `0`. -/
def kruppWalk : InsWalk two (2 * 2) := Dbl.walk two_isGreat 0 le_rfl

/-- The Krupp arrangement. -/
noncomputable def krupp : Arrangement 3 (Fin 8 ⊕ (Fin (2 * 2) × Fin 4)) := kruppWalk.ins

theorem krupp_gap (i : Fin (2 * 2)) : kruppWalk.gap i = 1 := by
  rw [gap_eq_one_iff]
  revert i; decide +kernel

theorem krupp_gapQ (i : Fin (2 * 2)) : kruppWalk.gapQ i = 1 := by
  rw [gapQ_eq_one_iff]
  revert i; decide +kernel

theorem krupp_psz (k : ℕ) : kruppWalk.psz k = 3 := by
  rw [psz_eq, krupp_gap]

theorem krupp_qsz (k : ℕ) : kruppWalk.qsz k = 3 := by
  rw [qsz_eq, krupp_gapQ]

theorem card_cell_two : Fintype.card two.Cell = 4 := card_orbit_φ8

theorem krupp_visited : kruppWalk.visited = univ := by
  apply eq_univ_of_card
  rw [visited, card_image_of_injective _ kruppWalk.cell_inj, card_univ, Fintype.card_fin,
    card_cell_two]

theorem krupp_p2 : krupp.p 2 = 0 := by
  rw [krupp, ins_p, krupp_visited, sdiff_self]
  simp [krupp_gap, krupp_gapQ]

theorem krupp_p3 : krupp.p 3 = 8 := by
  rw [krupp, ins_p, krupp_visited, sdiff_self]
  simp [krupp_gap, krupp_gapQ]

end Pca.TriMin
