/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# FROS Theorem 1 for `n ≤ 7`

FROS = Y. Alves Radtke, S. Felsner, J. Obenaus, S. Roch, M. Scheucher, B. Vogtenhuber, *Flip Graph
Connectivity for Arrangements of Pseudolines and Pseudocircles*, https://arxiv.org/abs/2310.19711.

FROS Theorem 1: "For `n ≤ 7` and `n ≥ 24`, the triangle flip graph `F_n` on marked arrangements of
`n` pseudolines is `(n−2)`-connected." This file proves the case `n ≤ 7` (`thm1_le_seven`).

FROS section 3.2.1: for `n ≤ 7` all arrangements are realizable [28] (`stretchable_le_seven`,
proved from the catalog axiom `OrientedMatroids.finschi_rank3_complete`), so `F_n = FL_n`, and
FROS Proposition 2 applies. The combinatorial part
of the proof of Proposition 2: "After deleting `n−3` arrangements in this graph, each of `F_Λ` and
`F_Λ'` is still connected, by Corollary 11 [axiom `fz_balinski`]. They also share at least one
shellable arrangement `S`, by Lemma 9 [`shellable_realizes`]." The continuous-motion part of
Proposition 2 is not needed.

Here one fixed shellable vertex outside the deleted set serves all `F_Λ` at once. The shellable
signotopes `stair m` (`σ(a,b,c) = +` iff `a < m`, `m ≤ n - 2`) are `n - 1` distinct vertices, so
one of them survives the deletion of `n - 3` vertices, and `F_n` has more than `n - 2` vertices.
-/
import Pca.FlipGraph.PL.Axioms
import Pca.FlipGraph.PL.Shell
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi

open Finset Function Pca.Great.Sig

namespace Pca.FlipGraph.PL

variable {n : ℕ}

instance : Finite (Sigs n) := by unfold Sigs; infer_instance

/-- The shellable signotope with `σ(a,b,c) = +` iff `a < m` (lines `0, …, m-1` inserted below
all crossings, the others above, in the shelling order `0, 1, …, n-1`). -/
def stair (m : ℕ) (T : Finset (Fin n)) : Bool := decide (T.card = 3 ∧ ∃ x ∈ T, x.val < m)

lemma stair_triple (m : ℕ) {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    stair m {a, b, c} = decide (a.val < m) := by
  have hab' := Fin.lt_def.1 hab
  have hbc' := Fin.lt_def.1 hbc
  unfold stair
  rw [card_eq_three.2 ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩]
  simp only [true_and, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
  congr 1
  apply propext
  constructor
  · rintro (h | h | h) <;> omega
  · exact Or.inl

lemma isSig_stair (m : ℕ) : IsSig (stair (n := n) m) := by
  intro x₁ x₂ x₃ x₄ h12 h23 h34
  rw [stair_triple m h23 h34, stair_triple m (h12.trans h23) h34,
    stair_triple m h12 (h23.trans h34), stair_triple m h12 h23]
  cases decide (x₂.val < m) <;> cases decide (x₁.val < m) <;> decide

lemma isShellable_stair (m : ℕ) : IsShellable (stair (n := n) m) := by
  refine ⟨Fin.val, fun i => decide (i.val < m), Fin.val_injective, fun a b c hab hbc => ?_⟩
  rw [stair_triple m hab hbc]
  unfold shellSign
  rw [if_pos ⟨hab, hab.trans hbc⟩]

/-- `stair m` as a vertex of `F_n`. -/
def stairV (m : ℕ) : Sigs n :=
  ⟨stair m, isSig_stair m, fun X hX => by simp [stair, hX]⟩

lemma stairV_injOn : Set.InjOn (stairV (n := n)) {m | m + 2 ≤ n} := by
  intro m hm m' hm' h
  simp only [Set.mem_ofPred_eq] at hm hm'
  by_contra hne
  have key : ∀ m m' : ℕ, m + 2 ≤ n → m' + 2 ≤ n → m < m' → stairV (n := n) m ≠ stairV m' := by
    intro m m' hm hm' hlt h
    have h1 : (⟨m, by omega⟩ : Fin n) < ⟨m + 1, by omega⟩ := Fin.mk_lt_mk.2 (by omega)
    have h2 : (⟨m + 1, by omega⟩ : Fin n) < ⟨m + 2, by omega⟩ := Fin.mk_lt_mk.2 (by omega)
    have := congrFun (congrArg Subtype.val h) {⟨m, by omega⟩, ⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩}
    simp only [stairV, stair_triple _ h1 h2] at this
    simp [hlt] at this
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key m m' hm hm' hlt h
  · exact key m' m hm' hm hlt h.symm

/-- `F_n` has more than `n - 2` vertices. -/
lemma sub_two_lt_card : n - 2 < Nat.card (Sigs n) := by
  have h1 : n - 1 ≤ Nat.card (Sigs n) := by
    have := Nat.card_le_card_of_injective (fun i : Fin (n - 1) => stairV (n := n) i.val)
      (fun i j h => Fin.ext (stairV_injOn (by simp; omega) (by simp; omega) h))
    simpa using this
  have : Nonempty (Sigs n) := ⟨stairV 0⟩
  have h2 : 0 < Nat.card (Sigs n) := Nat.card_pos
  omega

/-- Some `stair m` with `m ≤ n - 2` avoids a set of fewer than `n - 1` vertices. -/
lemma exists_stair_notMem (U : Finset (Sigs n)) (hU : U.card < n - 1) :
    ∃ m, m + 2 ≤ n ∧ stairV m ∉ U := by
  classical
  by_contra h
  push Not at h
  have hsub : (range (n - 1)).image stairV ⊆ U := by
    intro σ hσ
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hσ
    exact h m (by simp at hm; omega)
  have := card_le_card hsub
  rw [card_image_of_injOn (fun m hm m' hm' => stairV_injOn (by simp at hm ⊢; omega)
    (by simp at hm' ⊢; omega)), card_range] at this
  omega

lemma notMem_of_compl {α : Type*} {U : Finset α} (x : ↥((↑U : Set α)ᶜ)) : x.1 ∉ U := by
  have := x.2
  rwa [Set.mem_compl_iff, mem_coe] at this

lemma notMem_subtype {U : Finset (Sigs n)} {L : Set (Sigs n)} [DecidablePred (· ∈ L)] {x : L}
    (h : x.1 ∉ U) : x ∉ U.subtype (· ∈ L) := fun h' => h (mem_subtype.1 h')

/-- **FROS Theorem 1, case `n ≤ 7`**: the triangle flip graph `F_n` on marked arrangements of `n`
pseudolines is `(n - 2)`-connected. Uses the axioms `fz_balinski` and (through
`stretchable_le_seven`) `OrientedMatroids.finschi_rank3_complete`. -/
theorem thm1_le_seven (hn : n ≤ 7) : IsKConnected (flipGraph n) (n - 2) := by
  classical
  refine ⟨sub_two_lt_card, fun U hU => ?_⟩
  obtain ⟨m, hm, hmU⟩ := exists_stair_notMem U (by omega)
  let S : ↥((↑U : Set (Sigs n))ᶜ) := ⟨stairV m, by rw [Set.mem_compl_iff, mem_coe]; exact hmU⟩
  -- every vertex outside `U` reaches `S`
  have reach : ∀ x : ↥((↑U : Set (Sigs n))ᶜ),
      ((flipGraph n).induce ((↑U : Set (Sigs n))ᶜ)).Reachable x S := by
    intro x
    obtain ⟨s, t, hr⟩ := stretchable_le_seven hn x.1
    have hxL : x.1 ∈ lineSigs s := ⟨t, hr⟩
    have hSL : stairV m ∈ lineSigs s := shellable_realizes (isShellable_stair m) hr.1
    obtain ⟨-, hc⟩ := fz_balinski s hr.1
    let U' : Finset (lineSigs s) := U.subtype (· ∈ lineSigs s)
    have hU' : U'.card < n - 2 := by
      rw [card_subtype]; exact lt_of_le_of_lt (card_filter_le _ _) hU
    have hconn := hc U' hU'
    let x' : ↥((↑U' : Set (lineSigs s))ᶜ) := ⟨⟨x.1, hxL⟩, by
      rw [Set.mem_compl_iff, mem_coe]; exact notMem_subtype (notMem_of_compl x)⟩
    let S' : ↥((↑U' : Set (lineSigs s))ᶜ) := ⟨⟨stairV m, hSL⟩, by
      rw [Set.mem_compl_iff, mem_coe]; exact notMem_subtype hmU⟩
    let f : ((flipGraph n).induce (lineSigs s)).induce ((↑U' : Set (lineSigs s))ᶜ) →g
        (flipGraph n).induce ((↑U : Set (Sigs n))ᶜ) :=
      ⟨fun v => ⟨v.1.1, by
        rw [Set.mem_compl_iff, mem_coe]; exact fun h => notMem_of_compl v (mem_subtype.2 h)⟩,
        fun h => h⟩
    exact (hconn.preconnected x' S').map f
  have : Nonempty ↥((↑U : Set (Sigs n))ᶜ) := ⟨S⟩
  exact (SimpleGraph.connected_iff _).2 ⟨fun x y => (reach x).trans (reach y).symm, inferInstance⟩

end Pca.FlipGraph.PL
