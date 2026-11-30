/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# Rank 3 as a special case of the odd-rank extension theorem

BFS = H. Bergold, S. Felsner, M. Scheucher, *An extension theorem for signotopes*,
https://arxiv.org/abs/2303.04079.

The rank-3 definitions of `SigDefs.lean` (`IsSig`, `IsFliple`, `Extends`) agree with the rank-`r`
definitions of `SigRank.lean` for `r = 3` (`isSig_iff_isSignotope`, `isFliple_iff`,
`extends_iff`), and Levi's extension lemma for 3-signotopes (`Pca.Great.Sig.levi`, proved
separately) follows from BFS Theorem 1.2 (`levi_of_twoExtendable`). In the rank-`r` statement the
fliples `I*` with `I*↓k = I` are existential; they are necessarily the lifts `lift k I`
(`eq_lift_of_pull`).
-/
import Pca.Great.SigRank
import Mathlib.Tactic.FinCases

open Finset Function

namespace Pca.Great.Sig

variable {n : ℕ}

lemma amoc4_iff (a b c d : Bool) : AtMostOneChange [a, b, c, d] ↔
    (a = c → b = a) ∧ (a = d → b = a) ∧ (a = d → c = a) ∧ (b = d → c = b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma erase_four {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset (Fin n)).erase a = {b, c, d} ∧
    ({a, b, c, d} : Finset (Fin n)).erase b = {a, c, d} ∧
    ({a, b, c, d} : Finset (Fin n)).erase c = {a, b, d} ∧
    ({a, b, c, d} : Finset (Fin n)).erase d = {a, b, c} := by
  simp only [Fin.lt_def] at hab hbc hcd
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext v <;> simp only [mem_erase, mem_insert, mem_singleton,
    Fin.ext_iff] <;> constructor <;> intro h <;> omega

lemma card_four {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset (Fin n)).card = 4 := by
  simp only [Fin.lt_def] at hab hbc hcd
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair] <;>
    simp only [mem_insert, mem_singleton, Fin.ext_iff, ne_eq] <;> omega

/-- A 4-subset of `Fin n` is `{a, b, c, d}` with `a < b < c < d`. -/
lemma exists_four {X : Finset (Fin n)} (hX : X.card = 4) :
    ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ X = {a, b, c, d} := by
  let e := X.orderEmbOfFin hX
  refine ⟨e 0, e 1, e 2, e 3, e.lt_iff_lt.2 (by decide), e.lt_iff_lt.2 (by decide),
    e.lt_iff_lt.2 (by decide), ?_⟩
  ext v
  constructor
  · intro hv
    have : v ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hv
    obtain ⟨i, rfl⟩ := this
    fin_cases i <;> simp
  · intro hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact orderEmbOfFin_mem X hX _

/-- The rank-3 definition `IsSig` is the `r = 3` case of the working form `IsSigOrdR`. -/
theorem isSig_iff_isSigOrdR {σ : Finset (Fin n) → Bool} :
    IsSig σ ↔ IsSigOrdR 3 (fun x : Fin n => x.val) σ := by
  constructor
  · intro hσ X hX x hx y hy z hz hxy hyz
    beta_reduce at hxy hyz
    obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := exists_four hX
    obtain ⟨Ea, Eb, Ec, Ed⟩ := erase_four hab hbc hcd
    obtain ⟨t1, t2, t3, t4⟩ := (amoc4_iff _ _ _ _).1 (hσ a b c d hab hbc hcd)
    simp only [Fin.lt_def] at hab hbc hcd
    simp only [mem_insert, mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl <;> first | omega |
      (simp only [Ea, Eb, Ec, Ed]; assumption)
  · intro hσ a b c d hab hbc hcd
    have hX := card_four hab hbc hcd
    obtain ⟨Ea, Eb, Ec, Ed⟩ := erase_four hab hbc hcd
    have m : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d → v ∈ ({a, b, c, d} : Finset (Fin n)) := by
      intro v hv
      simp only [mem_insert, mem_singleton]
      exact hv
    have h := fun u v w hu hv hw (huv : u < v) (hvw : v < w) =>
      hσ _ hX u (m u hu) v (m v hv) w (m w hw) huv hvw
    simp only [Fin.lt_def] at hab hbc hcd h
    refine (amoc4_iff _ _ _ _).2 ⟨?_, ?_, ?_, ?_⟩
    · have := h a b c (by simp) (by simp) (by simp) hab hbc
      rwa [Ea, Eb, Ec] at this
    · have := h a b d (by simp) (by simp) (by simp) hab (by omega)
      rwa [Ea, Eb, Ed] at this
    · have := h a c d (by simp) (by simp) (by simp) (by omega) hcd
      rwa [Ea, Ec, Ed] at this
    · have := h b c d (by simp) (by simp) (by simp) hbc hcd
      rwa [Eb, Ec, Ed] at this

theorem isSig_iff_isSignotope {σ : Finset (Fin n) → Bool} : IsSig σ ↔ IsSignotope 3 σ := by
  rw [isSig_iff_isSigOrdR, isSignotope_iff]

theorem isFliple_iff {σ : Finset (Fin n) → Bool} {F : Finset (Fin n)} :
    IsFliple σ F ↔ IsFlipleR 3 σ F := by
  simp only [IsFliple, IsFlipleR, isSig_iff_isSignotope]

theorem extends_iff {σ' : Finset (Fin (n + 1)) → Bool} {k : Fin (n + 1)}
    {σ : Finset (Fin n) → Bool} : Extends σ' k σ ↔ ExtendsR 3 σ' k σ := by
  rw [extendsR_iff_del]
  rfl

/-- An `r`-set `I'` with `I'↓k = I` for an `(r-1)`-set `I` contains `k`, so it is the lift. -/
lemma eq_lift_of_pull {r : ℕ} {k : Fin (n + 1)} {I : Finset (Fin n)} {I' : Finset (Fin (n + 1))}
    (hI : I.card + 1 = r) (hI' : I'.card = r) (h : pull k I' = I) : I' = lift k I := by
  subst h
  have hk : k ∈ I' := by
    by_contra hk
    have := card_pull_of_not_mem hk
    omega
  exact eq_lift_pull hk

/-- Levi's extension lemma for 3-signotopes (`levi`) as the case `r = 3` of BFS Theorem 1.2. -/
theorem levi_of_twoExtendable (σ : Finset (Fin n) → Bool) (hσ : IsSig σ) (I J : Finset (Fin n))
    (hI : I.card = 2) (hJ : J.card = 2) (hIJ : Disjoint I J) :
    ∃ (k : Fin (n + 1)) (σ' : Finset (Fin (n + 1)) → Bool), IsSig σ' ∧ Extends σ' k σ ∧
      IsFliple σ' (lift k I) ∧ IsFliple σ' (lift k J) := by
  obtain ⟨k, σ', hs, hext, I', J', hfI, hfJ, hpI, hpJ⟩ :=
    twoExtendable_of_odd (r := 3) ⟨1, rfl⟩ le_rfl σ (isSig_iff_isSignotope.1 hσ) I J hI hJ hIJ
  rw [eq_lift_of_pull (by omega) hfI.1 hpI] at hfI
  rw [eq_lift_of_pull (by omega) hfJ.1 hpJ] at hfJ
  exact ⟨k, σ', isSig_iff_isSignotope.2 hs, extends_iff.2 hext, isFliple_iff.2 hfI,
    isFliple_iff.2 hfJ⟩

end Pca.Great.Sig
