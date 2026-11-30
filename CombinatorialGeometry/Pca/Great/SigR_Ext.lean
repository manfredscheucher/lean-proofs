/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# Extension of a rotated `r`-signotope by a new last element (BFS Proposition 3.1, Lemma 3.5)

BFS = H. Bergold, S. Felsner, M. Scheucher, *An extension theorem for signotopes*,
https://arxiv.org/abs/2303.04079.

Rank-`r` version of `Pca/Great/Sig_Ext.lean`, whose (rank independent) extension `ext k σ g` is
reused: the new element is `k : Fin (n + 1)`, after `k + 1` rotations it is the last element, the
signs there are those of `σ_rot(k)` on old sets and `g P` on `P ∪ {k}` (`extT`). Deleting `k`
gives `σ` (`del_ext`, BFS Lemma 3.5), and changing `g M` changes exactly the sign of `M ∪ {k}`
(`ext_update`, BFS Lemma 2.2). Here: the signotope part for rank `r`.
-/
import Pca.Great.Sig_Ext
import Pca.Great.SigR_Twist

open Finset Function

namespace Pca.Great.Sig

variable {n r : ℕ}

lemma pull_erase_succAbove (k : Fin (n + 1)) (X : Finset (Fin (n + 1))) (w : Fin n) :
    pull k (X.erase (k.succAbove w)) = (pull k X).erase w := by
  ext y
  simp [mem_erase]

lemma pull_erase_self (k : Fin (n + 1)) (X : Finset (Fin (n + 1))) :
    pull k (X.erase k) = pull k X := by
  ext y
  simp [mem_erase, Fin.succAbove_ne]

lemma map_pull {k : Fin (n + 1)} {X : Finset (Fin (n + 1))} (hk : k ∉ X) :
    (pull k X).map k.succAboveEmb = X := by
  ext x
  by_cases hx : x = k
  · subst hx
    simp [hk, Fin.succAbove_ne]
  · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hx
    simp

lemma card_pull_of_not_mem {k : Fin (n + 1)} {X : Finset (Fin (n + 1))} (hk : k ∉ X) :
    (pull k X).card = X.card := by
  conv_rhs => rw [← map_pull hk]
  rw [card_map]

lemma card_pull_of_mem {k : Fin (n + 1)} {X : Finset (Fin (n + 1))} (hk : k ∈ X) :
    (pull k X).card + 1 = X.card := by
  conv_rhs => rw [eq_lift_pull hk]
  rw [lift, card_insert_of_notMem (by simp [Fin.succAbove_ne]), card_map]

/-- BFS Proposition 3.1 (signotope part), after `k` rotations: the extension by a new last element
is an `r`-signotope if the signs `g` satisfy the packet condition with the new element. -/
theorem isSigOrdR_extT (k : Fin (n + 1)) {τ g : Finset (Fin n) → Bool}
    (hτ : IsSigOrdR r (key n k.val) τ) (hg : ValidExtR r (key n k.val) τ g) :
    IsSigOrdR r (key (n + 1) (k.val + 1)) (extT k τ g) := by
  intro X hX x hx y hy z hz hxy hyz
  have hl := isLast_key_ext k
  have nk : ∀ w, key (n + 1) (k.val + 1) w < key (n + 1) (k.val + 1) z → w ≠ k := by
    rintro w hw rfl
    exact absurd (hl z (ne_of_key_lt hw).symm) (by omega)
  obtain ⟨x₀, rfl⟩ := Fin.exists_succAbove_eq (nk x (hxy.trans hyz))
  obtain ⟨y₀, rfl⟩ := Fin.exists_succAbove_eq (nk _ hyz)
  rw [key_succAbove, key_succAbove] at hxy
  rw [mem_pull.symm] at hx hy
  have ee : ∀ w : Fin n, extT k τ g (X.erase (k.succAbove w)) =
      if k ∈ X then g ((pull k X).erase w) else τ ((pull k X).erase w) := fun w => by
    simp [extT, mem_erase, pull_erase_succAbove]
  by_cases hzk : z = k
  · subst hzk
    have hP : (pull z X).card = r := by have := card_pull_of_mem hz; omega
    have := (hg _ hP x₀ hx y₀ hy (by omega)).1
    rw [ee, ee, if_pos hz, if_pos hz]
    simpa [extT, pull_erase_self] using this
  · obtain ⟨z₀, rfl⟩ := Fin.exists_succAbove_eq hzk
    rw [key_succAbove, key_succAbove] at hyz
    rw [mem_pull.symm] at hz
    rw [ee, ee, ee]
    by_cases hk : k ∈ X
    · have hP : (pull k X).card = r := by have := card_pull_of_mem hk; omega
      rw [if_pos hk, if_pos hk, if_pos hk]
      exact (hg _ hP x₀ hx y₀ hy (by omega)).2 z₀ hz (by omega)
    · rw [if_neg hk, if_neg hk, if_neg hk]
      exact hτ _ (by rw [card_pull_of_not_mem hk, hX]) x₀ hx y₀ hy z₀ hz (by omega) (by omega)

/-- The extension is an `r`-signotope for odd `r` (BFS Proposition 3.1 and Lemma 2.1). -/
theorem isSigOrdR_ext (hr : Odd r) {σ g : Finset (Fin n) → Bool}
    (hσ : IsSigOrdR r (fun x : Fin n => x.val) σ) (k : Fin (n + 1))
    (hg : ValidExtR r (key n k.val) (twist k.val σ) g) :
    IsSigOrdR r (fun x : Fin (n + 1) => x.val) (ext k σ g) := by
  apply isSigOrdR_of_twist hr (j := k.val + 1) (by omega)
  rw [ext, twist_twist]
  exact isSigOrdR_extT k (isSigOrdR_twist hσ k.val (by omega)) hg

end Pca.Great.Sig
