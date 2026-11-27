/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Pca.TriMin.Api

/-!
# Walks given by natural indices; walks along a newly inserted curve

Helpers for the walks of the bundle construction (Felsner, Roch, Scheucher, *Arrangements of
Pseudocircles: On Digons and Triangles*, https://arxiv.org/abs/2208.12110, Theorem 4):

* `adj_of_nat`: the adjacency condition of a walk `i ↦ f i.val`, checked on natural indices,
* `twice_of_lift`: a walk in `W.ins` that crosses, up to two crossings with the new curve, the
  curves crossed by `W` (via an injection of the indices) crosses every curve twice,
* `gap_two_of_Tn`, `qsz_of_Tn`: a walk that crosses the old darts `Tn k`, `Tn (k + 1)` of `W`
  consecutively (it runs along the new curve of `W` on the side of the old darts) cuts off a
  quadrilateral, and the other piece has the size of the cell left of the new curve.
-/

open Equiv Finset

namespace Pca.Great.InsWalk

variable {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}

theorem finRotate_val {K : ℕ} (i : Fin K) :
    ((finRotate K i : Fin K) : ℕ) = if i.val + 1 = K then 0 else i.val + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by have := i.isLt; omega⟩
  rw [coe_finRotate]
  by_cases h : i = Fin.last m
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'; exact h (Fin.ext (by simp; omega))

/-- The adjacency condition of a walk given on natural indices. -/
theorem adj_of_nat (A : Arrangement n D) {K : ℕ} (hK : 0 < K) (f : ℕ → D)
    (h : ∀ j, j + 1 < K → A.cellOf (A.α (f j)) = A.cellOf (f (j + 1)))
    (h0 : A.cellOf (A.α (f (K - 1))) = A.cellOf (f 0)) (i : Fin K) :
    A.cellOf (A.α (f i.val)) = A.cellOf (f (finRotate K i).val) := by
  rw [finRotate_val]
  split_ifs with hi
  · rw [show i.val = K - 1 by omega]; exact h0
  · exact h _ (by have := i.isLt; omega)

variable {A : Arrangement n D} {K : ℕ} (W : InsWalk A K)

/-- **Every curve is crossed twice** by a walk in `W.ins` whose crossed curves are those of `W`
(lifted, via an injection `ι` of the indices) and the new curve at two further indices. -/
theorem twice_of_lift {K' : ℕ} (f : Fin K' → D ⊕ (Fin K × Fin 4)) (ι : Fin K → Fin K')
    (hι : Function.Injective ι)
    (hcur : ∀ i, W.ins.curve (f (ι i)) = Fin.castSucc (A.curve (W.t i)))
    (a b : Fin K') (hab : a ≠ b) (ha : W.ins.curve (f a) = Fin.last n)
    (hb : W.ins.curve (f b) = Fin.last n) (hrange : ∀ j, j ≠ a → j ≠ b → ∃ i, ι i = j)
    (e : Fin (n + 1)) : (univ.filter fun j => W.ins.curve (f j) = e).card = 2 := by
  have hnot : ∀ i, ι i ≠ a ∧ ι i ≠ b := fun i => ⟨fun h => by
    have := hcur i; rw [h, ha] at this; exact Fin.castSucc_ne_last _ this.symm, fun h => by
    have := hcur i; rw [h, hb] at this; exact Fin.castSucc_ne_last _ this.symm⟩
  induction e using Fin.lastCases with
  | last =>
    have : (univ.filter fun j => W.ins.curve (f j) = Fin.last n) = {a, b} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hj
        by_contra hne
        push Not at hne
        obtain ⟨i, rfl⟩ := hrange j hne.1 hne.2
        rw [hcur] at hj; exact Fin.castSucc_ne_last _ hj
      · rintro (rfl | rfl); exacts [ha, hb]
    rw [this, card_pair hab]
  | cast e0 =>
    rw [← W.twice e0]
    symm
    refine card_bij (fun i _ => ι i) ?_ (fun i _ j _ h => hι h) ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      rw [hcur, hi]
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      have hja : j ≠ a := fun h => by rw [h, ha] at hj; exact Fin.castSucc_ne_last _ hj.symm
      have hjb : j ≠ b := fun h => by rw [h, hb] at hj; exact Fin.castSucc_ne_last _ hj.symm
      obtain ⟨i, rfl⟩ := hrange j hja hjb
      refine ⟨i, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [hcur] at hj
      exact Fin.castSucc_injective _ hj

/-! ## Distinctness of the named darts -/

theorem fk_eq {a b : ℕ} (h : W.fk a = W.fk b) (ha : a < K) (hb : b < K) : a = b :=
  (W.fk_inj ha hb).1 h

theorem Tn_inj {a b : ℕ} (ha : a < K) (hb : b < K) : W.Tn a = W.Tn b ↔ a = b := by
  rw [Tn, Tn, Sum.inl.injEq, W.t_inj.eq_iff, W.fk_inj ha hb]

theorem Sn_inj {a b : ℕ} (ha : a < K) (hb : b < K) : W.Sn a = W.Sn b ↔ a = b := by
  rw [Sn, Sn, Sum.inl.injEq, (W.αt_inj).eq_iff, W.fk_inj ha hb]

theorem Tn_ne_Sn (a b : ℕ) : W.Tn a ≠ W.Sn b := by
  rw [Tn, Sn, Ne, Sum.inl.injEq]; exact W.t_ne_α _ _

theorem inr_inj {a b : ℕ} (ha : a < K) (hb : b < K) (r r' : Fin 4) :
    (Sum.inr (W.fk a, r) : D ⊕ (Fin K × Fin 4)) = .inr (W.fk b, r') ↔ a = b ∧ r = r' := by
  rw [Sum.inr.injEq, Prod.mk.injEq, W.fk_inj ha hb]

/-! ## More cells of `W.ins` -/

theorem Qn_K : W.Qn K = W.Qn 0 := by rw [Qn, Qn, W.fk_K]
theorem Vn_K : W.Vn K = W.Vn 0 := by rw [Vn, Vn, W.fk_K]
theorem Pn_K : W.Pn K = W.Pn 0 := by rw [Pn, Pn, W.fk_K]

theorem cellOf_Vn_succ (k : ℕ) : W.ins.cellOf (W.Vn (k + 1)) = W.ins.cellOf (W.Pn k) := by
  rw [← W.ins.cellOf_φ (W.Pn k), W.φ_Pn]

theorem cellOf_Un (k : ℕ) : W.ins.cellOf (W.Un k) = W.ins.cellOf (W.Qn (k + 1)) := by
  rw [← W.ins.cellOf_φ (W.Qn (k + 1)), W.φ_Qn]

theorem cellOf_Sn (k : ℕ) : W.ins.cellOf (W.Sn k) = W.ins.cellOf (W.Pn k) := by
  rw [← W.ins.cellOf_φ (W.Sn k), W.φ_Sn]

theorem cellOf_inl_φt (k : ℕ) :
    W.ins.cellOf (.inl (A.φ (W.t (W.fk (k + 1))))) = W.ins.cellOf (W.Pn k) := by
  rw [← W.φ_Vn, W.ins.cellOf_φ, W.cellOf_Vn_succ]

theorem Λ_inl_φt (k : ℕ) : W.Λ (.inl (A.φ (W.t (W.fk (k + 1))))) = .inr (W.fk k) := by
  rw [← W.Λ_Pn]; exact (W.cellOf_eq_iff_Λ).1 (W.cellOf_inl_φt k)

theorem Λ_Vn_zero : W.Λ (W.Vn 0) = .inr (W.fk (K - 1)) := by
  have := W.three_le
  have h := W.Λ_Vn (K - 1)
  rw [show K - 1 + 1 = K by omega, W.Vn_K] at h
  exact h

/-! ## Running along the new curve on the side of the old darts -/

variable {K' : ℕ} (W' : InsWalk W.ins K')

theorem unvisited_of_Λ {x : D ⊕ (Fin K × Fin 4)} (h : ∀ i, W.Λ x ≠ W.Λ (W'.t i)) :
    W'.Unvisited x := fun i hi => h i ((W.cellOf_eq_iff_Λ).1 hi)

theorem gap_two_of_Tn {i : Fin K'} {k : ℕ} (h1 : W'.t i = W.Tn k)
    (h2 : W'.t (W'.nx i) = W.Tn (k + 1)) : W'.gap i = 2 := by
  apply W'.gap_eq_two
  · rw [h1, h2, W.φ_Tn, W.α_Tn]; simp [Qn, Un]
  · rw [h1, h2, W.φ_Tn, W.φ_Qn, W.α_Tn]

/-- The size of the cell left of the new curve at the crossing `k`. -/
noncomputable def qsz (k : ℕ) : ℕ := (W.ins.cellOf (W.Qn k)).size

/-- The size of the cell right of the new curve at the crossing `k`. -/
noncomputable def psz (k : ℕ) : ℕ := (W.ins.cellOf (W.Pn k)).size

theorem qsz_eq (k : ℕ) : W.qsz k = W.gapQ (W.fk k) + 2 := W.size_q _
theorem psz_eq (k : ℕ) : W.psz k = W.gap (W.fk k) + 2 := W.size_p _

theorem cellOf_Tn (k : ℕ) : W.ins.cellOf (W.Tn k) = W.ins.cellOf (W.Qn k) := by
  rw [← W.ins.cellOf_φ (W.Tn k), W.φ_Tn]

/-- Along the old darts the cells left of the new curve keep their size. -/
theorem qsz_of_Tn {i : Fin K'} {k : ℕ} (h1 : W'.t i = W.Tn k)
    (h2 : W'.t (W'.nx i) = W.Tn (k + 1)) : W'.qsz (i.val + 1) = W.qsz (k + 1) := by
  have hs := W'.gap_add_gapQ i
  rw [gap_two_of_Tn W W' h1 h2, h2, cellOf_Tn] at hs
  rw [qsz_eq, ← W'.nx_fk, W'.fk_fin]
  unfold qsz
  omega

end Pca.Great.InsWalk
