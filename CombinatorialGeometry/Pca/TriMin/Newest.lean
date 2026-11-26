/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Pca.TriMin.InsSize

/-!
# The cells along a newly inserted curve are pairwise distinct

The new curve of `W.ins` runs along the darts `p i = inr (i, 2)`. The cell right of `p i` has the
label `inr i` and the cell left of it the label `inl (cellOf (t (i + 1)))`, so the cells on each
side of the new curve are pairwise distinct. This is what makes walks along the newest curve
valid insertion walks.
-/

open Equiv Finset

namespace Pca.Great.InsWalk

variable {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
variable {A : Arrangement n D} {K : ℕ} (W : InsWalk A K)

theorem cellOf_p_injective :
    Function.Injective fun i : Fin K => W.ins.cellOf (.inr (i, 2)) := by
  intro i j h
  have := congrArg W.cellLabel h
  simpa [cellLabel_mk, Λ_p] using this

theorem cellOf_αp_injective :
    Function.Injective fun i : Fin K => W.ins.cellOf (W.ins.α (.inr (i, 2))) := by
  intro i j h
  have := congrArg W.cellLabel h
  simp only [ins_α, α'_apply, αfun_p, cellLabel_mk, Λ_q, Sum.inl.injEq] at this
  exact (finRotate K).injective (W.cell_inj this)

theorem cellOf_p_ne_αp (i j : Fin K) :
    W.ins.cellOf (.inr (i, 2)) ≠ W.ins.cellOf (W.ins.α (.inr (j, 2))) := by
  intro h
  have := congrArg W.cellLabel h
  simp [cellLabel_mk, Λ_p, ins_α, α'_apply, αfun_p, Λ_q] at this

end Pca.Great.InsWalk
