/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Pca.TriMin.W4b
import Pca.TriMin.Base
import Pca.TriMin.Bound

/-!
# Digon-free arrangements with `⌈4n/3⌉` triangles

Felsner, Roch, Scheucher, *Arrangements of Pseudocircles: On Digons and Triangles*,
https://arxiv.org/abs/2208.12110, Theorem 4: for every `n ≥ 6` there is a digon-free
(intersecting) arrangement of `n` pseudocircles with `⌈4n/3⌉` triangles. Together with the lower
bound `ceil_le_p3_of_digon_free` (Snoeyink–Hershberger, as used in the paper) this gives
`trimin`: for `n ≥ 6` the minimum number of triangles of a digon-free arrangement is `⌈4n/3⌉`.

The construction (`round`): the newest curve `c` of `A = W0.ins` is replaced by a bundle of four
curves, inserted one at a time (`W2`, `W3`, `W4`), with the four twists at the four triangles
along `c` (the pattern `Good`). The intermediate arrangements have `+2`, `+3` and the final one
`+4` triangles, and the fourth curve has the pattern `Good` again. The start is the Krupp
arrangement (8 triangles), where every cell along the newest curve is a triangle; the first round
gives `N_6^Δ` (6 curves, 8 triangles).
-/

open Equiv Finset Pca.Great Pca.Great.InsWalk

namespace Pca.TriMin

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

/-- The cells along the newest curve at the twist positions `s1`, `s2 = K - 1`, `s3`, `s4`
(`s3 < s4 < s1 < s2`): at each position one of the two cells is a triangle. -/
structure Good {D : Type*} [Fintype D] [DecidableEq D] {m : ℕ} {A : Arrangement m D} {K : ℕ}
    (W : InsWalk A K) (s3 s4 s1 : ℕ) : Prop where
  h34 : s3 < s4
  h41 : s4 < s1
  hs : s1 + 2 ≤ K
  p1 : W.psz s1 = 3
  q1 : W.qsz (s1 + 1) ≠ 3
  p2 : W.psz (K - 1) ≠ 3
  q2 : W.qsz 0 = 3
  p3 : W.psz s3 = 3
  q3 : W.qsz (s3 + 1) ≠ 3
  q4 : W.qsz (s4 + 1) = 3
  p4 : W.psz s4 ≠ 3

section Round

variable {D0 : Type*} [Fintype D0] [DecidableEq D0] {m : ℕ} {A0 : Arrangement m D0} {K0 : ℕ}
variable (W0 : InsWalk A0 K0) {s1 : ℕ} (hs : s1 + 2 ≤ K0) {s3 s4 : ℕ} (h34 : s3 < s4)
  (h41 : s4 < s1) (hp2 : W0.ins.p 2 = 0)
include hs h34 h41 hp2

/-- **One round**: the number of triangles after each of the three insertions. -/
theorem round_p3 :
    (W2 W0 hs).ins.p 3 = W0.ins.p 3 + nt (W0.qsz 0) + nt (W0.qsz (s1 + 1)) + nt (W0.psz s1) +
      nt (W0.psz (K0 - 1)) ∧
    (W3 W0 hs (h34.trans h41)).ins.p 3 = (W2 W0 hs).ins.p 3 + nt (W0.qsz (s3 + 1)) +
      nt (W0.psz s3) ∧
    (W4 W0 hs (h34.trans h41) h34 h41).ins.p 3 = (W3 W0 hs (h34.trans h41)).ins.p 3 +
      nt (W0.qsz (s4 + 1)) + nt (W0.psz s4) :=
  ⟨p3_A1 W0 hs hp2, p3_A2 W0 hs (h34.trans h41) hp2, p3_A3 W0 hs (h34.trans h41) h34 h41 hp2⟩

/-- **One round**: the arrangements stay digon-free. -/
theorem round_p2 :
    (W2 W0 hs).ins.p 2 = 0 ∧ (W3 W0 hs (h34.trans h41)).ins.p 2 = 0 ∧
      (W4 W0 hs (h34.trans h41) h34 h41).ins.p 2 = 0 := by
  have h1 := (W2 W0 hs).p2_ins hp2
  have h2 := (W3 W0 hs (h34.trans h41)).p2_ins h1
  exact ⟨h1, h2, (W4 W0 hs (h34.trans h41) h34 h41).p2_ins h2⟩

/-- **One round**: the fourth curve has the pattern `Good` again. -/
theorem round_good :
    Good (W4 W0 hs (h34.trans h41) h34 h41) 2 (s1 + 3 - s4) (K0 + 4 + s3 - s4) where
  h34 := by omega
  h41 := by omega
  hs := by omega
  p1 := W4_psz_s1 W0 hs (h34.trans h41) h34 h41
  q1 := W4_qsz_s1 W0 hs (h34.trans h41) h34 h41
  p2 := W4_psz_s2 W0 hs (h34.trans h41) h34 h41 hp2
  q2 := W4_qsz_s2 W0 hs (h34.trans h41) h34 h41
  p3 := W4_psz_s3 W0 hs (h34.trans h41) h34 h41
  q3 := W4_qsz_s3 W0 hs (h34.trans h41) h34 h41 hp2
  q4 := W4_qsz_s4 W0 hs (h34.trans h41) h34 h41
  p4 := W4_psz_s4 W0 hs (h34.trans h41) h34 h41

end Round

/-- A digon-free arrangement of `n` pseudocircles with `t` triangles exists. -/
def Realizable (n t : ℕ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (A : Arrangement n D), A.p 2 = 0 ∧ A.p 3 = t

/-- A state of the construction: `W.ins` has `m + 1` curves, no digon and `t` triangles, and its
newest curve has the pattern `Good`. -/
structure State (m t : ℕ) where
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  A : Arrangement m D
  K : ℕ
  W : InsWalk A K
  s3 : ℕ
  s4 : ℕ
  s1 : ℕ
  good : Good W s3 s4 s1
  p2 : W.ins.p 2 = 0
  p3 : W.ins.p 3 = t

attribute [instance] State.fin State.dec

theorem State.realizable {m t : ℕ} (S : State m t) : Realizable (m + 1) t :=
  ⟨S.D ⊕ (Fin S.K × Fin 4), inferInstance, inferInstance, S.W.ins, S.p2, S.p3⟩

/-- **The step `n → n + 3`** of the construction, with the arrangements for `n + 1` and
`n + 2` on the way. -/
theorem State.next {m t : ℕ} (S : State m t) :
    Realizable (m + 2) (t + 2) ∧ Realizable (m + 3) (t + 3) ∧ Nonempty (State (m + 3) (t + 4)) := by
  obtain ⟨D, A, K, W, s3, s4, s1, g, hp2, hp3⟩ := S
  obtain ⟨e1, e2, e3⟩ := round_p3 W g.hs g.h34 g.h41 hp2
  obtain ⟨f1, f2, f3⟩ := round_p2 W g.hs g.h34 g.h41 hp2
  have v1 : nt (W.qsz 0) + nt (W.qsz (s1 + 1)) + nt (W.psz s1) + nt (W.psz (K - 1)) = 2 := by
    simp [nt, g.q2, g.q1, g.p1, g.p2]
  have v2 : nt (W.qsz (s3 + 1)) + nt (W.psz s3) = 1 := by simp [nt, g.q3, g.p3]
  have v3 : nt (W.qsz (s4 + 1)) + nt (W.psz s4) = 1 := by simp [nt, g.q4, g.p4]
  refine ⟨⟨_, inferInstance, inferInstance, (W2 W g.hs).ins, f1, by omega⟩,
    ⟨_, inferInstance, inferInstance, (W3 W g.hs (g.h34.trans g.h41)).ins, f2, by omega⟩,
    ⟨⟨_, (W3 W g.hs (g.h34.trans g.h41)).ins, _, W4 W g.hs (g.h34.trans g.h41) g.h34 g.h41,
      _, _, _, round_good W g.hs g.h34 g.h41 hp2, f3, by omega⟩⟩⟩

/-- **The first state**: one round from the Krupp arrangement gives `N_6^Δ` (6 curves, no digon,
8 triangles). -/
theorem state_six : Nonempty (State 5 8) := by
  have hs : 2 + 2 ≤ 2 * 2 := le_rfl
  have h34 : 0 < 1 := Nat.one_pos
  have h41 : 1 < 2 := Nat.one_lt_two
  have hp2 : kruppWalk.ins.p 2 = 0 := krupp_p2
  obtain ⟨e1, e2, e3⟩ := round_p3 kruppWalk hs h34 h41 hp2
  obtain ⟨-, -, f3⟩ := round_p2 kruppWalk hs h34 h41 hp2
  have h3 : kruppWalk.ins.p 3 = 8 := krupp_p3
  simp only [krupp_psz, krupp_qsz, nt, ↓reduceIte, add_zero] at e1 e2 e3
  exact ⟨⟨_, (W3 kruppWalk hs (h34.trans h41)).ins, _,
    W4 kruppWalk hs (h34.trans h41) h34 h41, _, _, _, round_good kruppWalk hs h34 h41 hp2, f3,
    by omega⟩⟩

theorem state_all (k : ℕ) : Nonempty (State (5 + 3 * k) (8 + 4 * k)) := by
  induction k with
  | zero => exact state_six
  | succ k ih =>
    obtain ⟨S⟩ := ih
    obtain ⟨-, -, ⟨S'⟩⟩ := S.next
    exact ⟨by rw [show 5 + 3 * (k + 1) = 5 + 3 * k + 3 by ring,
      show 8 + 4 * (k + 1) = 8 + 4 * k + 4 by ring]; exact S'⟩

theorem Realizable.congr {n n' t t' : ℕ} (hn : n = n') (ht : t = t') (h : Realizable n t) :
    Realizable n' t' := by
  subst hn ht; exact h

/-- **Felsner, Roch, Scheucher, Theorem 4**: for every `n ≥ 6` there is a digon-free arrangement
of `n` pseudocircles with exactly `⌈4n/3⌉ = (4n + 2) / 3` triangles. -/
theorem realizable_ceil {n : ℕ} (hn : 6 ≤ n) : Realizable n ((4 * n + 2) / 3) := by
  obtain ⟨k, r, hr, hnk⟩ : ∃ k r, r < 3 ∧ n = 6 + 3 * k + r :=
    ⟨(n - 6) / 3, (n - 6) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨S⟩ := state_all k
  obtain ⟨h1, h2, -⟩ := S.next
  have h0 := S.realizable
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · exact h0.congr (by omega) (by omega)
  · exact h1.congr (by omega) (by omega)
  · exact h2.congr (by omega) (by omega)

end Pca.TriMin

namespace Pca.Arrangement

/-- **The minimum number of triangles of digon-free arrangements** (Felsner, Roch, Scheucher,
https://arxiv.org/abs/2208.12110, Theorem 4 with the lower bound of Snoeyink–Hershberger): for
`n ≥ 6`, every digon-free arrangement of `n` pseudocircles has at least `⌈4n/3⌉` triangles, and
some digon-free arrangement has exactly `⌈4n/3⌉` triangles (`⌈4n/3⌉ = (4n + 2) / 3`). -/
theorem trimin (n : ℕ) (hn : 6 ≤ n) :
    (∀ (D : Type*) [Fintype D] [DecidableEq D] (A : Arrangement n D),
      A.p 2 = 0 → (4 * n + 2) / 3 ≤ A.p 3) ∧
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (A : Arrangement n D),
      A.p 2 = 0 ∧ A.p 3 = (4 * n + 2) / 3 :=
  ⟨fun _ _ _ A h => A.ceil_le_p3_of_digon_free h, TriMin.realizable_ceil hn⟩

end Pca.Arrangement
