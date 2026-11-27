/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# The triangle flip graph of pseudoline arrangements (signotope model)

FROS = Y. Alves Radtke, S. Felsner, J. Obenaus, S. Roch, M. Scheucher, B. Vogtenhuber, *Flip Graph
Connectivity for Arrangements of Pseudolines and Pseudocircles*, https://arxiv.org/abs/2310.19711.

FROS section 1: "The flip graph `G^3_n` of 3-signotopes is the triangle flip graph of arrangements
of `n` pseudolines." Marked arrangements of `n` pseudolines up to isomorphism correspond to
3-signotopes on `[n]` (Felsner-Weil), triangles to fliples. So `F_n` is modelled here as the graph
on 3-signotopes (`Pca.Great.Sig.IsSig`) in which two signotopes are adjacent if they differ on
exactly one 3-subset. The correspondence itself is not formalized.

* `Sigs n`: 3-signotopes on `Fin n`, normalized to `false` off the 3-subsets.
* `flipGraph n`: the flip graph `F_n`.
* `IsKConnected G k`: more than `k` vertices, and connected after removing fewer than `k` vertices.
* `Realizes s t σ`: the lines `y = s i * x + t i` (slopes increasing) realize `σ`.
  `lineSigs s` is the vertex set of `F_Λ` (FROS section 3) for the slope vector `Λ = s`.
* `IsShellable σ` (FROS section 2): there is a shelling order in which every element is extreme
  among the elements after it.
-/
import Pca.Great.SigDefs
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite

open Finset Function Pca.Great.Sig

namespace Pca.FlipGraph.PL

variable {n : ℕ}

/-- The 3-signotopes on `Fin n` (vertices of `F_n`), with value `false` on all sets that are not
3-subsets (`IsSig` ignores those values). -/
def Sigs (n : ℕ) : Type := {σ : Finset (Fin n) → Bool // IsSig σ ∧ ∀ X, X.card ≠ 3 → σ X = false}

/-- The **triangle flip graph** `F_n` (FROS): a flip changes the sign of one 3-subset. -/
def flipGraph (n : ℕ) : SimpleGraph (Sigs n) where
  Adj σ τ := ∃ F : Finset (Fin n), F.card = 3 ∧ τ.1 = update σ.1 F (!σ.1 F)
  symm := ⟨fun σ τ ⟨F, hF, h⟩ => by
    refine ⟨F, hF, ?_⟩
    rw [h, update_idem, update_self, Bool.not_not, update_eq_self]⟩
  loopless := ⟨fun σ ⟨F, _, h⟩ => by
    have := congrFun h F
    rw [update_self] at this
    cases hσ : σ.1 F <;> simp [hσ] at this⟩

/-- `G` is **`k`-connected**: it has more than `k` vertices and removing any set of fewer than `k`
vertices leaves a connected graph. -/
def IsKConnected {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Nat.card V ∧ ∀ U : Finset V, U.card < k → (G.induce (↑U : Set V)ᶜ).Connected

/-- The `x`-coordinate of the crossing of the lines `i` and `j`, for the lines
`y = s i * x + t i`. -/
noncomputable def crossX (s t : Fin n → ℝ) (i j : Fin n) : ℝ := (t j - t i) / (s i - s j)

/-- The lines `y = s i * x + t i` **realize** `σ`: the slopes increase (so line `0` is the top one
on the left, as in `Pca.Great.Sig.IsSig`; the marked cell is the top cell), no three lines pass
through a point, and for `a < b < c` the sign `σ(a,b,c)` is `+` iff the crossing of `a` and `c`
lies below `b`. -/
def Realizes (s t : Fin n → ℝ) (σ : Finset (Fin n) → Bool) : Prop :=
  StrictMono s ∧ ∀ a b c : Fin n, a < b → b < c →
    s a * crossX s t a c + t a ≠ s b * crossX s t a c + t b ∧
    σ {a, b, c} = decide (s a * crossX s t a c + t a < s b * crossX s t a c + t b)

/-- The vertex set `A_Λ` of `F_Λ` (FROS section 3): the signotopes realized by lines with the slopes
`s`. -/
def lineSigs (s : Fin n → ℝ) : Set (Sigs n) := {σ | ∃ t, Realizes s t σ.1}

/-- The sign of `{a, b, c}` (`a < b < c`) in a shellable arrangement with shelling key `p` and
directions `ε`: the `p`-first element `e` of the triple is extreme among the later elements, with
all their crossings above `e` if `ε e`, below otherwise. This gives `σ = ε e` if `e` is `a` or `c`,
and `σ = !ε e` if `e` is the middle element `b` (`σ(a,b,c) = +` iff the crossing of `a, c` is below
`b`, iff the crossing of `b, c` is above `a`, iff the crossing of `a, b` is above `c`). -/
def shellSign (p : Fin n → ℕ) (ε : Fin n → Bool) (a b c : Fin n) : Bool :=
  if p a < p b ∧ p a < p c then ε a else if p b < p c then !ε b else ε c

/-- `σ` is **shellable** (FROS section 2: an arrangement is shellable if it has an extreme line `ℓ`
and `A - ℓ` is shellable): there is a shelling order, given by an injective key `p`, such that
every element is extreme among the elements after it. -/
def IsShellable (σ : Finset (Fin n) → Bool) : Prop :=
  ∃ (p : Fin n → ℕ) (ε : Fin n → Bool), Injective p ∧
    ∀ a b c : Fin n, a < b → b < c → σ {a, b, c} = shellSign p ε a b c

end Pca.FlipGraph.PL
