/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Warren's bound (Oleĭnik–Petrovskiĭ, Milnor, Thom, Warren)

Statement only, proof `sorry` (not formalized yet, not in Mathlib). Needed for the upper bound on
the number of order types (arXiv:2007.15334, Goodman–Pollack).

H. E. Warren, *Lower bounds for approximation by nonlinear manifolds*, Trans. Amer. Math. Soc. 133
(1968), 167-178, Theorem 3: for `m ≥ d` real polynomials of degree at most `D ≥ 1` in `d` variables,
the set where none of them vanishes has at most `(4 e D m / d)^d` connected components.
-/

open MvPolynomial

namespace OrderTypes

/-- **Warren's bound.** TODO: proof. -/
theorem warren_bound {d m D : ℕ} (hd : 1 ≤ d) (hm : d ≤ m) (hD : 1 ≤ D) (P : Fin m → MvPolynomial (Fin d) ℝ)
    (hP : ∀ i, (P i).totalDegree ≤ D) :
    let S := {x : Fin d → ℝ | ∀ i, eval x (P i) ≠ 0}
    Finite (ConnectedComponents S) ∧
      (Nat.card (ConnectedComponents S) : ℝ) ≤ (4 * Real.exp 1 * D * m / d) ^ d := by
  sorry

end OrderTypes
