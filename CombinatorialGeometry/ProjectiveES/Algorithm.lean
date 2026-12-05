/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ProjectiveES.Chart
import ConvexCount.Incremental

/-!
# Counting projective k-gons and k-holes (Section 9 of the paper, corrected)

The algorithm of Theorem 9 (gons and holes; islands are not treated): for each ordered pair `s ≠ t`
and each sign `τ` of `t`, run the algorithm of Mitchell, Rote, Sundaram and Woeginger
(`ConvexCount`) in the *edge chart* `(s, t, τ)` with the first edge fixed to `s t` ("in the initial
phase we only count 3-gons of the form `s, t, p`"), sum over all charts and divide by `k`.

The edge chart is given to `ConvexCount` as an oracle (`chartOracle`): the orientation is the
chirotope reoriented by the signs `csg` (`s` positive, `t` with sign `τ`, every other point `i`
with sign `τ χ(s, t, i)`, so that it lies to the left of `s → t`), and every point other than `s`
lies above `s`. Only the chirotope is used, so the algorithm runs on any (computable) chirotope.

Deviation from the paper: the paper uses, for each unordered pair `{s, t}`, only the two planes
obtained by removing a line parallel to `st` close to it. A projective gon whose edge between
`s` and `t` passes through the point at infinity of the line `st` is a convex gon in neither of
these planes (both removed lines pass through that point), so it is missed; e.g. three points
determine four projective triangles, but only two of them are found per pair. Here the charts
`(s, t, τ)` and `(t, s, τ)` with `τ = ±` give four charts per pair (two for each of the two
projective segments between `s` and `t`); each projective gon is found once per vertex `s`
(with `t` its successor, the next vertex counterclockwise in the chart), so `k` times in total.

* `edgeCount`, `edgeCountEmpty`: the tabulated recursion (`ConvexCount.Oracle.table`) in one
  chart; `edgeCountInc`, `edgeCountEmptyInc`: the incremental evaluation
  (`ConvexCount.Oracle.incTable`), `O(k n²)` per chart up to sorting, as in the paper (running
  time not formalized).
* `projCount`, `projCountEmpty` (and `…Inc`): the sum over all charts, divided by `k`.

Correctness is in `ProjectiveES.Correct`.
-/

namespace ProjectiveES

open OrderTypes ConvexCount

variable {n : ℕ}

/-- The sign of the point `i` in the edge chart `(s, t, τ)`. -/
def csg (χ : Chirotope n) (s t : Fin n) (τ : Bool) (i : Fin n) : SignType :=
  if i = s then 1 else if i = t then bsg τ else bsg τ * χ s t i

/-- The oracle of the edge chart `(s, t, τ)`: the reoriented chirotope, and every point other than
`s` lies above `s`. -/
def chartOracle (χ : Chirotope n) (s t : Fin n) (τ : Bool) : Oracle n where
  pos a b c := decide (csg χ s t τ a * csg χ s t τ b * csg χ s t τ c * χ a b c = 1)
  above a p := decide (p ≠ a)

/-- The number of convex `k`-gons with first edge `s t` in the edge chart `(s, t, τ)`. -/
def edgeCount (χ : Chirotope n) (k : ℕ) (s t : Fin n) (τ : Bool) : ℕ :=
  let O := chartOracle χ s t τ
  let T := O.table s (k - 3)
  ∑ q, if O.first s t q then Oracle.get T t q else 0

/-- The number of empty convex `k`-gons with first edge `s t` in the edge chart `(s, t, τ)`. -/
def edgeCountEmpty (χ : Chirotope n) (k : ℕ) (s t : Fin n) (τ : Bool) : ℕ :=
  let O := chartOracle χ s t τ
  let T := O.tableEmpty s (k - 3)
  ∑ q, if O.first s t q then Oracle.get T t q else 0

/-- `edgeCount`, evaluated incrementally. -/
def edgeCountInc (χ : Chirotope n) (k : ℕ) (s t : Fin n) (τ : Bool) : ℕ :=
  let O := chartOracle χ s t τ
  let C := Oracle.incTable (Array.ofFn (O.around s)) (k - 3)
  ∑ q, if O.first s t q then Oracle.get C q t else 0

/-- `edgeCountEmpty`, evaluated incrementally. -/
def edgeCountEmptyInc (χ : Chirotope n) (k : ℕ) (s t : Fin n) (τ : Bool) : ℕ :=
  let O := chartOracle χ s t τ
  let C := Oracle.incTableEmpty (Array.ofFn (O.around s)) (O.emptyTab s) (k - 3)
  ∑ q, if O.first s t q then Oracle.get C q t else 0

/-- The sum of a per-chart count over all edge charts `(s, t, τ)`, `s ≠ t`. -/
def sumCharts (e : Fin n → Fin n → Bool → ℕ) : ℕ :=
  ∑ s, ∑ t, if s = t then 0 else e s t false + e s t true

/-- **The number of projective `k`-gons** (Theorem 9, `3 ≤ k`). -/
def projCount (χ : Chirotope n) (k : ℕ) : ℕ := sumCharts (edgeCount χ k) / k

/-- **The number of projective `k`-holes** (Theorem 9, `3 ≤ k`). -/
def projCountEmpty (χ : Chirotope n) (k : ℕ) : ℕ := sumCharts (edgeCountEmpty χ k) / k

/-- `projCount`, evaluated incrementally. -/
def projCountInc (χ : Chirotope n) (k : ℕ) : ℕ := sumCharts (edgeCountInc χ k) / k

/-- `projCountEmpty`, evaluated incrementally. -/
def projCountEmptyInc (χ : Chirotope n) (k : ℕ) : ℕ := sumCharts (edgeCountEmptyInc χ k) / k

end ProjectiveES
