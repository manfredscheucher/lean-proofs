/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.Algebra.BigOperators.Fin

/-!
# The counting algorithm of Mitchell, Rote, Sundaram and Woeginger

J. S. B. Mitchell, G. Rote, G. Sundaram, G. Woeginger, *Counting convex polygons in planar point
sets*, Inf. Process. Lett. 56 (1995) 191–194.

The algorithm reads the point set only through two predicates (`Oracle`): `pos a b c` (`c` lies
strictly to the left of the directed line `ab`) and `above s p` (`p` lies in the half-plane `U_s`
above `s`). For a fixed lowest vertex `s`, the polygons are traversed counterclockwise
`s, p, q, r, …`, so `p` is the first and the last vertex is the largest in the angular order
about `s`.

* `g s m p q` is the paper's `g(p, q, m + 3, s)` (recursion (3)): the number of convex
  `(m + 3)`-gons with lowest vertex `s` whose first two vertices after `s` are `p, q`. The next
  vertex `r` must satisfy `next s p q r`, i.e. `r ∈ U_s ∩ H_{p,q} ∩ H_{s,q}`.
* `gEmpty s m p q` is the paper's `G(p, q, m + 3, s)` (Section 4): the triangle `s p q` must be
  empty at every step.
* `count k` and `countEmpty k` sum these over all `s` and all valid first edges `p q`
  (the paper writes `g(p, q, k - 1, s)` in this sum; since `g(p, q, 3, s) = 1` counts triangles,
  the index is `k`).
* `table`, `countFast`, `tableEmpty`, `countEmptyFast`: the tabulated dynamic program (one table
  of size `n × n` per level), with `countFast_eq` and `countEmptyFast_eq`.

Correctness for point sets is in `ConvexCount.Main`.
-/

namespace ConvexCount

/-- The two predicates the algorithm reads from the point set. -/
structure Oracle (n : ℕ) where
  /-- `pos a b c`: `c` lies strictly to the left of the directed line from `a` to `b`. -/
  pos : Fin n → Fin n → Fin n → Bool
  /-- `above s p`: `p` lies in the half-plane `U_s` above `s`. -/
  above : Fin n → Fin n → Bool

namespace Oracle

variable {n : ℕ} (O : Oracle n)

/-- `p, q` can be the first two vertices after the lowest vertex `s`: `p, q ∈ U_s` and
`q ∈ H_{s,p}`. -/
def first (s p q : Fin n) : Bool := O.above s p && O.above s q && O.pos s p q

/-- `r` can follow the edge `p q`: `r ∈ U_s ∩ H_{p,q} ∩ H_{s,q}`. -/
def next (s p q r : Fin n) : Bool := O.above s r && O.pos p q r && O.pos s q r

/-- No point other than `s, p, q` lies strictly inside the triangle `s p q` (counterclockwise). -/
def emptyTri (s p q : Fin n) : Bool :=
  decide (∀ x : Fin n, x ≠ s → x ≠ p → x ≠ q →
    ¬ (O.pos s p x = true ∧ O.pos p q x = true ∧ O.pos q s x = true))

/-- Recursion (3): `g s m p q = g(p, q, m + 3, s)`. -/
def g (s : Fin n) : ℕ → Fin n → Fin n → ℕ
  | 0, _, _ => 1
  | m + 1, p, q => ∑ r, if O.next s p q r then g s m q r else 0

/-- Section 4: `gEmpty s m p q = G(p, q, m + 3, s)`. -/
def gEmpty (s : Fin n) : ℕ → Fin n → Fin n → ℕ
  | 0, p, q => if O.emptyTri s p q then 1 else 0
  | m + 1, p, q =>
    if O.emptyTri s p q then ∑ r, if O.next s p q r then gEmpty s m q r else 0 else 0

/-- The number of convex `k`-gons (`3 ≤ k`). -/
def count (k : ℕ) : ℕ := ∑ s, ∑ p, ∑ q, if O.first s p q then O.g s (k - 3) p q else 0

/-- The number of empty convex `k`-gons (`3 ≤ k`). -/
def countEmpty (k : ℕ) : ℕ :=
  ∑ s, ∑ p, ∑ q, if O.first s p q then O.gEmpty s (k - 3) p q else 0

/-! ### The tabulated dynamic program -/

/-- Entry `(p, q)` of an `n × n` table. -/
def get (T : Array (Array ℕ)) (p q : Fin n) : ℕ := (T.getD p.val #[]).getD q.val 0

/-- The `n × n` table of a function. -/
def tab (f : Fin n → Fin n → ℕ) : Array (Array ℕ) :=
  Array.ofFn fun p => Array.ofFn fun q => f p q

theorem get_tab (f : Fin n → Fin n → ℕ) (p q : Fin n) : get (tab f) p q = f p q := by
  simp [get, tab, Array.getD_eq_getD_getElem?]

/-- The tables of `g s m` for `m = 0, 1, …`, each level computed from the previous one. -/
def table (s : Fin n) : ℕ → Array (Array ℕ)
  | 0 => tab (n := n) fun _ _ => 1
  | m + 1 =>
    let T := table s m
    tab fun p q => ∑ r, if O.next s p q r then get T q r else 0

/-- The tables of `gEmpty s m`. -/
def tableEmpty (s : Fin n) : ℕ → Array (Array ℕ)
  | 0 => tab fun p q => if O.emptyTri s p q then 1 else 0
  | m + 1 =>
    let T := tableEmpty s m
    tab fun p q => if O.emptyTri s p q then ∑ r, if O.next s p q r then get T q r else 0 else 0

theorem get_table (s : Fin n) (m : ℕ) (p q : Fin n) : get (O.table s m) p q = O.g s m p q := by
  induction m generalizing p q with
  | zero => simp [table, get_tab, g]
  | succ m ih => simp [table, get_tab, g, ih]

theorem get_tableEmpty (s : Fin n) (m : ℕ) (p q : Fin n) :
    get (O.tableEmpty s m) p q = O.gEmpty s m p q := by
  induction m generalizing p q with
  | zero => simp [tableEmpty, get_tab, gEmpty]
  | succ m ih => simp [tableEmpty, get_tab, gEmpty, ih]

/-- `count` evaluated with the tables. -/
def countFast (k : ℕ) : ℕ :=
  ∑ s, let T := O.table s (k - 3); ∑ p, ∑ q, if O.first s p q then get T p q else 0

/-- `countEmpty` evaluated with the tables. -/
def countEmptyFast (k : ℕ) : ℕ :=
  ∑ s, let T := O.tableEmpty s (k - 3); ∑ p, ∑ q, if O.first s p q then get T p q else 0

theorem countFast_eq (k : ℕ) : O.countFast k = O.count k := by
  simp [countFast, count, get_table]

theorem countEmptyFast_eq (k : ℕ) : O.countEmptyFast k = O.countEmpty k := by
  simp [countEmptyFast, countEmpty, get_tableEmpty]

end Oracle

end ConvexCount
