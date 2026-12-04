/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ErrDefs
import KHoles.NextOrderAlgebra
import KHoles.NextOrderLemmaF

/-!
# Chord functions, smooth bodies and polygons: shared definitions

Definitions for the formalisation of the chord-function formula, the theorem on smooth bodies and
the theorem on polygons of the follow-up paper on holes in random point sets (in preparation).
This file contains only definitions.

* Chord functions: `eDir θ = (cos θ, sin θ)`, `nDir θ = (-sin θ, cos θ)`,
  `rot θ (t, s) = t e_θ + s ν_θ`, and `chord K θ s = c_θ(s)`, the length of the chord of `K`
  parallel to `e_θ` at offset `s`.
* `d2 c h s = δ²_h c(s)`, `PhiK K θ h t = Φ_θ(h,t)`, `PsiK K z = Ψ_K(z)`.
* `wcut N x = 1[x < 1] (1 - x)^N` (the convention `x_+^0 = 1[x > 0]`) and `Gt n c h = G_n(c,h)/2`.
* Ends of chords: `suppN K θ` (support value in direction `ν_θ`), `cDepth K θ x` (chord at depth
  `x` below the support line), `endA K θ t = a(t)`, `LamK K θ h t = Λ(h,t)`, `psiEnd K θ z = ψ(z)`.
* Smooth bodies via a `C²` support function (`SmoothSupport`, `bodyOf`, `rhoS`, `affPerim`, `Cap`);
  formalisation choice, the paper describes the boundary by arc length and curvature.
* Convex polygons via outer normal angles (`IsPolygon`, `polyOf`, `polyVertex`); formalisation
  choice, not via the convex hull of `r` points.
* `Eerr K n = EH_{2,3}^K(n) - (2n² - (2 + 8π²/3) n)`.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace KHoles

/-! ### Chord functions -/

/-- The unit vector `e_θ = (cos θ, sin θ)`. -/
noncomputable def eDir (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- The unit normal `ν_θ = (-sin θ, cos θ)` (`e_θ` rotated by `90°`). -/
noncomputable def nDir (θ : ℝ) : ℝ × ℝ := (-Real.sin θ, Real.cos θ)

/-- Rotated coordinates: `rot θ (t, s) = t e_θ + s ν_θ`. -/
noncomputable def rot (θ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := q.1 • eDir θ + q.2 • nDir θ

/-- The chord function `c_θ(s)`: the length of `K ∩ {p | ⟨p, ν_θ⟩ = s}`. -/
noncomputable def chord (K : Set (ℝ × ℝ)) (θ s : ℝ) : ℝ :=
  (volume {t : ℝ | rot θ (t, s) ∈ K}).toReal

/-- The second difference `δ²_h c(s) = 2c(s) - c(s+h) - c(s-h)`. -/
def d2 (c : ℝ → ℝ) (h s : ℝ) : ℝ := 2 * c s - c (s + h) - c (s - h)

/-- `Φ_θ(h,t) = ∫_{c_θ ≥ t} δ²_h c_θ`. -/
noncomputable def PhiK (K : Set (ℝ × ℝ)) (θ h t : ℝ) : ℝ :=
  ∫ s in {s | t ≤ chord K θ s}, d2 (chord K θ) h s

/-- `Ψ_K(z) = ∫_0^π ∫_0^∞ Φ_θ(h, 2z/h) h⁻³ dh dθ`. -/
noncomputable def PsiK (K : Set (ℝ × ℝ)) (z : ℝ) : ℝ :=
  ∫ θ in Ioo 0 Real.pi, ∫ h in Ioi 0, PhiK K θ h (2 * z / h) / h ^ 3

/-- The weight `(1 - x)_+^N` with the convention `x_+^0 = 1[x > 0]`. -/
noncomputable def wcut (N : ℕ) (x : ℝ) : ℝ≥0∞ :=
  if x < 1 then ENNReal.ofReal ((1 - x) ^ N) else 0

/-- `G̃_n(c,h) = ∫_0^c (c-u) u (1 - uh/2)_+^{n-3} du = G_n(c,h)/2`. -/
noncomputable def Gt (n : ℕ) (c h : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioo 0 c, ENNReal.ofReal ((c - u) * u) * wcut (n - 3) (u * h / 2)

/-! ### Ends of chords -/

/-- The support value of `K` in direction `ν_θ`: `sup_{p ∈ K} ⟨p, ν_θ⟩`. -/
noncomputable def suppN (K : Set (ℝ × ℝ)) (θ : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ => p.1 * (-Real.sin θ) + p.2 * Real.cos θ) '' K)

/-- The chord of `K` at depth `x` below the support line with outer normal `ν_θ`. -/
noncomputable def cDepth (K : Set (ℝ × ℝ)) (θ x : ℝ) : ℝ :=
  chord K θ (suppN K θ - x)

/-- The length of the longest chord parallel to `e_θ` (`μ`). -/
noncomputable def chordMax (K : Set (ℝ × ℝ)) (θ : ℝ) : ℝ :=
  sSup (range (chord K θ))

/-- `a(t) = min {x | c(x) ≥ t}` in the depth coordinate. -/
noncomputable def endA (K : Set (ℝ × ℝ)) (θ t : ℝ) : ℝ :=
  sInf {x | t ≤ cDepth K θ x}

/-- The end term `Λ(h,t) = ∫_0^h (c(a+u) - c(a-u)) du`, `a = a(t)`, for `0 < t ≤ μ`, else `0`. -/
noncomputable def LamK (K : Set (ℝ × ℝ)) (θ h t : ℝ) : ℝ :=
  if 0 < t ∧ t ≤ chordMax K θ then nextOrderEnd (cDepth K θ) (endA K θ t) h else 0

/-- `ψ(z) = ∫_0^∞ Λ(h, 2z/h) h⁻³ dh` (the paper's `ψ_φ` with `u_φ = ν_θ`). -/
noncomputable def psiEnd (K : Set (ℝ × ℝ)) (θ z : ℝ) : ℝ :=
  ∫ h in Ioi 0, LamK K θ h (2 * z / h) / h ^ 3

/-! ### Smooth bodies -/

/-- `f` is the support function of a convex body with `C²` boundary of positive curvature:
`f` is `C²`, `2π`-periodic, and the radius of curvature `f + f''` is positive. -/
structure SmoothSupport (f : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 f
  periodic : Function.Periodic f (2 * Real.pi)
  pos : ∀ φ, 0 < f φ + deriv (deriv f) φ

/-- The convex body with support function `f`: `{p | ∀ φ, ⟨p, u_φ⟩ ≤ f(φ)}`. -/
def bodyOf (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | ∀ φ, p.1 * Real.cos φ + p.2 * Real.sin φ ≤ f φ}

/-- The radius of curvature `ρ(φ) = f(φ) + f''(φ)` at the boundary point with outer normal `u_φ`. -/
noncomputable def rhoS (f : ℝ → ℝ) (φ : ℝ) : ℝ := f φ + deriv (deriv f) φ

/-- The affine perimeter `ap(K) = ∫ κ^{1/3} ds = ∫_0^{2π} ρ(φ)^{2/3} dφ`. -/
noncomputable def affPerim (f : ℝ → ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..2 * Real.pi, rhoS f φ ^ (2 / 3 : ℝ)

/-- The constant `C_ap = 2^{8/3} √(π/3) Γ(1/6)`. -/
noncomputable def Cap : ℝ :=
  (2 : ℝ) ^ (8 / 3 : ℝ) * Real.sqrt (Real.pi / 3) * Real.Gamma (1 / 6)

/-! ### Convex polygons -/

/-- The intersection point of the lines `⟨p, u_a⟩ = ha` and `⟨p, u_b⟩ = hb` (`sin (b - a) ≠ 0`). -/
noncomputable def lineMeet (a ha b hb : ℝ) : ℝ × ℝ :=
  ((ha * Real.sin b - hb * Real.sin a) / Real.sin (b - a),
    (hb * Real.cos a - ha * Real.cos b) / Real.sin (b - a))

/-- The polygon `{p | ∀ j < r, ⟨p, u_{α j}⟩ ≤ hp j}`. -/
def polyOf (r : ℕ) (α hp : ℕ → ℝ) : Set (ℝ × ℝ) :=
  {p | ∀ j < r, p.1 * Real.cos (α j) + p.2 * Real.sin (α j) ≤ hp j}

/-- The vertex `v_j` between the edges with outer normals `u_{α j}` and `u_{α (j+1)}`. -/
noncomputable def polyVertex (α hp : ℕ → ℝ) (j : ℕ) : ℝ × ℝ :=
  lineMeet (α j) (hp j) (α (j + 1)) (hp (j + 1))

/-- A convex polygon with `r` vertices, given by its outer normal angles `α` and support values
`hp` (extended `r`-periodically: `α (j + r) = α j + 2π`): the angles increase with gaps in
`(0, π)`, and the `r` vertices `v_j` lie in `K` and are pairwise consecutive-distinct. -/
structure IsPolygon (r : ℕ) (α hp : ℕ → ℝ) : Prop where
  three_le : 3 ≤ r
  shift_α : ∀ j, α (j + r) = α j + 2 * Real.pi
  shift_hp : ∀ j, hp (j + r) = hp j
  gap_pos : ∀ j, α j < α (j + 1)
  gap_lt : ∀ j, α (j + 1) - α j < Real.pi
  vertex_mem : ∀ j, polyVertex α hp j ∈ polyOf r α hp
  vertex_ne : ∀ j, polyVertex α hp j ≠ polyVertex α hp (j + 1)

/-! ### The error term -/

/-- `E(n) = EH_{2,3}^K(n) - (2n² - (2 + 8π²/3) n)`. -/
noncomputable def Eerr (K : Set (ℝ × ℝ)) (n : ℕ) : ℝ :=
  (EH K n 3).toReal - (2 * (n : ℝ) ^ 2 - (2 + 8 * Real.pi ^ 2 / 3) * n)

end KHoles
