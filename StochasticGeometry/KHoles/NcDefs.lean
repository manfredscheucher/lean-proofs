/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ErrDefs

/-!
# Non-convex regions: shared definitions

Definitions for the formalisation of the theorem on non-convex regions and the proposition on
k-holes near a hole in the follow-up paper on holes in random point sets (in preparation),
see `doc/kholes/kholes.md`. This file contains only definitions and `rfl`-lemmas.

* `eucBall z r` (open Euclidean disk), `eucCBall z R` (closed disk), `annulus z r R`.
* `hullAreaIn K q = area (conv q ∩ K)`, `emptyProbIn K k N` (the hole probability for a
  possibly non-convex `K`: the other points avoid `conv q ∩ K`).
* `tentP ℓ x s` (tent on `[0, ℓ]` with apex `x` and height one), `tent = tentP 1`,
  `aE E x = ∫_E τ_x`, `Ffun E = ∫_E 1 / aE E` (the functional `F(E)` of the paper),
  `segSet K p₁ p₂ = E(p₁, p₂)`, `cK K = E[F(E(p₁, p₂))]` (the constant `c(K)`).
* The physical frame of a pair: `rframe p₁ p₂ q = p₁ + (q.1/ℓ)(p₂ - p₁) + (q.2/ℓ)(p₂ - p₁)^⊥`
  (an isometry with `rframe 0 = p₁`, `rframe (ℓ, 0) = p₂`), `framePre K p₁ p₂` (`K` in this
  frame), `lensP ℓ`, `triP ℓ q = conv {0, (ℓ,0), q}`, `aP K₀ ℓ q = area (triP ℓ q ∩ K₀)`,
  `gP K₀ ℓ N = ∫_{lensP ℓ ∩ K₀} (1 - aP)^N`, `fN K n p = (n-2) gP (framePre K p) ℓ (n-3)`
  (the function `f_n(p₁, p₂)` of the exact formula `EH₃ = binom(n,2) E[f_n]`).
* `annR σ`, `cAnn σ` (the constant of the unit-area annulus with radius ratio `σ`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-! ### Disks and annuli (Euclidean) -/

/-- The open Euclidean disk with center `z` and radius `r`. -/
def eucBall (z : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {p | sqDist 1 p z < r ^ 2}

/-- The closed Euclidean disk with center `z` and radius `R`. -/
def eucCBall (z : ℝ × ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  {p | sqDist 1 p z ≤ R ^ 2}

/-- The closed annulus with center `z` and radii `r ≤ R`. -/
def annulus (z : ℝ × ℝ) (r R : ℝ) : Set (ℝ × ℝ) :=
  {p | r ^ 2 ≤ sqDist 1 p z ∧ sqDist 1 p z ≤ R ^ 2}

/-! ### Holes in non-convex regions -/

/-- Area of the part of the convex hull of `q` that lies in `K`. -/
noncomputable def hullAreaIn (K : Set (ℝ × ℝ)) {ι : Type*} (q : ι → ℝ × ℝ) : ℝ≥0∞ :=
  volume (convexHull ℝ (range q) ∩ K)

/-- `∫_{K^k} 1[q convex independent] (1 - area (conv q ∩ K))^N dq`: the probability that `k`
given points of a sample of `k + N` uniform points of `K` form a `k`-hole. -/
noncomputable def emptyProbIn (K : Set (ℝ × ℝ)) (k N : ℕ) : ℝ≥0∞ :=
  ∫⁻ q, (ciSet (Fin k)).indicator (fun q => (1 - hullAreaIn K q) ^ N) q ∂ptLaw K k

/-! ### The functional `F` and the constant `c(K)` -/

/-- The tent on `[0, ℓ]` with apex `x` and height one (used for `0 < x < ℓ`, `0 ≤ s ≤ ℓ`). -/
noncomputable def tentP (ℓ x s : ℝ) : ℝ :=
  if s ≤ x then s / x else (ℓ - s) / (ℓ - x)

/-- The tent `τ_x` on `[0, 1]` with apex `x`. -/
noncomputable def tent (x s : ℝ) : ℝ :=
  tentP 1 x s

/-- `a_E(x) = ∫_E τ_x(s) ds`. -/
noncomputable def aE (E : Set ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in E, ENNReal.ofReal (tent x s)

/-- `F(E) = ∫_E dx / a_E(x) ∈ [0, ∞]`. -/
noncomputable def Ffun (E : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ x in E, (aE E x)⁻¹

/-- `E(p₁, p₂) = {s ∈ [0, 1] : (1 - s) p₁ + s p₂ ∈ K}`. -/
def segSet (K : Set (ℝ × ℝ)) (p₁ p₂ : ℝ × ℝ) : Set ℝ :=
  {s | s ∈ Icc (0 : ℝ) 1 ∧ p₁ + s • (p₂ - p₁) ∈ K}

/-- `c(K) = E[F(E(p₁, p₂))]` for independent uniform points of `K` (`volume K = 1`). -/
noncomputable def cK (K : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  ∫⁻ p, Ffun (segSet K p.1 p.2) ∂pairLaw K

/-! ### The physical frame of a pair -/

/-- The rigid frame of the pair `p₁, p₂` (`ℓ = |p₂ - p₁|`):
`q ↦ p₁ + (q.1 / ℓ) (p₂ - p₁) + (q.2 / ℓ) (p₂ - p₁)^⊥`. -/
noncomputable def rframe (p₁ p₂ : ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  pairMap p₁ p₂ 1 ((eucDist p₁ p₂)⁻¹ • q)

/-- `K` in the frame of the pair `p₁, p₂`. -/
def framePre (K : Set (ℝ × ℝ)) (p₁ p₂ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  rframe p₁ p₂ ⁻¹' K

/-- The lens over the base `(0,0), (ℓ,0)`: points closer than `ℓ` to both base points. -/
def lensP (ℓ : ℝ) : Set (ℝ × ℝ) :=
  {q | sqDist 1 q (0, 0) < ℓ ^ 2 ∧ sqDist 1 q (ℓ, 0) < ℓ ^ 2}

/-- The triangle `conv {(0,0), (ℓ,0), q}`. -/
noncomputable def triP (ℓ : ℝ) (q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(0, 0), (ℓ, 0), q}

/-- `a(p)`: the area of the part of the triangle `(0,0), (ℓ,0), q` in `K₀`. -/
noncomputable def aP (K₀ : Set (ℝ × ℝ)) (ℓ : ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  volume (triP ℓ q ∩ K₀)

/-- `∫_{lensP ℓ ∩ K₀} (1 - a(q))^N dq`. -/
noncomputable def gP (K₀ : Set (ℝ × ℝ)) (ℓ : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ q in lensP ℓ ∩ K₀, (1 - aP K₀ ℓ q) ^ N

/-- `f_n(p₁, p₂) = (n - 2) ∫_{K ∩ L} (1 - a(p))^(n-3) dp` (exact formula for non-convex `K`). -/
noncomputable def fN (K : Set (ℝ × ℝ)) (n : ℕ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ :=
  ((n - 2 : ℕ) : ℝ≥0∞) * gP (framePre K p.1 p.2) (eucDist p.1 p.2) (n - 3)

/-! ### The annulus constant -/

/-- Outer radius of the unit-area annulus with radius ratio `σ`: `π R² (1 - σ²) = 1`. -/
noncomputable def annR (σ : ℝ) : ℝ :=
  1 / Real.sqrt (Real.pi * (1 - σ ^ 2))

/-- `c(K)` for the unit-area annulus centered at `0` with radius ratio `σ`. -/
noncomputable def cAnn (σ : ℝ) : ℝ≥0∞ :=
  cK (annulus 0 (σ * annR σ) (annR σ))

/-! ### Trivial lemmas -/

lemma mem_eucBall (z p : ℝ × ℝ) (r : ℝ) : p ∈ eucBall z r ↔ sqDist 1 p z < r ^ 2 := Iff.rfl

lemma mem_annulus (z p : ℝ × ℝ) (r R : ℝ) :
    p ∈ annulus z r R ↔ r ^ 2 ≤ sqDist 1 p z ∧ sqDist 1 p z ≤ R ^ 2 := Iff.rfl

lemma mem_segSet (K : Set (ℝ × ℝ)) (p₁ p₂ : ℝ × ℝ) (s : ℝ) :
    s ∈ segSet K p₁ p₂ ↔ s ∈ Icc (0 : ℝ) 1 ∧ p₁ + s • (p₂ - p₁) ∈ K := Iff.rfl

lemma mem_framePre (K : Set (ℝ × ℝ)) (p₁ p₂ q : ℝ × ℝ) :
    q ∈ framePre K p₁ p₂ ↔ rframe p₁ p₂ q ∈ K := Iff.rfl

lemma mem_lensP (ℓ : ℝ) (q : ℝ × ℝ) :
    q ∈ lensP ℓ ↔ sqDist 1 q (0, 0) < ℓ ^ 2 ∧ sqDist 1 q (ℓ, 0) < ℓ ^ 2 := Iff.rfl

lemma tent_def (x s : ℝ) : tent x s = if s ≤ x then s / x else (1 - s) / (1 - x) := rfl

lemma fN_def (K : Set (ℝ × ℝ)) (n : ℕ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    fN K n p = ((n - 2 : ℕ) : ℝ≥0∞) * gP (framePre K p.1 p.2) (eucDist p.1 p.2) (n - 3) := rfl

end KHoles
