/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.HoleDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Error term for 3-holes: shared definitions

Definitions for the formalisation of the error-term theorem of the follow-up paper on holes in
random point sets (in preparation). This file contains only definitions (no proofs beyond `rfl`).

Normalised coordinates: for a pair `p₁, p₂` with `L = sqDist 1 p₁ p₂ = ℓ²`, a point is written
`p = pairMap p₁ p₂ 1 w`, `w = (x, y)`, i.e. `p = p₁ + x (p₂ - p₁) + y (p₂ - p₁)^⊥`. Then
`|p - p₁|² = L (x² + y²)`, the triangle `p₁ p₂ p` has area `L |y| / 2`, and `dp = L dw`.
In these coordinates (paper notation `p = p₁ + x' e + h e^⊥`: `x' = ℓ x`, `h = ℓ y`):

* `strip L = {0 ≤ x ≤ 1, L |y| ≤ 2}` (the strip `S`),
* `lens = {x² + y² < 1, (1 - x)² + y² < 1}` (the lens `L`),
* `wgt N L w = (1 - L |y| / 2)^N` (the weight `w`, with `N = n - 3`; truncated subtraction in
  `ℝ≥0∞`, so it is the real weight on the strip),
* `secInt N L A = L ∫_A wgt N L` (`= ∫_{pairMap '' A} w(p) dp`),
* `pairPre K p₁ p₂ = pairMap p₁ p₂ 1 ⁻¹' K`,
* `pairLaw K`: law of the pair `(p₁, p₂)` (unnormalised: `volume.restrict K` twice).

`DL K n` and `DB K n` are the lens and boundary terms of the exact formula for the deficit,
`Dfct K n = 4 binom(n,2) - EH_3` the deficit. Further: `phiL` (`φ`),
`gammaN n s` (`γ_n(s)`), `c2`, `DiamLE K Δ` (Euclidean diameter at most `Δ`), `eucDist`,
`inrad K q` (Euclidean distance to the complement).
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-! ### The exact representation -/

/-- The law of the pair `(p₁, p₂)` of independent uniform points in `K`. -/
noncomputable def pairLaw (K : Set (ℝ × ℝ)) : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (volume.restrict K).prod (volume.restrict K)

/-- Twice the signed area of the triangle `a b c`: `det (b - a, c - a)`. -/
def triDet (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The configuration `p₁, p₂, p` as a family indexed by `Fin 3` (`= cons2 p₁ p₂ ![p]`). -/
def tri3 (p₁ p₂ p : ℝ × ℝ) : Fin 3 → ℝ × ℝ :=
  cons2 p₁ p₂ (fun _ : Fin 1 => p)

/-- The lens in normalised coordinates: points closer than `1` to both `(0,0)` and `(1,0)`. -/
def lens : Set (ℝ × ℝ) :=
  {w | sqDist 1 w (0, 0) < 1 ∧ sqDist 1 w (1, 0) < 1}

/-- The strip in normalised coordinates (`L = ℓ²`): `0 ≤ x ≤ 1`, `L |y| ≤ 2`. -/
def strip (L : ℝ) : Set (ℝ × ℝ) :=
  {w | 0 ≤ w.1 ∧ w.1 ≤ 1 ∧ L * |w.2| ≤ 2}

/-- The weight `(1 - L |y| / 2)^N` (`N = n - 3`; truncated subtraction in `ℝ≥0∞`).
For `w = pairMap`-coordinates of `p`, `L |y| / 2` is the area of the triangle `p₁ p₂ p`. -/
noncomputable def wgt (N : ℕ) (L : ℝ) (w : ℝ × ℝ) : ℝ≥0∞ :=
  (1 - ENNReal.ofReal (L * |w.2| / 2)) ^ N

/-- `L ∫_A wgt N L`: the weight of the region `A` (normalised coordinates, Jacobian `L`). -/
noncomputable def secInt (N : ℕ) (L : ℝ) (A : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal L * ∫⁻ w in A, wgt N L w

/-- `K` in the normalised coordinates of the pair `p₁, p₂`. -/
def pairPre (K : Set (ℝ × ℝ)) (p₁ p₂ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  pairMap p₁ p₂ 1 ⁻¹' K

/-- The lens term `D_L(n) = 3 binom(n,3) E[∫_{S \ L} w]`. -/
noncomputable def DL (K : Set (ℝ × ℝ)) (n : ℕ) : ℝ≥0∞ :=
  3 * n.choose 3 * ∫⁻ p, secInt (n - 3) (sqDist 1 p.1 p.2)
    (strip (sqDist 1 p.1 p.2) \ lens) ∂pairLaw K

/-- The boundary term `D_B(n) = 3 binom(n,3) E[∫_{(S ∩ L) \ K} w]`. -/
noncomputable def DB (K : Set (ℝ × ℝ)) (n : ℕ) : ℝ≥0∞ :=
  3 * n.choose 3 * ∫⁻ p, secInt (n - 3) (sqDist 1 p.1 p.2)
    ((strip (sqDist 1 p.1 p.2) ∩ lens) \ pairPre K p.1 p.2) ∂pairLaw K

/-- The deficit `D^K(n) = 4 binom(n,2) - EH_3^K(n)` (real valued). -/
noncomputable def Dfct (K : Set (ℝ × ℝ)) (n : ℕ) : ℝ :=
  4 * (n.choose 2 : ℝ) - (EH K n 3).toReal

/-! ### The lens term -/

/-- `φ(u) = 2 - 2 √(1 - u²)` for `u ≤ √3/2`, `1` otherwise (used for `u ≥ 0`): the fraction of
the strip at height `u ℓ` that is not in the lens. -/
noncomputable def phiL (u : ℝ) : ℝ :=
  if u ≤ Real.sqrt 3 / 2 then 2 - 2 * Real.sqrt (1 - u ^ 2) else 1

/-- `γ_n(s) = 4 ∫_0^1 φ(2t/s²) (1 - t)^(n-3) dt`. -/
noncomputable def gammaN (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  4 * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (phiL (2 * t / s ^ 2) * (1 - t) ^ (n - 3))

/-- `c₂ = ∫_0^∞ φ(u) u^(-5/2) du`. -/
noncomputable def c2 : ℝ :=
  (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (phiL u * u ^ (-(5 / 2 : ℝ)))).toReal

/-! ### Geometry of `K` -/

/-- Euclidean distance (the norm on `ℝ × ℝ` is the sup norm). -/
noncomputable def eucDist (a b : ℝ × ℝ) : ℝ :=
  Real.sqrt (sqDist 1 a b)

/-- The Euclidean diameter of `K` is at most `Δ`. -/
def DiamLE (K : Set (ℝ × ℝ)) (Δ : ℝ) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, sqDist 1 a b ≤ Δ ^ 2

/-- Euclidean distance from `q` to the complement of `K` (`d(q)` in the paper). -/
noncomputable def inrad (K : Set (ℝ × ℝ)) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ⨅ x ∈ Kᶜ, ENNReal.ofReal (eucDist q x)

/-! ### Trivial lemmas -/

lemma pairLaw_def (K : Set (ℝ × ℝ)) :
    pairLaw K = (volume.restrict K).prod (volume.restrict K) := rfl

@[simp] lemma tri3_zero (p₁ p₂ p : ℝ × ℝ) : tri3 p₁ p₂ p 0 = p₁ := rfl

@[simp] lemma tri3_one (p₁ p₂ p : ℝ × ℝ) : tri3 p₁ p₂ p 1 = p₂ := rfl

@[simp] lemma tri3_two (p₁ p₂ p : ℝ × ℝ) : tri3 p₁ p₂ p 2 = p := rfl

lemma mem_lens (w : ℝ × ℝ) :
    w ∈ lens ↔ sqDist 1 w (0, 0) < 1 ∧ sqDist 1 w (1, 0) < 1 := Iff.rfl

lemma mem_pairPre (K : Set (ℝ × ℝ)) (p₁ p₂ w : ℝ × ℝ) :
    w ∈ pairPre K p₁ p₂ ↔ pairMap p₁ p₂ 1 w ∈ K := Iff.rfl

end KHoles
