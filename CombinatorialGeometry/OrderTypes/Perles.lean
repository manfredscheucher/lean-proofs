/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# The Perles configuration: a degenerate order type without rational realization

B. Grünbaum, *Convex Polytopes* (1967; 2nd ed. 2003), Section 5.5, pp. 93–94 (due to M. A. Perles):
the configuration of 9 points `A, …, I` in which exactly the sets
`ABEF, ADG, AHI, BCH, BGI, CEG, CFI, DEI, DFH` are collinear is realizable in the real plane
(from the regular pentagon) but not with rational coordinates: the cross ratio `(A, B; E, F)`
is `(3 ± √5)/2`. See also Björner, Las Vergnas, Sturmfels, White, Ziegler, *Oriented Matroids*
(2nd ed. 1999), p. 355 (the oriented matroid `GP(9)`), Richter-Gebert, Ziegler, *Oriented
matroids*, Handbook of Discrete and Computational Geometry (1997), Section 6.3, and
arXiv:2007.15334, Section 1 (degenerate order types only realizable with irrational coordinates).

Labels `A, …, I` are `0, …, 8`. Main results:

* `sqrt5_of_isRealization`: a realization over any field `K` gives `w ∈ K` with `w² = 5`
  (proof: affine coordinates with `A = (0,0)`, `B = (1,0)`, `C = (0,1)`, then a polynomial
  identity, computed with Sage, shows that the line `ABEF` carries points `E = (t,0)`,
  `F = (f,0)` with `t²f² - t²f - t² - tf² + 3tf - f² = 0`, whose discriminant in `t` is
  `5 f² (f-1)²`),
* `not_isRealization_rat`: no rational realization,
* `perlesPoints_isRealization`: an explicit real realization (an affine image of the regular
  pentagon, coordinates in `ℤ[√5]`),
* `perles_order_type`: the order type `perlesOT` of `perlesPoints` is degenerate, realizable,
  and not realizable with rational coordinates. (We work in the affine plane, with labeled
  order types; this is stronger than the statement for the incidence structure only.)
-/

namespace OrderTypes.Perles

/-- `det3` over an arbitrary commutative ring (in the expanded form of `det3_eq`). -/
def pdet {K : Type*} [CommRing K] (p q r : K × K) : K :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

theorem det3_eq_pdet (p q r : ℝ × ℝ) : det3 p q r = pdet p q r := det3_eq p q r

/-- Grünbaum's nine lines `ABEF, ADG, AHI, BCH, BGI, CEG, CFI, DEI, DFH`. -/
def lines : List (List (Fin 9)) :=
  [[0, 1, 4, 5], [0, 3, 6], [0, 7, 8], [1, 2, 7], [1, 6, 8], [2, 4, 6], [2, 5, 8], [3, 4, 8],
    [3, 5, 7]]

/-- The labels `a, b, c` lie on a common line of the configuration. -/
def OnLine (a b c : Fin 9) : Prop := ∃ L ∈ lines, a ∈ L ∧ b ∈ L ∧ c ∈ L

instance (a b c : Fin 9) : Decidable (OnLine a b c) := by unfold OnLine; infer_instance

/-- A realization of the Perles configuration over `K`: three points with pairwise distinct
labels are collinear if and only if they lie on one of the nine lines. -/
def IsRealization {K : Type*} [CommRing K] (P : Fin 9 → K × K) : Prop :=
  ∀ a b c : Fin 9, a ≠ b → a ≠ c → b ≠ c → (pdet (P a) (P b) (P c) = 0 ↔ OnLine a b c)

/-! ### Every realization contains `√5` -/

/-- The algebraic core, in affine coordinates `A = (0,0)`, `B = (1,0)`, `C = (0,1)`,
`D = (u,v)`, `E = (t,0)`, `F = (f,0)`, `G = (g1,g2)`, `H = (h1,h2)`, `I = (i1,i2)`. -/
theorem core {K : Type*} [Field K] (u v t f g1 g2 h1 h2 i1 i2 : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (hf0 : f ≠ 0) (hf1 : f ≠ 1)
    (hADG : pdet (0, 0) (u, v) (g1, g2) = 0) (hCEG : pdet (0, 1) (t, 0) (g1, g2) = 0)
    (hBCH : pdet (1, 0) (0, 1) (h1, h2) = 0) (hDFH : pdet (u, v) (f, 0) (h1, h2) = 0)
    (hAHI : pdet (0, 0) (h1, h2) (i1, i2) = 0) (hBGI : pdet (1, 0) (g1, g2) (i1, i2) = 0)
    (hCFI : pdet (0, 1) (f, 0) (i1, i2) = 0) (hDEI : pdet (u, v) (t, 0) (i1, i2) = 0) :
    ∃ w : K, w * w = 5 := by
  simp only [pdet] at hADG hCEG hBCH hDFH hAHI hBGI hCFI hDEI
  have hT : u * v * (t^2*f^2 - t^2*f - t^2 - t*f^2 + 3*t*f - f^2) = 0 := by
    linear_combination (-i2*u*t*f^2 + i2*t^2*f^2 + i2*u*t*f - 2*i2*t^2*f - i1*u*f^2 + i1*t*f^2 + i2*t*f^2 + i1*u*f - 2*i1*t*f + i1*f^2 + u*f^2 - t*f^2 - u*f + 2*t*f - f^2) * hADG + (i2*u*t*f^2 - u*v*t*f^2 - i2*t^2*f^2 + v*t^2*f^2 - i2*u*t*f + u*v*t*f + 2*i2*t^2*f - 2*v*t^2*f + u*v*f^2 - i2*t*f^2 - u*v*f + 2*v*t*f - v*f^2) * hCEG + (i2*u*t^2*f - i1*v*t^2*f - i2*t^2*f^2 + i2*u^2*t - i1*u*v*t - i2*u*t^2 + i1*v*t^2 - i2*u^2*f + i1*u*v*f - i2*u*t*f + i2*t^2*f + i2*u*f^2) * hBCH + (-i1*t^2*f - i2*t^2*f - i1*u*t - i2*u*t + i1*t^2 + i2*t^2 + i1*u*f + i2*u*f) * hDFH + (u*t^2*f + v*t^2*f - t^2*f^2 + u^2*t + u*v*t - u*t^2 - v*t^2 - u^2*f - u*v*f - u*t*f + t^2*f + u*f^2) * hAHI + (-u*v*t*f^2 + v*t^2*f^2 + u*v*t*f - 2*v*t^2*f - u^2*f^2 + u*t*f^2 + v*t*f^2 + u^2*f - 2*u*t*f + u*f^2) * hBGI + (-u*v*t*f - v*t^2 + u*v*f + v*t*f) * hCFI + (-g2*u*t*f^2 + g2*t^2*f^2 + g2*u*t*f - 2*g2*t^2*f - g1*u*f^2 + g1*t*f^2 + g2*t*f^2 - t^2*f^2 + g1*u*f - 2*g1*t*f + 2*t^2*f + g1*f^2 + u*f^2 + u*t - 2*u*f - t*f) * hDEI
  have hT' : t^2*f^2 - t^2*f - t^2 - t*f^2 + 3*t*f - f^2 = 0 := by
    rcases mul_eq_zero.1 hT with h | h
    · exact absurd h (mul_ne_zero hu hv)
    · exact h
  have hff : f * (f - 1) ≠ 0 := mul_ne_zero hf0 (sub_ne_zero.2 hf1)
  refine ⟨(2 * (f^2 - f - 1) * t + 3 * f - f^2) / (f * (f - 1)), ?_⟩
  field_simp
  linear_combination 4 * (f^2 - f - 1) * hT'

/-- The affine coordinates of `z` with respect to `a` (origin), `b` and `c`. -/
def nrm {K : Type*} [Field K] (a b c z : K × K) : K × K :=
  (pdet a z c / pdet a b c, pdet a b z / pdet a b c)

theorem pdet_div {K : Type*} [Field K] {d : K} (hd : d ≠ 0) (p q r : K × K) :
    pdet (p.1 / d, p.2 / d) (q.1 / d, q.2 / d) (r.1 / d, r.2 / d) = pdet p q r / d ^ 2 := by
  simp only [pdet]; field_simp

theorem pdet_affine {K : Type*} [CommRing K] (a b c x y z : K × K) :
    pdet (pdet a x c, pdet a b x) (pdet a y c, pdet a b y) (pdet a z c, pdet a b z) =
      pdet a b c * pdet x y z := by
  simp only [pdet]; ring

theorem pdet_nrm {K : Type*} [Field K] (a b c : K × K) (h : pdet a b c ≠ 0) (x y z : K × K) :
    pdet (nrm a b c x) (nrm a b c y) (nrm a b c z) = pdet x y z / pdet a b c := by
  have := pdet_div h (pdet a x c, pdet a b x) (pdet a y c, pdet a b y) (pdet a z c, pdet a b z)
  simp only [nrm] at this ⊢
  rw [this, pdet_affine]
  field_simp

theorem sqrt5_of_isRealization {K : Type*} [Field K] {P : Fin 9 → K × K}
    (hP : IsRealization P) : ∃ w : K, w * w = 5 := by
  have hABC : pdet (P 0) (P 1) (P 2) ≠ 0 := by
    rw [Ne, hP 0 1 2 (by decide) (by decide) (by decide)]; decide
  set Q := fun i => nrm (P 0) (P 1) (P 2) (P i) with hQ
  -- collinearity in the normalized coordinates
  have hz : ∀ a b c : Fin 9, a ≠ b → a ≠ c → b ≠ c →
      (pdet (Q a) (Q b) (Q c) = 0 ↔ OnLine a b c) := by
    intro a b c hab hac hbc
    rw [hQ, pdet_nrm _ _ _ hABC, div_eq_zero_iff, or_iff_left hABC]
    exact hP a b c hab hac hbc
  have hQ0 : Q 0 = (0, 0) := by
    simp only [hQ, nrm, pdet]; ext <;> simp
  have hQ1 : Q 1 = (1, 0) := by
    simp only [hQ, nrm]; ext
    · exact div_self hABC
    · simp only [pdet]; rw [div_eq_zero_iff]; left; ring
  have hQ2 : Q 2 = (0, 1) := by
    simp only [hQ, nrm]; ext
    · simp only [pdet]; rw [div_eq_zero_iff]; left; ring
    · exact div_self hABC
  have col : ∀ a b c : Fin 9, a ≠ b → a ≠ c → b ≠ c → OnLine a b c →
      pdet (Q a) (Q b) (Q c) = 0 := fun a b c h1 h2 h3 h => (hz a b c h1 h2 h3).2 h
  have ncol : ∀ a b c : Fin 9, a ≠ b → a ≠ c → b ≠ c → ¬ OnLine a b c →
      pdet (Q a) (Q b) (Q c) ≠ 0 := fun a b c h1 h2 h3 h h0 => h ((hz a b c h1 h2 h3).1 h0)
  have hE : (Q 4).2 = 0 := by
    have := col 0 1 4 (by decide) (by decide) (by decide) (by decide)
    rw [hQ0, hQ1] at this; simpa [pdet] using this
  have hF : (Q 5).2 = 0 := by
    have := col 0 1 5 (by decide) (by decide) (by decide) (by decide)
    rw [hQ0, hQ1] at this; simpa [pdet] using this
  have e4 : Q 4 = ((Q 4).1, 0) := Prod.ext rfl hE
  have e5 : Q 5 = ((Q 5).1, 0) := Prod.ext rfl hF
  have e3 : Q 3 = ((Q 3).1, (Q 3).2) := rfl
  have e6 : Q 6 = ((Q 6).1, (Q 6).2) := rfl
  have e7 : Q 7 = ((Q 7).1, (Q 7).2) := rfl
  have e8 : Q 8 = ((Q 8).1, (Q 8).2) := rfl
  have hu := ncol 0 2 3 (by decide) (by decide) (by decide) (by decide)
  have hv := ncol 0 1 3 (by decide) (by decide) (by decide) (by decide)
  have hf0 := ncol 0 2 5 (by decide) (by decide) (by decide) (by decide)
  have hf1 := ncol 1 2 5 (by decide) (by decide) (by decide) (by decide)
  rw [hQ0, hQ2, e3] at hu
  rw [hQ0, hQ1, e3] at hv
  rw [hQ0, hQ2, e5] at hf0
  rw [hQ1, hQ2, e5] at hf1
  simp only [pdet] at hu hv hf0 hf1
  have h1 := col 0 3 6 (by decide) (by decide) (by decide) (by decide)
  have h2 := col 2 4 6 (by decide) (by decide) (by decide) (by decide)
  have h3 := col 1 2 7 (by decide) (by decide) (by decide) (by decide)
  have h4 := col 3 5 7 (by decide) (by decide) (by decide) (by decide)
  have h5 := col 0 7 8 (by decide) (by decide) (by decide) (by decide)
  have h6 := col 1 6 8 (by decide) (by decide) (by decide) (by decide)
  have h7 := col 2 5 8 (by decide) (by decide) (by decide) (by decide)
  have h8 := col 3 4 8 (by decide) (by decide) (by decide) (by decide)
  rw [hQ0, e3, e6] at h1
  rw [hQ2, e4, e6] at h2
  rw [hQ1, hQ2, e7] at h3
  rw [e3, e5, e7] at h4
  rw [hQ0, e7, e8] at h5
  rw [hQ1, e6, e8] at h6
  rw [hQ2, e5, e8] at h7
  rw [e3, e4, e8] at h8
  refine core _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ h1 h2 h3 h4 h5 h6 h7 h8
  · intro h; apply hu; rw [h]; ring
  · intro h; apply hv; rw [h]; ring
  · intro h; apply hf0; rw [h]; ring
  · intro h; apply hf1; rw [h]; ring

/-- There is no rational `w` with `w² = 5`. -/
theorem not_sq_eq_five (w : ℚ) : w * w ≠ 5 := by
  intro h
  have hirr : Irrational (√5) := by
    have := Nat.Prime.irrational_sqrt Nat.prime_five
    simpa using this
  apply hirr
  refine ⟨|w|, ?_⟩
  have h' : ((w : ℝ)) ^ 2 = 5 := by rw [sq]; exact_mod_cast h
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, h']

/-- **Perles, Grünbaum.** The configuration has no realization with rational coordinates. -/
theorem not_isRealization_rat (q : Fin 9 → ℚ × ℚ) : ¬ IsRealization q := fun h =>
  let ⟨w, hw⟩ := sqrt5_of_isRealization h
  not_sq_eq_five w hw

/-- The same for real points with rational coordinates. -/
theorem not_isRealization_ratCast (q : Fin 9 → ℚ × ℚ) :
    ¬ IsRealization (fun i => (((q i).1 : ℝ), ((q i).2 : ℝ))) := by
  intro h
  apply not_isRealization_rat q
  intro a b c hab hac hbc
  rw [← h a b c hab hac hbc]
  simp only [pdet]
  constructor
  · intro h0; exact_mod_cast congrArg (fun x : ℚ => (x : ℝ)) h0
  · intro h0; exact_mod_cast h0

/-! ### A real realization -/

/-- The points over `ℤ[√5]`: an affine image of the regular pentagon (vertices `A, B, C, D`),
its inner pentagon (`E, F, G, H`) and the center `I`. -/
def pts5 : Fin 9 → ℤ√5 × ℤ√5 :=
  ![(⟨-1, 1⟩, ⟨4, 0⟩), (⟨-1, 1⟩, ⟨-4, 0⟩), (⟨-1, -1⟩, ⟨-2, 2⟩), (⟨-1, -1⟩, ⟨2, -2⟩),
    (⟨-1, 1⟩, ⟨-8, 4⟩), (⟨-1, 1⟩, ⟨8, -4⟩), (⟨4, -2⟩, ⟨6, -2⟩), (⟨4, -2⟩, ⟨-6, 2⟩),
    (⟨0, 0⟩, ⟨0, 0⟩)]

theorem pts5_isRealization : IsRealization pts5 := by
  unfold IsRealization; decide +kernel

/-- The embedding `ℤ[√5] → ℝ`. -/
noncomputable def emb : ℤ√5 →+* ℝ :=
  Zsqrtd.lift ⟨√5, by rw [Real.mul_self_sqrt (by norm_num)]; norm_num⟩

theorem emb_injective : Function.Injective emb := by
  refine Zsqrtd.lift_injective _ fun n h => ?_
  have h1 : n ≤ 2 := by nlinarith
  have h2 : -2 ≤ n := by nlinarith
  interval_cases n <;> omega

/-- The real realization. -/
noncomputable def perlesPoints : Fin 9 → ℝ × ℝ := fun i => (emb (pts5 i).1, emb (pts5 i).2)

theorem perlesPoints_isRealization : IsRealization perlesPoints := by
  intro a b c hab hac hbc
  rw [← pts5_isRealization a b c hab hac hbc]
  have : pdet (perlesPoints a) (perlesPoints b) (perlesPoints c) =
      emb (pdet (pts5 a) (pts5 b) (pts5 c)) := by
    simp [pdet, perlesPoints]
  rw [this, ← map_zero emb, emb_injective.eq_iff]

/-! ### The order type -/

/-- The order type (chirotope) of the Perles configuration `perlesPoints`. -/
noncomputable def perlesOT : Chirotope 9 := chirotope perlesPoints

theorem isRealization_iff_chirotope (P : Fin 9 → ℝ × ℝ) (hP : chirotope P = perlesOT) :
    IsRealization P := by
  intro a b c hab hac hbc
  rw [← perlesPoints_isRealization a b c hab hac hbc]
  have := congrFun (congrFun (congrFun hP a) b) c
  simp only [perlesOT, chirotope] at this
  rw [← det3_eq_pdet, ← det3_eq_pdet, ← orient_eq_zero_iff, ← orient_eq_zero_iff, this]

/-- **The Perles order type** (Grünbaum, *Convex Polytopes*, pp. 93–94): a degenerate order type
of 9 points that is realizable, but not with rational coordinates. -/
theorem perles_order_type :
    perlesOT 0 1 4 = 0 ∧ (∃ P : Fin 9 → ℝ × ℝ, chirotope P = perlesOT) ∧
      ∀ q : Fin 9 → ℚ × ℚ, chirotope (fun i => (((q i).1 : ℝ), ((q i).2 : ℝ))) ≠ perlesOT := by
  refine ⟨?_, ⟨perlesPoints, rfl⟩, fun q hq => not_isRealization_ratCast q
    (isRealization_iff_chirotope _ hq)⟩
  have := (perlesPoints_isRealization 0 1 4 (by decide) (by decide) (by decide)).2 (by decide)
  simp only [perlesOT, chirotope, orient_eq_zero_iff, det3_eq_pdet]
  exact this

end OrderTypes.Perles
