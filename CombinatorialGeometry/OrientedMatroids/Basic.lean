/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.Data.Real.Basic

/-!
# Chirotopes (oriented matroids) of rank `r` on `n` elements

Following J. Richter-Gebert, G. M. Ziegler, *Oriented matroids*, Handbook of Discrete and
Computational Geometry (1997), Section 6.2.3 (the chirotope axioms (CHI1), (CHI2)), see also
A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*
(2nd ed. 1999), Section 3.5–3.6.

A *chirotope of rank `r`* on `E = {0, …, n-1}` is an alternating sign map
`χ : Eʳ → {-, 0, +}` such that
* (CHI1) the supports `{a : χ a ≠ 0}` are the (ordered) bases of a matroid: there is a basis,
  and Steinitz exchange holds;
* (CHI2) the three-term Grassmann–Plücker relations hold: for every `λ ∈ E^{r-2}` and
  `a, b, c, d ∈ E` the set
  `{χ(λ,a,b) χ(λ,c,d), -χ(λ,a,c) χ(λ,b,d), χ(λ,a,d) χ(λ,b,c)}` contains `{-1, +1}` or equals
  `{0}`.

Here `λ` and the two free positions are encoded by a tuple `l : Fin r → Fin n` and two distinct
positions `i ≠ j` (`χ(λ,x,y) = χ (update (update l i x) j y)`); the entries of `l` at `i`, `j`
are irrelevant. Allowing `a, b, c, d ∈ λ` (excluded in the handbook) adds nothing: then all three
products vanish.

Main definitions:
* `IsChirotope χ`;
* `Realizable χ`: there are vectors `v₀, …, v_{n-1} ∈ ℝʳ` with `χ a = sign det (v_{a 0}, …)`;
* `Isomorphic χ ψ`: `χ` arises from `ψ` by relabeling, reorientation (negating elements) and a
  global sign; the classes are the *isomorphism classes* of L. Finschi's catalog
  (https://finschi.com/math/om/?p=catom). For odd `r` the global sign is a reorientation;
* `Simple χ`: no loops and no parallel elements.

Main results: `Realizable.of_isomorphic` (realizability is a property of isomorphism classes).
-/

namespace OrientedMatroids

open Matrix Function

variable {r n : ℕ}

/-- A sign map on ordered `r`-tuples of elements of `Fin n`. -/
abbrev SignMap (r n : ℕ) := (Fin r → Fin n) → SignType

/-- Three signs `{s₁, s₂, s₃}` either contain both `-1` and `+1`, or are all `0`
(the sign condition of a three-term Grassmann–Plücker relation). -/
def GPSigns (s₁ s₂ s₃ : SignType) : Prop :=
  (s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0) ∨
    ((s₁ = 1 ∨ s₂ = 1 ∨ s₃ = 1) ∧ (s₁ = -1 ∨ s₂ = -1 ∨ s₃ = -1))

instance (s₁ s₂ s₃ : SignType) : Decidable (GPSigns s₁ s₂ s₃) := by
  unfold GPSigns; infer_instance

/-- **Chirotope** of rank `r` on `Fin n` (Richter-Gebert–Ziegler, Handbook of DCG,
Section 6.2.3). -/
structure IsChirotope (χ : SignMap r n) : Prop where
  /-- Swapping two entries changes the sign. -/
  alternating : ∀ (a : Fin r → Fin n) (i j : Fin r), i ≠ j → χ (a ∘ Equiv.swap i j) = -χ a
  /-- (CHI1) The matroid has a basis. -/
  nonzero : ∃ a, χ a ≠ 0
  /-- (CHI1) Steinitz exchange for the bases `{a | χ a ≠ 0}`. -/
  exchange : ∀ a b : Fin r → Fin n, χ a ≠ 0 → χ b ≠ 0 → ∀ i, ∃ j, χ (update a i (b j)) ≠ 0
  /-- (CHI2) The three-term Grassmann–Plücker relations. -/
  gp : ∀ (l : Fin r → Fin n) (i j : Fin r), i ≠ j → ∀ a b c d : Fin n,
    let T := fun x y => χ (update (update l i x) j y)
    GPSigns (T a b * T c d) (-(T a c * T b d)) (T a d * T b c)

/-- The sign map of a vector configuration `v₀, …, v_{n-1} ∈ ℝʳ`:
`a ↦ sign det (v_{a 0}, …, v_{a (r-1)})` (the vectors are the rows). -/
noncomputable def signDet (v : Fin n → Fin r → ℝ) : SignMap r n :=
  fun a => SignType.sign (Matrix.det (Matrix.of fun i => v (a i)))

/-- `χ` is **realizable**: it is the sign map of a configuration of vectors in `ℝʳ`. -/
def Realizable (χ : SignMap r n) : Prop :=
  ∃ v : Fin n → Fin r → ℝ, χ = signDet v

/-- `χ` and `ψ` are **isomorphic**: `χ` arises from `ψ` by relabeling `π`, reorientation
(`ε e = -1` negates the element `e`) and a global sign `η`. -/
def Isomorphic (χ ψ : SignMap r n) : Prop :=
  ∃ (π : Equiv.Perm (Fin n)) (ε : Fin n → SignType) (η : SignType),
    (∀ e, ε e ≠ 0) ∧ η ≠ 0 ∧ ∀ a, χ a = η * (∏ i, ε (a i)) * ψ (π ∘ a)

/-- `e` is a **loop**: it lies in no basis. -/
def IsLoop (χ : SignMap r n) (e : Fin n) : Prop :=
  ∀ a, e ∈ Set.range a → χ a = 0

/-- `e ≠ f` are **parallel**: no basis contains both (for non-loops this means that `{e, f}`
has rank `1`). -/
def IsParallel (χ : SignMap r n) (e f : Fin n) : Prop :=
  e ≠ f ∧ ∀ a, e ∈ Set.range a → f ∈ Set.range a → χ a = 0

/-- `χ` is **simple**: no loops and no two (distinct) elements lie in no common basis. -/
def Simple (χ : SignMap r n) : Prop :=
  (∀ e, ¬IsLoop χ e) ∧ ∀ e f, ¬IsParallel χ e f

/-! ### Realizability is invariant under isomorphism -/

theorem sign_signType_cast (s : SignType) : SignType.sign (s : ℝ) = s := by
  cases s <;> simp

/-- The sign of a product of a sign and a real number. -/
theorem sign_cast_mul (s : SignType) (x : ℝ) :
    SignType.sign ((s : ℝ) * x) = s * SignType.sign x := by
  rw [sign_mul, sign_signType_cast]

/-- Scaling the rows by `c` and the columns by `u` multiplies the determinant by both
products. -/
theorem det_scale (c u : Fin r → ℝ) (M : Matrix (Fin r) (Fin r) ℝ) :
    (Matrix.of fun i j => c i * (u j * M i j)).det = (∏ i, c i) * ((∏ j, u j) * M.det) := by
  have h := Matrix.det_mul_column c (Matrix.of fun i j => u j * M i j)
  simp only [Matrix.of_apply] at h
  rw [h, Matrix.det_mul_row]

/-- The sign of a product of signs (as reals). -/
theorem sign_prod_cast {ι : Type*} (s : Finset ι) (f : ι → SignType) :
    SignType.sign (∏ i ∈ s, (f i : ℝ)) = ∏ i ∈ s, f i := by
  rw [← signHom_apply, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [signHom_apply, sign_signType_cast]

/-- Realizability is invariant under isomorphism (for `r ≥ 1`: the global sign is realized by
negating the first coordinate). -/
theorem Realizable.of_isomorphic [NeZero r] {χ ψ : SignMap r n} (h : Isomorphic χ ψ)
    (hψ : Realizable ψ) : Realizable χ := by
  obtain ⟨π, ε, η, -, -, hχ⟩ := h
  obtain ⟨w, rfl⟩ := hψ
  -- column scaling: the first coordinate times `η`
  let u : Fin r → ℝ := update 1 0 (η : ℝ)
  have hu : ∏ j, u j = (η : ℝ) := by
    rw [Fintype.prod_eq_single 0 (fun j hj => by simp [u, update_of_ne hj])]
    simp [u]
  refine ⟨fun e j => (ε e : ℝ) * (u j * w (π e) j), funext fun a => ?_⟩
  rw [hχ a, signDet, signDet]
  have := det_scale (fun i => (ε (a i) : ℝ)) u (Matrix.of fun i => w (π (a i)))
  simp only [Matrix.of_apply] at this
  simp only [Function.comp_apply]
  rw [this, hu, sign_mul, sign_prod_cast, sign_cast_mul, ← mul_assoc, mul_comm (∏ i, ε (a i)) η]

end OrientedMatroids
