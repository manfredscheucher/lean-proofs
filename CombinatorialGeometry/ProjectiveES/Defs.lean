/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrientedMatroids.Rank3
import ErdosSzekeres.Chains

/-!
# Projective k-gons and k-holes: combinatorial definitions

M. Balko, M. Scheucher, P. Valtr, *Erdős–Szekeres-type problems in the real projective plane*,
SoCG 2022, https://arxiv.org/abs/2203.07518 (theorem numbers refer to the arXiv version).

A point of the real projective plane `ℝP²` is a nonzero vector `v ∈ ℝ³` up to (also negative)
scaling; a point `(x, y)` of the plane `ℝ² ⊂ ℝP²` is the vector `vec (x, y) = (1, x, y)`. The
orientation of three vectors is `vchi v a b c = sign det (v a, v b, v c)`; it equals
`OrientedMatroids.signDet` (`vchi_eq_signDet`) and, for points of `ℝ²`, `OrderTypes.chirotope`
(`vchi_vec`). Rescaling `v i` by a negative factor *reorients* the element `i` (`reorient`).

A projective polygon with vertex set `G` is the image in `ℝP²` of the cone spanned by the
vectors `ε i • v i` (`i ∈ G`) for signs `ε`; the signs `ε` and `-ε` give the same polygon. We
encode `ε` by the set `N` of negated elements. In terms of the chirotope:

* `InPTri ψ a b c d`: `ψ a b d = ψ b c d = ψ c a d`, i.e. (by Cramer's rule, for distinct
  points in general position) `d` or `-d` lies in the cone spanned by `a, b, c`: the projective
  point `d` lies in the projective triangle `a b c`. For points of `ℝ²` without reorientation this is `ErdosSzekeres.InTriangle`.
* `IsPGon χ G N`: no element of `G` lies in the projective triangle of three others (after
  negating `N`). This is the combinatorial form of the paper's projective `|G|`-gon (Definition 1;
  equivalently, the points are in convex position in some affine chart in which the linear form
  of the line at infinity has the signs `N` on `G`, see `ProjectiveES.isPGon_iff_chart`).
* `IsPHole χ G N`: moreover no point outside `G` lies in such a triangle (Definition 2).
* `pgons χ k`, `pholes χ k`: the projective `k`-gons and `k`-holes, one representative `(G, N)`
  per sign class, normalized by `N ⊆ G` and `min G ∉ N` (`Normal`). For points in general
  position, distinct sign classes are distinct polygons as subsets of `ℝP²`
  (`ProjectiveES.ppoly_inj`, `ProjectiveES.card_normSet_eq_ncard` in `ProjectiveES.Polygon`).

`IsPGon` and `IsPHole` depend on `N` only through the signs on `G` up to a global sign
(`isPGon_congr`, `isPHole_congr`).
-/

namespace ProjectiveES

open OrderTypes Finset

variable {n : ℕ}

/-! ### Vectors and their chirotope -/

/-- The determinant of three vectors of `ℝ³` (as rows). -/
def vdet (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

theorem vdet_rot (u v w : Fin 3 → ℝ) : vdet v w u = vdet u v w := by simp only [vdet]; ring

theorem vdet_swap (u v w : Fin 3 → ℝ) : vdet u w v = -vdet u v w := by simp only [vdet]; ring

theorem vdet_smul (a b c : ℝ) (u v w : Fin 3 → ℝ) :
    vdet (a • u) (b • v) (c • w) = a * b * c * vdet u v w := by
  simp only [vdet, Pi.smul_apply, smul_eq_mul]; ring

/-- The chirotope of a configuration of vectors (points of `ℝP²`). -/
noncomputable def vchi (v : Fin n → Fin 3 → ℝ) : Chirotope n :=
  fun a b c => SignType.sign (vdet (v a) (v b) (v c))

/-- General position: any three distinct vectors are linearly independent (no three of the
points of `ℝP²` lie on a projective line). -/
def GenPos (v : Fin n → Fin 3 → ℝ) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → vdet (v a) (v b) (v c) ≠ 0

/-- `vchi` is the sign map `OrientedMatroids.signDet` of the vector configuration. -/
theorem vchi_eq_signDet (v : Fin n → Fin 3 → ℝ) (a b c : Fin n) :
    vchi v a b c = OrientedMatroids.signDet v ![a, b, c] := by
  rw [OrientedMatroids.Rank3.signDet_apply, OrientedMatroids.Rank3.det_rows]; rfl

/-- The point `(x, y)` of `ℝ² ⊂ ℝP²` as the vector `(1, x, y)`. -/
def vec (p : ℝ × ℝ) : Fin 3 → ℝ := ![1, p.1, p.2]

theorem vdet_vec (p q r : ℝ × ℝ) : vdet (vec p) (vec q) (vec r) = det3 p q r := by
  simp only [vdet, vec, det3_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem vchi_vec (P : Fin n → ℝ × ℝ) : vchi (vec ∘ P) = chirotope P := by
  funext a b c; simp [vchi, chirotope, orient, vdet_vec]

theorem genPos_vec_iff (P : Fin n → ℝ × ℝ) : GenPos (vec ∘ P) ↔ Nondegenerate P := by
  simp only [GenPos, Nondegenerate, Function.comp, vdet_vec, ne_eq, orient, sign_eq_zero_iff]

/-! ### Uniform chirotopes and reorientation -/

/-- An alternating sign map on triples that is nonzero on distinct triples (a uniform rank-3
chirotope without the Grassmann–Plücker relations, which are not needed here). -/
structure Uniform (χ : Chirotope n) : Prop where
  rot : ∀ a b c, χ b c a = χ a b c
  swap : ∀ a b c, χ a c b = -χ a b c
  ne_zero : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → χ a b c ≠ 0

theorem uniform_vchi {v : Fin n → Fin 3 → ℝ} (hv : GenPos v) : Uniform (vchi v) where
  rot a b c := by simp only [vchi, vdet_rot]
  swap a b c := by simp only [vchi]; rw [vdet_swap, Left.sign_neg]
  ne_zero a b c hab hac hbc := by simpa [vchi] using hv a b c hab hac hbc

/-- The sign of the element `a` after negating the elements of `N`. -/
def sg (N : Finset (Fin n)) (a : Fin n) : SignType := if a ∈ N then -1 else 1

/-- The chirotope after negating the elements of `N` (reorientation). -/
def reorient (χ : Chirotope n) (N : Finset (Fin n)) : Chirotope n :=
  fun a b c => sg N a * sg N b * sg N c * χ a b c

theorem sg_mul_self (N : Finset (Fin n)) (a : Fin n) : sg N a * sg N a = 1 := by
  unfold sg; split_ifs <;> rfl

theorem sg_ne_zero (N : Finset (Fin n)) (a : Fin n) : sg N a ≠ 0 := by
  unfold sg; split_ifs <;> decide

theorem signType_mul_self {e : SignType} (he : e ≠ 0) : e * e = 1 := by
  cases e <;> first | rfl | exact absurd rfl he

theorem Uniform.reorient {χ : Chirotope n} (hχ : Uniform χ) (N : Finset (Fin n)) :
    Uniform (reorient χ N) where
  rot a b c := by simp only [ProjectiveES.reorient, hχ.rot a b c]; ac_rfl
  swap a b c := by
    simp only [ProjectiveES.reorient, hχ.swap a b c, mul_neg]
    congr 1; ac_rfl
  ne_zero a b c hab hac hbc := by
    simp only [ProjectiveES.reorient, ne_eq, mul_eq_zero, sg_ne_zero, false_or]
    exact hχ.ne_zero a b c hab hac hbc

/-! ### Projective triangles, gons and holes -/

/-- `d` lies in the projective triangle `a b c`: `ψ a b d = ψ b c d = ψ c a d`, i.e. `d` or `-d`
lies in the cone spanned by `a, b, c`. -/
def InPTri (ψ : Chirotope n) (a b c d : Fin n) : Prop := ψ a b d = ψ b c d ∧ ψ b c d = ψ c a d

instance (ψ : Chirotope n) (a b c d : Fin n) : Decidable (InPTri ψ a b c d) := by
  unfold InPTri; infer_instance

/-- **Projective gon** (combinatorial form of Definition 1): after negating `N`, no element of `G`
lies in the projective triangle of three other elements of `G`. -/
def IsPGon (χ : Chirotope n) (G N : Finset (Fin n)) : Prop :=
  ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, ∀ d ∈ G, a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c →
    ¬ InPTri (reorient χ N) a b c d

/-- **Projective hole** (Definition 2): a projective gon such that no other point lies in the
projective triangle of three of its vertices. -/
def IsPHole (χ : Chirotope n) (G N : Finset (Fin n)) : Prop :=
  IsPGon χ G N ∧ ∀ q, q ∉ G → ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, a ≠ b → a ≠ c → b ≠ c →
    ¬ InPTri (reorient χ N) a b c q

instance (χ : Chirotope n) (G N : Finset (Fin n)) : Decidable (IsPGon χ G N) := by
  unfold IsPGon; infer_instance

instance (χ : Chirotope n) (G N : Finset (Fin n)) : Decidable (IsPHole χ G N) := by
  unfold IsPHole; infer_instance

/-- The normalized representative of a sign class on `G`: `N ⊆ G` and the smallest element of
`G` is not negated. -/
def Normal (G N : Finset (Fin n)) : Prop := N ⊆ G ∧ ∀ a ∈ N, ∃ b ∈ G, b < a

instance (G N : Finset (Fin n)) : Decidable (Normal G N) := by unfold Normal; infer_instance

/-- The projective `k`-gons of `χ`: the normalized sign classes `(G, N)` with `|G| = k`. -/
def pgons (χ : Chirotope n) (k : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  univ.filter fun GN => GN.1.card = k ∧ Normal GN.1 GN.2 ∧ IsPGon χ GN.1 GN.2

/-- The projective `k`-holes of `χ`: the normalized sign classes `(G, N)` with `|G| = k`. -/
def pholes (χ : Chirotope n) (k : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  univ.filter fun GN => GN.1.card = k ∧ Normal GN.1 GN.2 ∧ IsPHole χ GN.1 GN.2

/-! ### Invariance under the sign class -/

theorem reorient_congr {χ : Chirotope n} {N N' : Finset (Fin n)} {e e' : SignType}
    (he : e * e = 1) {a b d : Fin n} (ha : sg N' a = e * sg N a) (hb : sg N' b = e * sg N b)
    (hd : sg N' d = e' * sg N d) : reorient χ N' a b d = e' * reorient χ N a b d := by
  simp only [reorient, ha, hb, hd]
  calc e * sg N a * (e * sg N b) * (e' * sg N d) * χ a b d
      = (e * e) * e' * (sg N a * sg N b * sg N d * χ a b d) := by ac_rfl
    _ = _ := by rw [he, one_mul]

/-- `InPTri` only depends on the signs of `a, b, c` up to a global sign and not on the sign of
`d`. -/
theorem inPTri_congr {χ : Chirotope n} {N N' : Finset (Fin n)} {e : SignType} (he : e * e = 1)
    {a b c d : Fin n} (ha : sg N' a = e * sg N a) (hb : sg N' b = e * sg N b)
    (hc : sg N' c = e * sg N c) :
    InPTri (reorient χ N') a b c d ↔ InPTri (reorient χ N) a b c d := by
  obtain ⟨e', hd, he'⟩ : ∃ e', sg N' d = e' * sg N d ∧ e' * e' = 1 :=
    ⟨sg N' d * sg N d, by rw [mul_assoc, sg_mul_self, mul_one],
      signType_mul_self (mul_ne_zero (sg_ne_zero _ _) (sg_ne_zero _ _))⟩
  have canc : ∀ x y : SignType, e' * x = e' * y ↔ x = y := fun x y =>
    ⟨fun h => calc x = e' * e' * x := by rw [he', one_mul]
      _ = e' * (e' * y) := by rw [mul_assoc, h]
      _ = y := by rw [← mul_assoc, he', one_mul], fun h => h ▸ rfl⟩
  simp only [InPTri, reorient_congr he ha hb hd, reorient_congr he hb hc hd,
    reorient_congr he hc ha hd, canc]

theorem isPGon_congr {χ : Chirotope n} {G N N' : Finset (Fin n)} {e : SignType} (he : e * e = 1)
    (h : ∀ x ∈ G, sg N' x = e * sg N x) : IsPGon χ G N' ↔ IsPGon χ G N := by
  unfold IsPGon
  refine forall₂_congr fun a ha => forall₂_congr fun b hb => forall₂_congr fun c hc =>
    forall₂_congr fun d hd => ?_
  rw [inPTri_congr he (h a ha) (h b hb) (h c hc)]

theorem isPHole_congr {χ : Chirotope n} {G N N' : Finset (Fin n)} {e : SignType} (he : e * e = 1)
    (h : ∀ x ∈ G, sg N' x = e * sg N x) : IsPHole χ G N' ↔ IsPHole χ G N := by
  unfold IsPHole
  rw [isPGon_congr he h]
  refine and_congr Iff.rfl (forall_congr' fun q => forall_congr' fun _ =>
    forall₂_congr fun a ha => forall₂_congr fun b hb => forall₂_congr fun c hc => ?_)
  rw [inPTri_congr he (h a ha) (h b hb) (h c hc)]

theorem sg_sdiff {G N : Finset (Fin n)} {x : Fin n} (hx : x ∈ G) : sg (G \ N) x = -1 * sg N x := by
  unfold sg; by_cases h : x ∈ N <;> simp [h, hx]

theorem sg_inter {G N : Finset (Fin n)} {x : Fin n} (hx : x ∈ G) : sg (N ∩ G) x = 1 * sg N x := by
  unfold sg; by_cases h : x ∈ N <;> simp [h, hx]

/-- The global sign flip `ε ↦ -ε` gives the same projective gon. -/
theorem isPGon_sdiff_iff {χ : Chirotope n} {G N : Finset (Fin n)} :
    IsPGon χ G (G \ N) ↔ IsPGon χ G N :=
  isPGon_congr (e := -1) rfl fun _ hx => sg_sdiff hx

theorem isPHole_sdiff_iff {χ : Chirotope n} {G N : Finset (Fin n)} :
    IsPHole χ G (G \ N) ↔ IsPHole χ G N :=
  isPHole_congr (e := -1) rfl fun _ hx => sg_sdiff hx

theorem isPGon_inter_iff {χ : Chirotope n} {G N : Finset (Fin n)} :
    IsPGon χ G (N ∩ G) ↔ IsPGon χ G N :=
  isPGon_congr (e := 1) rfl fun _ hx => sg_inter hx

theorem isPHole_inter_iff {χ : Chirotope n} {G N : Finset (Fin n)} :
    IsPHole χ G (N ∩ G) ↔ IsPHole χ G N :=
  isPHole_congr (e := 1) rfl fun _ hx => sg_inter hx

end ProjectiveES
