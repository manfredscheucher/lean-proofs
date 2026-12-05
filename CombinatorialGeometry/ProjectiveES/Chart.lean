/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ProjectiveES.Defs
import ConvexCount.Geometry

/-!
# Affine charts of the projective plane

Removing the line `f = 0` from `ℝP²` leaves a Euclidean plane `ρ`; with two further linear forms
`X, Y` such that `f, X, Y` are linearly independent, the point `x` of `ρ` has the affine
coordinates `(X x / f x, Y x / f x)` (`Chart.pt`). Every Euclidean plane `ρ ⊂ ℝP²` with an affine
coordinate system arises this way.

* `det3_pt`: `det3 (pt a) (pt b) (pt c) · f a · f b · f c = det (f, X, Y) · det (a, b, c)`. Hence
  the orientation of three points in the chart is their orientation in `ℝ³`, reoriented by the
  signs of `f` (`chirotope_pt`).
* `chartN χ s t τ`: the reorientation that keeps `s`, gives `t` the sign `τ` and puts every other
  point to the left of `s → t`.
* `exists_edgeChart`: in general position this reorientation is realized by a chart in which
  `s = (0, 0)`, `τ t = (1, 0)` and all other points lie strictly above the `x`-axis, so `s` is the
  lowest point.
-/

namespace ProjectiveES

open OrderTypes Finset ConvexCount

variable {n : ℕ}

/-- The dot product of two vectors of `ℝ³`. -/
def dot (f x : Fin 3 → ℝ) : ℝ := f 0 * x 0 + f 1 * x 1 + f 2 * x 2

/-- The cross product of two vectors of `ℝ³`. -/
def cross (u w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]

theorem dot_cross (u w x : Fin 3 → ℝ) : dot (cross u w) x = vdet x u w := by
  simp only [dot, cross, vdet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem vdet_self13 (u w : Fin 3 → ℝ) : vdet u w u = 0 := by simp only [vdet]; ring

theorem vdet_self23 (u w : Fin 3 → ℝ) : vdet u w w = 0 := by simp only [vdet]; ring

theorem vdet_self12 (u w : Fin 3 → ℝ) : vdet u u w = 0 := by simp only [vdet]; ring

/-- The determinant of the rows of the edge chart. -/
theorem vdet_chart_rows (A B h : Fin 3 → ℝ) (c : ℝ) :
    vdet (cross B h + cross h A + c • cross A B) (cross h A) (cross A B) = vdet A B h ^ 2 := by
  simp only [cross, vdet, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem dot_smul (f x : Fin 3 → ℝ) (a : ℝ) : dot f (a • x) = a * dot f x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

/-- An affine chart: the Euclidean plane `ℝP² \ {f = 0}` with affine coordinates `X / f, Y / f`. -/
structure Chart where
  /-- The line at infinity is `f = 0`. -/
  f : Fin 3 → ℝ
  /-- The first affine coordinate is `X / f`. -/
  X : Fin 3 → ℝ
  /-- The second affine coordinate is `Y / f`. -/
  Y : Fin 3 → ℝ

namespace Chart

/-- The determinant of the three linear forms (nonzero for a chart). -/
def det (C : Chart) : ℝ := vdet C.f C.X C.Y

/-- The affine coordinates of the point `x` in the chart. -/
noncomputable def pt (C : Chart) (x : Fin 3 → ℝ) : ℝ × ℝ :=
  (dot C.X x / dot C.f x, dot C.Y x / dot C.f x)

theorem pt_smul (C : Chart) (x : Fin 3 → ℝ) {a : ℝ} (ha : a ≠ 0) : C.pt (a • x) = C.pt x := by
  simp only [pt, dot_smul, mul_div_mul_left _ _ ha]

theorem det3_pt (C : Chart) {a b c : Fin 3 → ℝ} (ha : dot C.f a ≠ 0) (hb : dot C.f b ≠ 0)
    (hc : dot C.f c ≠ 0) :
    det3 (C.pt a) (C.pt b) (C.pt c) * (dot C.f a * dot C.f b * dot C.f c) =
      C.det * vdet a b c := by
  simp only [det3_eq, pt, det]
  field_simp
  simp only [vdet, dot]
  ring

/-- The orientation of three points in a chart: their orientation in `ℝ³`, times the signs of
`f` and the sign of the chart. -/
theorem sign_det3_pt (C : Chart) {a b c : Fin 3 → ℝ} (ha : dot C.f a ≠ 0) (hb : dot C.f b ≠ 0)
    (hc : dot C.f c ≠ 0) :
    SignType.sign (det3 (C.pt a) (C.pt b) (C.pt c)) = SignType.sign C.det *
      (SignType.sign (dot C.f a) * SignType.sign (dot C.f b) * SignType.sign (dot C.f c) *
        SignType.sign (vdet a b c)) := by
  have e := congrArg SignType.sign (C.det3_pt ha hb hc)
  simp only [sign_mul] at e
  have hs : ∀ x : ℝ, x ≠ 0 → SignType.sign x * SignType.sign x = 1 := fun x hx =>
    signType_mul_self (by simpa using hx)
  calc SignType.sign (det3 (C.pt a) (C.pt b) (C.pt c))
      = SignType.sign (det3 (C.pt a) (C.pt b) (C.pt c)) *
        (SignType.sign (dot C.f a) * SignType.sign (dot C.f a)) *
        (SignType.sign (dot C.f b) * SignType.sign (dot C.f b)) *
        (SignType.sign (dot C.f c) * SignType.sign (dot C.f c)) := by
        rw [hs _ ha, hs _ hb, hs _ hc]; simp
    _ = (SignType.sign (det3 (C.pt a) (C.pt b) (C.pt c)) *
        (SignType.sign (dot C.f a) * SignType.sign (dot C.f b) * SignType.sign (dot C.f c))) *
        (SignType.sign (dot C.f a) * SignType.sign (dot C.f b) * SignType.sign (dot C.f c)) := by
        ac_rfl
    _ = _ := by rw [e]; simp only [mul_comm, mul_left_comm]

end Chart

/-- In a chart of positive determinant in which `f` has the sign `sg N i` at `v i`, the
chirotope of the chart points is the chirotope of `v` reoriented by `N`. -/
theorem chirotope_pt {v : Fin n → Fin 3 → ℝ} {C : Chart} (hC : 0 < C.det) {N : Finset (Fin n)}
    (hf : ∀ i, SignType.sign (dot C.f (v i)) = sg N i) :
    chirotope (fun i => C.pt (v i)) = reorient (vchi v) N := by
  have hne : ∀ i, dot C.f (v i) ≠ 0 := fun i h => sg_ne_zero N i (by rw [← hf, h, sign_zero])
  funext a b c
  simp only [chirotope, orient, reorient, vchi]
  rw [C.sign_det3_pt (hne a) (hne b) (hne c), hf, hf, hf, sign_pos hC, one_mul]

/-! ### The edge chart -/

/-- The sign `±1` of a Boolean (`true` = negative). -/
def bsg (τ : Bool) : SignType := if τ then -1 else 1

/-- The reorientation of the edge chart of `s, t` with sign `τ` of `t`: `s` keeps its sign, `t`
gets the sign `τ` and every other point `i` the sign `τ χ(s, t, i)`, so that it lies to the left
of `s → t`. -/
def chartN (χ : Chirotope n) (s t : Fin n) (τ : Bool) : Finset (Fin n) :=
  univ.filter fun i => i ≠ s ∧ if i = t then τ = true else bsg τ * χ s t i = -1

theorem bsg_mul_self (τ : Bool) : bsg τ * bsg τ = 1 := by cases τ <;> rfl

theorem sg_chartN_s (χ : Chirotope n) (s t : Fin n) (τ : Bool) : sg (chartN χ s t τ) s = 1 := by
  simp [sg, chartN]

theorem sg_chartN_t (χ : Chirotope n) {s t : Fin n} (hst : s ≠ t) (τ : Bool) :
    sg (chartN χ s t τ) t = bsg τ := by
  cases τ <;> simp [sg, chartN, bsg, Ne.symm hst]

theorem sg_chartN {χ : Chirotope n} {s t i : Fin n} (τ : Bool) (his : i ≠ s) (hit : i ≠ t)
    (h0 : χ s t i ≠ 0) : sg (chartN χ s t τ) i = bsg τ * χ s t i := by
  simp only [sg, chartN, mem_filter, mem_univ, true_and, his, hit, if_false, ne_eq,
    not_false_eq_true]
  revert h0
  generalize χ s t i = x
  cases τ <;> cases x <;> decide

/-- In the edge chart every point other than `s, t` lies to the left of `s → t`. -/
theorem reorient_chartN {χ : Chirotope n} (hχ : Uniform χ) {s t i : Fin n} (hst : s ≠ t)
    (τ : Bool) (his : i ≠ s) (hit : i ≠ t) : reorient χ (chartN χ s t τ) s t i = 1 := by
  have h0 := hχ.ne_zero s t i hst (Ne.symm his) (Ne.symm hit)
  simp only [reorient, sg_chartN_s, sg_chartN_t χ hst, sg_chartN τ his hit h0, one_mul]
  calc bsg τ * (bsg τ * χ s t i) * χ s t i = (bsg τ * bsg τ) * (χ s t i * χ s t i) := by ac_rfl
    _ = 1 := by rw [bsg_mul_self, signType_mul_self h0, one_mul]

/-- The value `±1` of a sign as a real number. -/
theorem sg_cast_mul_self (N : Finset (Fin n)) (i : Fin n) :
    ((sg N i : SignType) : ℝ) * (sg N i : ℝ) = 1 := by
  unfold sg; split_ifs <;> simp

theorem sign_sg_cast (N : Finset (Fin n)) (i : Fin n) : SignType.sign ((sg N i : SignType) : ℝ) =
    sg N i := by
  unfold sg; split_ifs <;> simp

/-- **The edge chart.** For points in general position, `s ≠ t` and a third point `r`, the
reorientation `chartN` is realized by a chart of positive determinant in which `s` is the lowest
point (in the lexicographic order `(y, x)` of `ConvexCount.key`). -/
theorem exists_edgeChart {v : Fin n → Fin 3 → ℝ} (hv : GenPos v) {s t r : Fin n} (hst : s ≠ t)
    (hrs : r ≠ s) (hrt : r ≠ t) (τ : Bool) :
    ∃ C : Chart, 0 < C.det ∧
      (∀ i, SignType.sign (dot C.f (v i)) = sg (chartN (vchi v) s t τ) i) ∧
      ∀ p, p ≠ s → key (C.pt (v s)) < key (C.pt (v p)) := by
  classical
  set N := chartN (vchi v) s t τ
  set w : Fin n → Fin 3 → ℝ := fun i => ((sg N i : SignType) : ℝ) • v i with hw
  set A := w s
  set B := w t
  set h := cross A B
  set D := vdet A B h
  have hws : w s = v s := by simp [hw, N, sg_chartN_s]
  -- orientations of the reoriented vectors
  have hvdet : ∀ a b c, vdet (w a) (w b) (w c) =
      ((sg N a : ℝ) * (sg N b : ℝ) * (sg N c : ℝ)) * vdet (v a) (v b) (v c) := fun a b c => by
    simp only [hw, vdet_smul]
  have hpos : ∀ i, i ≠ s → i ≠ t → 0 < vdet A B (w i) := fun i his hit => by
    have e := reorient_chartN (uniform_vchi hv) hst τ his hit
    simp only [reorient, vchi] at e
    have : SignType.sign (vdet A B (w i)) = 1 := by
      rw [hvdet, sign_mul, sign_mul, sign_mul, sign_sg_cast, sign_sg_cast, sign_sg_cast]; exact e
    exact sign_eq_one_iff.1 this
  -- `h ≠ 0`, so `D = |h|² > 0`
  have hD : D = h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 := by
    simp only [D, h, cross, vdet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hDpos : 0 < D := by
    rw [hD]
    by_contra hle
    have h0 : h 0 = 0 := by nlinarith [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg (h 2)]
    have h1 : h 1 = 0 := by nlinarith [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg (h 2)]
    have h2 : h 2 = 0 := by nlinarith [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg (h 2)]
    have := hpos r hrs hrt
    rw [show vdet A B (w r) = dot h (w r) by rw [dot_cross]; exact vdet_rot (w r) A B] at this
    simp [dot, h0, h1, h2] at this
  -- the linear forms
  set F0 := cross B h
  set F1 := cross h A
  have hF0 : ∀ x, dot F0 x = vdet x B h := fun x => dot_cross _ _ _
  have hF1 : ∀ x, dot F1 x = vdet A x h := fun x => by rw [dot_cross, vdet_rot]
  have hF2 : ∀ x, dot h x = vdet A B x := fun x => by rw [dot_cross]; exact (vdet_rot x A B).symm
  have hF2nn : ∀ i, 0 ≤ dot h (w i) := fun i => by
    rw [hF2]
    by_cases his : i = s
    · rw [his]; exact (vdet_self13 _ _).ge
    by_cases hit : i = t
    · rw [hit]; exact (vdet_self23 _ _).ge
    exact (hpos i his hit).le
  set c : ℝ := ∑ i, (|dot F0 (w i)| + |dot F1 (w i)| + 1) / dot h (w i)
  have hc : ∀ i, (|dot F0 (w i)| + |dot F1 (w i)| + 1) / dot h (w i) ≤ c := fun i =>
    single_le_sum (f := fun i => (|dot F0 (w i)| + |dot F1 (w i)| + 1) / dot h (w i))
      (fun j _ => div_nonneg (by positivity) (hF2nn j)) (mem_univ i)
  let C : Chart := ⟨F0 + F1 + c • h, F1, h⟩
  have hf : ∀ x, dot C.f x = dot F0 x + dot F1 x + c * dot h x := fun x => by
    simp only [C, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hfA : dot C.f A = D := by
    rw [hf, hF0, hF1, hF2, vdet_self12, vdet_self13]; ring
  have hfB : dot C.f B = D := by
    rw [hf, hF0, hF1, hF2, vdet_self12, vdet_self23]; ring
  have hfpos : ∀ i, 0 < dot C.f (w i) := fun i => by
    by_cases his : i = s
    · rw [his]; exact hfA ▸ hDpos
    by_cases hit : i = t
    · rw [hit]; exact hfB ▸ hDpos
    have hp := hpos i his hit
    rw [← hF2] at hp
    have hci := hc i
    rw [div_le_iff₀ hp] at hci
    rw [hf]
    nlinarith [le_abs_self (dot F0 (w i)), le_abs_self (dot F1 (w i)),
      neg_abs_le (dot F0 (w i)), neg_abs_le (dot F1 (w i))]
  refine ⟨C, ?_, fun i => ?_, fun p hps => ?_⟩
  · show 0 < vdet (F0 + F1 + c • h) F1 h
    rw [show vdet (F0 + F1 + c • h) F1 h = D ^ 2 from vdet_chart_rows A B h c]; positivity
  · have e : v i = ((sg N i : SignType) : ℝ) • w i := by
      simp only [hw, smul_smul, sg_cast_mul_self, one_smul]
    rw [e, dot_smul, sign_mul, sign_sg_cast, sign_pos (hfpos i), mul_one]
  · have hpt : ∀ i, C.pt (v i) = C.pt (w i) := fun i => by
      rw [hw]; exact (C.pt_smul _ (by unfold sg; split_ifs <;> simp)).symm
    have hs : C.pt (w s) = (0, 0) := by
      simp only [Chart.pt]
      rw [show C.X = F1 from rfl, show C.Y = h from rfl, hF1, hF2]
      have e1 : vdet A (w s) h = 0 := vdet_self12 _ _
      have e2 : vdet A B (w s) = 0 := vdet_self13 _ _
      rw [e1, e2, zero_div]
    rw [hpt, hpt, hs, key_lt_iff]
    by_cases hpt' : p = t
    · rw [hpt']
      right
      simp only [Chart.pt]
      rw [show C.X = F1 from rfl, show C.Y = h from rfl, hF1, hF2, hfB]
      have e1 : vdet A B (w t) = 0 := vdet_self23 _ _
      have e2 : vdet A (w t) h = D := rfl
      rw [e1, e2, zero_div, div_self hDpos.ne']
      exact ⟨rfl, one_pos⟩
    · left
      simp only [Chart.pt]
      rw [show C.Y = h from rfl]
      exact div_pos (hF2 _ ▸ hpos p hps hpt') (hfpos p)

end ProjectiveES
