/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Translate.LevelsQuad
import ErdosSzekeres.Chains
import OrderTypes.Chirotope3

/-!
# Point sets in the plane as 3-signotopes

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Sections 4.3 and 6.5; S. Felsner, H. Weil, *Sweeps, arrangements and signotopes*,
Discrete Appl. Math. 109 (2001). A set of `n` points in general position, labeled by increasing
`x`-coordinate, gives the sign function `ptSig P {a, b, c} = +` iff `P a, P b, P c` (`a < b < c`)
is counterclockwise (`0 < OrderTypes.det3`). This file proves that it is a 3-signotope and that the
combinatorial notions of `Translate.Levels*` mean what they should for the points, so that the
results proved there for signotopes hold for point sets.

* `isSig_ptSig`: the orientations of a point set sorted by `x` form a 3-signotope. The two
  ingredients are `ErdosSzekeres.four_point` (`abc`, `bcd` of equal sign force `abd`, `acd` of that
  sign) and the identity `[bcd] - [acd] + [abd] - [abc] = 0`.
* `sgn3_ptSig`: the alternating extension `sgn3` of `ptSig P` is the chirotope of `P`
  (`OrderTypes.chirotope`); only general position is needed.
* `lvl_ptSig`, `lvl_ptSig_swap`: `lvl (ptSig P) a b` is the number of points strictly to the right
  of the directed line from `P a` to `P b`, and `lvl (ptSig P) b a` the number to its left.
* `convexPos_ptSig_iff`, `numConvex_ptSig`: `ConvexPos` is convex position of the four points
  (Mathlib's `ConvexIndependent`), so `numConvex (ptSig P)` is the number of 4-subsets of the
  points in convex position.

Corollaries for point sets: `numConvex_add_sum_points` (Felsner Lemma 4.11),
`four_mul_numConvex_ge_points` (Felsner Thm 4.10, in the exact form of
`Translate.Allowable.four_mul_numConvex_ge`), `card_le_kEdges_points` (Felsner Thm 4.16, the
`≤ k`-edge bound), `isJEdge_ptSig_iff` (`j`-edges of the point set).

Main definition (new core definition): `ptSig`.
-/

open Finset OrderTypes

namespace Translate.Allowable

open Pca.Great.Sig ErdosSzekeres

variable {n : ℕ}

/-! ## The signotope of a point set -/

/-- The triangle signs of a point set: for `a < b < c` the sign of `{a, b, c}` is `+` iff the
points `P a, P b, P c` are in counterclockwise order. -/
noncomputable def ptSig (P : Fin n → ℝ × ℝ) : Finset (Fin n) → Bool := fun S => by
  classical
  exact decide (∃ a b c : Fin n, a < b ∧ b < c ∧ S = {a, b, c} ∧ 0 < det3 (P a) (P b) (P c))

lemma ptSig_triple (P : Fin n → ℝ × ℝ) {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    ptSig P {a, b, c} = decide (0 < det3 (P a) (P b) (P c)) := by
  unfold ptSig
  rw [decide_eq_decide]
  constructor
  · rintro ⟨a', b', c', h1, h2, hS, ht⟩
    obtain ⟨rfl, rfl, rfl⟩ := triple_eq hab hbc h1 h2 hS
    exact ht
  · exact fun h => ⟨a, b, c, hab, hbc, rfl, h⟩

private lemma det3_ne_zero {P : Fin n → ℝ × ℝ} (hnd : Nondegenerate P) {a b c : Fin n} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : det3 (P a) (P b) (P c) ≠ 0 :=
  (orient_eq_zero_iff _ _ _).not.1 (hnd a b c hab hac hbc)

/-- **Point sets are 3-signotopes** (Felsner–Weil 2001; Felsner Section 6.5): the orientations of a
point set in general position, sorted along a direction `x + t y`, are monotone on every 4-set. -/
theorem isSig_ptSig_lin {P : Fin n → ℝ × ℝ} (t : ℝ) (hl : StrictMono fun i => lin t (P i))
    (hnd : Nondegenerate P) : IsSig (ptSig P) := by
  intro x₁ x₂ x₃ x₄ h12 h23 h34
  have h13 := h12.trans h23
  have h24 := h23.trans h34
  have h14 := h13.trans h34
  rw [ptSig_triple P h23 h34, ptSig_triple P h13 h34, ptSig_triple P h12 h24,
    ptSig_triple P h12 h23]
  set D1 := det3 (P x₁) (P x₂) (P x₃)
  set D2 := det3 (P x₁) (P x₂) (P x₄)
  set D3 := det3 (P x₁) (P x₃) (P x₄)
  set D4 := det3 (P x₂) (P x₃) (P x₄)
  have i4 : D4 - D3 + D2 - D1 = 0 := by simp only [D1, D2, D3, D4, det3_eq]; ring
  have fp : 0 < D1 → 0 < D4 → 0 < D2 ∧ 0 < D3 := fun a b => by
    simpa using four_point t 1 (hl h12) (hl h23) (hl h34) (by simpa using a) (by simpa using b)
  have fm : D1 < 0 → D4 < 0 → D2 < 0 ∧ D3 < 0 := fun a b => by
    have := four_point t (-1) (hl h12) (hl h23) (hl h34) (by linarith) (by linarith)
    constructor <;> linarith [this.1, this.2]
  have s : ∀ D : ℝ, D ≠ 0 → (0 < D ∧ decide (0 < D) = true) ∨ (D < 0 ∧ decide (0 < D) = false) :=
    fun D hD => by
      rcases lt_or_gt_of_ne hD with h | h
      · exact Or.inr ⟨h, by simp [h.not_gt]⟩
      · exact Or.inl ⟨h, by simp [h]⟩
  rcases s D1 (det3_ne_zero hnd h12.ne h13.ne h23.ne) with ⟨a1, e1⟩ | ⟨a1, e1⟩ <;>
  rcases s D2 (det3_ne_zero hnd h12.ne h14.ne h24.ne) with ⟨a2, e2⟩ | ⟨a2, e2⟩ <;>
  rcases s D3 (det3_ne_zero hnd h13.ne h14.ne h34.ne) with ⟨a3, e3⟩ | ⟨a3, e3⟩ <;>
  rcases s D4 (det3_ne_zero hnd h23.ne h24.ne h34.ne) with ⟨a4, e4⟩ | ⟨a4, e4⟩ <;>
  rw [e1, e2, e3, e4] <;>
  first
    | decide
    | (exfalso; linarith)
    | (exfalso; have := fp a1 a4; linarith [this.1, this.2])
    | (exfalso; have := fm a1 a4; linarith [this.1, this.2])

/-- **Point sets are 3-signotopes**, sorted by `x` (the case `t = 0` of `isSig_ptSig_lin`). -/
theorem isSig_ptSig {P : Fin n → ℝ × ℝ} (hx : StrictMono fun i => (P i).1)
    (hnd : Nondegenerate P) : IsSig (ptSig P) :=
  isSig_ptSig_lin 0 (by simpa [lin] using hx) hnd

/-! ## The sign map is the chirotope -/

lemma sgn3_ptSig_sorted {P : Fin n → ℝ × ℝ} (hnd : Nondegenerate P) {x y z : Fin n} (hxy : x < y)
    (hyz : y < z) : sgn3 (ptSig P) x y z = chirotope P x y z := by
  rw [sgn3_of_lt _ hxy hyz, ptSig_triple P hxy hyz, chirotope, orient]
  rcases lt_or_gt_of_ne (det3_ne_zero hnd hxy.ne (hxy.trans hyz).ne hyz.ne) with h | h
  · simp [h.not_gt, h, bsign]
  · simp [h, bsign]

/-- **The sign map of `ptSig P` is the chirotope of `P`**: `sgn3 (ptSig P) x y z` is the sign of
`det3 (P x) (P y) (P z)` for all `x, y, z` (general position suffices, no sorting). -/
theorem sgn3_ptSig {P : Fin n → ℝ × ℝ} (hnd : Nondegenerate P) (x y z : Fin n) :
    sgn3 (ptSig P) x y z = chirotope P x y z := by
  have k := fun {x y z : Fin n} (h1 : x < y) (h2 : y < z) => sgn3_ptSig_sorted hnd h1 h2
  have s12 : ∀ x y z : Fin n, sgn3 (ptSig P) y x z = chirotope P y x z →
      sgn3 (ptSig P) x y z = chirotope P x y z := fun x y z h => by
    rw [sgn3_swap12, chirotope, orient_swap12] at h
    rw [chirotope]
    exact neg_inj.1 h
  have s23 : ∀ x y z : Fin n, sgn3 (ptSig P) x z y = chirotope P x z y →
      sgn3 (ptSig P) x y z = chirotope P x y z := fun x y z h => by
    rw [sgn3_swap23, chirotope, orient_swap23] at h
    rw [chirotope]
    exact neg_inj.1 h
  have z0 : ∀ p q r : ℝ × ℝ, p = q ∨ p = r ∨ q = r → orient p q r = 0 := by
    rintro p q r (rfl | rfl | rfl) <;> rw [orient_eq_zero_iff, det3_eq] <;> ring
  have d0 : ∀ x y z : Fin n, x = y ∨ x = z ∨ y = z → sgn3 (ptSig P) x y z = chirotope P x y z := by
    rintro x y z (rfl | rfl | rfl) <;> simp [sgn3, ori_self, chirotope, z0]
  rcases lt_trichotomy x y with h1 | rfl | h1
  · rcases lt_trichotomy y z with h2 | rfl | h2
    · exact k h1 h2
    · exact d0 _ _ _ (by simp)
    · rcases lt_trichotomy x z with h3 | rfl | h3
      · exact s23 _ _ _ (k h3 h2)
      · exact d0 _ _ _ (by simp)
      · exact s23 _ _ _ (s12 _ _ _ (k h3 h1))
  · exact d0 _ _ _ (by simp)
  · rcases lt_trichotomy x z with h3 | rfl | h3
    · exact s12 _ _ _ (k h1 h3)
    · exact d0 _ _ _ (by simp)
    · rcases lt_trichotomy y z with h2 | rfl | h2
      · exact s12 _ _ _ (s23 _ _ _ (k h2 h3))
      · exact d0 _ _ _ (by simp)
      · exact s12 _ _ _ (s23 _ _ _ (s12 _ _ _ (k h2 h1)))

lemma sgn3_ptSig_eq_neg_one {P : Fin n → ℝ × ℝ} (hnd : Nondegenerate P) (x y z : Fin n) :
    sgn3 (ptSig P) x y z = -1 ↔ det3 (P x) (P y) (P z) < 0 := by
  rw [sgn3_ptSig hnd, chirotope, orient, sign_eq_neg_one_iff]

/-- **Levels of a point set**: `lvl (ptSig P) a b` is the number of points strictly to the right
of the directed line from `P a` to `P b`. -/
theorem lvl_ptSig {P : Fin n → ℝ × ℝ} (hnd : Nondegenerate P) (a b : Fin n) :
    lvl (ptSig P) a b = (univ.filter fun z => det3 (P a) (P b) (P z) < 0).card := by
  unfold lvl
  simp only [sgn3_ptSig_eq_neg_one hnd]

/-- `lvl (ptSig P) b a` is the number of points strictly to the left of the directed line from
`P a` to `P b`. -/
theorem lvl_ptSig_swap {P : Fin n → ℝ × ℝ} (hnd : Nondegenerate P) (a b : Fin n) :
    lvl (ptSig P) b a = (univ.filter fun z => 0 < det3 (P a) (P b) (P z)).card := by
  rw [lvl_ptSig hnd]
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and, det3_swap12 (P a)]
  constructor <;> intro h <;> linarith

/-- The `j`-edges of `ptSig P` are the pairs `{a, b}` with exactly `j` points on one side of the
line through `P a` and `P b` (Felsner Section 4.1, undirected). -/
theorem isJEdge_ptSig_iff {P : Fin n → ℝ × ℝ} (hnd : Nondegenerate P) (j : ℕ) (a b : Fin n) :
    IsJEdge (ptSig P) j a b ↔ a ≠ b ∧
      ((univ.filter fun z => det3 (P a) (P b) (P z) < 0).card = j ∨
        (univ.filter fun z => 0 < det3 (P a) (P b) (P z)).card = j) := by
  rw [IsJEdge, lvl_ptSig hnd, lvl_ptSig_swap hnd]

/-! ## Convex position -/

/-- `InTri` for `ptSig P` is `ErdosSzekeres.InTriangle` for the points. -/
theorem inTri_ptSig_iff {P : Fin n → ℝ × ℝ} (hnd : Nondegenerate P) (x y z b : Fin n) :
    InTri (ptSig P) x y z b ↔ InTriangle (P x) (P y) (P z) (P b) := by
  simp only [InTri, InTriangle, sgn3_ptSig hnd, chirotope, orient, ← sign_mul, sign_eq_one_iff]

/-- A point outside a non-degenerate triangle is separated from its corners by a closed
half-plane bounded by one of the edges. -/
lemma exists_sep_of_not_inTriangle {x y z b : ℝ × ℝ} (h0 : det3 x y z ≠ 0)
    (h1 : det3 x y b ≠ 0) (h2 : det3 y z b ≠ 0) (h3 : det3 z x b ≠ 0) (h : ¬ InTriangle x y z b) :
    ∃ C : Set (ℝ × ℝ), Convex ℝ C ∧ b ∉ C ∧ x ∈ C ∧ y ∈ C ∧ z ∈ C := by
  simp only [InTriangle, not_and_or, not_lt] at h
  set A := det3 x y z
  have r1 : det3 y z x = A := det3_rotate x y z
  have r2 : det3 z x y = A := by rw [← r1, det3_rotate]
  have e : ∀ u v : ℝ × ℝ, det3 u v u = 0 ∧ det3 u v v = 0 := fun u v => by
    constructor <;> rw [det3_eq] <;> ring
  have half : ∀ u v w : ℝ × ℝ, det3 u v w = A → A * det3 u v b < 0 →
      ∃ C : Set (ℝ × ℝ), Convex ℝ C ∧ b ∉ C ∧ u ∈ C ∧ v ∈ C ∧ w ∈ C := by
    intro u v w hw hb
    refine ⟨{p | 0 ≤ A * det3 u v p}, (convex_of_affine fun p q t => det3_affine A u v p q t).1,
      ?_, ?_, ?_, ?_⟩ <;> simp only [Set.mem_ofPred_eq, not_le, (e u v).1, (e u v).2, mul_zero,
        le_refl, hw, hb]
    exact mul_self_nonneg A
  rcases h with h | h | h
  · exact half x y z rfl (lt_of_le_of_ne h (mul_ne_zero h0 h1))
  · obtain ⟨C, hC, hb, hy, hz, hx⟩ := half y z x r1 (lt_of_le_of_ne h (mul_ne_zero h0 h2))
    exact ⟨C, hC, hb, hx, hy, hz⟩
  · obtain ⟨C, hC, hb, hz, hx, hy⟩ := half z x y r2 (lt_of_le_of_ne h (mul_ne_zero h0 h3))
    exact ⟨C, hC, hb, hx, hy, hz⟩

/-- **Convex position**: four points `P a, P b, P c, P d` (`a < b < c < d`) are in convex position
(`ConvexIndependent`, indexed by the 4-set `S`) iff `ConvexPos (ptSig P) a b c d`. -/
theorem convexPos_ptSig_iff {P : Fin n → ℝ × ℝ} (hnd : Nondegenerate P) {S : Finset (Fin n)}
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) (hS : S = {a, b, c, d}) :
    ConvexPos (ptSig P) a b c d ↔ ConvexIndependent ℝ (fun x : S => P x) := by
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have had := hac.trans hcd
  have mem : ∀ w, w ∈ S ↔ w = a ∨ w = b ∨ w = c ∨ w = d := by simp [hS]
  constructor
  · rintro ⟨n1, n2, n3, n4⟩
    refine convexIndependent_of_sep _ fun ⟨i, hi⟩ => ?_
    have sep : ∀ j k l, j ≠ i → k ≠ i → l ≠ i → j ≠ k → k ≠ l → j ≠ l →
        ¬ InTri (ptSig P) j k l i → (∀ w ∈ S, w = i ∨ w = j ∨ w = k ∨ w = l) →
        ∃ C : Set (ℝ × ℝ), Convex ℝ C ∧ P i ∉ C ∧
          ∀ w : S, w ≠ ⟨i, hi⟩ → (fun x : S => P x) w ∈ C := by
      intro j k l hji hki hli hjk hkl hjl hn hcov
      rw [inTri_ptSig_iff hnd] at hn
      obtain ⟨C, hC, hiC, hjC, hkC, hlC⟩ := exists_sep_of_not_inTriangle
        (det3_ne_zero hnd hjk hjl hkl) (det3_ne_zero hnd hjk hji hki)
        (det3_ne_zero hnd hkl hki hli) (det3_ne_zero hnd hjl.symm hli hji) hn
      refine ⟨C, hC, hiC, fun ⟨w, hw⟩ hne => ?_⟩
      have hwi : w ≠ i := fun e => hne (Subtype.ext e)
      rcases hcov w hw with rfl | rfl | rfl | rfl
      · exact absurd rfl hwi
      · exact hjC
      · exact hkC
      · exact hlC
    have cov : ∀ w ∈ S, w = a ∨ w = b ∨ w = c ∨ w = d := fun w hw => (mem w).1 hw
    rcases (mem i).1 hi with rfl | rfl | rfl | rfl
    · exact sep b c d hab.ne' hac.ne' had.ne' hbc.ne hcd.ne hbd.ne n1 (by simpa using cov)
    · exact sep a c d hab.ne hbc.ne' hbd.ne' hac.ne hcd.ne had.ne n2
        (fun w hw => by have := cov w hw; tauto)
    · exact sep a b d hac.ne hbc.ne hcd.ne' hab.ne hbd.ne had.ne n3
        (fun w hw => by have := cov w hw; tauto)
    · exact sep a b c had.ne hbd.ne hcd.ne hab.ne hbc.ne hac.ne n4
        (fun w hw => by have := cov w hw; tauto)
  · intro hci
    have notIn : ∀ i j k l, i ∈ S → j ∈ S → k ∈ S → l ∈ S → j ≠ i → k ≠ i → l ≠ i →
        ¬ InTri (ptSig P) j k l i := by
      intro i j k l hi hj hk hl hji hki hli hin
      rw [inTri_ptSig_iff hnd] at hin
      have h := mem_convexHull_of_inTriangle hin
      refine hci {x | x.1 ≠ i} ⟨i, hi⟩ (convexHull_mono ?_ h) rfl
      rintro _ hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨⟨j, hj⟩, hji, rfl⟩
      · exact ⟨⟨k, hk⟩, hki, rfl⟩
      · exact ⟨⟨l, hl⟩, hli, rfl⟩
    have ma := (mem a).2 (by simp)
    have mb := (mem b).2 (by simp)
    have mc := (mem c).2 (by simp)
    have md := (mem d).2 (by simp)
    exact ⟨notIn a b c d ma mb mc md hab.ne' hac.ne' had.ne',
      notIn b a c d mb ma mc md hab.ne hbc.ne' hbd.ne',
      notIn c a b d mc ma mb md hac.ne hbc.ne hcd.ne',
      notIn d a b c md ma mb mc had.ne hbd.ne hcd.ne⟩

/-- A sorted 4-set has only one sorted representation. -/
private lemma quad_eq {a b c d a' b' c' d' : Fin n} (h1 : a < b) (h2 : b < c) (h3 : c < d) (h1' : a' < b')
    (h2' : b' < c') (h3' : c' < d') (h : ({a, b, c, d} : Finset (Fin n)) = {a', b', c', d'}) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have m : ∀ x, x ∈ ({a, b, c, d} : Finset (Fin n)) ↔ x ∈ ({a', b', c', d'} : Finset (Fin n)) :=
    fun x => by rw [h]
  have m1 := (m a).1 (by simp)
  have m2 := (m b).1 (by simp)
  have m3 := (m c).1 (by simp)
  have m4 := (m d).1 (by simp)
  have m5 := (m a').2 (by simp)
  have m6 := (m b').2 (by simp)
  have m7 := (m c').2 (by simp)
  have m8 := (m d').2 (by simp)
  clear m h
  simp only [mem_insert, mem_singleton, Fin.ext_iff] at m1 m2 m3 m4 m5 m6 m7 m8
  simp only [Fin.lt_def] at h1 h2 h3 h1' h2' h3'
  have ea : (a : ℕ) = a' := by clear m2 m3 m4 m6 m7 m8; omega
  have ed : (d : ℕ) = d' := by clear m1 m2 m3 m5 m6 m7; omega
  have eb : (b : ℕ) = b' := by clear m1 m3 m4 m5 m7 m8; omega
  have ec : (c : ℕ) = c' := by clear m1 m2 m4 m5 m6 m8; omega
  exact ⟨Fin.ext ea, Fin.ext eb, Fin.ext ec, Fin.ext ed⟩

open Classical in
/-- **`numConvex` counts convex quadrilaterals**: for points in general position, the number
`numConvex (ptSig P)` of sorted 4-tuples with `ConvexPos` is the number of 4-subsets of the points
in convex position. -/
theorem numConvex_ptSig {P : Fin n → ℝ × ℝ} (hnd : Nondegenerate P) :
    numConvex (ptSig P) = ((univ.powersetCard 4).filter fun S : Finset (Fin n) =>
      ConvexIndependent ℝ (fun x : S => P x)).card := by
  unfold numConvex
  refine card_bij (fun q _ => ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin n))) ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ hq
    simp only [quads, mem_filter, mem_univ, true_and] at hq
    obtain ⟨⟨hab, hbc, hcd⟩, hconv⟩ := hq
    have hac := hab.trans hbc
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, card_eq_four.2 ⟨a, b, c, d, hab.ne,
      hac.ne, (hac.trans hcd).ne, hbc.ne, (hbc.trans hcd).ne, hcd.ne, rfl⟩⟩,
      (convexPos_ptSig_iff hnd hab hbc hcd rfl).1 hconv⟩
  · rintro ⟨a, b, c, d⟩ hq ⟨a', b', c', d'⟩ hq' h
    simp only [quads, mem_filter, mem_univ, true_and] at hq hq'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_eq hq.1.1 hq.1.2.1 hq.1.2.2 hq'.1.1 hq'.1.2.1 hq'.1.2.2 h
    rfl
  · intro S hS
    simp only [mem_filter, mem_powersetCard] at hS
    obtain ⟨⟨-, hc⟩, hci⟩ := hS
    set f := S.orderEmbOfFin hc
    have hf : ∀ i j : Fin 4, i < j → f i < f j := fun i j h => f.strictMono h
    have hSf : S = {f 0, f 1, f 2, f 3} := by
      ext w
      constructor
      · intro hw
        have : w ∈ Set.range f := by rw [range_orderEmbOfFin]; exact hw
        obtain ⟨i, rfl⟩ := this
        fin_cases i <;> simp
      · intro hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> exact orderEmbOfFin_mem S hc _
    refine ⟨(f 0, f 1, f 2, f 3), ?_, hSf.symm⟩
    have h01 := hf 0 1 (by decide)
    have h12 := hf 1 2 (by decide)
    have h23 := hf 2 3 (by decide)
    simp only [quads, mem_filter, mem_univ, true_and]
    exact ⟨⟨h01, h12, h23⟩, (convexPos_ptSig_iff hnd h01 h12 h23 hSf).2 hci⟩

/-! ## Corollaries for point sets -/

open Classical in
/-- **Felsner Lemma 4.11 for point sets**: for `n` points in general position with distinct
`x`-coordinates (labeled by increasing `x`), the number `□` of 4-subsets in convex position plus
`Σ_{a<b} (points right of ab) · (points left of ab)` is `3 C(n,4)`. -/
theorem numConvex_add_sum_points {P : Fin n → ℝ × ℝ} (hx : StrictMono fun i => (P i).1)
    (hnd : Nondegenerate P) :
    ((univ.powersetCard 4).filter fun S : Finset (Fin n) =>
        ConvexIndependent ℝ (fun x : S => P x)).card +
      ∑ p ∈ pairs n, (univ.filter fun z => det3 (P p.1) (P p.2) (P z) < 0).card *
        (univ.filter fun z => 0 < det3 (P p.1) (P p.2) (P z)).card = 3 * n.choose 4 := by
  rw [← numConvex_ptSig hnd, ← numConvex_add_sum_lvl_mul (isSig_ptSig hx hnd)]
  congr 1
  exact sum_congr rfl fun p _ => by rw [lvl_ptSig hnd, lvl_ptSig_swap hnd]

open Classical in
/-- **Felsner Thm 4.10 for point sets** (exact form, Ábrego–Fernández-Merchant, Graphs Combin. 21
(2005); Lovász, Vesztergombi, Wagner, Welzl, Contemp. Math. 342 (2004)): `n` points in general
position, labeled by increasing `x`-coordinate, have at least `¼ ⌊n/2⌋⌊(n-1)/2⌋⌊(n-2)/2⌋⌊(n-3)/2⌋`
4-subsets in convex position. -/
theorem four_mul_numConvex_ge_points {P : Fin n → ℝ × ℝ} (hx : StrictMono fun i => (P i).1)
    (hnd : Nondegenerate P) :
    (n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) ≤
      4 * ((univ.powersetCard 4).filter fun S : Finset (Fin n) =>
        ConvexIndependent ℝ (fun x : S => P x)).card := by
  rw [← numConvex_ptSig hnd]
  exact four_mul_numConvex_ge (isSig_ptSig hx hnd)

/-- **Felsner Thm 4.16 for point sets** (the `≤ k`-edge bound of Lovász–Vesztergombi–Wagner–Welzl
and Ábrego–Fernández-Merchant): for `n` points in general position, labeled by increasing
`x`-coordinate, and `2k < n`, at least `3 C(k+1, 2)` pairs `{a, b}` have fewer than `k` points on one side of the
line through `P a` and `P b`. -/
theorem card_le_kEdges_points {P : Fin n → ℝ × ℝ} (hx : StrictMono fun i => (P i).1)
    (hnd : Nondegenerate P) {k : ℕ} (hk : 2 * k < n) :
    3 * (k + 1).choose 2 ≤ ((pairs n).filter fun p =>
      min (univ.filter fun z => det3 (P p.1) (P p.2) (P z) < 0).card
        (univ.filter fun z => 0 < det3 (P p.1) (P p.2) (P z)).card < k).card := by
  refine (card_le_kEdges (isSig_ptSig hx hnd) hk).trans_eq (congrArg card (filter_congr ?_))
  intro p _
  rw [lvl_ptSig hnd, lvl_ptSig_swap hnd]

end Translate.Allowable
