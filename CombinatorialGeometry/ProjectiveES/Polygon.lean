/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ProjectiveES.Bridge
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Join

/-!
# Projective polygons as subsets of the projective plane

The polygon of a sign class `(G, N)` as a subset of `ℝP²` (`ppoly`): the points `x` (nonzero
vectors of `ℝ³`, up to nonzero scaling) such that a nonzero multiple of `x` is a convex combination
of the signed vertices `sg N i • v i` (`sv`). In an affine chart in which `f` is positive at the
signed vertices, this is the convex hull of the vertices (`mem_ppoly_iff`): the affine polygon of
the paper's Definition 1.

`ppoly_inj`: two projective gons with at least three vertices that are the same subset of `ℝP²`
have the same vertex set and the same sign class. Hence the normalized sign classes `pgons` and
`pholes` are in bijection with the projective `k`-gons and `k`-holes as subsets of `ℝP²`
(`card_normSet_eq_ncard`, `projCount_eq_ncard`, `projCountEmpty_eq_ncard`).
-/

namespace ProjectiveES

open OrderTypes Finset
open scoped Pointwise

variable {n : ℕ} {v : Fin n → Fin 3 → ℝ}

/-- The signed vertex `sg N i • v i`. -/
noncomputable def sv (v : Fin n → Fin 3 → ℝ) (N : Finset (Fin n)) (i : Fin n) : Fin 3 → ℝ :=
  ((sg N i : SignType) : ℝ) • v i

/-- The projective polygon of `(G, N)` as a subset of `ℝP²`: the nonzero vectors with a nonzero
multiple in the convex hull of the signed vertices. -/
def ppoly (v : Fin n → Fin 3 → ℝ) (G N : Finset (Fin n)) : Set (Fin 3 → ℝ) :=
  {x | x ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ c • x ∈ convexHull ℝ (sv v N '' (G : Set (Fin n)))}

theorem sg_cast_ne_zero (N : Finset (Fin n)) (i : Fin n) : ((sg N i : SignType) : ℝ) ≠ 0 := by
  unfold sg; split_ifs <;> norm_num

theorem Chart.pt_sv (C : Chart) (N : Finset (Fin n)) (i : Fin n) :
    C.pt (sv v N i) = C.pt (v i) := C.pt_smul _ (sg_cast_ne_zero N i)

theorem dot_add_smul (g y₁ y₂ : Fin 3 → ℝ) (a b : ℝ) :
    dot g (a • y₁ + b • y₂) = a * dot g y₁ + b * dot g y₂ := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem pos_comb {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : 0 < x)
    (hy : 0 < y) : 0 < a * x + b * y := by
  rcases ha.lt_or_eq with ha | rfl
  · nlinarith [mul_nonneg hb hy.le]
  · simp only [zero_add] at hab; subst hab; simpa using hy

/-- The cone over a convex set of a chart is convex. -/
theorem convex_chartCone (C : Chart) {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) :
    Convex ℝ {y : Fin 3 → ℝ | 0 < dot C.f y ∧ C.pt y ∈ K} := by
  rintro y₁ ⟨f₁, k₁⟩ y₂ ⟨f₂, k₂⟩ a b ha hb hab
  have hS := pos_comb ha hb hab f₁ f₂
  refine ⟨by rw [dot_add_smul]; exact hS, ?_⟩
  have e : C.pt (a • y₁ + b • y₂) = (a * dot C.f y₁ / (a * dot C.f y₁ + b * dot C.f y₂)) •
      C.pt y₁ + (b * dot C.f y₂ / (a * dot C.f y₁ + b * dot C.f y₂)) • C.pt y₂ := by
    simp only [Chart.pt, dot_add_smul, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    ext <;> field_simp
  rw [e]
  exact hK k₁ k₂ (div_nonneg (mul_nonneg ha f₁.le) hS.le) (div_nonneg (mul_nonneg hb f₂.le) hS.le)
    (by rw [← add_div, div_self hS.ne'])

/-- The positive multiples of a convex set form a convex set. -/
theorem convex_posMul {K : Set (Fin 3 → ℝ)} (hK : Convex ℝ K) :
    Convex ℝ {y | ∃ c : ℝ, 0 < c ∧ c • y ∈ K} := by
  rintro y₁ ⟨c₁, hc₁, h₁⟩ y₂ ⟨c₂, hc₂, h₂⟩ a b ha hb hab
  have hS : 0 < a / c₁ + b / c₂ := by
    have := pos_comb ha hb hab (inv_pos.2 hc₁) (inv_pos.2 hc₂)
    simpa [div_eq_mul_inv] using this
  refine ⟨(a / c₁ + b / c₂)⁻¹, inv_pos.2 hS, ?_⟩
  have e : (a / c₁ + b / c₂)⁻¹ • (a • y₁ + b • y₂) =
      (a / c₁ / (a / c₁ + b / c₂)) • (c₁ • y₁) + (b / c₂ / (a / c₁ + b / c₂)) • (c₂ • y₂) := by
    ext j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
  rw [e]
  exact hK h₁ h₂ (div_nonneg (div_nonneg ha hc₁.le) hS.le)
    (div_nonneg (div_nonneg hb hc₂.le) hS.le) (by rw [← add_div, div_self hS.ne'])

/-- The point of `ℝ³` with `f = 1` and affine coordinates `p` (the inverse of the chart). -/
noncomputable def Chart.lift (C : Chart) (p : ℝ × ℝ) : Fin 3 → ℝ :=
  C.det⁻¹ • (cross C.X C.Y + p.1 • cross C.Y C.f + p.2 • cross C.f C.X)

theorem Chart.cramer (C : Chart) (y : Fin 3 → ℝ) : C.det • y = dot C.f y • cross C.X C.Y +
    dot C.X y • cross C.Y C.f + dot C.Y y • cross C.f C.X := by
  funext j
  fin_cases j <;>
  · simp only [Chart.det, cross, dot, vdet, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    ring

theorem Chart.lift_pt (C : Chart) (hC : C.det ≠ 0) {y : Fin 3 → ℝ} (hy : dot C.f y ≠ 0) :
    y = dot C.f y • C.lift (C.pt y) := by
  have h1 : dot C.f y * (dot C.X y / dot C.f y) = dot C.X y := by field_simp
  have h2 : dot C.f y * (dot C.Y y / dot C.f y) = dot C.Y y := by field_simp
  have e : dot C.f y • (cross C.X C.Y + (dot C.X y / dot C.f y) • cross C.Y C.f +
      (dot C.Y y / dot C.f y) • cross C.f C.X) = C.det • y := by
    rw [C.cramer, smul_add, smul_add, smul_smul, smul_smul, h1, h2]
  simp only [Chart.lift, Chart.pt]
  rw [smul_comm, e, smul_smul, inv_mul_cancel₀ hC, one_smul]

theorem Chart.lift_comb (C : Chart) (p q : ℝ × ℝ) {a b : ℝ} (hab : a + b = 1) :
    C.lift (a • p + b • q) = a • C.lift p + b • C.lift q := by
  obtain rfl : b = 1 - a := by linarith
  funext j
  simp only [Chart.lift, Pi.smul_apply, Pi.add_apply, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul]
  ring

/-- **The polygon in a chart** in which `f` is positive at the signed vertices: a point `x`
belongs to the projective polygon iff it lies in the chart and its affine coordinates lie in the
convex hull of the vertices. -/
theorem mem_ppoly_iff (C : Chart) (hC : C.det ≠ 0) {G N : Finset (Fin n)}
    (hpos : ∀ i ∈ G, 0 < dot C.f (sv v N i)) {x : Fin 3 → ℝ} :
    x ∈ ppoly v G N ↔ dot C.f x ≠ 0 ∧
      C.pt x ∈ convexHull ℝ ((fun i => C.pt (v i)) '' (G : Set (Fin n))) := by
  constructor
  · rintro ⟨-, c, hc, hcx⟩
    have hsub : convexHull ℝ (sv v N '' (G : Set (Fin n))) ⊆ {y | 0 < dot C.f y ∧
        C.pt y ∈ convexHull ℝ ((fun i => C.pt (v i)) '' (G : Set (Fin n)))} := by
      refine convexHull_min ?_ (convex_chartCone C (convex_convexHull ℝ _))
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨hpos i hi, by rw [C.pt_sv]; exact subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩
    obtain ⟨h1, h2⟩ := hsub hcx
    rw [dot_smul] at h1
    rw [C.pt_smul _ hc] at h2
    exact ⟨fun h => by rw [h, mul_zero] at h1; exact lt_irrefl _ h1, h2⟩
  · rintro ⟨hf, hp⟩
    set T := {y : Fin 3 → ℝ | ∃ c : ℝ, 0 < c ∧ c • y ∈ convexHull ℝ (sv v N '' (G : Set (Fin n)))}
    have hS : convexHull ℝ ((fun i => C.pt (v i)) '' (G : Set (Fin n))) ⊆ {p | C.lift p ∈ T} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨i, hi, rfl⟩
        have e := C.lift_pt hC (hpos i hi).ne'
        rw [C.pt_sv] at e
        refine ⟨dot C.f (sv v N i), hpos i hi, ?_⟩
        show dot C.f (sv v N i) • C.lift (C.pt (v i)) ∈ _
        rw [← e]
        exact subset_convexHull ℝ _ ⟨i, hi, rfl⟩
      · intro p hp q hq a b ha hb hab
        show C.lift (a • p + b • q) ∈ T
        rw [C.lift_comb p q hab]
        exact convex_posMul (convex_convexHull ℝ _) hp hq ha hb hab
    obtain ⟨c, hc, hcx⟩ := hS hp
    have e := C.lift_pt hC hf
    have hx0 : x ≠ 0 := fun h => hf (by simp [h, dot])
    refine ⟨hx0, c * (dot C.f x)⁻¹, mul_ne_zero hc.ne' (inv_ne_zero hf), ?_⟩
    rw [show (c * (dot C.f x)⁻¹) • x = (c * (dot C.f x)⁻¹) • (dot C.f x • C.lift (C.pt x)) from
      congrArg _ e, smul_smul, mul_assoc, inv_mul_cancel₀ hf, mul_one]
    exact hcx

/-- In general position with at least three points, the points are nonzero vectors. -/
theorem ne_zero_of_card (hv : GenPos v) {G : Finset (Fin n)} (hG : 3 ≤ G.card) (i : Fin n) :
    v i ≠ 0 := by
  obtain ⟨a, ha, hai⟩ := exists_mem_ne (by omega : 1 < G.card) i
  obtain ⟨b, hb, hbi, hba⟩ : ∃ b ∈ G, b ≠ i ∧ b ≠ a := by
    by_contra h
    push Not at h
    have : G ⊆ {i, a} := fun x hx => by
      by_cases hxi : x = i
      · simp [hxi]
      · simp [h x hx hxi]
    have := card_le_card this
    have := card_le_two (a := i) (b := a)
    omega
  intro h0
  exact hv i a b (Ne.symm hai) (Ne.symm hbi) (Ne.symm hba) (by simp [h0, vdet])

theorem sv_mem_ppoly (hv : GenPos v) {G N : Finset (Fin n)} (hG : 3 ≤ G.card) {i : Fin n}
    (hi : i ∈ G) : v i ∈ ppoly v G N :=
  ⟨ne_zero_of_card hv hG i, _, sg_cast_ne_zero N i, subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩

/-- A vertex of a convex polygon (not in the hull of the other vertices) that lies in the convex
hull of a set `B` whose convex hull is contained in that of the polygon belongs to `B`. -/
theorem mem_of_convexHull {A B : Set (ℝ × ℝ)} (hA : A.Finite) {x : ℝ × ℝ} (hx : x ∈ A)
    (hxA : x ∉ convexHull ℝ (A \ {x})) (hAB : A ⊆ convexHull ℝ B)
    (hBA : B ⊆ convexHull ℝ A) : x ∈ B := by
  by_contra hxB
  rcases (A \ {x}).eq_empty_or_nonempty with h0 | hne
  · have hA1 : A ⊆ {x} := fun y hy => by
      by_contra hyx; exact (Set.eq_empty_iff_forall_notMem.1 h0) y ⟨hy, hyx⟩
    have hB : B ⊆ {x} := hBA.trans (convexHull_min hA1 (convex_singleton (𝕜 := ℝ) x))
    have hxB' := hAB hx
    rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp at hxB'
    · exact hxB ((hB hb) ▸ hb)
  obtain ⟨f, u, hfx, hfK⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (Set.Finite.isClosed_convexHull (𝕜 := ℝ) (hA.subset Set.sdiff_subset)) hxA
  have hgt : ∀ b ∈ B, f x < f b := by
    intro b hb
    have hbA := hBA hb
    rw [show A = insert x (A \ {x}) by simp [Set.insert_eq_of_mem hx],
      convexHull_insert hne, mem_convexJoin] at hbA
    obtain ⟨_, rfl, y, hy, α, β, hα, hβ, hαβ, rfl⟩ := hbA
    have hfy := hfK y hy
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases hβ.lt_or_eq with hβ | rfl
    · obtain rfl : α = 1 - β := by linarith
      nlinarith [mul_lt_mul_of_pos_left (hfx.trans hfy) hβ]
    · simp only [add_zero] at hαβ
      subst hαβ
      exact absurd (by simpa using hb) hxB
  have hsub : convexHull ℝ B ⊆ {z | f x < f z} :=
    convexHull_min hgt (convex_halfSpace_gt f.isLinear _)
  exact lt_irrefl _ (show f x < f x from hsub (hAB hx))

theorem pos_of_sign {C : Chart} {N : Finset (Fin n)} {i : Fin n}
    (h : SignType.sign (dot C.f (v i)) = sg N i) : 0 < dot C.f (sv v N i) := by
  simp only [sv, dot_smul]
  refine sign_eq_one_iff.1 ?_
  rw [sign_mul, sign_sg_cast, h, sg_mul_self]

theorem vdet_add_smul (u w y z : Fin 3 → ℝ) (a b : ℝ) :
    vdet (a • u + b • w) y z = a * vdet u y z + b * vdet w y z := by
  simp only [vdet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem exists_third {G : Finset (Fin n)} (hG : 3 ≤ G.card) (a b : Fin n) :
    ∃ c ∈ G, c ≠ a ∧ c ≠ b := by
  by_contra h
  push Not at h
  have : G ⊆ {a, b} := fun x hx => by
    by_cases hxa : x = a
    · simp [hxa]
    · simp [h x hx hxa]
  have := card_le_card this
  have := card_le_two (a := a) (b := b)
  omega

/-- If two projective gons are the same subset of `ℝP²`, the vertex set of the second is
contained in the vertex set of the first, and in a chart of the second the linear form `f` has a
constant sign at the signed vertices of the first. -/
theorem subset_of_ppoly_eq (hv : GenPos v) {G N G' N' : Finset (Fin n)}
    (h' : IsPGon (vchi v) G' N') (hG : 3 ≤ G.card) (hG' : 3 ≤ G'.card)
    (he : ppoly v G N = ppoly v G' N') :
    G' ⊆ G ∧ ∃ C : Chart, C.det ≠ 0 ∧ (∀ j ∈ G', SignType.sign (dot C.f (v j)) = sg N' j) ∧
      ∃ e : SignType, e * e = 1 ∧ ∀ i ∈ G, SignType.sign (dot C.f (sv v N i)) = e := by
  obtain ⟨C, hC, hf', hci'⟩ := (isPGon_iff_chart hv hG').1 h'
  have hpos' : ∀ j ∈ G', 0 < dot C.f (sv v N' j) := fun j hj => pos_of_sign (hf' j hj)
  have hmem : ∀ y, y ∈ ppoly v G N → dot C.f y ≠ 0 ∧
      C.pt y ∈ convexHull ℝ ((fun i => C.pt (v i)) '' (G' : Set (Fin n))) :=
    fun y hy => (mem_ppoly_iff C hC hpos').1 (he ▸ hy)
  have hfv : ∀ i ∈ G, dot C.f (v i) ≠ 0 := fun i hi => (hmem _ (sv_mem_ppoly hv hG hi)).1
  have hfsv : ∀ i ∈ G, dot C.f (sv v N i) ≠ 0 := fun i hi => by
    simp only [sv, dot_smul]; exact mul_ne_zero (sg_cast_ne_zero N i) (hfv i hi)
  -- `f` has a constant sign at the signed vertices of the first polygon
  have hsgn : ∀ a ∈ G, ∀ b ∈ G, 0 < dot C.f (sv v N a) → ¬ dot C.f (sv v N b) < 0 := by
    intro a ha b hb hfa hfb
    have hab : a ≠ b := by rintro rfl; linarith
    set fa := dot C.f (sv v N a)
    set fb := dot C.f (sv v N b)
    have hS : 0 < fa - fb := by linarith
    set y := (-fb) • sv v N a + fa • sv v N b
    have hy : y ∈ ppoly v G N := by
      refine ⟨fun hy0 => ?_, (fa - fb)⁻¹, inv_ne_zero hS.ne', ?_⟩
      · obtain ⟨c, hc, hca, hcb⟩ := exists_third hG a b
        have e1 := congrArg (fun z => vdet z (sv v N b) (v c)) hy0
        simp only [y, vdet_add_smul] at e1
        have e2 : vdet (sv v N a) (sv v N b) (v c) = ((sg N a : SignType) : ℝ) *
            ((sg N b : SignType) : ℝ) * vdet (v a) (v b) (v c) := by
          simpa [sv] using vdet_smul ((sg N a : SignType) : ℝ) ((sg N b : SignType) : ℝ) 1
            (v a) (v b) (v c)
        rw [e2, show vdet (sv v N b) (sv v N b) (v c) = 0 from vdet_self12 _ _,
          show vdet (0 : Fin 3 → ℝ) (sv v N b) (v c) = 0 by simp [vdet], mul_zero,
          add_zero] at e1
        exact mul_ne_zero (neg_ne_zero.2 hfb.ne) (mul_ne_zero (mul_ne_zero
          (sg_cast_ne_zero N a) (sg_cast_ne_zero N b)) (hv a b c hab (Ne.symm hca)
          (Ne.symm hcb))) e1
      · have e : (fa - fb)⁻¹ • y = (-fb / (fa - fb)) • sv v N a + (fa / (fa - fb)) • sv v N b := by
          simp only [y, smul_add, smul_smul]; congr 2 <;> ring
        rw [e]
        exact convex_convexHull ℝ _ (subset_convexHull ℝ (sv v N '' (G : Set (Fin n)))
          ⟨a, ha, rfl⟩) (subset_convexHull ℝ (sv v N '' (G : Set (Fin n))) ⟨b, hb, rfl⟩)
          (div_nonneg (by linarith) hS.le) (div_nonneg hfa.le hS.le)
          (by rw [← add_div, div_eq_one_iff_eq hS.ne']; ring)
    exact (hmem y hy).1 (by simp only [y, dot_add_smul]; ring)
  obtain ⟨a0, ha0⟩ := card_pos.1 (by omega : 0 < G.card)
  obtain ⟨e, he1, hse⟩ : ∃ e : SignType, e * e = 1 ∧
      ∀ i ∈ G, SignType.sign (dot C.f (sv v N i)) = e := by
    rcases lt_or_gt_of_ne (hfsv a0 ha0) with hn | hp
    · refine ⟨-1, rfl, fun i hi => sign_neg ?_⟩
      rcases lt_or_gt_of_ne (hfsv i hi) with h | h
      · exact h
      · exact absurd hn (hsgn i hi a0 ha0 h)
    · refine ⟨1, rfl, fun i hi => sign_pos ?_⟩
      rcases lt_or_gt_of_ne (hfsv i hi) with h | h
      · exact absurd h (hsgn a0 ha0 i hi hp)
      · exact h
  refine ⟨?_, C, hC, hf', e, he1, hse⟩
  -- a chart with `f` positive at the signed vertices of the first polygon
  obtain ⟨C₂, hC₂, hpos, hpt⟩ : ∃ C₂ : Chart, C₂.det ≠ 0 ∧ (∀ i ∈ G, 0 < dot C₂.f (sv v N i)) ∧
      ∀ y, C₂.pt y = C.pt y := by
    by_cases h1 : e = 1
    · exact ⟨C, hC, fun i hi => sign_eq_one_iff.1 (h1 ▸ hse i hi), fun _ => rfl⟩
    · have hm : e = -1 := by revert h1 he1; generalize e = x; cases x <;> decide
      refine ⟨C.neg, by rw [Chart.neg_det]; exact neg_ne_zero.2 hC, fun i hi => ?_,
        Chart.neg_pt C⟩
      rw [Chart.dot_neg]
      exact neg_pos.2 (sign_eq_neg_one_iff.1 (hm ▸ hse i hi))
  set p : Fin n → ℝ × ℝ := fun i => C.pt (v i)
  have hAB : p '' (G' : Set (Fin n)) ⊆ convexHull ℝ (p '' (G : Set (Fin n))) := by
    rintro _ ⟨j, hj, rfl⟩
    have := ((mem_ppoly_iff C₂ hC₂ hpos).1 (he ▸ sv_mem_ppoly hv hG' hj)).2
    simp only [hpt] at this
    exact this
  have hBA : p '' (G : Set (Fin n)) ⊆ convexHull ℝ (p '' (G' : Set (Fin n))) := by
    rintro _ ⟨i, hi, rfl⟩
    exact (hmem _ (sv_mem_ppoly hv hG hi)).2
  intro j hj
  have hxA : p j ∉ convexHull ℝ (p '' (G' : Set (Fin n)) \ {p j}) := by
    intro hx
    have hsub : p '' (G' : Set (Fin n)) \ {p j} ⊆
        (fun k : G' => p k) '' (Set.univ \ {⟨j, hj⟩}) := by
      rintro _ ⟨⟨k, hk, rfl⟩, hkj⟩
      refine ⟨⟨k, hk⟩, ⟨trivial, fun h => hkj ?_⟩, rfl⟩
      simp only [Set.mem_singleton_iff, Subtype.mk.injEq] at h ⊢
      rw [h]
    exact convexIndependent_iff_notMem_convexHull_sdiff.1 hci' ⟨j, hj⟩ Set.univ
      (convexHull_mono hsub hx)
  obtain ⟨i, hi, hij⟩ := mem_of_convexHull ((G'.finite_toSet).image p) ⟨j, hj, rfl⟩ hxA hAB hBA
  by_contra hjG
  have hne : i ≠ j := fun h => hjG (h ▸ hi)
  obtain ⟨c, hc, hci, hcj⟩ := exists_third hG' i j
  have hfj : dot C.f (v j) ≠ 0 := fun h0 => by
    have := hf' j hj; rw [h0, sign_zero] at this; exact sg_ne_zero N' j this.symm
  have hfc : dot C.f (v c) ≠ 0 := fun h0 => by
    have := hf' c hc; rw [h0, sign_zero] at this; exact sg_ne_zero N' c this.symm
  have hd := C.det3_pt (hfv i hi) hfj hfc
  have h0 : det3 (C.pt (v i)) (C.pt (v j)) (C.pt (v c)) = 0 := by
    have : C.pt (v i) = C.pt (v j) := hij
    rw [this, det3_eq]; ring
  rw [h0, zero_mul] at hd
  exact mul_ne_zero hC (hv i j c hne (Ne.symm hci) (Ne.symm hcj)) hd.symm

/-- **Distinct sign classes are distinct polygons**: two projective gons (at least three
vertices) that are the same subset of `ℝP²` have the same vertices and the same signs up to a
global sign. -/
theorem ppoly_inj (hv : GenPos v) {G N G' N' : Finset (Fin n)} (h : IsPGon (vchi v) G N)
    (h' : IsPGon (vchi v) G' N') (hG : 3 ≤ G.card) (hG' : 3 ≤ G'.card)
    (he : ppoly v G N = ppoly v G' N') :
    G = G' ∧ ∃ e : SignType, e * e = 1 ∧ ∀ i ∈ G, sg N' i = e * sg N i := by
  obtain ⟨h1, C, -, hf', e, he1, hse⟩ := subset_of_ppoly_eq hv h' hG hG' he
  obtain ⟨h2, -⟩ := subset_of_ppoly_eq hv h hG' hG he.symm
  have hGG : G = G' := Subset.antisymm h2 h1
  refine ⟨hGG, e, he1, fun i hi => ?_⟩
  have := hse i hi
  simp only [sv, dot_smul, sign_mul, sign_sg_cast, hf' i (hGG ▸ hi)] at this
  rw [← this, mul_comm (sg N i) (sg N' i), mul_assoc, sg_mul_self, mul_one]

theorem ppoly_congr {G N N' : Finset (Fin n)} {e : SignType} (he : e * e = 1)
    (h : ∀ x ∈ G, sg N' x = e * sg N x) : ppoly v G N' = ppoly v G N := by
  have hE : ((e : SignType) : ℝ) * (e : ℝ) = 1 := by
    have := congrArg (fun s : SignType => (s : ℝ)) he
    simpa using this
  have hE0 : ((e : SignType) : ℝ) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hE; exact zero_ne_one hE
  have himg : sv v N' '' (G : Set (Fin n)) =
      ((e : SignType) : ℝ) • (sv v N '' (G : Set (Fin n))) := by
    ext y
    simp only [Set.mem_image, Set.mem_smul_set, mem_coe]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨sv v N i, ⟨i, hi, rfl⟩, by simp [sv, h i hi, smul_smul]⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, by simp [sv, h i hi, smul_smul]⟩
  ext x
  simp only [ppoly, Set.mem_ofPred_eq, himg, convexHull_smul]
  refine and_congr Iff.rfl ⟨fun ⟨c, hc, hx⟩ => ⟨(e : ℝ) * c, mul_ne_zero hE0 hc, ?_⟩,
    fun ⟨c, hc, hx⟩ => ⟨(e : ℝ) * c, mul_ne_zero hE0 hc, ?_⟩⟩
  · obtain ⟨z, hz, hzx⟩ := Set.mem_smul_set.1 hx
    rw [mul_smul, ← hzx, smul_smul, hE, one_smul]; exact hz
  · rw [mul_smul]; exact Set.smul_mem_smul_set hx

/-- The projective polygons with property `Φ` (e.g. `IsPGon`, `IsPHole`) on `k` vertices, as
subsets of `ℝP²`. -/
def polySets (v : Fin n → Fin 3 → ℝ) (Φ : Finset (Fin n) → Finset (Fin n) → Prop) (k : ℕ) :
    Set (Set (Fin 3 → ℝ)) :=
  {X | ∃ G N, G.card = k ∧ Φ G N ∧ X = ppoly v G N}

theorem card_normSet_eq_ncard (hv : GenPos v) {Φ : Finset (Fin n) → Finset (Fin n) → Prop}
    [∀ G N, Decidable (Φ G N)] (hΦ : Admissible (vchi v) Φ) {k : ℕ} (hk : 3 ≤ k) :
    (normSet Φ k).card = (polySets v Φ k).ncard := by
  have hset : polySets v Φ k = (fun GN : Finset (Fin n) × Finset (Fin n) => ppoly v GN.1 GN.2) ''
      (normSet Φ k : Set _) := by
    ext X
    simp only [polySets, Set.mem_ofPred_eq, Set.mem_image, mem_coe, normSet, mem_filter,
      mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨G, N, hG, hP, rfl⟩
      have hne : G.Nonempty := card_pos.1 (by omega)
      have hPi : Φ G (N ∩ G) := (hΦ.congr G _ _ 1 rfl fun x hx => sg_inter hx).2 hP
      by_cases hn : Normal G (N ∩ G)
      · exact ⟨G, N ∩ G, ⟨hG, hn, hPi⟩, ppoly_congr (e := 1) rfl fun x hx => sg_inter hx⟩
      · refine ⟨G, G \ (N ∩ G), ⟨hG, (normal_sdiff_iff inter_subset_right hne).2 hn,
          (hΦ.congr G _ _ (-1) rfl fun x hx => sg_sdiff hx).2 hPi⟩, ?_⟩
        rw [ppoly_congr (e := -1) rfl fun x hx => sg_sdiff hx,
          ppoly_congr (e := 1) rfl fun x hx => sg_inter hx]
    · rintro ⟨G, N, ⟨hG, -, hP⟩, rfl⟩
      exact ⟨G, N, hG, hP, rfl⟩
  have hinj : Set.InjOn (fun GN : Finset (Fin n) × Finset (Fin n) => ppoly v GN.1 GN.2)
      (normSet Φ k : Set _) := by
    rintro ⟨G, N⟩ h ⟨G', N'⟩ h' he
    simp only [mem_coe, normSet, mem_filter, mem_univ, true_and] at h h'
    obtain ⟨hGG, e, -, hs⟩ := ppoly_inj hv (hΦ.gon _ _ h.2.2) (hΦ.gon _ _ h'.2.2) (by omega)
      (by omega) he
    subst hGG
    have hne : G.Nonempty := card_pos.1 (by omega)
    have hm := G.min'_mem hne
    have hN : G.min' hne ∉ N := (normal_iff h.2.1.1 hne).1 h.2.1
    have hN' : G.min' hne ∉ N' := (normal_iff h'.2.1.1 hne).1 h'.2.1
    have he1 : e = 1 := by
      have := hs _ hm
      simp only [sg, hN, hN', if_false, mul_one] at this
      exact this.symm
    subst he1
    simp only [Prod.mk.injEq, true_and]
    ext x
    by_cases hx : x ∈ G
    · rw [mem_iff_sg, mem_iff_sg (N := N'), hs x hx, one_mul]
    · exact ⟨fun hxN => absurd (h.2.1.1 hxN) hx, fun hxN => absurd (h'.2.1.1 hxN) hx⟩
  rw [hset, hinj.ncard_image, Set.ncard_coe_finset]

/-- **The algorithm counts the projective `k`-gons as subsets of `ℝP²`.** -/
theorem projCount_eq_ncard (hv : GenPos v) {k : ℕ} (hk : 3 ≤ k) :
    projCount (vchi v) k = (polySets v (IsPGon (vchi v)) k).ncard := by
  rw [projCount_eq hv hk]
  exact card_normSet_eq_ncard hv (admissible_isPGon _) hk

/-- **The algorithm counts the projective `k`-holes as subsets of `ℝP²`.** -/
theorem projCountEmpty_eq_ncard (hv : GenPos v) {k : ℕ} (hk : 3 ≤ k) :
    projCountEmpty (vchi v) k = (polySets v (IsPHole (vchi v)) k).ncard := by
  rw [projCountEmpty_eq hv hk]
  exact card_normSet_eq_ncard hv (admissible_isPHole _) hk

end ProjectiveES
