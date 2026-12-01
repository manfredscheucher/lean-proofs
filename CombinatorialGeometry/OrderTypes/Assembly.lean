/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.Boxes

/-!
# Many order types on the grid `{0, …, 3n⁴ - 1}²`

The construction of arXiv:2007.15334, Section 2, plugged into the counting lemma
`BoxSystem.card_gridOrderTypes_ge`: the frame `D ∪ U ∪ L ∪ R` (labels `0, …, 4p-1`) and the
`p⁴` boxes, all translated by `(p, p)`. Result (`card_construction`): for parameters satisfying
`Hyp n λ p`, at least `(p⁴ - 2n³)^{n-4p}` non-degenerate order types of `n` points are realizable
on the integer grid of size `3n⁴ × 3n⁴`.
-/

open Finset

namespace OrderTypes.Construction

open Wedge

variable {n lam p : ℕ}

/-- A line through two different points contains at most `w + 1` points of a set in a
`w × w` square. -/
theorem card_line_le {S : Finset (ℤ × ℤ)} {lo w : ℤ} (hw : 0 ≤ w)
    (hS : ∀ z ∈ S, lo ≤ z.1 ∧ z.1 ≤ lo + w ∧ lo ≤ z.2 ∧ z.2 ≤ lo + w) {u v : ℤ × ℤ} (huv : u ≠ v) :
    ((S.filter fun z => detZ u v z = 0).card : ℤ) ≤ w + 1 := by
  have hIcc : ((Icc lo (lo + w)).card : ℤ) = w + 1 := by
    rw [Int.card_Icc, show lo + w + 1 - lo = w + 1 by ring, Int.toNat_of_nonneg (by linarith)]
  rw [← hIcc]
  norm_cast
  by_cases h1 : u.1 = v.1
  · have h2 : u.2 ≠ v.2 := fun h => huv (Prod.ext h1 h)
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro z hz
      have := hS z (mem_filter.1 hz).1
      exact mem_Icc.2 ⟨this.2.2.1, this.2.2.2⟩
    · intro z hz z' hz' he
      have e1 := (mem_filter.1 hz).2
      have e2 := (mem_filter.1 hz').2
      simp only [detZ, h1, sub_self, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero,
        sub_eq_zero] at e1 e2
      have hv : v.2 ≠ u.2 := Ne.symm h2
      exact Prod.ext ((e1.resolve_left hv).trans (e2.resolve_left hv).symm) he
  · refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro z hz
      have := hS z (mem_filter.1 hz).1
      exact mem_Icc.2 ⟨this.1, this.2.1⟩
    · intro z hz z' hz' he
      have e1 := (mem_filter.1 hz).2
      have e2 := (mem_filter.1 hz').2
      simp only [detZ] at e1 e2
      have he' : z.1 = z'.1 := he
      rw [he'] at e1
      have : (v.1 - u.1) * (z.2 - z'.2) = 0 := by linear_combination e1 - e2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h).symm h1
      · exact Prod.ext he' (sub_eq_zero.1 h)

/-- The translation by `(p, p)`. -/
def t (p : ℕ) : ℤ × ℤ := ((p : ℤ), (p : ℤ))

/-- The frame points: label `q p + i` is the point `i` of the copy `q` (`D, U, L, R`). -/
def frame (n lam p : ℕ) (j : ℕ) : ℤ × ℤ :=
  if h : j / p < 4 then FP (s n lam) (A n) (m n) (σ p) ⟨j / p, h⟩ (j % p) + t p else 0

theorem frame_eq (hp : 0 < p) (j : ℕ) (hj : j < 4 * p) :
    frame n lam p j = FP (s n lam) (A n) (m n) (σ p) ⟨j / p, by
      rw [Nat.div_lt_iff_lt_mul hp]; linarith⟩ (j % p) + t p := by
  rw [frame, dif_pos]

theorem frame_eq' (hp : 0 < p) (q : Fin 4) {i : ℕ} (hi : i < p) :
    frame n lam p (q.val * p + i) = FP (s n lam) (A n) (m n) (σ p) q i + t p := by
  have h1 : (q.val * p + i) / p = q.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hi, zero_add]
  have h2 : (q.val * p + i) % p = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hq : (q.val * p + i) / p < 4 := by rw [h1]; exact q.2
  rw [frame, dif_pos hq]
  congr 2
  · exact Fin.ext h1

/-- The coordinates of the frame points lie in `[-p, m + p]`. -/
theorem FP_range (H : Hyp n lam p) (q : Fin 4) {i : ℕ} (hi : i < p) :
    let z := FP (s n lam) (A n) (m n) (σ p) q i
    z.1 ≥ -(p : ℤ) ∧ z.1 ≤ m n + p ∧ z.2 ≥ -(p : ℤ) ∧ z.2 ≤ m n + p := by
  have F := frameHyp H
  obtain ⟨h0, hp⟩ := F.hσ i
  obtain ⟨hsa0, hsa⟩ := sa_le H hi
  have hA := F.hA
  have hm := F.hm
  have hpA := F.hpA
  fin_cases q <;> simp only [FP, Dp, Up, Lp, Rp] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem m_add_lt (H : Hyp n lam p) : m n + 2 * p < 3 * (n : ℤ) ^ 4 := by
  obtain ⟨hN, -, -, -, hPN, h5, h4, h3, h2, -, -, -⟩ := arith H
  simp only [m]; nlinarith

/-- The index type of the boxes. -/
abbrev Idx (p : ℕ) := Fin p × Fin p × Fin p × Fin p

/-- The translated boxes. -/
def boxT (n lam p : ℕ) (i : Idx p) : Finset (ℤ × ℤ) :=
  (box n lam p i.1 i.2.1 i.2.2.1 i.2.2.2).image (· + t p)

theorem mem_boxT {i : Idx p} {z : ℤ × ℤ} :
    z ∈ boxT n lam p i ↔ z - t p ∈ box n lam p i.1 i.2.1 i.2.2.1 i.2.2.2 := by
  simp only [boxT, mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩; simpa using hw
  · intro h; exact ⟨_, h, by simp⟩

theorem box_coords (H : Hyp n lam p) {a b c d : ℕ} (ha : a < p) (hb : b < p) (hc : c < p)
    (hd : d < p) {z : ℤ × ℤ} (hz : z ∈ box n lam p a b c d) :
    A n - 8 * (n : ℤ) ^ 2 ≤ z.1 ∧ z.1 ≤ 2 * A n + 8 * (n : ℤ) ^ 2 ∧
      A n - 8 * (n : ℤ) ^ 2 ≤ z.2 ∧ z.2 ≤ 2 * A n + 8 * (n : ℤ) ^ 2 := by
  obtain ⟨hX1, hX2⟩ := x0_bounds H ha hc hd
  obtain ⟨hY1, hY2⟩ := y0_bounds H ha hb hc hd
  obtain ⟨-, -, hs3⟩ := small H
  simp only [box, mem_product, mem_Icc] at hz
  obtain ⟨⟨hx1, hx2⟩, hy1, hy2⟩ := hz
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem detZ_t (u v w : ℤ × ℤ) : detZ (u + t p) (v + t p) w = detZ u v (w - t p) := by
  rw [← detZ_add u v (w - t p) (t p), sub_add_cancel]

/-- The box system of the construction. -/
def system (H : Hyp n lam p) : BoxSystem (3 * n ^ 4) (4 * p) (Idx p) where
  F := frame n lam p
  box := boxT n lam p
  frame_grid := by
    intro j hj
    have hp : 0 < p := by have := H.hp3; omega
    rw [frame_eq hp j hj]
    obtain ⟨h1, h2, h3, h4⟩ := FP_range H ⟨j / p, by rw [Nat.div_lt_iff_lt_mul hp]; linarith⟩
      (Nat.mod_lt j hp)
    have := m_add_lt H
    simp only [InGrid, Prod.fst_add, Prod.snd_add, t]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  frame_nondeg := by
    intro a ha b hb c hc hab hac hbc
    have hp : 0 < p := by have := H.hp3; omega
    rw [frame_eq hp a ha, frame_eq hp b hb, frame_eq hp c hc, detZ_add]
    have hlt : ∀ j : ℕ, ((j % p : ℕ) : ℤ) < p := fun j => by exact_mod_cast Nat.mod_lt j hp
    have hinj : ∀ x y : ℕ, x / p = y / p → x % p = y % p → x = y := fun x y h1 h2 => by
      rw [← Nat.div_add_mod x p, ← Nat.div_add_mod y p, h1, h2]
    refine frame_nondeg (frameHyp H) _ _ _ (hlt a) (hlt b) (hlt c) ?_ ?_ ?_
    · intro h; simp only [Prod.mk.injEq, Fin.mk.injEq] at h; exact hab (hinj _ _ h.1 h.2)
    · intro h; simp only [Prod.mk.injEq, Fin.mk.injEq] at h; exact hac (hinj _ _ h.1 h.2)
    · intro h; simp only [Prod.mk.injEq, Fin.mk.injEq] at h; exact hbc (hinj _ _ h.1 h.2)
  three_le := by have := H.hp3; omega
  box_grid := by
    intro i z hz
    rw [mem_boxT] at hz
    obtain ⟨h1, h2, h3, h4⟩ := box_coords H i.1.2 i.2.1.2 i.2.2.1.2 i.2.2.2.2 hz
    obtain ⟨-, hs2, -⟩ := small H
    have := m_add_lt H
    have hm := (frameHyp H).hm
    simp only [t, Prod.fst_sub, Prod.snd_sub] at h1 h2 h3 h4
    simp only [InGrid]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  sep := by
    rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ hne
    have hp : 0 < p := by have := H.hp3; omega
    -- the frame labels of `L_i`, `R_j`, `D_i`, `U_j`
    have eL : ∀ i : Fin p, frame n lam p (2 * p + i) = Lp (s n lam) (A n) (σ p) i + t p :=
      fun i => frame_eq' (q := 2) hp i.2
    have eR : ∀ i : Fin p, frame n lam p (3 * p + i) = Rp (s n lam) (A n) (m n) (σ p) i + t p :=
      fun i => frame_eq' (q := 3) hp i.2
    have eD : ∀ i : Fin p, frame n lam p (0 * p + i) = Dp (s n lam) (A n) (σ p) i + t p :=
      fun i => frame_eq' (q := 0) hp i.2
    have eU : ∀ i : Fin p, frame n lam p (1 * p + i) = Up (s n lam) (A n) (m n) (σ p) i + t p :=
      fun i => frame_eq' (q := 1) hp i.2
    have hl2 : ∀ i : Fin p, 2 * p + (i : ℕ) < 4 * p := fun i => by have := i.2; omega
    have hl3 : ∀ i : Fin p, 3 * p + (i : ℕ) < 4 * p := fun i => by have := i.2; omega
    have hl0 : ∀ i : Fin p, 0 * p + (i : ℕ) < 4 * p := fun i => by have := i.2; omega
    have hl1 : ∀ i : Fin p, 1 * p + (i : ℕ) < 4 * p := fun i => by have := i.2; omega
    have hbx := fun (z : ℤ × ℤ) (hz : z ∈ boxT n lam p (a, b, c, d)) => mem_boxT.1 hz
    have hbx' := fun (z : ℤ × ℤ) (hz : z ∈ boxT n lam p (a', b', c', d')) => mem_boxT.1 hz
    by_cases hab : (a, b) = (a', b')
    · simp only [Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      have hcd : (c : ℕ) < c' ∨ ((c : ℕ) = c' ∧ (d : ℕ) < d') ∨ (c' : ℕ) < c ∨
          ((c' : ℕ) = c ∧ (d' : ℕ) < d) := by
        by_contra h
        apply hne
        have h1 : (c : ℕ) = c' := by omega
        have h2 : (d : ℕ) = d' := by omega
        rw [Fin.ext h1, Fin.ext h2]
      rcases hcd with h | h | h | h
      · refine ⟨_, hl0 c', _, hl1 d', fun z hz z' hz' => ?_⟩
        rw [eD, eU, detZ_t, detZ_t]
        have s1 := (box_sign_DU H a.2 b.2 c.2 d.2 (hbx z hz) c'.2 d'.2).2 (by omega)
        have s2 := (box_sign_DU H a.2 b.2 c'.2 d'.2 (hbx' z' hz') c'.2 d'.2).1 (by omega)
        rw [sign_pos s1, sign_neg s2]; decide
      · refine ⟨_, hl0 c', _, hl1 d', fun z hz z' hz' => ?_⟩
        rw [eD, eU, detZ_t, detZ_t]
        have s1 := (box_sign_DU H a.2 b.2 c.2 d.2 (hbx z hz) c'.2 d'.2).2 (by omega)
        have s2 := (box_sign_DU H a.2 b.2 c'.2 d'.2 (hbx' z' hz') c'.2 d'.2).1 (by omega)
        rw [sign_pos s1, sign_neg s2]; decide
      · refine ⟨_, hl0 c, _, hl1 d, fun z hz z' hz' => ?_⟩
        rw [eD, eU, detZ_t, detZ_t]
        have s1 := (box_sign_DU H a.2 b.2 c.2 d.2 (hbx z hz) c.2 d.2).1 (by omega)
        have s2 := (box_sign_DU H a.2 b.2 c'.2 d'.2 (hbx' z' hz') c.2 d.2).2 (by omega)
        rw [sign_neg s1, sign_pos s2]; decide
      · refine ⟨_, hl0 c, _, hl1 d, fun z hz z' hz' => ?_⟩
        rw [eD, eU, detZ_t, detZ_t]
        have s1 := (box_sign_DU H a.2 b.2 c.2 d.2 (hbx z hz) c.2 d.2).1 (by omega)
        have s2 := (box_sign_DU H a.2 b.2 c'.2 d'.2 (hbx' z' hz') c.2 d.2).2 (by omega)
        rw [sign_neg s1, sign_pos s2]; decide
    · have hab' : (a : ℕ) < a' ∨ ((a : ℕ) = a' ∧ (b : ℕ) < b') ∨ (a' : ℕ) < a ∨
          ((a' : ℕ) = a ∧ (b' : ℕ) < b) := by
        by_contra h
        apply hab
        have h1 : (a : ℕ) = a' := by omega
        have h2 : (b : ℕ) = b' := by omega
        rw [Fin.ext h1, Fin.ext h2]
      rcases hab' with h | h | h | h
      · refine ⟨_, hl2 a', _, hl3 b', fun z hz z' hz' => ?_⟩
        rw [eL, eR, detZ_t, detZ_t]
        have s1 := (box_sign_LR H a.2 b.2 c.2 d.2 (hbx z hz) a'.2 b'.2).2 (by omega)
        have s2 := (box_sign_LR H a'.2 b'.2 c'.2 d'.2 (hbx' z' hz') a'.2 b'.2).1 (by omega)
        rw [sign_neg s1, sign_pos s2]; decide
      · refine ⟨_, hl2 a', _, hl3 b', fun z hz z' hz' => ?_⟩
        rw [eL, eR, detZ_t, detZ_t]
        have s1 := (box_sign_LR H a.2 b.2 c.2 d.2 (hbx z hz) a'.2 b'.2).2 (by omega)
        have s2 := (box_sign_LR H a'.2 b'.2 c'.2 d'.2 (hbx' z' hz') a'.2 b'.2).1 (by omega)
        rw [sign_neg s1, sign_pos s2]; decide
      · refine ⟨_, hl2 a, _, hl3 b, fun z hz z' hz' => ?_⟩
        rw [eL, eR, detZ_t, detZ_t]
        have s1 := (box_sign_LR H a.2 b.2 c.2 d.2 (hbx z hz) a.2 b.2).1 (by omega)
        have s2 := (box_sign_LR H a'.2 b'.2 c'.2 d'.2 (hbx' z' hz') a.2 b.2).2 (by omega)
        rw [sign_pos s1, sign_neg s2]; decide
      · refine ⟨_, hl2 a, _, hl3 b, fun z hz z' hz' => ?_⟩
        rw [eL, eR, detZ_t, detZ_t]
        have s1 := (box_sign_LR H a.2 b.2 c.2 d.2 (hbx z hz) a.2 b.2).1 (by omega)
        have s2 := (box_sign_LR H a'.2 b'.2 c'.2 d'.2 (hbx' z' hz') a.2 b.2).2 (by omega)
        rw [sign_pos s1, sign_neg s2]; decide

theorem card_box (a b c d : ℕ) : (box n lam p a b c d).card = (2 * n + 1) ^ 2 := by
  simp only [box, card_product, Int.card_Icc]
  have : ∀ x : ℤ, (x + n + 1 - (x - n)).toNat = 2 * n + 1 := fun x => by
    rw [show x + n + 1 - (x - n) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  rw [this, this, sq]

/-- **The construction.** At least `(p⁴ - 2n³)^{n-4p}` order types on the `3n⁴ × 3n⁴` grid. -/
theorem card_construction (H : Hyp n lam p) :
    (p ^ 4 - 2 * n ^ 3) ^ (n - 4 * p) ≤ (gridOrderTypes n (3 * n ^ 4)).card := by
  have hn4 : 4 * p ≤ n := by
    have := H.hpl; have := H.hlam
    nlinarith
  refine (system H).card_gridOrderTypes_ge (M := (2 * n + 1) ^ 2) (W := 6 * n ^ 3) hn4
    (by positivity) (fun i => ?_) (fun u v huv => ?_) ?_
  · simp only [system, boxT]
    rw [card_image_of_injective _ (add_left_injective _), card_box]
  · -- all box points lie in a square of side `A + 16 n²`
    obtain ⟨hs1, hs2, hs3⟩ := small H
    have hb := card_line_le (S := univ.biUnion (boxT n lam p))
      (lo := A n - 8 * (n : ℤ) ^ 2 + p) (w := A n + 16 * (n : ℤ) ^ 2)
      (add_nonneg (frameHyp H).hA.le (by positivity))
      (by
        intro z hz
        obtain ⟨i, -, hi⟩ := mem_biUnion.1 hz
        rw [mem_boxT] at hi
        obtain ⟨h1, h2, h3, h4⟩ := box_coords H i.1.2 i.2.1.2 i.2.2.1.2 i.2.2.2.2 hi
        simp only [t, Prod.fst_sub, Prod.snd_sub] at h1 h2 h3 h4
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith) huv
    have h6 : A n + 16 * (n : ℤ) ^ 2 + 1 ≤ 6 * (n : ℤ) ^ 3 := by
      obtain ⟨hN, -, -, -, -, -, -, h3, h2, -, -, -⟩ := arith H
      simp only [A]; nlinarith
    have : ((univ.biUnion (system H).box).filter fun z => detZ u v z = 0).card ≤
        ((6 * n ^ 3 : ℕ) : ℤ) := by
      push_cast; exact hb.trans h6
    exact_mod_cast this
  · have hcard : Fintype.card (Idx p) = p ^ 4 := by simp [Idx]; ring
    rw [hcard]
    have h1 : p ^ 4 - 2 * n ^ 3 + 2 * n ^ 3 = p ^ 4 := Nat.sub_add_cancel H.hp4
    have h2 : n ^ 2 * (6 * n ^ 3) ≤ 2 * n ^ 3 * (2 * n + 1) ^ 2 := by
      have e1 : n ^ 2 * (6 * n ^ 3) = 6 * n ^ 5 := by ring
      have e2 : 2 * n ^ 3 * (2 * n + 1) ^ 2 = 8 * n ^ 5 + 8 * n ^ 4 + 2 * n ^ 3 := by ring
      rw [e1, e2]; omega
    calc (p ^ 4 - 2 * n ^ 3) * (2 * n + 1) ^ 2 + n ^ 2 * (6 * n ^ 3)
        ≤ (p ^ 4 - 2 * n ^ 3) * (2 * n + 1) ^ 2 + 2 * n ^ 3 * (2 * n + 1) ^ 2 :=
          Nat.add_le_add_left h2 _
      _ = p ^ 4 * (2 * n + 1) ^ 2 := by rw [← add_mul, h1]

end OrderTypes.Construction
