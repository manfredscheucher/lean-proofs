/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.Construction

/-!
# The boxes in the almost-square regions

arXiv:2007.15334, Section 2, "Almost-square regions". For `a, b, c, d < p` we take the integer
point `(x₀, y₀)` (`x0`, `y0`) close to the intersection of the middle line between `L_a R_b` and
`L_a R_{b+1}` with the middle line between `D_c U_d` and `D_c U_{d+1}`:
`x₀ = A + s c + ⌊s γ (A + s a + σ_c) / 2m⌋`, `y₀ = A + s a + ⌊s β (x₀ + σ_a) / 2m⌋` with
`β = 2(b-a)+1`, `γ = 2(d-c)+1`, and the box `[x₀ - n, x₀ + n] × [y₀ - n, y₀ + n]`.
Every point of the box lies above exactly the lines `L_{a'} R_{b'}` with `(a', b') ≤ (a, b)`
and to the right of exactly the lines `D_{c'} U_{d'}` with `(c', d') ≤ (c, d)`
(lexicographically): `box_sign_LR`, `box_sign_DU`.
-/

open Finset

namespace OrderTypes.Construction

open Wedge

variable {n lam p : ℕ}

/-- `2(b-a)+1`. -/
def β (a b : ℕ) : ℤ := 2 * ((b : ℤ) - a) + 1

/-- The `x`-offset of the box center. -/
def q1 (n lam p a c d : ℕ) : ℤ :=
  (s n lam * β c d * (A n + s n lam * a + σ p c)) / (2 * m n)
/-- The `x`-coordinate of the box center. -/
def x0 (n lam p a c d : ℕ) : ℤ := A n + s n lam * c + q1 n lam p a c d
/-- The `y`-offset of the box center. -/
def q2 (n lam p a b c d : ℕ) : ℤ :=
  (s n lam * β a b * (x0 n lam p a c d + σ p a)) / (2 * m n)
/-- The `y`-coordinate of the box center. -/
def y0 (n lam p a b c d : ℕ) : ℤ := A n + s n lam * a + q2 n lam p a b c d

/-- The box of `(2n+1)²` grid points. -/
def box (n lam p a b c d : ℕ) : Finset (ℤ × ℤ) :=
  Icc (x0 n lam p a c d - n) (x0 n lam p a c d + n) ×ˢ
    Icc (y0 n lam p a b c d - n) (y0 n lam p a b c d + n)

/-- The error bound `E = 2m + 14 A n² + 2 m n + 2 A n`. -/
def E (n : ℕ) : ℤ := 2 * m n + 14 * A n * (n : ℤ) ^ 2 + 2 * m n * n + 2 * A n * n

theorem ediv_bounds {x D : ℤ} (hD : 0 < D) : D * (x / D) ≤ x ∧ x < D * (x / D) + D := by
  have h1 := Int.mul_ediv_add_emod x D
  have h2 := Int.emod_nonneg x hD.ne'
  have h3 := Int.emod_lt_of_pos x hD
  constructor <;> linarith

theorem m_pos (H : Hyp n lam p) : 0 < m n := by
  have := (frameHyp H).hm; have := (frameHyp H).hA; linarith

/-- `|⌊x / 2m⌋| ≤ 7 n²` when `|x| ≤ 6 A²`. -/
theorem abs_ediv_le (H : Hyp n lam p) {x : ℤ} (hx : |x| ≤ 6 * A n ^ 2) :
    |x / (2 * m n)| ≤ 7 * (n : ℤ) ^ 2 := by
  obtain ⟨hN, -, -, -, -, h5, h4, h3, h2, -, -, -⟩ := arith H
  have hm := m_pos H
  obtain ⟨hl, hu⟩ := ediv_bounds (x := x) (by linarith : (0 : ℤ) < 2 * m n)
  have hx' := abs_le.1 hx
  have key : 6 * A n ^ 2 + 2 * m n ≤ 2 * m n * (7 * (n : ℤ) ^ 2) := by
    simp only [A, m]; nlinarith
  rw [abs_le]; constructor
  · by_contra h
    have : x / (2 * m n) + 1 ≤ -(7 * (n : ℤ) ^ 2) := by linarith
    have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℤ) ≤ 2 * m n)
    nlinarith
  · by_contra h
    have : 7 * (n : ℤ) ^ 2 + 1 ≤ x / (2 * m n) := by linarith
    have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℤ) ≤ 2 * m n)
    nlinarith

theorem abs_sβ (H : Hyp n lam p) {a b : ℕ} (ha : a < p) (hb : b < p) :
    |s n lam * β a b| ≤ 2 * A n := by
  have F := frameHyp H
  have hsp := F.hsp
  have ha' : (a : ℤ) < p := by exact_mod_cast ha
  have hb' : (b : ℤ) < p := by exact_mod_cast hb
  rw [abs_mul, abs_of_pos F.hs]
  have : |β a b| ≤ 2 * p := by
    simp only [β]; rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg a : (0 : ℤ) ≤ a),
      (Nat.cast_nonneg b : (0 : ℤ) ≤ b)]
  calc s n lam * |β a b| ≤ s n lam * (2 * p) := mul_le_mul_of_nonneg_left this F.hs.le
    _ = 2 * (s n lam * p) := by ring
    _ ≤ 2 * A n := by linarith

theorem sa_le (H : Hyp n lam p) {a : ℕ} (ha : a < p) : 0 ≤ s n lam * a ∧ s n lam * a ≤ A n := by
  have F := frameHyp H
  have ha' : (a : ℤ) ≤ p := by exact_mod_cast ha.le
  exact ⟨mul_nonneg F.hs.le (Nat.cast_nonneg _),
    le_trans (mul_le_mul_of_nonneg_left ha' F.hs.le) F.hsp⟩

theorem small (H : Hyp n lam p) :
    16 * (n : ℤ) ^ 2 ≤ A n ∧ (p : ℤ) + 8 * (n : ℤ) ^ 2 ≤ A n ∧ (n : ℤ) ≤ (n : ℤ) ^ 2 := by
  obtain ⟨hN, -, -, -, hPN, h5, h4, h3, h2, -, -, -⟩ := arith H
  simp only [A]; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem q1_bound (H : Hyp n lam p) {a c d : ℕ} (ha : a < p) (hc : c < p) (hd : d < p) :
    |q1 n lam p a c d| ≤ 7 * (n : ℤ) ^ 2 := by
  apply abs_ediv_le H
  have F := frameHyp H
  have h1 := abs_sβ H hc hd
  obtain ⟨h0, h2⟩ := sa_le H ha
  obtain ⟨hσ0, hσp⟩ := F.hσ c
  have := F.hpA
  have hA := F.hA
  calc |s n lam * β c d * (A n + s n lam * a + σ p c)| ≤ (2 * A n) * (3 * A n) := by
        apply abs_mul_le' h1; rw [abs_le]; constructor <;> linarith
    _ = 6 * A n ^ 2 := by ring

theorem x0_bounds (H : Hyp n lam p) {a c d : ℕ} (ha : a < p) (hc : c < p) (hd : d < p) :
    A n - 7 * (n : ℤ) ^ 2 ≤ x0 n lam p a c d ∧ x0 n lam p a c d ≤ 2 * A n + 7 * (n : ℤ) ^ 2 := by
  have h := abs_le.1 (q1_bound H ha hc hd)
  obtain ⟨h0, h2⟩ := sa_le H hc
  simp only [x0]; constructor <;> linarith

theorem q2_bound (H : Hyp n lam p) {a b c d : ℕ} (ha : a < p) (hb : b < p) (hc : c < p)
    (hd : d < p) : |q2 n lam p a b c d| ≤ 7 * (n : ℤ) ^ 2 := by
  apply abs_ediv_le H
  have F := frameHyp H
  have h1 := abs_sβ H ha hb
  obtain ⟨hx1, hx2⟩ := x0_bounds H ha hc hd
  obtain ⟨hσ0, hσp⟩ := F.hσ a
  obtain ⟨-, hs2, -⟩ := small H
  have hA := F.hA
  calc |s n lam * β a b * (x0 n lam p a c d + σ p a)| ≤ (2 * A n) * (3 * A n) := by
        apply abs_mul_le' h1; rw [abs_le]; constructor <;> nlinarith
    _ = 6 * A n ^ 2 := by ring

theorem y0_bounds (H : Hyp n lam p) {a b c d : ℕ} (ha : a < p) (hb : b < p) (hc : c < p)
    (hd : d < p) :
    A n - 7 * (n : ℤ) ^ 2 ≤ y0 n lam p a b c d ∧ y0 n lam p a b c d ≤ 2 * A n + 7 * (n : ℤ) ^ 2 := by
  have h := abs_le.1 (q2_bound H ha hb hc hd)
  obtain ⟨h0, h2⟩ := sa_le H ha
  simp only [y0]; constructor <;> linarith

/-- The margins `2E + 8 p B < s A` and `4 A² < m (s - B)` with `B = 8 n²`. -/
theorem margins (H : Hyp n lam p) :
    2 * E n + 8 * p * (8 * (n : ℤ) ^ 2) < s n lam * A n ∧
      4 * A n * A n < m n * (s n lam - 8 * (n : ℤ) ^ 2) := by
  obtain ⟨hN, hΛ, hP, -, hPN, h5, h4, h3, h2, hΛ5, hΛ2, -⟩ := arith H
  simp only [E, s, A, m]
  constructor
  · nlinarith
  · have : 56 * (n : ℤ) ^ 2 ≤ 2 * (n : ℤ) ^ 2 * lam - 8 * (n : ℤ) ^ 2 := by linarith
    have h0 : (0 : ℤ) ≤ (n : ℤ) ^ 3 := by positivity
    have h6 : 2 * (n : ℤ) ^ 4 * (56 * (n : ℤ) ^ 2) ≤
        (2 * (n : ℤ) ^ 4 + 4 * (n : ℤ) ^ 3) * (2 * (n : ℤ) ^ 2 * lam - 8 * (n : ℤ) ^ 2) := by
      apply mul_le_mul (by linarith) this (by positivity) (by linarith)
    nlinarith

/-- The hypotheses of `sign_detZ_LR` for a point of the box, horizontal version. -/
theorem box_wedge_h (H : Hyp n lam p) {a b c d : ℕ} (ha : a < p) (hb : b < p) (hc : c < p)
    (hd : d < p) {z : ℤ × ℤ} (hz : z ∈ box n lam p a b c d) :
    0 ≤ z.1 ∧ z.1 ≤ 3 * A n ∧ A n ≤ 2 * (z.1 + σ p a) ∧
      |z.2 - A n - s n lam * a| ≤ 8 * (n : ℤ) ^ 2 ∧
      |2 * m n * (z.2 - A n - s n lam * a) - s n lam * (2 * ((b : ℤ) - a) + 1) * (z.1 + σ p a)|
        ≤ E n := by
  have F := frameHyp H
  simp only [box, mem_product, mem_Icc] at hz
  obtain ⟨⟨hx1, hx2⟩, hy1, hy2⟩ := hz
  obtain ⟨hX1, hX2⟩ := x0_bounds H ha hc hd
  obtain ⟨hs1, hs2, hs3⟩ := small H
  obtain ⟨hσ0, hσp⟩ := F.hσ a
  have hq2 := abs_le.1 (q2_bound H ha hb hc hd)
  have hA := F.hA
  have hm := m_pos H
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · have : z.2 - A n - s n lam * a = q2 n lam p a b c d + (z.2 - y0 n lam p a b c d) := by
      simp only [y0]; ring
    rw [this, abs_le]; constructor <;> linarith
  · -- `2mY - sβX = (2m q₂ - n₂) + 2m δy - sβ δx`
    obtain ⟨hl, hu⟩ := ediv_bounds (x := s n lam * β a b * (x0 n lam p a c d + σ p a))
      (by linarith : (0 : ℤ) < 2 * m n)
    have hid : 2 * m n * (z.2 - A n - s n lam * a) -
        s n lam * (2 * ((b : ℤ) - a) + 1) * (z.1 + σ p a) =
        (2 * m n * q2 n lam p a b c d - s n lam * β a b * (x0 n lam p a c d + σ p a)) +
          2 * m n * (z.2 - y0 n lam p a b c d) -
            s n lam * β a b * (z.1 - x0 n lam p a c d) := by
      simp only [y0, q2, β]; ring
    have hδy : |2 * m n * (z.2 - y0 n lam p a b c d)| ≤ 2 * m n * n := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℤ) < 2 * m n)]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
    have hδx : |s n lam * β a b * (z.1 - x0 n lam p a c d)| ≤ 2 * A n * n :=
      abs_mul_le' (abs_sβ H ha hb) (abs_le.2 ⟨by linarith, by linarith⟩)
    have e1 := abs_le.1 hδy
    have e2 := abs_le.1 hδx
    have hq2def : q2 n lam p a b c d =
        s n lam * β a b * (x0 n lam p a c d + σ p a) / (2 * m n) := rfl
    rw [← hq2def] at hl hu
    rw [hid, abs_le]
    have hE : 2 * m n + 2 * m n * n + 2 * A n * n ≤ E n := by
      simp only [E]; have : 0 ≤ 14 * A n * (n : ℤ) ^ 2 := by positivity
      linarith
    constructor <;> linarith

/-- The hypotheses of `sign_detZ_LR` for the swapped point, vertical version. -/
theorem box_wedge_v (H : Hyp n lam p) {a b c d : ℕ} (ha : a < p) (hb : b < p) (hc : c < p)
    (hd : d < p) {z : ℤ × ℤ} (hz : z ∈ box n lam p a b c d) :
    0 ≤ z.2 ∧ z.2 ≤ 3 * A n ∧ A n ≤ 2 * (z.2 + σ p c) ∧
      |z.1 - A n - s n lam * c| ≤ 8 * (n : ℤ) ^ 2 ∧
      |2 * m n * (z.1 - A n - s n lam * c) - s n lam * (2 * ((d : ℤ) - c) + 1) * (z.2 + σ p c)|
        ≤ E n := by
  have F := frameHyp H
  simp only [box, mem_product, mem_Icc] at hz
  obtain ⟨⟨hx1, hx2⟩, hy1, hy2⟩ := hz
  obtain ⟨hY1, hY2⟩ := y0_bounds H ha hb hc hd
  obtain ⟨hs1, hs2, hs3⟩ := small H
  obtain ⟨hσ0, hσp⟩ := F.hσ c
  have hq1 := abs_le.1 (q1_bound H ha hc hd)
  have hA := F.hA
  have hm := m_pos H
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · have : z.1 - A n - s n lam * c = q1 n lam p a c d + (z.1 - x0 n lam p a c d) := by
      simp only [x0]; ring
    rw [this, abs_le]; constructor <;> linarith
  · obtain ⟨hl, hu⟩ := ediv_bounds (x := s n lam * β c d * (A n + s n lam * a + σ p c))
      (by linarith : (0 : ℤ) < 2 * m n)
    have hid : 2 * m n * (z.1 - A n - s n lam * c) -
        s n lam * (2 * ((d : ℤ) - c) + 1) * (z.2 + σ p c) =
        (2 * m n * q1 n lam p a c d - s n lam * β c d * (A n + s n lam * a + σ p c)) -
          s n lam * β c d * q2 n lam p a b c d +
          2 * m n * (z.1 - x0 n lam p a c d) - s n lam * β c d * (z.2 - y0 n lam p a b c d) := by
      simp only [x0, y0, β]; ring
    have hδx : |2 * m n * (z.1 - x0 n lam p a c d)| ≤ 2 * m n * n := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℤ) < 2 * m n)]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
    have hδy : |s n lam * β c d * (z.2 - y0 n lam p a b c d)| ≤ 2 * A n * n :=
      abs_mul_le' (abs_sβ H hc hd) (abs_le.2 ⟨by linarith, by linarith⟩)
    have hq : |s n lam * β c d * q2 n lam p a b c d| ≤ 2 * A n * (7 * (n : ℤ) ^ 2) :=
      abs_mul_le' (abs_sβ H hc hd) (q2_bound H ha hb hc hd)
    have e1 := abs_le.1 hδy
    have e2 := abs_le.1 hδx
    have e3 := abs_le.1 hq
    have hq1def : q1 n lam p a c d =
        s n lam * β c d * (A n + s n lam * a + σ p c) / (2 * m n) := rfl
    rw [← hq1def] at hl hu
    rw [hid, abs_le]
    simp only [E]
    constructor <;> nlinarith

/-- **Sign pattern, horizontal.** -/
theorem box_sign_LR (H : Hyp n lam p) {a b c d : ℕ} (ha : a < p) (hb : b < p) (hc : c < p)
    (hd : d < p) {z : ℤ × ℤ} (hz : z ∈ box n lam p a b c d) {a' b' : ℕ} (ha' : a' < p)
    (hb' : b' < p) :
    (a' < a ∨ (a' = a ∧ b' ≤ b) →
        0 < detZ (Lp (s n lam) (A n) (σ p) a') (Rp (s n lam) (A n) (m n) (σ p) b') z) ∧
      (¬ (a' < a ∨ (a' = a ∧ b' ≤ b)) →
        detZ (Lp (s n lam) (A n) (σ p) a') (Rp (s n lam) (A n) (m n) (σ p) b') z < 0) := by
  have F := frameHyp H
  obtain ⟨h1, h2, h3, h4, h5⟩ := box_wedge_h H ha hb hc hd hz
  obtain ⟨m1, m2⟩ := margins H
  exact sign_detZ_LR F.hσ F.hs (m_pos H) F.hsp F.hpA h1 h2 h3 h4 h5 m1 m2
    (by exact_mod_cast ha'.le) (by exact_mod_cast hb'.le)

/-- **Sign pattern, vertical.** -/
theorem box_sign_DU (H : Hyp n lam p) {a b c d : ℕ} (ha : a < p) (hb : b < p) (hc : c < p)
    (hd : d < p) {z : ℤ × ℤ} (hz : z ∈ box n lam p a b c d) {c' d' : ℕ} (hc' : c' < p)
    (hd' : d' < p) :
    (c' < c ∨ (c' = c ∧ d' ≤ d) →
        detZ (Dp (s n lam) (A n) (σ p) c') (Up (s n lam) (A n) (m n) (σ p) d') z < 0) ∧
      (¬ (c' < c ∨ (c' = c ∧ d' ≤ d)) →
        0 < detZ (Dp (s n lam) (A n) (σ p) c') (Up (s n lam) (A n) (m n) (σ p) d') z) := by
  have F := frameHyp H
  obtain ⟨h1, h2, h3, h4, h5⟩ := box_wedge_v H ha hb hc hd hz
  obtain ⟨m1, m2⟩ := margins H
  have := sign_detZ_LR (z := z.swap) (a := c) (b := d) F.hσ F.hs (m_pos H) F.hsp F.hpA h1 h2 h3
    h4 h5 m1 m2 (a' := c') (b' := d') (by exact_mod_cast hc'.le) (by exact_mod_cast hd'.le)
  rw [detZ_DU]
  exact ⟨fun h => neg_neg_of_pos (this.1 h), fun h => neg_pos_of_neg (this.2 h)⟩

end OrderTypes.Construction
