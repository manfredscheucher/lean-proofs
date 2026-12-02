/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.MinNonreal.Trig
import OrderTypes.MinNonreal.Limits
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Ring.Int.Parity

/-!
# The bent configurations: signs as `ε → 0⁺`

Bokowski–Sturmfels 1989, p. 587, proof of Lemma 1 (ii), realizes `χ \ {1}` and `χ \ {1'}` by
bending a regular `l`-gon. Here one explicit family does both (see
`_private/doc/ordertypes-minimal.md`, proof route 2): for a window start `w ∈ ℤ` let `ã` be the
representative of `a` in `[w, w + l)` (`rep`), `ω = π / l`, and
* `V_a ↦ X w ε a = (1 - ε ã) e(2 a ω)` (a slightly shrinking spiral; the regular polygon at
  `ε = 0`),
* `F_i ↦ R U ε i`, `U ε i = e(ψ_i) + (εκ/2) e'(ψ_i)`, `ψ_i = π/2 + (2i+3) ω`,
  `κ = (3/2) cot(3ω/2)` (`kappa`).

This file computes, for each type of triple, the sign of the quantity that decides the
orientation for large `R` (`det(X,X,X)`, `cross(X_b - X_a, U_i)`, `cross(U_a, U_b)`,
`det(U,U,U)`) for small `ε > 0`. At a chord parallel to the direction of `F_i`
(`2i+3 ≡ a+b mod l`) the value at `ε = 0` vanishes and the first-order coefficient is
`± (κ sin(tω) - t cos(tω))`, `t = b̃ - ã`; it has the sign required by `χ_l` iff `|t| = 1`
exactly for the bent chord `{i+1, i+2}` (`WinOK`).
-/

namespace OrderTypes.MinNonreal

open Real Filter Topology

variable {l : ℕ}

/-! ### Window representatives -/

variable (l) in
/-- The representative of `a` in the window `[w, w + l)`. -/
def rep (w : ℤ) (a : Fin l) : ℤ := w + (zz a - w) % l

theorem rep_ge (hl : 0 < l) (w : ℤ) (a : Fin l) : w ≤ rep l w a := by
  have := Int.emod_nonneg (zz a - w) (by omega : (l : ℤ) ≠ 0)
  unfold rep; omega

theorem rep_lt (hl : 0 < l) (w : ℤ) (a : Fin l) : rep l w a < w + l := by
  have := Int.emod_lt_of_pos (zz a - w) (by omega : (0 : ℤ) < l)
  unfold rep; omega

theorem rep_dvd (w : ℤ) (a : Fin l) : (l : ℤ) ∣ rep l w a - zz a :=
  ⟨-((zz a - w) / l), by rw [rep, Int.emod_def]; ring⟩

theorem fin_eq_of_dvd {a b : Fin l} (h : (l : ℤ) ∣ zz a - zz b) : a = b := by
  apply zz_inj
  have := Int.eq_zero_of_abs_lt_dvd h (by
    have := zz_lt a; have := zz_lt b; have := zz_nonneg a; have := zz_nonneg b
    rw [abs_lt]; constructor <;> omega)
  omega

theorem zz_add_dvd [NeZero l] (a b : Fin l) : (l : ℤ) ∣ zz (a + b) - (zz a + zz b) := by
  rw [zz_add]; split_ifs
  · simp
  · exact ⟨-1, by ring⟩

/-- `rep` of distinct residues differ by less than `l` and are distinct. -/
theorem rep_sub_bounds (hl : 0 < l) (w : ℤ) (a b : Fin l) :
    |rep l w b - rep l w a| < l := by
  have := rep_ge hl w a; have := rep_lt hl w a; have := rep_ge hl w b; have := rep_lt hl w b
  rw [abs_lt]; constructor <;> omega

theorem rep_ne (w : ℤ) {a b : Fin l} (hab : a ≠ b) : rep l w b - rep l w a ≠ 0 := by
  intro h
  apply hab
  apply fin_eq_of_dvd
  have h1 := rep_dvd w a; have h2 := rep_dvd w b
  have : zz a - zz b = (rep l w b - zz b) - (rep l w a - zz a) - (rep l w b - rep l w a) := by
    ring
  rw [this, h]
  simpa using dvd_sub h2 h1

/-! ### More evaluations of `sgnP`, `sgnS` -/

theorem sgnP_add_mul_two (k m : ℤ) : sgnP l (k + m * (2 * l)) = sgnP l k := by
  unfold sgnP; rw [Int.add_mul_emod_self_right]

theorem sgnP_int_mul (hl : 0 < l) (j : ℤ) : sgnP l (j * l) = SignType.sign ((-1 : ℝ) ^ j) := by
  rcases Int.even_or_odd' j with ⟨m, rfl | rfl⟩
  · rw [show 2 * m * (l : ℤ) = 0 + m * (2 * l) by ring, sgnP_add_mul_two,
      sgnP_of_lt hl le_rfl (by omega), Even.neg_one_zpow ⟨m, by ring⟩, sign_one]
  · rw [show (2 * m + 1) * (l : ℤ) = l + m * (2 * l) by ring, sgnP_add_mul_two,
      sgnP_of_ge le_rfl (by omega), Odd.neg_one_zpow ⟨m, rfl⟩, sign_neg (by norm_num)]

theorem sgnS_eq_sign (hl : 0 < l) {s : ℤ} (hs : |s| < l) : sgnS l s = SignType.sign s := by
  rw [abs_lt] at hs
  rcases lt_trichotomy s 0 with h | h | h
  · rw [sgnS_of_neg (by omega) h, sign_neg h]
  · subst h; rw [sgnS_of_dvd (dvd_zero _), sign_zero]
  · rw [sgnS_of_pos hl h (by omega), sign_pos h]

/-! ### The configuration -/

variable (l) in
/-- The direction angle `ψ_i = π/2 + (2i+3) π/l` of the far point `F_i`. -/
noncomputable def psi (i : Fin l) : ℝ := π / 2 + (2 * zz i + 3) * (π / l)

/-- The vertex `V_a`: `(1 - ε ã) e(2 a π / l)`. -/
noncomputable def X (w : ℤ) (ε : ℝ) (a : Fin l) : ℝ × ℝ :=
  (1 - ε * rep l w a) • e (2 * zz a * (π / l))

/-- The direction of the far point `F_i`: `e(ψ_i) + (ε κ / 2) e'(ψ_i)`. -/
noncomputable def U (ε : ℝ) (i : Fin l) : ℝ × ℝ :=
  e (psi l i) + (ε * kappa l / 2) • e' (psi l i)

theorem X_zero (w : ℤ) (a : Fin l) : X w 0 a = e (2 * zz a * (π / l)) := by simp [X]

theorem U_zero (i : Fin l) : U 0 i = e (psi l i) := by simp [U]

theorem continuous_X (w : ℤ) (a : Fin l) : Continuous fun ε => X w ε a := by
  unfold X; fun_prop

theorem continuous_U (i : Fin l) : Continuous fun ε : ℝ => U ε i := by
  unfold U; fun_prop

theorem continuous_det3 {f g h : ℝ → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous fun ε => det3 (f ε) (g ε) (h ε) := by
  simp only [det3_eq]; fun_prop

theorem continuous_cr {f g : ℝ → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun ε => cr (f ε) (g ε) := by
  simp only [cr]; fun_prop

/-! ### Three vertices, three far points, a vertex and two far points -/

theorem ev_vvv (hl : 0 < l) (w : ℤ) {a b c : Fin l} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), SignType.sign (det3 (X w ε a) (X w ε b) (X w ε c)) = vvv a b c := by
  have h0 : det3 (X w 0 a) (X w 0 b) (X w 0 c) =
      4 * sin (((zz b - zz a : ℤ) : ℝ) * (π / l)) * sin (((zz c - zz b : ℤ) : ℝ) * (π / l)) *
        sin (((zz c - zz a : ℤ) : ℝ) * (π / l)) := by
    rw [X_zero, X_zero, X_zero, det3_e]; push_cast; ring_nf
  have hs : SignType.sign (det3 (X w 0 a) (X w 0 b) (X w 0 c)) = vvv a b c := by
    rw [h0, sign_mul, sign_mul, sign_mul, sign_pos (by norm_num : (0 : ℝ) < 4), one_mul,
      sign_sin_int_mul hl, sign_sin_int_mul hl, sign_sin_int_mul hl]; rfl
  have hne : det3 (X w 0 a) (X w 0 b) (X w 0 c) ≠ 0 := fun h =>
    vvv_ne_zero hl hab hac hbc (by rw [← hs, h, sign_zero])
  filter_upwards [eventually_sign_nhds (continuous_det3 (continuous_X w a) (continuous_X w b)
    (continuous_X w c)).continuousAt hne] with ε hε
  rw [hε, hs]

theorem ev_fff (hl : 0 < l) {a b c : Fin l} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), SignType.sign (det3 (U ε a) (U ε b) (U ε c)) = vvv a b c := by
  have h0 : det3 (U 0 a) (U 0 b) (U 0 c) =
      4 * sin (((zz b - zz a : ℤ) : ℝ) * (π / l)) * sin (((zz c - zz b : ℤ) : ℝ) * (π / l)) *
        sin (((zz c - zz a : ℤ) : ℝ) * (π / l)) := by
    rw [U_zero, U_zero, U_zero, det3_e]; simp only [psi]; push_cast; ring_nf
  have hs : SignType.sign (det3 (U 0 a) (U 0 b) (U 0 c)) = vvv a b c := by
    rw [h0, sign_mul, sign_mul, sign_mul, sign_pos (by norm_num : (0 : ℝ) < 4), one_mul,
      sign_sin_int_mul hl, sign_sin_int_mul hl, sign_sin_int_mul hl]; rfl
  have hne : det3 (U 0 a) (U 0 b) (U 0 c) ≠ 0 := fun h =>
    vvv_ne_zero hl hab hac hbc (by rw [← hs, h, sign_zero])
  filter_upwards [eventually_sign_nhds (continuous_det3 (continuous_U a) (continuous_U b)
    (continuous_U c)).continuousAt hne] with ε hε
  rw [hε, hs]

theorem ev_vff (hodd : Odd l) {a b : Fin l} (hab : a ≠ b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), SignType.sign (cr (U ε a) (U ε b)) = vff a b := by
  have hl : 0 < l := hodd.pos
  have h0 : cr (U 0 a) (U 0 b) = sin (((2 * (zz b - zz a) : ℤ) : ℝ) * (π / l)) := by
    rw [U_zero, U_zero, cr_e_e]; simp only [psi]; push_cast; ring_nf
  have hs : SignType.sign (cr (U 0 a) (U 0 b)) = vff a b := by
    rw [h0, sign_sin_int_mul hl]; rfl
  have hne : cr (U 0 a) (U 0 b) ≠ 0 := fun h =>
    vff_ne_zero hodd hab (by rw [← hs, h, sign_zero])
  filter_upwards [eventually_sign_nhds (continuous_cr (continuous_U a)
    (continuous_U b)).continuousAt hne] with ε hε
  rw [hε, hs]

/-! ### Two vertices and a far point -/

variable [NeZero l]

variable (l) in
/-- The window condition for the triple `{V_a, V_b, F_i}`: if the chord `{a, b}` is the bent
chord `{i+1, i+2}`, its representatives are adjacent (it does not wrap around the window). -/
def WinOK (w : ℤ) (a b i : Fin l) : Prop := Bent a b i → |rep l w b - rep l w a| = 1

omit [NeZero l] in
/-- The expansion of `cross(X_b - X_a, U_i)` in `ε`. -/
theorem cr_XU_expand (w : ℤ) (a b i : Fin l) (ε : ℝ) :
    cr (X w ε b - X w ε a) (U ε i) =
      cr (e (2 * zz b * (π / l)) - e (2 * zz a * (π / l))) (e (psi l i)) +
      ε * ((kappa l / 2 * (cr (e (2 * zz b * (π / l))) (e' (psi l i)) -
          cr (e (2 * zz a * (π / l))) (e' (psi l i))) +
          (rep l w a * cr (e (2 * zz a * (π / l))) (e (psi l i)) -
            rep l w b * cr (e (2 * zz b * (π / l))) (e (psi l i)))) +
        ε * (kappa l / 2 * (rep l w a * cr (e (2 * zz a * (π / l))) (e' (psi l i)) -
            rep l w b * cr (e (2 * zz b * (π / l))) (e' (psi l i))))) := by
  simp only [X, U, cr, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul]
  ring

omit [NeZero l] in
/-- The value at `ε = 0`: `2 sin((b-a)ω) sin((2i+3-a-b)ω)`. -/
theorem cr_XU_zero (a b i : Fin l) :
    cr (e (2 * zz b * (π / l)) - e (2 * zz a * (π / l))) (e (psi l i)) =
      2 * sin (((zz b - zz a : ℤ) : ℝ) * (π / l)) *
        sin (((2 * zz i + 3 - zz a - zz b : ℤ) : ℝ) * (π / l)) := by
  have hsub : ∀ p q r : ℝ × ℝ, cr (p - q) r = cr p r - cr q r := by
    intro p q r; simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
  rw [hsub, cr_e_e, cr_e_e, sin_sub_sin]
  have h1 : (psi l i - 2 * zz b * (π / l) - (psi l i - 2 * zz a * (π / l))) / 2 =
      -(((zz b - zz a : ℤ) : ℝ) * (π / l)) := by push_cast; ring
  have h2 : (psi l i - 2 * zz b * (π / l) + (psi l i - 2 * zz a * (π / l))) / 2 =
      ((2 * zz i + 3 - zz a - zz b : ℤ) : ℝ) * (π / l) + π / 2 := by
    simp only [psi]; push_cast; ring
  rw [h1, h2, sin_neg, cos_add_pi_div_two]
  ring

theorem bent_dvd (hl : 2 < l) {a b i : Fin l} (h : Bent a b i) :
    (l : ℤ) ∣ 2 * zz i + 3 - zz a - zz b := by
  have h1 := zz_add_dvd i 1; have h2 := zz_add_dvd i 2
  rw [zz_one (by omega)] at h1; rw [zz_two hl] at h2
  rw [← dvd_neg]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · convert dvd_add h1 h2 using 1; ring
  · convert dvd_add h2 h1 using 1; ring

omit [NeZero l] in
theorem dvd_of_eq_sub {x y z : ℤ} (hx : (l : ℤ) ∣ x) (hy : (l : ℤ) ∣ y) (h : z = x - y) :
    (l : ℤ) ∣ z := h ▸ dvd_sub hx hy

omit [NeZero l] in
theorem dvd_of_eq_add {x y z : ℤ} (hx : (l : ℤ) ∣ x) (hy : (l : ℤ) ∣ y) (h : z = x + y) :
    (l : ℤ) ∣ z := h ▸ dvd_add hx hy

/-- If `y = x + 1`, then their representatives are adjacent, or `x` is last and `y` first in the
window. -/
theorem rep_succ (hl : 0 < l) (w : ℤ) {x y : Fin l} (h : y = x + 1) (h1 : 1 < l) :
    rep l w y - rep l w x = 1 ∨ (rep l w x = w + l - 1 ∧ rep l w y = w) := by
  have hd : (l : ℤ) ∣ rep l w y - rep l w x - 1 := by
    have := zz_add_dvd x 1
    rw [zz_one h1, ← h] at this
    exact dvd_of_eq_add (dvd_of_eq_sub (rep_dvd w y) (rep_dvd w x) rfl) this (by ring)
  have := rep_ge hl w x; have := rep_lt hl w x; have := rep_ge hl w y; have := rep_lt hl w y
  by_cases hc : -(l : ℤ) < rep l w y - rep l w x - 1
  · left
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  · right; omega

/-- Deleting `V_c`: window start `c + 1`. -/
theorem winOK_V (hl : 5 ≤ l) (c : Fin l) {a b i : Fin l} (ha : a ≠ c) (hb : b ≠ c) :
    WinOK l (zz c + 1) a b i := by
  intro hB
  have hl0 : 0 < l := by omega
  have key : ∀ x y : Fin l, y = x + 1 → x ≠ c → |rep l (zz c + 1) y - rep l (zz c + 1) x| = 1 := by
    intro x y hxy hx
    rcases rep_succ hl0 (zz c + 1) hxy (by omega) with h | ⟨h1, -⟩
    · rw [h]; rfl
    · exfalso; apply hx
      apply fin_eq_of_dvd
      exact dvd_of_eq_sub (dvd_refl (l : ℤ)) (rep_dvd (zz c + 1) x) (by rw [h1]; ring)
  have h12 : i + 2 = i + 1 + 1 := by rw [add_assoc]; congr 1; ext; simp [Fin.val_add]
  rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key _ _ h12 ha
  · rw [abs_sub_comm]; exact key _ _ h12 hb

/-- Deleting `F_c`: window start `c + 2`. -/
theorem winOK_F (hl : 5 ≤ l) (c : Fin l) {a b i : Fin l} (hi : i ≠ c) :
    WinOK l (zz c + 2) a b i := by
  intro hB
  have hl0 : 0 < l := by omega
  have h12 : i + 2 = i + 1 + 1 := by rw [add_assoc]; congr 1; ext; simp [Fin.val_add]
  have key : |rep l (zz c + 2) (i + 2) - rep l (zz c + 2) (i + 1)| = 1 := by
    rcases rep_succ hl0 (zz c + 2) h12 (by omega) with h | ⟨h1, -⟩
    · rw [h]; rfl
    · exfalso; apply hi
      apply fin_eq_of_dvd
      have := zz_add_dvd i 1
      rw [zz_one (by omega)] at this
      exact dvd_of_eq_sub (dvd_of_eq_sub (dvd_refl (l : ℤ)) (rep_dvd (zz c + 2) (i + 1)) rfl)
        this (by rw [h1]; ring)
  rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key
  · rw [abs_sub_comm]; exact key

/-- At a parallel chord, `|b̃ - ã| = 1` exactly for the bent chord (odd `l`). -/
theorem abs_t_eq_one_iff (hodd : Odd l) (hl : 5 ≤ l) (w : ℤ) {a b i : Fin l}
    (htie : (l : ℤ) ∣ 2 * zz i + 3 - zz a - zz b) (hok : WinOK l w a b i) :
    |rep l w b - rep l w a| = 1 ↔ Bent a b i := by
  refine ⟨fun h => ?_, hok⟩
  have ha := rep_dvd w a; have hb := rep_dvd w b
  have h1 := zz_add_dvd i 1; have h2 := zz_add_dvd i 2
  rw [zz_one (by omega)] at h1; rw [zz_two (by omega)] at h2
  rcases abs_eq (zero_le_one' ℤ) |>.1 h with h | h
  · -- `b̃ = ã + 1`: `a = i + 1`, `b = i + 2`
    have hab : (l : ℤ) ∣ zz b - zz a - 1 := dvd_of_eq_sub ha hb (by linarith)
    have e1 : (l : ℤ) ∣ 2 * (zz i + 1 - zz a) := dvd_of_eq_add htie hab (by ring)
    have e2 := dvd_of_dvd_two_mul hodd e1
    have hai : (l : ℤ) ∣ zz (i + 1) - zz a := dvd_of_eq_add h1 e2 (by ring)
    have e3 := dvd_add h2 hai
    have e4 := dvd_add hab h1
    have hbi : (l : ℤ) ∣ zz (i + 2) - zz b := dvd_of_eq_sub e3 e4 (by ring)
    exact Or.inl ⟨(fin_eq_of_dvd hai).symm, (fin_eq_of_dvd hbi).symm⟩
  · -- `b̃ = ã - 1`: `a = i + 2`, `b = i + 1`
    have hab : (l : ℤ) ∣ zz a - zz b - 1 := dvd_of_eq_sub hb ha (by linarith)
    have e1 : (l : ℤ) ∣ 2 * (zz i + 2 - zz a) := dvd_of_eq_sub htie hab (by ring)
    have e2 := dvd_of_dvd_two_mul hodd e1
    have hai : (l : ℤ) ∣ zz (i + 2) - zz a := dvd_of_eq_add h2 e2 (by ring)
    have e3 := dvd_sub h1 h2
    have e4 := dvd_add hai hab
    have hbi : (l : ℤ) ∣ zz (i + 1) - zz b := dvd_of_eq_add e3 e4 (by ring)
    exact Or.inr ⟨(fin_eq_of_dvd hai).symm, (fin_eq_of_dvd hbi).symm⟩

/-- The first-order coefficient at a parallel chord `2i+3-a-b = j l`:
`(-1)^j (κ sin(sω) - t cos(sω))`, `s = b - a`, `t = b̃ - ã`. -/
theorem first_order_tie (w : ℤ) (a b i : Fin l) (j : ℤ)
    (hj : 2 * zz i + 3 - zz a - zz b = l * j) :
    kappa l / 2 * (cr (e (2 * zz b * (π / l))) (e' (psi l i)) -
          cr (e (2 * zz a * (π / l))) (e' (psi l i))) +
        (rep l w a * cr (e (2 * zz a * (π / l))) (e (psi l i)) -
          rep l w b * cr (e (2 * zz b * (π / l))) (e (psi l i))) =
      (-1 : ℝ) ^ j * (kappa l * sin (((zz b - zz a : ℤ) : ℝ) * (π / l)) -
        ((rep l w b - rep l w a : ℤ) : ℝ) * cos (((zz b - zz a : ℤ) : ℝ) * (π / l))) := by
  have hl : (l : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l
  have hkω : ((2 * zz i + 3 - zz a - zz b : ℤ) : ℝ) * (π / l) = j * π := by
    rw [hj]; push_cast; field_simp
  set D := ((zz b - zz a : ℤ) : ℝ) * (π / l)
  have hA : psi l i - 2 * zz a * (π / l) = (D + π / 2) + j * π := by
    rw [← hkω]; simp only [psi, D]; push_cast; ring
  have hB : psi l i - 2 * zz b * (π / l) = (-D + π / 2) + j * π := by
    rw [← hkω]; simp only [psi, D]; push_cast; ring
  rw [cr_e_e', cr_e_e', cr_e_e, cr_e_e, hA, hB, sin_add_int_mul_pi, sin_add_int_mul_pi,
    cos_add_int_mul_pi, cos_add_int_mul_pi, sin_add_pi_div_two, sin_add_pi_div_two,
    cos_add_pi_div_two, cos_add_pi_div_two, sin_neg, cos_neg]
  push_cast
  ring

theorem ev_vvf (hodd : Odd l) (hl5 : 5 ≤ l) (w : ℤ) {a b i : Fin l} (hab : a ≠ b)
    (hok : WinOK l w a b i) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), SignType.sign (cr (X w ε b - X w ε a) (U ε i)) = vvf a b i := by
  have hl : 0 < l := by omega
  have hza := zz_lt a; have hzb := zz_lt b; have hza0 := zz_nonneg a; have hzb0 := zz_nonneg b
  have hs : |zz b - zz a| < l := by rw [abs_lt]; constructor <;> omega
  have hsS : sgnS l (zz b - zz a) = SignType.sign (zz b - zz a) := sgnS_eq_sign hl hs
  have hcont : ContinuousAt (fun ε => cr (X w ε b - X w ε a) (U ε i)) 0 :=
    (continuous_cr ((continuous_X w b).sub (continuous_X w a)) (continuous_U i)).continuousAt
  have hf0 : cr (X w 0 b - X w 0 a) (U 0 i) =
      cr (e (2 * zz b * (π / l)) - e (2 * zz a * (π / l))) (e (psi l i)) := by
    rw [X_zero, X_zero, U_zero]
  by_cases hk : (l : ℤ) ∣ 2 * zz i + 3 - zz a - zz b
  · -- a chord parallel to the direction of `F_i`: first order
    obtain ⟨j, hj⟩ := hk
    set L1 := kappa l / 2 * (cr (e (2 * zz b * (π / l))) (e' (psi l i)) -
          cr (e (2 * zz a * (π / l))) (e' (psi l i))) +
        (rep l w a * cr (e (2 * zz a * (π / l))) (e (psi l i)) -
          rep l w b * cr (e (2 * zz b * (π / l))) (e (psi l i))) with hL1
    set L2 := kappa l / 2 * (rep l w a * cr (e (2 * zz a * (π / l))) (e' (psi l i)) -
            rep l w b * cr (e (2 * zz b * (π / l))) (e' (psi l i))) with hL2
    have h00 : cr (e (2 * zz b * (π / l)) - e (2 * zz a * (π / l))) (e (psi l i)) = 0 := by
      rw [cr_XU_zero, hj]
      have : (((l : ℤ) * j : ℤ) : ℝ) * (π / l) = j * π := by
        push_cast; field_simp
      rw [this, sin_int_mul_pi, mul_zero]
    have hexp : ∀ ε, cr (X w ε b - X w ε a) (U ε i) = ε * (L1 + ε * L2) := by
      intro ε; rw [cr_XU_expand, h00, zero_add]
    -- the sign of `L1`
    obtain ⟨t, ht⟩ : ∃ t : ℤ, t = rep l w b - rep l w a := ⟨_, rfl⟩
    have ht0 : t ≠ 0 := by rw [ht]; exact rep_ne w hab
    have htl : |t| < l := by rw [ht]; exact rep_sub_bounds hl w a b
    have hiff : |t| = 1 ↔ Bent a b i := by
      rw [ht]; exact abs_t_eq_one_iff hodd hl5 w ⟨j, hj⟩ hok
    obtain ⟨d, hd⟩ : (l : ℤ) ∣ t - (zz b - zz a) :=
      dvd_of_eq_sub (rep_dvd w b) (rep_dvd w a) (by rw [ht]; ring)
    have hd1 : d = -1 ∨ d = 0 ∨ d = 1 := by
      rw [abs_lt] at htl hs
      rcases lt_trichotomy d 0 with h | h | h
      · left
        by_contra hne
        have : d ≤ -2 := by omega
        nlinarith
      · right; left; exact h
      · right; right
        by_contra hne
        have : 2 ≤ d := by omega
        nlinarith
    have hsig : SignType.sign (kappa l * sin (((zz b - zz a : ℤ) : ℝ) * (π / l)) -
        (t : ℝ) * cos (((zz b - zz a : ℤ) : ℝ) * (π / l))) =
        SignType.sign (zz b - zz a) * (if |t| = 1 then -1 else 1) := by
      have hk := sign_kappa (by omega : 2 ≤ l) ht0 htl
      rcases hd1 with rfl | rfl | rfl
      · have e1 : ((zz b - zz a : ℤ) : ℝ) * (π / l) = (t : ℝ) * (π / l) + π := by
          have : (zz b - zz a : ℤ) = t + l := by linarith
          rw [this]; push_cast; field_simp
        rw [e1, sin_add_pi, cos_add_pi,
          show kappa l * -sin (t * (π / l)) - t * -cos (t * (π / l)) =
            -(kappa l * sin (t * (π / l)) - t * cos (t * (π / l))) by ring, Left.sign_neg, hk,
          sign_neg (show t < 0 by rw [abs_lt] at htl hs; linarith),
          sign_pos (show 0 < zz b - zz a by rw [abs_lt] at htl hs; linarith)]
        split_ifs <;> decide
      · have : t = zz b - zz a := by linarith
        rw [← this, hk]
      · have e1 : ((zz b - zz a : ℤ) : ℝ) * (π / l) = (t : ℝ) * (π / l) - π := by
          have : (zz b - zz a : ℤ) = t - l := by linarith
          rw [this]; push_cast; field_simp
        rw [e1, sin_sub_pi, cos_sub_pi,
          show kappa l * -sin (t * (π / l)) - t * -cos (t * (π / l)) =
            -(kappa l * sin (t * (π / l)) - t * cos (t * (π / l))) by ring, Left.sign_neg, hk,
          sign_pos (show 0 < t by rw [abs_lt] at htl hs; linarith),
          sign_neg (show zz b - zz a < 0 by rw [abs_lt] at htl hs; linarith)]
        split_ifs <;> decide
    have hL1v : SignType.sign L1 = vvf a b i := by
      rw [hL1, first_order_tie w a b i j hj, sign_mul, ← ht, hsig, ← sgnP_int_mul hl, ← hsS]
      unfold vvf
      rw [hj, mul_comm (l : ℤ) j]
      by_cases hB : Bent a b i
      · rw [if_pos (hiff.2 hB), if_pos hB]
        simp only [neg_one_mul, mul_neg, mul_one]
      · rw [if_neg (mt hiff.1 hB), if_neg hB]
        simp only [mul_one, one_mul]
    have hne : L1 ≠ 0 := fun h => vvf_ne_zero i hab (by rw [← hL1v, h, sign_zero])
    have hg : ContinuousAt (fun ε : ℝ => L1 + ε * L2) 0 := by fun_prop
    filter_upwards [eventually_sign_mul_self hg (by simpa using hne)] with ε hε
    rw [hexp, hε]; simpa using hL1v
  · -- generic chord: the value at `ε = 0`
    have hnb : ¬Bent a b i := fun h => hk (bent_dvd (by omega) h)
    have hval : SignType.sign (cr (e (2 * zz b * (π / l)) - e (2 * zz a * (π / l)))
        (e (psi l i))) = vvf a b i := by
      rw [cr_XU_zero, sign_mul, sign_mul, sign_pos (by norm_num : (0 : ℝ) < 2), one_mul,
        sign_sin_int_mul hl, sign_sin_int_mul hl]
      unfold vvf
      rw [if_neg hnb, one_mul, sgnS_of_mod_ne (fun h => hk (Int.dvd_of_emod_eq_zero h)),
        mul_comm]
    have hne : cr (X w 0 b - X w 0 a) (U 0 i) ≠ 0 := by
      rw [hf0]; exact fun h => vvf_ne_zero i hab (by rw [← hval, h, sign_zero])
    filter_upwards [eventually_sign_nhds hcont hne] with ε hε
    rw [hε, hf0, hval]

end OrderTypes.MinNonreal
