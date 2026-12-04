/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Translate.SigChirotope
import OrientedMatroids.Rank3
import Pca.FlipGraph.PL.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# From vectors realizing the chirotope of a signotope to lines

Let `σ` be a 3-signotope on `Fin n` (`n ≥ 2`) and `v₀, …, vₙ ∈ ℝ³` vectors realizing the
chirotope `sigChi (extendTop σ)` (the signotope with the line at infinity `n` added). Then the
lines `y = s i * x + t i` with

* `φ x = D(x, Q, w) + D(P, x, w)`, positive on all `vᵢ`, `i < n` (`w = vₙ`, `P = v₀`,
  `Q = v_{n-1}`, `D` the determinant),
* `s i = D(P, vᵢ, w) / φ(vᵢ)`, `t i = -D(vᵢ, P, Q) / φ(vᵢ)`

realize `σ` (`Pca.FlipGraph.PL.Realizes`). Geometrically: the linear map
`x ↦ (φ x, D(P,x,w), D(x,P,Q))` has determinant `D(P,Q,w)² > 0` and sends `w` to `(0, 0, ·)`;
dehomogenizing gives the points `(1, s i, -t i)`, and the point `(1, s, -t)` is dual to the line
`y = s x + t`. Since `φ` is positive on all `vᵢ`, no reorientation is needed.

Main results: `exists_realizes_of_signDet`, `exists_realizes_of_realizable`.
-/

namespace Translate

open OrientedMatroids Pca.FlipGraph.PL Pca.Great.Sig

/-- The determinant of three rows `x, y, z ∈ ℝ³`. -/
def det3 (x y z : Fin 3 → ℝ) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)

/-- The dot product in `ℝ³`. -/
def dot3 (x c : Fin 3 → ℝ) : ℝ := x 0 * c 0 + x 1 * c 1 + x 2 * c 2

/-- The cross product in `ℝ³`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem det3_eq_dot_cross (x u v : Fin 3 → ℝ) : det3 x u v = dot3 x (cross3 u v) := by
  simp [det3, dot3, cross3]; ring

/-- `det (X M) = det X · det M` for the matrix `M` with columns `c₀, c₁, c₂`. -/
theorem det3_dot (x y z c₀ c₁ c₂ : Fin 3 → ℝ) :
    det3 ![dot3 x c₀, dot3 x c₁, dot3 x c₂] ![dot3 y c₀, dot3 y c₁, dot3 y c₂]
      ![dot3 z c₀, dot3 z c₁, dot3 z c₂] = det3 x y z * det3 c₀ c₁ c₂ := by
  simp [det3, dot3]; ring

/-- `det (a × b + b × c, b × c, c × a)`-type identity for the normalizing map. -/
theorem det3_cross (P Q w : Fin 3 → ℝ) :
    det3 (cross3 Q w + cross3 w P) (cross3 w P) (cross3 P Q) = det3 P Q w ^ 2 := by
  simp [det3, cross3]; ring

/-- Lines through two points: `(s_c - s_a) · (y_b - y_a)` at the crossing `x` of the lines `a`
and `c` is the determinant of the points `(1, s, -t)`. -/
theorem line_identity {sa sb sc ta tb tc : ℝ} (h : sa ≠ sc) :
    (sc - sa) * ((sb * ((tc - ta) / (sa - sc)) + tb) - (sa * ((tc - ta) / (sa - sc)) + ta)) =
      (sb - sa) * (ta - tc) - (sc - sa) * (ta - tb) := by
  have hX : (tc - ta) / (sa - sc) * (sa - sc) = tc - ta := div_mul_cancel₀ _ (sub_ne_zero.2 h)
  linear_combination (-(sb - sa)) * hX

/-- The determinant of the dehomogenized points `(1, ψ/φ, ω/φ)`. -/
theorem dehom_identity {φa φb φc ψa ψb ψc ωa ωb ωc : ℝ} (ha : φa ≠ 0) (hb : φb ≠ 0)
    (hc : φc ≠ 0) :
    ((ψb / φb - ψa / φa) * (-ωa / φa - -ωc / φc) - (ψc / φc - ψa / φa) * (-ωa / φa - -ωb / φb)) *
      (φa * φb * φc) = det3 ![φa, ψa, ωa] ![φb, ψb, ωb] ![φc, ψc, ωc] := by
  simp only [det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- Vectors realizing `sigChi τ` give the signs of the determinants. -/
theorem sign_det3_of_eq {m : ℕ} {τ : Finset (Fin m) → Bool} {v : Fin m → Fin 3 → ℝ}
    (hv : sigChi τ = signDet v) (x y z : Fin m) :
    SignType.sign (det3 (v x) (v y) (v z)) = sgn3 τ x y z := by
  have h := congrFun hv ![x, y, z]
  rw [Rank3.signDet_apply, Rank3.det_rows] at h
  simpa [sigChi, det3] using h.symm

/-- **Lines from vectors**: if `v` realizes the chirotope of `σ` with the line at infinity added
(`n ≥ 2`), then lines realize `σ`. -/
theorem exists_realizes_of_signDet {n : ℕ} (hn : 2 ≤ n) (σ : Finset (Fin n) → Bool)
    (v : Fin (n + 1) → Fin 3 → ℝ) (hv : sigChi (extendTop σ) = signDet v) :
    ∃ s t : Fin n → ℝ, Realizes s t σ := by
  have hs := sign_det3_of_eq hv
  set w := v (Fin.last n)
  let V : Fin n → Fin 3 → ℝ := fun i => v i.castSucc
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have h01 : i₀ < i₁ := Fin.mk_lt_mk.2 (by omega)
  set P := V i₀
  set Q := V i₁
  -- signs with the line at infinity, and of three lines
  have hw : ∀ i j : Fin n, i < j → 0 < det3 (V i) (V j) w := by
    intro i j hij
    have := hs i.castSucc j.castSucc (Fin.last n)
    rw [sgn3_of_lt _ (Fin.castSucc_lt_castSucc_iff.2 hij) (Fin.castSucc_lt_last j),
      extendTop_last] at this
    exact sign_eq_one_iff.1 this
  have hw0 : ∀ i : Fin n, det3 (V i) (V i) w = 0 := fun i => by simp only [det3]; ring
  have h3 : ∀ a b c : Fin n, a < b → b < c →
      SignType.sign (det3 (V a) (V b) (V c)) = bsign (σ {a, b, c}) := by
    intro a b c hab hbc
    rw [hs, sgn3_of_lt _ (Fin.castSucc_lt_castSucc_iff.2 hab)
      (Fin.castSucc_lt_castSucc_iff.2 hbc), extendTop_castSucc]
  -- the normalizing functional `φ` and the coordinates `ψ`, `ω`
  let φ : Fin n → ℝ := fun i => det3 (V i) Q w + det3 P (V i) w
  let ψ : Fin n → ℝ := fun i => det3 P (V i) w
  let ω : Fin n → ℝ := fun i => det3 (V i) P Q
  have hφ : ∀ i, 0 < φ i := by
    intro i
    have hi₁ : i ≤ i₁ := Fin.le_def.2 (by have := i.2; show i.val ≤ n - 1; omega)
    have hi₀ : i₀ ≤ i := Fin.le_def.2 (Nat.zero_le _)
    have a : 0 ≤ det3 (V i) Q w := by
      rcases hi₁.lt_or_eq with h | h
      · exact (hw i i₁ h).le
      · rw [h]; exact (hw0 i₁).ge
    have b : 0 ≤ det3 P (V i) w := by
      rcases hi₀.lt_or_eq with h | h
      · exact (hw i₀ i h).le
      · rw [← h]; exact (hw0 i₀).ge
    by_cases e : i = i₀
    · have h : 0 < det3 (V i) Q w := hw i i₁ (e ▸ h01)
      exact add_pos_of_pos_of_nonneg h b
    · have h : 0 < det3 P (V i) w := hw i₀ i (lt_of_le_of_ne hi₀ (Ne.symm e))
      exact add_pos_of_nonneg_of_pos a h
  have hPQ : 0 < det3 P Q w := hw i₀ i₁ h01
  refine ⟨fun i => ψ i / φ i, fun i => -ω i / φ i, ?_, ?_⟩
  · -- the slopes increase
    intro i j hij
    simp only
    rw [div_lt_div_iff₀ (hφ i) (hφ j)]
    have key : ψ j * φ i - ψ i * φ j = det3 (V i) (V j) w * det3 P Q w := by
      simp only [ψ, φ, det3]; ring
    nlinarith [mul_pos (hw i j hij) hPQ]
  · intro a b c hab hbc
    have hsac : ψ a / φ a < ψ c / φ c := by
      rw [div_lt_div_iff₀ (hφ a) (hφ c)]
      have key : ψ c * φ a - ψ a * φ c = det3 (V a) (V c) w * det3 P Q w := by
        simp only [ψ, φ, det3]; ring
      nlinarith [mul_pos (hw a c (hab.trans hbc)) hPQ]
    -- `y_b - y_a = det(V a, V b, V c) · (positive)`
    have hΔ : det3 ![φ a, ψ a, ω a] ![φ b, ψ b, ω b] ![φ c, ψ c, ω c] =
        det3 (V a) (V b) (V c) * det3 P Q w ^ 2 := by
      have e : ∀ i, ![φ i, ψ i, ω i] = ![dot3 (V i) (cross3 Q w + cross3 w P),
          dot3 (V i) (cross3 w P), dot3 (V i) (cross3 P Q)] := fun i => by
        simp only [φ, ψ, ω, det3, dot3, cross3]
        ext k; fin_cases k <;> simp <;> ring
      rw [e, e, e, det3_dot, det3_cross]
    set L := (ψ b / φ b * crossX (fun i => ψ i / φ i) (fun i => -ω i / φ i) a c + -ω b / φ b) -
      (ψ a / φ a * crossX (fun i => ψ i / φ i) (fun i => -ω i / φ i) a c + -ω a / φ a) with hL
    have hL' : (ψ c / φ c - ψ a / φ a) * L * (φ a * φ b * φ c) =
        det3 (V a) (V b) (V c) * det3 P Q w ^ 2 := by
      rw [hL, crossX, line_identity hsac.ne, ← hΔ, ← dehom_identity (hφ a).ne' (hφ b).ne'
        (hφ c).ne']
    have hpos : 0 < (ψ c / φ c - ψ a / φ a) * (φ a * φ b * φ c) :=
      mul_pos (sub_pos.2 hsac) (mul_pos (mul_pos (hφ a) (hφ b)) (hφ c))
    have hK : 0 < det3 P Q w ^ 2 := pow_pos hPQ 2
    have hsgn := h3 a b c hab hbc
    have hLeq : L * ((ψ c / φ c - ψ a / φ a) * (φ a * φ b * φ c)) =
        det3 (V a) (V b) (V c) * det3 P Q w ^ 2 := by rw [← hL']; ring
    refine ⟨fun e => ?_, ?_⟩
    · have hL0 : L = 0 := by rw [hL, e, sub_self]
      rw [hL0, zero_mul] at hLeq
      have hD : det3 (V a) (V b) (V c) = 0 := by
        rcases mul_eq_zero.1 hLeq.symm with h | h
        · exact h
        · exact absurd h hK.ne'
      rw [hD, sign_zero] at hsgn
      revert hsgn; cases σ {a, b, c} <;> simp [bsign]
    · cases hσ : σ {a, b, c} <;> rw [hσ] at hsgn <;> simp only [bsign] at hsgn
      · have hD : det3 (V a) (V b) (V c) < 0 := sign_eq_neg_one_iff.1 hsgn
        have : L < 0 := by
          by_contra hc
          have := mul_nonneg (not_lt.1 hc) hpos.le
          nlinarith
        symm
        simpa [hL] using this.le
      · have hD : 0 < det3 (V a) (V b) (V c) := sign_eq_one_iff.1 hsgn
        have : 0 < L := by
          by_contra hc
          have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hpos.le
          nlinarith
        symm
        simpa [hL] using this

/-- **Lines from a realizable chirotope**: if the chirotope of the signotope `σ` with the line at
infinity added is realizable (`n ≥ 2`), then `σ` is realized by lines. -/
theorem exists_realizes_of_realizable {n : ℕ} (hn : 2 ≤ n) (σ : Finset (Fin n) → Bool)
    (h : Realizable (sigChi (extendTop σ))) : ∃ s t : Fin n → ℝ, Realizes s t σ := by
  obtain ⟨v, hv⟩ := h
  exact exists_realizes_of_signDet hn σ v hv

end Translate
