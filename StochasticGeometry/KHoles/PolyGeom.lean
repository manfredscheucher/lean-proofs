/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ChordEnds

/-!
# Convex polygons: corners and the facts (P1)-(P5)

Section "Polygons" of the follow-up paper on holes in random point sets (in preparation) (setup and
facts (P1)-(P5)). Formalisation choice: the polygon `K = polyOf r α hp` is given by its outer normal
angles `α` (gaps in `(0, π)`, `α (j + r) = α j + 2π`); the vertex `v_k = polyVertex α hp k` lies on
the lines `k` and `k + 1`, so its open normal arc is `(α k, α (k + 1))`. The paper's direction `φ`
corresponds to the chord direction `θ = φ - π/2` (outer normal `ν_θ = u_φ`); `⟨p, u_a⟩ = eCoord a p`
and the edge direction `t_a = nDir a`.

* Coordinates: `eCoord_decomp`, `eCoord_interp` (`sin(b-a) u_φ = sin(b-φ) u_a + sin(φ-a) u_b`),
  `mul_le_sin'` (`sin x ≥ (2/π²) x (π - x)` on `[0, π]`).
* Corners `IsCorner K v a b l₁ l₂` (a convex body in the wedge at `v`, containing the two edges of
  lengths `l₁`, `l₂`), `cornerSlope a b φ = cot β' + cot β''` (`β' = φ - a`, `β'' = b - φ`),
  `cornerDepth a b l₁ l₂ φ = min(l₁ sin β', l₂ sin β'')`: `IsCorner.suppN_eq`,
  `IsCorner.chordSet_eq`, `IsCorner.cDepth_eq` (`c_φ(x) = m_φ x` on `[0, x₁]`; the cap is the
  triangle with apex `v`), `cornerSlope_eq` (`m = sin(b-a)/(sin β' sin β'')`), and the bounds
  `cornerSlope_mul_min_le`, `le_cornerDepth` (P2), `le_cornerSlope_mul_depth` (P5).
* Periodicity in the direction: `cDepth_add_int_mul`, `psiEnd_add_int_mul`.
* (P4) in general form: `lipschitzWith_of_concaveOn`, `lipschitzWith_cDepth` (`c_θ` is Lipschitz
  on `ℝ` with constant `max(m, m')` if `c_θ(x) = m x` and `c_{θ-π}(y) = m' y` near `0`;
  `cDepth_width_sub`: `c_θ(b - y) = c_{θ-π}(y)` for the width `b`).
* Polygons: `convex_polyOf`, `isClosed_polyOf`, `IsPolygon.isCompact`, `IsPolygon.le_hp`,
  `IsPolygon.segment_subset` (edges lie in `K`; vertices lie in `K` by `IsPolygon.vertex_mem`),
  `IsPolygon.eCoord_vertex_left`/`_right`, `IsPolygon.vertex_add`, edge lengths `polyLen`
  (`IsPolygon.vertex_succ_sub`, `IsPolygon.polyLen_pos`), `IsPolygon.isCorner` (every vertex
  is a corner, with edges of lengths `ℓ' = polyLen α hp (k + r - 1)`, `ℓ'' = polyLen α hp k`),
  `IsPolygon.exists_arc` (the normal arcs `[α k, α (k+1))`, `k < r`, cover the circle).
* `angDist x` (distance of `x` to `2πℤ`) and `polyDelta r α φ = δ(φ)` (distance of `φ` to the edge
  normals and their antipodes): `IsPolygon.polyDelta_le`, `IsPolygon.polyDelta_le_min`
  (`δ ≤ min(β', β'')`), `IsPolygon.exists_antipode` (`φ - π` lies in an open normal arc at
  distance `≥ δ(φ)` from its ends).
* Polygon data `polySlope α k φ = m_φ`, `polyDepth r α hp k φ = x₁`, `polyQ r α hp k φ = Q_φ` for
  `φ ∈ (α k, α (k + 1))`: (P1) `IsPolygon.suppN_eq`, `IsPolygon.cDepth_eq`;
  (P2) `IsPolygon.exists_polySlope_le`, `IsPolygon.exists_le_polyDepth`;
  (P3) and (P4) `IsPolygon.exists_lipschitz`; (P5) `IsPolygon.exists_le_slope_mul_depth`,
  `IsPolygon.slope_mul_depth_le_chordMax`, `IsPolygon.polyQ_le_one`.
-/

open MeasureTheory Set Real

namespace KHoles

variable {K : Set (ℝ × ℝ)}

/-! ### Coordinates -/

lemma eCoord_add (a : ℝ) (p q : ℝ × ℝ) : eCoord a (p + q) = eCoord a p + eCoord a q := by
  simp only [eCoord, Prod.fst_add, Prod.snd_add]
  ring

lemma eCoord_sub (a : ℝ) (p q : ℝ × ℝ) : eCoord a (p - q) = eCoord a p - eCoord a q := by
  simp only [eCoord, Prod.fst_sub, Prod.snd_sub]
  ring

lemma eCoord_smul (a c : ℝ) (p : ℝ × ℝ) : eCoord a (c • p) = c * eCoord a p := by
  simp only [eCoord, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma eCoord_add_int_mul (a : ℝ) (n : ℤ) (p : ℝ × ℝ) :
    eCoord (a + n * (2 * π)) p = eCoord a p := by
  simp only [eCoord, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- `⟨p, u_φ⟩` is the coordinate normal to the chords of direction `θ = φ - π/2`. -/
lemma nCoord_sub_pi_div_two (φ : ℝ) (p : ℝ × ℝ) : nCoord (φ - π / 2) p = eCoord φ p := by
  simp only [nCoord, eCoord, sin_sub_pi_div_two, cos_sub_pi_div_two]
  ring

lemma eCoord_sub_pi_div_two (φ : ℝ) (p : ℝ × ℝ) :
    eCoord (φ - π / 2) p = p.1 * sin φ - p.2 * cos φ := by
  simp only [eCoord, sin_sub_pi_div_two, cos_sub_pi_div_two]
  ring

lemma eCoord_nDir (a b : ℝ) : eCoord a (nDir b) = sin (a - b) := by
  simp only [eCoord, nDir, sin_sub]
  ring

lemma eCoord_sub_pi_div_two_nDir (φ a : ℝ) : eCoord (φ - π / 2) (nDir a) = -cos (φ - a) := by
  rw [eCoord_sub_pi_div_two]
  simp only [nDir, cos_sub]
  ring

/-- `⟨p, u_a⟩ = sin(φ - a) ⟨p, e_θ⟩ + cos(φ - a) ⟨p, u_φ⟩` for `θ = φ - π/2`. -/
lemma eCoord_decomp (a φ : ℝ) (p : ℝ × ℝ) :
    eCoord a p = sin (φ - a) * eCoord (φ - π / 2) p + cos (φ - a) * eCoord φ p := by
  rw [eCoord_sub_pi_div_two]
  simp only [eCoord, sin_sub, cos_sub]
  linear_combination (-(p.1 * cos a + p.2 * sin a)) * sin_sq_add_cos_sq φ

/-- `sin(b - a) u_φ = sin(b - φ) u_a + sin(φ - a) u_b`. -/
lemma eCoord_interp (a b φ : ℝ) (p : ℝ × ℝ) :
    sin (b - a) * eCoord φ p = sin (b - φ) * eCoord a p + sin (φ - a) * eCoord b p := by
  simp only [eCoord, sin_sub]
  ring

lemma eq_of_coords {θ : ℝ} {p q : ℝ × ℝ} (h1 : eCoord θ p = eCoord θ q)
    (h2 : nCoord θ p = nCoord θ q) : p = q := by
  rw [← rot_coords θ p, ← rot_coords θ q, h1, h2]

/-- `sin x ≥ (2/π²) x (π - x)` on `[0, π]`. -/
lemma mul_le_sin' {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π) : 2 / π ^ 2 * (x * (π - x)) ≤ sin x := by
  rcases le_total x (π / 2) with h | h
  · have hs := mul_le_sin h0 h
    have : 2 / π ^ 2 * (x * (π - x)) = 2 / π * x * ((π - x) / π) := by
      field_simp
    rw [this]
    refine le_trans (mul_le_of_le_one_right (by positivity) ?_) hs
    rw [div_le_one pi_pos]
    linarith
  · have hs := mul_le_sin (x := π - x) (by linarith) (by linarith)
    rw [sin_pi_sub] at hs
    have : 2 / π ^ 2 * (x * (π - x)) = 2 / π * (π - x) * (x / π) := by
      field_simp
    rw [this]
    refine le_trans (mul_le_of_le_one_right (mul_nonneg (by positivity) (by linarith)) ?_) hs
    rw [div_le_one pi_pos]
    exact h1

/-! ### Corners -/

/-- The slope `m = cot β' + cot β''` of the chord function at a corner, `β' = φ - a`,
`β'' = b - φ`. -/
noncomputable def cornerSlope (a b φ : ℝ) : ℝ :=
  cos (φ - a) / sin (φ - a) + cos (b - φ) / sin (b - φ)

/-- The depth `x₁ = min(ℓ' sin β', ℓ'' sin β'')` of the nearer neighbour of the corner. -/
noncomputable def cornerDepth (a b l₁ l₂ φ : ℝ) : ℝ :=
  min (l₁ * sin (φ - a)) (l₂ * sin (b - φ))

/-- A corner of `K` at `v`: `K` is convex and lies in the wedge `⟨p, u_a⟩ ≤ ⟨v, u_a⟩`,
`⟨p, u_b⟩ ≤ ⟨v, u_b⟩` (`0 < b - a < π`), and it contains `v` and the points `v - l₁ t_a`,
`v + l₂ t_b` (`t_a = nDir a`) on the two edges at `v`. -/
structure IsCorner (K : Set (ℝ × ℝ)) (v : ℝ × ℝ) (a b l₁ l₂ : ℝ) : Prop where
  convex : Convex ℝ K
  lt : a < b
  sub_lt : b - a < π
  l₁_pos : 0 < l₁
  l₂_pos : 0 < l₂
  le_a : ∀ p ∈ K, eCoord a p ≤ eCoord a v
  le_b : ∀ p ∈ K, eCoord b p ≤ eCoord b v
  mem_v : v ∈ K
  mem₁ : v - l₁ • nDir a ∈ K
  mem₂ : v + l₂ • nDir b ∈ K

lemma sin_sub_left_pos {a b φ : ℝ} (hab : b - a < π) (hφ : φ ∈ Ioo a b) : 0 < sin (φ - a) :=
  sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])

lemma sin_sub_right_pos {a b φ : ℝ} (hab : b - a < π) (hφ : φ ∈ Ioo a b) : 0 < sin (b - φ) :=
  sin_pos_of_pos_of_lt_pi (by linarith [hφ.2]) (by linarith [hφ.1])

lemma cornerSlope_eq {a b φ : ℝ} (hab : b - a < π) (hφ : φ ∈ Ioo a b) :
    cornerSlope a b φ = sin (b - a) / (sin (φ - a) * sin (b - φ)) := by
  have hA := sin_sub_left_pos hab hφ
  have hB := sin_sub_right_pos hab hφ
  rw [cornerSlope, div_add_div _ _ hA.ne' hB.ne', show b - a = (φ - a) + (b - φ) by ring, sin_add]
  ring

lemma cornerSlope_pos {a b φ : ℝ} (hab : b - a < π) (hφ : φ ∈ Ioo a b) :
    0 < cornerSlope a b φ := by
  have hA := sin_sub_left_pos hab hφ
  have hB := sin_sub_right_pos hab hφ
  rw [cornerSlope_eq hab hφ]
  exact div_pos (sin_pos_of_pos_of_lt_pi (by linarith [hφ.1, hφ.2]) hab) (mul_pos hA hB)

lemma cornerDepth_pos {a b l₁ l₂ φ : ℝ} (hab : b - a < π) (hφ : φ ∈ Ioo a b) (h₁ : 0 < l₁)
    (h₂ : 0 < l₂) : 0 < cornerDepth a b l₁ l₂ φ :=
  lt_min (mul_pos h₁ (sin_sub_left_pos hab hφ)) (mul_pos h₂ (sin_sub_right_pos hab hφ))

/-- (P2), slope: `m · min(β', β'') ≤ π⁴ / (2g(π - g)²)` with `g = b - a`. -/
lemma cornerSlope_mul_min_le {a b φ : ℝ} (hab : b - a < π) (hφ : φ ∈ Ioo a b) :
    cornerSlope a b φ * min (φ - a) (b - φ) ≤ π ^ 4 / (2 * (b - a) * (π - (b - a)) ^ 2) := by
  have hA := sin_sub_left_pos hab hφ
  have hB := sin_sub_right_pos hab hφ
  have h1 : 0 < φ - a := by linarith [hφ.1]
  have h2 : 0 < b - φ := by linarith [hφ.2]
  have hg : 0 < π - (b - a) := by linarith
  set g := b - a with hgdef
  set d := min (φ - a) (b - φ) with hd
  have hd0 : 0 < d := lt_min h1 h2
  have hsA : 2 / π ^ 2 * ((φ - a) * (π - g)) ≤ sin (φ - a) :=
    le_trans (by gcongr; linarith [hφ.2]) (mul_le_sin' h1.le (by linarith [hφ.2]))
  have hsB : 2 / π ^ 2 * ((b - φ) * (π - g)) ≤ sin (b - φ) :=
    le_trans (by gcongr; linarith [hφ.1]) (mul_le_sin' h2.le (by linarith [hφ.1]))
  have hprod : d * g / 2 ≤ (φ - a) * (b - φ) := by
    rcases le_total (φ - a) (b - φ) with h | h
    · rw [hd, min_eq_left h]
      nlinarith
    · rw [hd, min_eq_right h]
      nlinarith
  have hAB : 2 / π ^ 4 * ((π - g) ^ 2 * g) * d ≤ sin (φ - a) * sin (b - φ) := by
    calc 2 / π ^ 4 * ((π - g) ^ 2 * g) * d
        = (2 / π ^ 2 * (π - g)) * (2 / π ^ 2 * (π - g)) * (d * g / 2) := by
          field_simp
      _ ≤ (2 / π ^ 2 * (π - g)) * (2 / π ^ 2 * (π - g)) * ((φ - a) * (b - φ)) :=
          mul_le_mul_of_nonneg_left hprod (mul_self_nonneg _)
      _ = (2 / π ^ 2 * ((φ - a) * (π - g))) * (2 / π ^ 2 * ((b - φ) * (π - g))) := by ring
      _ ≤ sin (φ - a) * sin (b - φ) :=
          mul_le_mul hsA hsB (mul_nonneg (by positivity) (mul_nonneg h2.le hg.le)) hA.le
  have hsg : sin g ≤ 1 := sin_le_one g
  have hg0 : 0 < g := by linarith
  have hX : 0 < 2 * g * (π - g) ^ 2 := by positivity
  rw [cornerSlope_eq hab hφ, div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hA hB) hX]
  have hπ := pi_pos
  calc sin g * d * (2 * g * (π - g) ^ 2) ≤ d * (2 * g * (π - g) ^ 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hsg hd0.le]) hX.le
    _ = π ^ 4 * (2 / π ^ 4 * ((π - g) ^ 2 * g) * d) := by
        field_simp
    _ ≤ π ^ 4 * (sin (φ - a) * sin (b - φ)) := by gcongr

/-- (P2), depth: `x₁ ≥ min(ℓ', ℓ'') (2/π²)(π - g) min(β', β'')`. -/
lemma le_cornerDepth {a b l₁ l₂ φ : ℝ} (hab : b - a < π) (hφ : φ ∈ Ioo a b) (h₁ : 0 < l₁)
    (h₂ : 0 < l₂) :
    min l₁ l₂ * (2 / π ^ 2 * (π - (b - a))) * min (φ - a) (b - φ) ≤
      cornerDepth a b l₁ l₂ φ := by
  have h1 : 0 < φ - a := by linarith [hφ.1]
  have h2 : 0 < b - φ := by linarith [hφ.2]
  have hg : 0 < π - (b - a) := by linarith
  have hsA : 2 / π ^ 2 * (π - (b - a)) * (φ - a) ≤ sin (φ - a) :=
    le_trans (by rw [mul_assoc, mul_comm (π - (b - a))]; gcongr; linarith [hφ.2])
      (mul_le_sin' h1.le (by linarith [hφ.2]))
  have hsB : 2 / π ^ 2 * (π - (b - a)) * (b - φ) ≤ sin (b - φ) :=
    le_trans (by rw [mul_assoc, mul_comm (π - (b - a))]; gcongr; linarith [hφ.1])
      (mul_le_sin' h2.le (by linarith [hφ.1]))
  refine le_min ?_ ?_
  · calc _ ≤ l₁ * (2 / π ^ 2 * (π - (b - a))) * (φ - a) := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_left _ _
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hsA h₁.le
  · calc _ ≤ l₂ * (2 / π ^ 2 * (π - (b - a))) * (b - φ) := by
          gcongr
          · exact min_le_right _ _
          · exact min_le_right _ _
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hsB h₂.le

/-- (P5): `m x₁ ≥ min(ℓ', ℓ'') sin g`. -/
lemma le_cornerSlope_mul_depth {a b l₁ l₂ φ : ℝ} (hab : b - a < π) (hφ : φ ∈ Ioo a b)
    (h₁ : 0 < l₁) (h₂ : 0 < l₂) :
    min l₁ l₂ * sin (b - a) ≤ cornerSlope a b φ * cornerDepth a b l₁ l₂ φ := by
  have hA := sin_sub_left_pos hab hφ
  have hB := sin_sub_right_pos hab hφ
  have hg : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith [hφ.1, hφ.2]) hab
  have key : min l₁ l₂ * (sin (φ - a) * sin (b - φ)) ≤ cornerDepth a b l₁ l₂ φ := by
    refine le_min ?_ ?_
    · calc min l₁ l₂ * (sin (φ - a) * sin (b - φ)) ≤ l₁ * (sin (φ - a) * 1) := by
            gcongr
            · exact min_le_left _ _
            · exact sin_le_one _
        _ = l₁ * sin (φ - a) := by ring
    · calc min l₁ l₂ * (sin (φ - a) * sin (b - φ)) ≤ l₂ * (1 * sin (b - φ)) := by
            gcongr
            · exact min_le_right _ _
            · exact sin_le_one _
        _ = l₂ * sin (b - φ) := by ring
  rw [cornerSlope_eq hab hφ]
  calc min l₁ l₂ * sin (b - a)
      = sin (b - a) / (sin (φ - a) * sin (b - φ)) * (min l₁ l₂ * (sin (φ - a) * sin (b - φ))) := by
        field_simp
    _ ≤ _ := by gcongr

namespace IsCorner

variable {v : ℝ × ℝ} {a b l₁ l₂ φ : ℝ}

/-- The support line with outer normal `u_φ`, `φ ∈ (a, b)`, passes through `v`. -/
theorem le_eCoord (hc : IsCorner K v a b l₁ l₂) (hφ : φ ∈ Ioo a b) {p : ℝ × ℝ} (hp : p ∈ K) :
    eCoord φ p ≤ eCoord φ v := by
  have h1 := eCoord_interp a b φ p
  have h2 := eCoord_interp a b φ v
  have h3 := mul_le_mul_of_nonneg_left (hc.le_a p hp) (sin_sub_right_pos hc.sub_lt hφ).le
  have h4 := mul_le_mul_of_nonneg_left (hc.le_b p hp) (sin_sub_left_pos hc.sub_lt hφ).le
  exact le_of_mul_le_mul_left (by linarith)
    (sin_pos_of_pos_of_lt_pi (by linarith [hc.lt]) hc.sub_lt)

/-- (P1): the support value in direction `u_φ` is `⟨v, u_φ⟩`. -/
theorem suppN_eq (hc : IsCorner K v a b l₁ l₂) (hφ : φ ∈ Ioo a b) :
    suppN K (φ - π / 2) = eCoord φ v := by
  refine IsGreatest.csSup_eq ⟨⟨v, hc.mem_v, nCoord_sub_pi_div_two φ v⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (nCoord_sub_pi_div_two φ p).trans_le (hc.le_eCoord hφ hp)

/-- The triangle with apex `v` spanned by the two edges lies in `K`. -/
lemma mem_triangle (hc : IsCorner K v a b l₁ l₂) {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂)
    (h12 : s₁ / l₁ + s₂ / l₂ ≤ 1) : v - s₁ • nDir a + s₂ • nDir b ∈ K := by
  have hl₁ := hc.l₁_pos.ne'
  have hl₂ := hc.l₂_pos.ne'
  have key := hc.convex.sum_mem (t := Finset.univ)
    (w := ![1 - s₁ / l₁ - s₂ / l₂, s₁ / l₁, s₂ / l₂])
    (z := ![v, v - l₁ • nDir a, v + l₂ • nDir b]) ?_ ?_ ?_
  · convert key using 1
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring
  · intro i _
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linarith
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
      exact div_nonneg h1 hc.l₁_pos.le
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact div_nonneg h2 hc.l₂_pos.le
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · intro i _
    fin_cases i
    · exact hc.mem_v
    · exact hc.mem₁
    · exact hc.mem₂

/-- (P1): the chord at depth `x ≤ x₁` is the chord of the wedge at `v`. -/
theorem chordSet_eq (hc : IsCorner K v a b l₁ l₂) (hφ : φ ∈ Ioo a b) {x : ℝ}
    (hx : x ≤ cornerDepth a b l₁ l₂ φ) :
    chordSet K (φ - π / 2) (eCoord φ v - x) =
      Icc (eCoord (φ - π / 2) v - x * (cos (b - φ) / sin (b - φ)))
        (eCoord (φ - π / 2) v + x * (cos (φ - a) / sin (φ - a))) := by
  have hA := sin_sub_left_pos hc.sub_lt hφ
  have hB := sin_sub_right_pos hc.sub_lt hφ
  have hsb : sin (φ - b) = -sin (b - φ) := by rw [← sin_neg, neg_sub]
  have hcb : cos (φ - b) = cos (b - φ) := by rw [← cos_neg, neg_sub]
  set e := eCoord (φ - π / 2) v with he
  ext t
  simp only [chordSet, mem_ofPred_eq, mem_Icc]
  set p := rot (φ - π / 2) (t, eCoord φ v - x) with hp
  have hpe : eCoord (φ - π / 2) p = t := eCoord_rot _ _
  have hpn : eCoord φ p = eCoord φ v - x := by
    rw [← nCoord_sub_pi_div_two, nCoord_rot]
  constructor
  · intro hpK
    have ha := hc.le_a p hpK
    have hb := hc.le_b p hpK
    rw [eCoord_decomp a φ p, eCoord_decomp a φ v, hpe, hpn] at ha
    rw [eCoord_decomp b φ p, eCoord_decomp b φ v, hpe, hpn, hsb, hcb] at hb
    constructor
    · have : -(x * cos (b - φ) / sin (b - φ)) ≤ t - e := by
        rw [neg_le, le_div_iff₀ hB]
        linarith
      rw [mul_div_assoc] at this
      linarith
    · have : t - e ≤ x * cos (φ - a) / sin (φ - a) := by
        rw [le_div_iff₀ hA]
        linarith
      rw [mul_div_assoc] at this
      linarith
  · rintro ⟨h1, h2⟩
    have hS : sin (b - a) = sin (φ - a) * cos (b - φ) + cos (φ - a) * sin (b - φ) := by
      rw [show b - a = (φ - a) + (b - φ) by ring, sin_add]
    have hSp : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith [hc.lt]) hc.sub_lt
    set S := sin (b - a)
    set s₁ := ((t - e) * sin (b - φ) + x * cos (b - φ)) / S with hs₁
    set s₂ := (x * cos (φ - a) - (t - e) * sin (φ - a)) / S with hs₂
    have h1' : 0 ≤ (t - e) * sin (b - φ) + x * cos (b - φ) := by
      have : -(x * (cos (b - φ) / sin (b - φ))) ≤ t - e := by linarith
      rw [← mul_div_assoc, neg_le, le_div_iff₀ hB] at this
      linarith
    have h2' : 0 ≤ x * cos (φ - a) - (t - e) * sin (φ - a) := by
      have : t - e ≤ x * (cos (φ - a) / sin (φ - a)) := by linarith
      rw [← mul_div_assoc, le_div_iff₀ hA] at this
      linarith
    have hs₁0 : 0 ≤ s₁ := div_nonneg h1' hSp.le
    have hs₂0 : 0 ≤ s₂ := div_nonneg h2' hSp.le
    -- `x = s₁ sin β' + s₂ sin β''`
    have hsum : s₁ * sin (φ - a) + s₂ * sin (b - φ) = x := by
      rw [hs₁, hs₂]
      field_simp
      rw [hS]
      ring
    have hpt : p = v - s₁ • nDir a + s₂ • nDir b := by
      refine eq_of_coords (θ := φ - π / 2) ?_ ?_
      · rw [hpe, eCoord_add, eCoord_sub, eCoord_smul, eCoord_smul, eCoord_sub_pi_div_two_nDir,
          eCoord_sub_pi_div_two_nDir, hcb, ← he, hs₁, hs₂]
        field_simp
        rw [hS]
        ring
      · rw [nCoord_sub_pi_div_two, nCoord_sub_pi_div_two, hpn, eCoord_add, eCoord_sub,
          eCoord_smul, eCoord_smul, eCoord_nDir, eCoord_nDir, hsb]
        linarith
    rw [hpt]
    refine hc.mem_triangle hs₁0 hs₂0 ?_
    have hx₁ : 0 < cornerDepth a b l₁ l₂ φ := cornerDepth_pos hc.sub_lt hφ hc.l₁_pos hc.l₂_pos
    have hd1 : cornerDepth a b l₁ l₂ φ ≤ l₁ * sin (φ - a) := min_le_left _ _
    have hd2 : cornerDepth a b l₁ l₂ φ ≤ l₂ * sin (b - φ) := min_le_right _ _
    have e1 : s₁ / l₁ ≤ s₁ * sin (φ - a) / cornerDepth a b l₁ l₂ φ := by
      rw [div_le_div_iff₀ hc.l₁_pos hx₁]
      nlinarith
    have e2 : s₂ / l₂ ≤ s₂ * sin (b - φ) / cornerDepth a b l₁ l₂ φ := by
      rw [div_le_div_iff₀ hc.l₂_pos hx₁]
      nlinarith
    calc s₁ / l₁ + s₂ / l₂ ≤ (s₁ * sin (φ - a) + s₂ * sin (b - φ)) / cornerDepth a b l₁ l₂ φ := by
          rw [add_div]
          linarith
      _ ≤ 1 := by
          rw [hsum, div_le_one hx₁]
          exact hx

/-- (P1): `c_φ(x) = m_φ x` for `0 ≤ x ≤ x₁`. -/
theorem cDepth_eq (hc : IsCorner K v a b l₁ l₂) (hφ : φ ∈ Ioo a b) {x : ℝ}
    (hx : x ∈ Icc 0 (cornerDepth a b l₁ l₂ φ)) :
    cDepth K (φ - π / 2) x = cornerSlope a b φ * x := by
  have hm := cornerSlope_pos hc.sub_lt hφ
  rw [cDepth, hc.suppN_eq hφ, chord_def, hc.chordSet_eq hφ hx.2, Real.volume_Icc,
    ENNReal.toReal_ofReal]
  · rw [cornerSlope]
    ring
  · have : 0 ≤ cornerSlope a b φ * x := mul_nonneg hm.le hx.1
    rw [cornerSlope] at this
    linarith

end IsCorner

/-! ### Periodicity in the direction -/

lemma rot_add_int_mul (θ : ℝ) (n : ℤ) : rot (θ + n * (2 * π)) = rot θ := by
  funext q
  simp only [rot_apply, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma chord_add_int_mul (K : Set (ℝ × ℝ)) (θ : ℝ) (n : ℤ) :
    chord K (θ + n * (2 * π)) = chord K θ := by
  funext s
  simp only [chord, rot_add_int_mul]

lemma suppN_add_int_mul (K : Set (ℝ × ℝ)) (θ : ℝ) (n : ℤ) :
    suppN K (θ + n * (2 * π)) = suppN K θ := by
  simp only [suppN, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma cDepth_add_int_mul (K : Set (ℝ × ℝ)) (θ : ℝ) (n : ℤ) :
    cDepth K (θ + n * (2 * π)) = cDepth K θ := by
  funext x
  simp only [cDepth, chord_add_int_mul, suppN_add_int_mul]

/-- `ψ_θ` is `2π`-periodic in `θ`. -/
theorem psiEnd_add_int_mul (K : Set (ℝ × ℝ)) (θ z : ℝ) (n : ℤ) :
    psiEnd K (θ + n * (2 * π)) z = psiEnd K θ z := by
  have hL : ∀ h t, LamK K (θ + n * (2 * π)) h t = LamK K θ h t := by
    intro h t
    unfold LamK endA chordMax
    rw [cDepth_add_int_mul, chord_add_int_mul]
  unfold psiEnd
  simp only [hL]

/-! ### (P4): Lipschitz bound from the slopes at the two ends -/

/-- A concave function with `f(x) = m x` on `[0, x₁]` has secant slopes at most `m` on `[0,b]`. -/
lemma sub_le_of_concaveOn {f : ℝ → ℝ} {b m x₁ : ℝ} (hf : ConcaveOn ℝ (Icc 0 b) f) (hx₁ : 0 < x₁)
    (hx₁b : x₁ ≤ b) (hlin : ∀ x ∈ Icc 0 x₁, f x = m * x) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ b) : f y - f x ≤ m * (y - x) := by
  have hf0 : f 0 = 0 := by rw [hlin 0 ⟨le_rfl, hx₁.le⟩, mul_zero]
  have hle : ∀ u ∈ Icc 0 b, f u ≤ m * u := by
    intro u hu
    rcases le_or_gt u x₁ with h | h
    · rw [hlin u ⟨hu.1, h⟩]
    · have hs := hf.slope_anti_adjacent ⟨le_rfl, hx₁.le.trans hx₁b⟩ hu hx₁ h
      rw [hf0, hlin x₁ ⟨hx₁.le, le_rfl⟩, sub_zero, sub_zero, mul_div_cancel_right₀ _ hx₁.ne',
        div_le_iff₀ (sub_pos.mpr h)] at hs
      linarith
  rcases hxy.eq_or_lt with rfl | hxy'
  · simp
  rcases hx.eq_or_lt with rfl | hx'
  · rw [hf0, sub_zero, sub_zero]
    exact hle y ⟨hxy, hy⟩
  · have hs := hf.slope_anti_adjacent ⟨le_rfl, hx.trans (hxy.trans hy)⟩ ⟨hx.trans hxy, hy⟩ hx' hxy'
    rw [hf0, sub_zero, sub_zero, div_le_iff₀ (sub_pos.mpr hxy')] at hs
    have h2 : f x / x ≤ m := by
      rw [div_le_iff₀ hx']
      exact hle x ⟨hx, hxy.trans hy⟩
    nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hxy)]

/-- A concave function on `[0, b]`, zero outside, with `f(x) = m x` near `0` and
`f(b - y) = m' y` near `b`, is Lipschitz with constant `max(m, m')`. -/
lemma lipschitzWith_of_concaveOn {f : ℝ → ℝ} {b m m' x₁ y₁ : ℝ}
    (hf : ConcaveOn ℝ (Icc 0 b) f) (hzero : ∀ x, x ∉ Icc 0 b → f x = 0) (hx₁ : 0 < x₁)
    (hx₁b : x₁ ≤ b) (hy₁ : 0 < y₁) (hy₁b : y₁ ≤ b) (hlin : ∀ x ∈ Icc 0 x₁, f x = m * x)
    (hlin' : ∀ y ∈ Icc 0 y₁, f (b - y) = m' * y) (hm : 0 ≤ m) :
    LipschitzWith (max m m').toNNReal f := by
  have hg : ConcaveOn ℝ (Icc 0 b) fun u => f (b - u) := by
    refine ⟨convex_Icc 0 b, fun x hx y hy p q hp hq hpq => ?_⟩
    have h := hf.2 (⟨by linarith [hx.2], by linarith [hx.1]⟩ : b - x ∈ Icc 0 b)
      (⟨by linarith [hy.2], by linarith [hy.1]⟩ : b - y ∈ Icc 0 b) hp hq hpq
    simp only [smul_eq_mul] at h ⊢
    rw [show b - (p * x + q * y) = p * (b - x) + q * (b - y) by linear_combination (-b) * hpq]
    exact h
  have hf0 : f 0 = 0 := by rw [hlin 0 ⟨le_rfl, hx₁.le⟩, mul_zero]
  have hfb : f b = 0 := by
    have := hlin' 0 ⟨le_rfl, hy₁.le⟩
    rwa [sub_zero, mul_zero] at this
  have hb0 : 0 ≤ b := hx₁.le.trans hx₁b
  have hL0 : 0 ≤ max m m' := hm.trans (le_max_left _ _)
  have hin : ∀ x y, 0 ≤ x → x ≤ y → y ≤ b → |f y - f x| ≤ max m m' * (y - x) := by
    intro x y hx hxy hy
    have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
    rw [abs_le]
    constructor
    · have h := sub_le_of_concaveOn hg hy₁ hy₁b hlin' (x := b - y) (y := b - x) (by linarith)
        (by linarith) (by linarith)
      simp only [sub_sub_cancel] at h
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right m m') hyx]
    · have h := sub_le_of_concaveOn hf hx₁ hx₁b hlin hx hxy hy
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left m m') hyx]
  -- clamp to `[0, b]`
  have hcf : ∀ u, f u = f (max 0 (min u b)) := by
    intro u
    rcases lt_or_ge u 0 with h | h
    · rw [hzero u fun hu => absurd hu.1 (not_le.mpr h), min_eq_left (by linarith),
        max_eq_left h.le, hf0]
    rcases le_or_gt u b with h' | h'
    · rw [min_eq_left h', max_eq_right h]
    · rw [hzero u fun hu => absurd hu.2 (not_le.mpr h'), min_eq_right h'.le, max_eq_right hb0,
        hfb]
  have hcm : ∀ u, max 0 (min u b) ∈ Icc 0 b := fun u =>
    ⟨le_max_left _ _, max_le hb0 (min_le_right _ _)⟩
  have hcmono : ∀ x y : ℝ, x ≤ y → max 0 (min x b) ≤ max 0 (min y b) := fun x y h =>
    max_le_max le_rfl (min_le_min h le_rfl)
  have hclip : ∀ x y : ℝ, x ≤ y → max 0 (min y b) - max 0 (min x b) ≤ y - x := by
    intro x y h
    calc max 0 (min y b) - max 0 (min x b) ≤ |max 0 (min y b) - max 0 (min x b)| := le_abs_self _
      _ ≤ max |0 - 0| |min y b - min x b| := abs_max_sub_max_le_max _ _ _ _
      _ ≤ |y - x| := by
          rw [sub_self, abs_zero]
          refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
          rw [sub_self, abs_zero]
          exact max_le le_rfl (abs_nonneg _)
      _ = y - x := abs_of_nonneg (sub_nonneg.mpr h)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL0, hcf x, hcf y]
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr h)]
    exact (hin _ _ (hcm x).1 (hcmono x y h) (hcm y).2).trans
      (mul_le_mul_of_nonneg_left (hclip x y h) hL0)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (hin _ _ (hcm y).1 (hcmono y x h) (hcm x).2).trans
      (mul_le_mul_of_nonneg_left (hclip y x h) hL0)

/-- The far end: `c_θ(w - y) = c_{θ-π}(y)` for the width `w = h(ν_θ) + h(-ν_θ)`. -/
lemma cDepth_width_sub {θ w : ℝ} (hw : w = suppN K θ + suppN K (θ - π)) (y : ℝ) :
    cDepth K θ (w - y) = cDepth K (θ - π) y := by
  rw [cDepth, cDepth, chord_sub_pi, hw]
  congr 1
  ring

lemma Icc_subset_depthSupp (hK : Convex ℝ K) (hKc : IsCompact K) {θ : ℝ}
    (hne : (chordSupp K θ).Nonempty) :
    Icc 0 (suppN K θ + suppN K (θ - π)) ⊆ depthSupp K θ := by
  intro x hx
  have h1 : suppN K θ ∈ chordSupp K θ := suppN_mem hKc hne
  have hne' : (chordSupp K (θ - π)).Nonempty := by
    obtain ⟨s, t, ht⟩ := hne
    exact ⟨-s, -t, by rw [rot_sub_pi, neg_neg, neg_neg]; exact ht⟩
  have h2 : -suppN K (θ - π) ∈ chordSupp K θ := by
    obtain ⟨t, ht⟩ := suppN_mem hKc hne'
    exact ⟨-t, by rw [rot_sub_pi] at ht; exact ht⟩
  exact (convex_iff_ordConnected.mp (convex_chordSupp hK θ)).out h2 h1
    ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- (P4), general form: if `c_θ(x) = m x` near `0` and `c_{θ-π}(y) = m' y` near `0`, then
`c_θ` is Lipschitz on `ℝ` with constant `max(m, m')`. -/
theorem lipschitzWith_cDepth (hK : Convex ℝ K) (hKc : IsCompact K) {θ m m' x₁ y₁ : ℝ}
    (hm : 0 < m) (hm' : 0 < m') (hx₁ : 0 < x₁) (hy₁ : 0 < y₁)
    (hlin : ∀ x ∈ Icc 0 x₁, cDepth K θ x = m * x)
    (hlin' : ∀ y ∈ Icc 0 y₁, cDepth K (θ - π) y = m' * y) :
    LipschitzWith (max m m').toNNReal (cDepth K θ) := by
  obtain ⟨w, hw⟩ : ∃ w, w = suppN K θ + suppN K (θ - π) := ⟨_, rfl⟩
  have hne : (chordSupp K θ).Nonempty := by
    by_contra h
    have h0 : cDepth K θ x₁ = 0 := cDepth_eq_zero_of_not_mem fun hx => h ⟨_, hx⟩
    rw [hlin x₁ ⟨hx₁.le, le_rfl⟩] at h0
    exact (mul_pos hm hx₁).ne' h0
  have hsub := Icc_subset_depthSupp hK hKc hne
  rw [← hw] at hsub
  have hzero : ∀ x, x ∉ Icc 0 w → cDepth K θ x = 0 := by
    intro x hx
    rcases lt_or_ge x 0 with h | h
    · exact cDepth_eq_zero_of_neg hKc h
    · have hxw : w < x := not_le.mp fun h' => hx ⟨h, h'⟩
      rw [show x = w - (w - x) by ring, cDepth_width_sub hw]
      exact cDepth_eq_zero_of_neg hKc (by linarith)
  have hx₁w : x₁ ≤ w := by
    by_contra h
    have h0 := hzero x₁ fun hx => h hx.2
    rw [hlin x₁ ⟨hx₁.le, le_rfl⟩] at h0
    exact (mul_pos hm hx₁).ne' h0
  have hy₁w : y₁ ≤ w := by
    by_contra h
    have h0 := hzero (w - y₁) fun hx => by linarith [hx.1]
    rw [cDepth_width_sub hw, hlin' y₁ ⟨hy₁.le, le_rfl⟩] at h0
    exact (mul_pos hm' hy₁).ne' h0
  exact lipschitzWith_of_concaveOn ((concaveOn_cDepth hK hKc θ).subset hsub (convex_Icc 0 w))
    hzero hx₁ hx₁w hy₁ hy₁w hlin (fun y hy => by rw [cDepth_width_sub hw]; exact hlin' y hy) hm.le

/-! ### Convex polygons -/

lemma eCoord_add_nat_mul (a : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    eCoord (a + n * (2 * π)) p = eCoord a p := by
  simp only [eCoord, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

lemma eCoord_lineMeet_left {a ha b hb : ℝ} (h : sin (b - a) ≠ 0) :
    eCoord a (lineMeet a ha b hb) = ha := by
  simp only [eCoord, lineMeet]
  field_simp
  rw [sin_sub]
  ring

lemma eCoord_lineMeet_right {a ha b hb : ℝ} (h : sin (b - a) ≠ 0) :
    eCoord b (lineMeet a ha b hb) = hb := by
  simp only [eCoord, lineMeet]
  field_simp
  rw [sin_sub]
  ring

/-- The polygon is convex. -/
theorem convex_polyOf (r : ℕ) (α hp : ℕ → ℝ) : Convex ℝ (polyOf r α hp) := by
  intro p hpK q hqK a b ha hb hab
  simp only [polyOf, mem_ofPred_eq] at hpK hqK ⊢
  intro j hj
  have h1 := mul_le_mul_of_nonneg_left (hpK j hj) ha
  have h2 := mul_le_mul_of_nonneg_left (hqK j hj) hb
  have e : a * hp j + b * hp j = hp j := by rw [← add_mul, hab, one_mul]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linarith

theorem isClosed_polyOf (r : ℕ) (α hp : ℕ → ℝ) : IsClosed (polyOf r α hp) := by
  have : polyOf r α hp =
      ⋂ j ∈ Iio r, {p : ℝ × ℝ | p.1 * cos (α j) + p.2 * sin (α j) ≤ hp j} := by
    ext p
    simp [polyOf]
  rw [this]
  exact isClosed_biInter fun j _ => isClosed_le (by fun_prop) continuous_const

/-- The length of the edge `[v_j, v_{j+1}]` on the line `j + 1` (signed along `t_{α (j+1)}`). -/
noncomputable def polyLen (α hp : ℕ → ℝ) (j : ℕ) : ℝ :=
  nCoord (α (j + 1)) (polyVertex α hp (j + 1) - polyVertex α hp j)

namespace IsPolygon

variable {r : ℕ} {α hp : ℕ → ℝ}

lemma pos (hP : IsPolygon r α hp) : 0 < r := by
  have := hP.three_le
  omega

lemma sin_gap_pos (hP : IsPolygon r α hp) (j : ℕ) : 0 < sin (α (j + 1) - α j) :=
  sin_pos_of_pos_of_lt_pi (by linarith [hP.gap_pos j]) (hP.gap_lt j)

lemma α_add_mul (hP : IsPolygon r α hp) (j q : ℕ) : α (j + r * q) = α j + q * (2 * π) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← add_assoc, hP.shift_α, ih]
    push_cast
    ring

lemma hp_add_mul (hP : IsPolygon r α hp) (j q : ℕ) : hp (j + r * q) = hp j := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, hP.shift_hp, ih]

lemma α_eq_mod (hP : IsPolygon r α hp) (j : ℕ) :
    α j = α (j % r) + ((j / r : ℕ) : ℝ) * (2 * π) := by
  conv_lhs => rw [← Nat.mod_add_div j r]
  exact hP.α_add_mul _ _

/-- Every point of the polygon satisfies all the (periodically extended) edge inequalities. -/
lemma le_hp (hP : IsPolygon r α hp) {p : ℝ × ℝ} (hpK : p ∈ polyOf r α hp) (j : ℕ) :
    eCoord (α j) p ≤ hp j := by
  have h := hpK (j % r) (Nat.mod_lt _ hP.pos)
  have hh : hp j = hp (j % r) := by
    conv_lhs => rw [← Nat.mod_add_div j r]
    exact hP.hp_add_mul _ _
  rw [hP.α_eq_mod j, eCoord_add_nat_mul, hh]
  exact h

lemma eCoord_vertex_left (hP : IsPolygon r α hp) (j : ℕ) :
    eCoord (α j) (polyVertex α hp j) = hp j :=
  eCoord_lineMeet_left (hP.sin_gap_pos j).ne'

lemma eCoord_vertex_right (hP : IsPolygon r α hp) (j : ℕ) :
    eCoord (α (j + 1)) (polyVertex α hp j) = hp (j + 1) :=
  eCoord_lineMeet_right (hP.sin_gap_pos j).ne'

lemma vertex_add (hP : IsPolygon r α hp) (j : ℕ) : polyVertex α hp (j + r) = polyVertex α hp j := by
  simp only [polyVertex, lineMeet]
  rw [show j + r + 1 = j + 1 + r by omega, hP.shift_α, hP.shift_α, hP.shift_hp, hP.shift_hp,
    add_sub_add_right_eq_sub]
  simp only [sin_add_two_pi, cos_add_two_pi]

/-- `v_{j+1} - v_j = ℓ_j t_{α (j+1)}`. -/
lemma vertex_succ_sub (hP : IsPolygon r α hp) (j : ℕ) :
    polyVertex α hp (j + 1) - polyVertex α hp j = polyLen α hp j • nDir (α (j + 1)) := by
  have he : eCoord (α (j + 1)) (polyVertex α hp (j + 1) - polyVertex α hp j) = 0 := by
    rw [eCoord_sub, hP.eCoord_vertex_left, hP.eCoord_vertex_right, sub_self]
  calc polyVertex α hp (j + 1) - polyVertex α hp j
      = rot (α (j + 1)) (eCoord (α (j + 1)) (polyVertex α hp (j + 1) - polyVertex α hp j),
          nCoord (α (j + 1)) (polyVertex α hp (j + 1) - polyVertex α hp j)) := (rot_coords _ _).symm
    _ = polyLen α hp j • nDir (α (j + 1)) := by
        rw [he]
        simp only [rot, zero_smul, zero_add]
        rfl

lemma polyLen_pos (hP : IsPolygon r α hp) (j : ℕ) : 0 < polyLen α hp j := by
  have hd := hP.vertex_succ_sub j
  have hmem := hP.le_hp (hP.vertex_mem (j + 1)) j
  rw [← hP.eCoord_vertex_left j] at hmem
  have h1 : eCoord (α j) (polyVertex α hp (j + 1) - polyVertex α hp j) ≤ 0 := by
    rw [eCoord_sub]
    linarith
  rw [hd, eCoord_smul, eCoord_nDir] at h1
  have hs : sin (α j - α (j + 1)) < 0 := by
    rw [← neg_sub, sin_neg]
    linarith [hP.sin_gap_pos j]
  have hne : polyLen α hp j ≠ 0 := by
    intro h0
    rw [h0, zero_smul, sub_eq_zero] at hd
    exact hP.vertex_ne j hd.symm
  rcases lt_or_gt_of_ne hne with h | h
  · nlinarith
  · exact h

/-- The edges `[v_j, v_{j+1}]` lie in the polygon. -/
theorem segment_subset (hP : IsPolygon r α hp) (j : ℕ) :
    segment ℝ (polyVertex α hp j) (polyVertex α hp (j + 1)) ⊆ polyOf r α hp :=
  (convex_polyOf r α hp).segment_subset (hP.vertex_mem j) (hP.vertex_mem (j + 1))

/-- Every vertex is a corner of the polygon: `K` lies in the wedge of the lines `k` and `k+1`,
with the edges `[v_{k-1}, v_k]` and `[v_k, v_{k+1}]` (`v_{k-1} = v_{k+r-1}`). -/
theorem isCorner (hP : IsPolygon r α hp) (k : ℕ) :
    IsCorner (polyOf r α hp) (polyVertex α hp k) (α k) (α (k + 1))
      (polyLen α hp (k + r - 1)) (polyLen α hp k) where
  convex := convex_polyOf r α hp
  lt := hP.gap_pos k
  sub_lt := hP.gap_lt k
  l₁_pos := hP.polyLen_pos _
  l₂_pos := hP.polyLen_pos _
  le_a p hpK := by
    rw [hP.eCoord_vertex_left]
    exact hP.le_hp hpK k
  le_b p hpK := by
    rw [hP.eCoord_vertex_right]
    exact hP.le_hp hpK (k + 1)
  mem_v := hP.vertex_mem k
  mem₁ := by
    have := hP.three_le
    have hd := hP.vertex_succ_sub (k + r - 1)
    rw [show k + r - 1 + 1 = k + r by omega, hP.vertex_add, hP.shift_α] at hd
    have hn : nDir (α k + 2 * π) = nDir (α k) := by
      simp only [nDir, sin_add_two_pi, cos_add_two_pi]
    rw [hn] at hd
    rw [← hd]
    convert hP.vertex_mem (k + r - 1) using 1
    abel
  mem₂ := by
    rw [← hP.vertex_succ_sub k]
    convert hP.vertex_mem (k + 1) using 1
    abel

/-- Every direction lies (modulo `2π`) in one of the normal arcs `[α k, α (k+1))`, `k < r`. -/
theorem exists_arc (hP : IsPolygon r α hp) (ψ : ℝ) :
    ∃ k < r, ∃ n : ℤ, α k ≤ ψ + n * (2 * π) ∧ ψ + n * (2 * π) < α (k + 1) := by
  classical
  have hy := toIcoMod_mem_Ico two_pi_pos (α 0) ψ
  have hyψ : toIcoMod two_pi_pos (α 0) ψ =
      ψ + ((-toIcoDiv two_pi_pos (α 0) ψ : ℤ) : ℝ) * (2 * π) := by
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    push_cast
    ring
  rw [hyψ] at hy
  have hr := hP.three_le
  have hex : ∃ k, ψ + ((-toIcoDiv two_pi_pos (α 0) ψ : ℤ) : ℝ) * (2 * π) < α (k + 1) :=
    ⟨r - 1, by rw [show r - 1 + 1 = 0 + r by omega, hP.shift_α]; exact hy.2⟩
  refine ⟨Nat.find hex, ?_, -toIcoDiv two_pi_pos (α 0) ψ, ?_, Nat.find_spec hex⟩
  · have := Nat.find_min' hex (show _ < α (r - 1 + 1) by
      rw [show r - 1 + 1 = 0 + r by omega, hP.shift_α]; exact hy.2)
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]
      exact hy.1
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
      exact not_lt.mp this

/-- A bound for `⟨p, u_ψ⟩` on the polygon, uniform in `ψ`. -/
lemma eCoord_le_bound (hP : IsPolygon r α hp) {p : ℝ × ℝ} (hpK : p ∈ polyOf r α hp) (ψ : ℝ) :
    eCoord ψ p ≤ ∑ k ∈ Finset.range r, (|hp k| + |hp (k + 1)|) / sin (α (k + 1) - α k) := by
  obtain ⟨k, hk, n, h1, h2⟩ := hP.exists_arc ψ
  rw [← eCoord_add_int_mul ψ n p]
  set φ := ψ + n * (2 * π)
  have hI := eCoord_interp (α k) (α (k + 1)) φ p
  have ha := hP.le_hp hpK k
  have hb := hP.le_hp hpK (k + 1)
  have hg := hP.sin_gap_pos k
  have hgl := hP.gap_lt k
  have hs1 : 0 ≤ sin (α (k + 1) - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2 : 0 ≤ sin (φ - α k) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have key : sin (α (k + 1) - α k) * eCoord φ p ≤ |hp k| + |hp (k + 1)| := by
    rw [hI]
    calc sin (α (k + 1) - φ) * eCoord (α k) p + sin (φ - α k) * eCoord (α (k + 1)) p
        ≤ sin (α (k + 1) - φ) * |hp k| + sin (φ - α k) * |hp (k + 1)| :=
          add_le_add (mul_le_mul_of_nonneg_left (ha.trans (le_abs_self _)) hs1)
            (mul_le_mul_of_nonneg_left (hb.trans (le_abs_self _)) hs2)
      _ ≤ |hp k| + |hp (k + 1)| :=
          add_le_add (mul_le_of_le_one_left (abs_nonneg _) (sin_le_one _))
            (mul_le_of_le_one_left (abs_nonneg _) (sin_le_one _))
  calc eCoord φ p ≤ (|hp k| + |hp (k + 1)|) / sin (α (k + 1) - α k) := by
        rw [le_div_iff₀ hg]
        linarith
    _ ≤ _ := Finset.single_le_sum (f := fun k => (|hp k| + |hp (k + 1)|) / sin (α (k + 1) - α k))
        (fun i _ => div_nonneg (by positivity) (hP.sin_gap_pos i).le) (Finset.mem_range.mpr hk)

/-- The polygon is compact. -/
theorem isCompact (hP : IsPolygon r α hp) : IsCompact (polyOf r α hp) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_polyOf r α hp) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨∑ k ∈ Finset.range r, (|hp k| + |hp (k + 1)|) / sin (α (k + 1) - α k),
    fun p hpK => ?_⟩
  have h0 := hP.eCoord_le_bound hpK 0
  have h1 := hP.eCoord_le_bound hpK π
  have h2 := hP.eCoord_le_bound hpK (π / 2)
  have h3 := hP.eCoord_le_bound hpK (-(π / 2))
  simp only [eCoord, cos_zero, sin_zero, cos_pi, sin_pi, cos_pi_div_two, sin_pi_div_two, cos_neg,
    sin_neg] at h0 h1 h2 h3
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

end IsPolygon

/-! ### Distance to the exceptional directions -/

/-- The distance of `x` to `2πℤ`. -/
noncomputable def angDist (x : ℝ) : ℝ := ‖(x : AddCircle (2 * π))‖

lemma angDist_le_abs (x : ℝ) : angDist x ≤ |x| :=
  QuotientAddGroup.norm_mk_le_norm.trans_eq (Real.norm_eq_abs x)

lemma angDist_add_int_mul (x : ℝ) (n : ℤ) : angDist (x + n * (2 * π)) = angDist x := by
  rw [angDist, angDist, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, add_zero]

/-- `δ(φ)`: the distance of `φ` to the set `E` of outer edge normals and their antipodes
(modulo `2π`). -/
noncomputable def polyDelta (r : ℕ) (α : ℕ → ℝ) (φ : ℝ) : ℝ :=
  ⨅ j : Fin r, min (angDist (φ - α j)) (angDist (φ - α j - π))

namespace IsPolygon

variable {r : ℕ} {α hp : ℕ → ℝ}

lemma polyDelta_le (hP : IsPolygon r α hp) (φ : ℝ) (j : ℕ) (n : ℤ) :
    polyDelta r α φ ≤ |φ - α j + n * (2 * π)| ∧ polyDelta r α φ ≤ |φ - π - α j + n * (2 * π)| := by
  have hle := ciInf_le (Finite.bddBelow_range
    (fun i : Fin r => min (angDist (φ - α i)) (angDist (φ - α i - π)))) ⟨j % r, Nat.mod_lt _ hP.pos⟩
  simp only at hle
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = j / r := ⟨_, rfl⟩
  have hα : α j = α (j % r) + (q : ℝ) * (2 * π) := by
    rw [hq]
    exact hP.α_eq_mod j
  have e1 : φ - α (j % r) = φ - α j + n * (2 * π) + (((q : ℤ) - n : ℤ) : ℝ) * (2 * π) := by
    rw [hα]
    push_cast
    ring
  have e2 : φ - α (j % r) - π =
      φ - π - α j + n * (2 * π) + (((q : ℤ) - n : ℤ) : ℝ) * (2 * π) := by
    rw [hα]
    push_cast
    ring
  rw [e2, e1, angDist_add_int_mul (φ - α j + n * (2 * π)),
    angDist_add_int_mul (φ - π - α j + n * (2 * π))] at hle
  exact ⟨(hle.trans (min_le_left _ _)).trans (angDist_le_abs _),
    (hle.trans (min_le_right _ _)).trans (angDist_le_abs _)⟩

/-- (P1): `δ(φ) ≤ min(β', β'')` on the normal arc of `v_k`. -/
lemma polyDelta_le_min (hP : IsPolygon r α hp) {k : ℕ} {φ : ℝ}
    (hφ : φ ∈ Ioo (α k) (α (k + 1))) :
    polyDelta r α φ ≤ min (φ - α k) (α (k + 1) - φ) := by
  have h1 := (hP.polyDelta_le φ k 0).1
  have h2 := (hP.polyDelta_le φ (k + 1) 0).1
  simp only [Int.cast_zero, zero_mul, add_zero] at h1 h2
  rw [abs_of_pos (by linarith [hφ.1])] at h1
  rw [abs_of_neg (by linarith [hφ.2]), neg_sub] at h2
  exact le_min h1 h2

/-- (P3), the antipodal direction: `φ - π` lies (modulo `2π`) in the open normal arc of some
vertex `v_{k'}`, at distance at least `δ(φ)` from its ends. -/
theorem exists_antipode (hP : IsPolygon r α hp) {φ : ℝ} (hδ : 0 < polyDelta r α φ) :
    ∃ k' < r, ∃ n : ℤ, φ - π + n * (2 * π) ∈ Ioo (α k') (α (k' + 1)) ∧
      polyDelta r α φ ≤ min (φ - π + n * (2 * π) - α k') (α (k' + 1) - (φ - π + n * (2 * π))) := by
  obtain ⟨k', hk', n, h1, h2⟩ := hP.exists_arc (φ - π)
  have d1 := (hP.polyDelta_le φ k' n).2
  have d2 := (hP.polyDelta_le φ (k' + 1) n).2
  rw [show φ - π - α k' + n * (2 * π) = φ - π + n * (2 * π) - α k' by ring] at d1
  rw [show φ - π - α (k' + 1) + n * (2 * π) = -(α (k' + 1) - (φ - π + n * (2 * π))) by ring,
    abs_neg, abs_of_pos (by linarith)] at d2
  rw [abs_of_nonneg (by linarith)] at d1
  have hlt : α k' < φ - π + n * (2 * π) := by
    rcases h1.eq_or_lt with h | h
    · rw [← h, sub_self] at d1
      linarith
    · exact h
  exact ⟨k', hk', n, ⟨hlt, h2⟩, le_min d1 d2⟩

end IsPolygon

/-! ### The polygon data `m_φ`, `x₁`, `Q_φ` and the facts (P1)-(P5) -/

/-- `m_φ = cot β' + cot β''` for `φ` in the normal arc `(α k, α (k+1))` of the vertex `v_k`
(`β' = φ - α k`, `β'' = α (k+1) - φ`). -/
noncomputable def polySlope (α : ℕ → ℝ) (k : ℕ) (φ : ℝ) : ℝ :=
  cornerSlope (α k) (α (k + 1)) φ

/-- `x₁ = min(ℓ' sin β', ℓ'' sin β'')`, the depth of the nearer neighbour of `v_k`, where
`ℓ' = |v_{k-1} v_k|` and `ℓ'' = |v_k v_{k+1}|`. -/
noncomputable def polyDepth (r : ℕ) (α hp : ℕ → ℝ) (k : ℕ) (φ : ℝ) : ℝ :=
  cornerDepth (α k) (α (k + 1)) (polyLen α hp (k + r - 1)) (polyLen α hp k) φ

/-- `Q_φ = m_φ x₁² / 2`, the area of the triangular cap of depth `x₁`. -/
noncomputable def polyQ (r : ℕ) (α hp : ℕ → ℝ) (k : ℕ) (φ : ℝ) : ℝ :=
  polySlope α k φ * polyDepth r α hp k φ ^ 2 / 2

namespace IsPolygon

variable {r : ℕ} {α hp : ℕ → ℝ} {k : ℕ} {φ : ℝ}

/-- (P1): the support line with outer normal `u_φ`, `φ ∈ (α k, α (k+1))`, meets `K` in `v_k`. -/
theorem suppN_eq (hP : IsPolygon r α hp) (hφ : φ ∈ Ioo (α k) (α (k + 1))) :
    suppN (polyOf r α hp) (φ - π / 2) = eCoord φ (polyVertex α hp k) :=
  (hP.isCorner k).suppN_eq hφ

/-- (P1): `c_φ(x) = m_φ x` for `0 ≤ x ≤ x₁`. -/
theorem cDepth_eq (hP : IsPolygon r α hp) (hφ : φ ∈ Ioo (α k) (α (k + 1))) {x : ℝ}
    (hx : x ∈ Icc 0 (polyDepth r α hp k φ)) :
    cDepth (polyOf r α hp) (φ - π / 2) x = polySlope α k φ * x :=
  (hP.isCorner k).cDepth_eq hφ hx

lemma polySlope_pos (hP : IsPolygon r α hp) (hφ : φ ∈ Ioo (α k) (α (k + 1))) :
    0 < polySlope α k φ :=
  cornerSlope_pos (hP.gap_lt k) hφ

lemma polyDepth_pos (hP : IsPolygon r α hp) (hφ : φ ∈ Ioo (α k) (α (k + 1))) :
    0 < polyDepth r α hp k φ :=
  cornerDepth_pos (hP.gap_lt k) hφ (hP.polyLen_pos _) (hP.polyLen_pos _)

/-- A positive lower bound for finitely many positive numbers: `(∑ 1/c_k)⁻¹ ≤ c_k`. -/
lemma exists_le_of_pos (hr : 0 < r) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) :
    ∃ c₀, 0 < c₀ ∧ ∀ k < r, c₀ ≤ c k := by
  have hS : 0 < ∑ k ∈ Finset.range r, 1 / c k :=
    Finset.sum_pos (fun k _ => one_div_pos.mpr (hc k)) (Finset.nonempty_range_iff.mpr hr.ne')
  refine ⟨1 / ∑ k ∈ Finset.range r, 1 / c k, one_div_pos.mpr hS, fun k hk => ?_⟩
  exact (one_div_le hS (hc k)).mpr (Finset.single_le_sum (f := fun k => 1 / c k)
    (fun i _ => (one_div_pos.mpr (hc i)).le) (Finset.mem_range.mpr hk))

/-- (P2), slope: `m_φ ≤ C/d` whenever `0 < d ≤ min(β', β'')`, in particular for `d = δ(φ)`. -/
theorem exists_polySlope_le (hP : IsPolygon r α hp) :
    ∃ C, 0 < C ∧ ∀ k < r, ∀ φ ∈ Ioo (α k) (α (k + 1)), ∀ d, 0 < d →
      d ≤ min (φ - α k) (α (k + 1) - φ) → polySlope α k φ ≤ C / d := by
  have hterm : ∀ k, 0 < π ^ 4 / (2 * (α (k + 1) - α k) * (π - (α (k + 1) - α k)) ^ 2) := fun k =>
    div_pos (by positivity) (mul_pos (mul_pos two_pos (sub_pos.mpr (hP.gap_pos k)))
      (pow_pos (sub_pos.mpr (hP.gap_lt k)) 2))
  refine ⟨∑ k ∈ Finset.range r, π ^ 4 / (2 * (α (k + 1) - α k) * (π - (α (k + 1) - α k)) ^ 2),
    Finset.sum_pos (fun k _ => hterm k) (Finset.nonempty_range_iff.mpr hP.pos.ne'),
    fun k hk φ hφ d hd hdm => ?_⟩
  have hmin : 0 < min (φ - α k) (α (k + 1) - φ) := hd.trans_le hdm
  have h1 := cornerSlope_mul_min_le (hP.gap_lt k) hφ
  have h2 := Finset.single_le_sum (f := fun k =>
    π ^ 4 / (2 * (α (k + 1) - α k) * (π - (α (k + 1) - α k)) ^ 2))
    (fun i _ => (hterm i).le) (Finset.mem_range.mpr hk)
  calc polySlope α k φ ≤ (∑ k ∈ Finset.range r,
        π ^ 4 / (2 * (α (k + 1) - α k) * (π - (α (k + 1) - α k)) ^ 2)) /
          min (φ - α k) (α (k + 1) - φ) := by
        rw [le_div_iff₀ hmin]
        exact h1.trans h2
    _ ≤ _ := div_le_div_of_nonneg_left (Finset.sum_nonneg fun i _ => (hterm i).le) hd hdm

/-- (P2), depth: `x₁ ≥ c d` whenever `0 ≤ d ≤ min(β', β'')`, in particular for `d = δ(φ)`. -/
theorem exists_le_polyDepth (hP : IsPolygon r α hp) :
    ∃ c, 0 < c ∧ ∀ k < r, ∀ φ ∈ Ioo (α k) (α (k + 1)), ∀ d, 0 ≤ d →
      d ≤ min (φ - α k) (α (k + 1) - φ) → c * d ≤ polyDepth r α hp k φ := by
  obtain ⟨c, hc, hck⟩ := exists_le_of_pos hP.pos (c := fun k =>
    min (polyLen α hp (k + r - 1)) (polyLen α hp k) * (2 / π ^ 2 * (π - (α (k + 1) - α k))))
    fun k => mul_pos (lt_min (hP.polyLen_pos _) (hP.polyLen_pos _))
      (mul_pos (by positivity) (sub_pos.mpr (hP.gap_lt k)))
  refine ⟨c, hc, fun k hk φ hφ d hd hdm => ?_⟩
  have h1 := le_cornerDepth (hP.gap_lt k) hφ (hP.polyLen_pos (k + r - 1)) (hP.polyLen_pos k)
  have hpos : 0 ≤ min (polyLen α hp (k + r - 1)) (polyLen α hp k) *
      (2 / π ^ 2 * (π - (α (k + 1) - α k))) :=
    (mul_pos (lt_min (hP.polyLen_pos _) (hP.polyLen_pos _))
      (mul_pos (by positivity) (sub_pos.mpr (hP.gap_lt k)))).le
  calc c * d ≤ min (polyLen α hp (k + r - 1)) (polyLen α hp k) *
        (2 / π ^ 2 * (π - (α (k + 1) - α k))) * min (φ - α k) (α (k + 1) - φ) :=
        mul_le_mul (hck k hk) hdm hd hpos
    _ ≤ _ := h1

/-- (P5): `m_φ x₁ ≥ c_* > 0`. -/
theorem exists_le_slope_mul_depth (hP : IsPolygon r α hp) :
    ∃ cs, 0 < cs ∧ ∀ k < r, ∀ φ ∈ Ioo (α k) (α (k + 1)),
      cs ≤ polySlope α k φ * polyDepth r α hp k φ := by
  obtain ⟨cs, hcs, hck⟩ := exists_le_of_pos hP.pos (c := fun k =>
    min (polyLen α hp (k + r - 1)) (polyLen α hp k) * sin (α (k + 1) - α k))
    fun k => mul_pos (lt_min (hP.polyLen_pos _) (hP.polyLen_pos _)) (hP.sin_gap_pos k)
  exact ⟨cs, hcs, fun k hk φ hφ => (hck k hk).trans
    (le_cornerSlope_mul_depth (hP.gap_lt k) hφ (hP.polyLen_pos _) (hP.polyLen_pos _))⟩

/-- (P5): `μ_φ ≥ m_φ x₁`. -/
theorem slope_mul_depth_le_chordMax (hP : IsPolygon r α hp) (hφ : φ ∈ Ioo (α k) (α (k + 1))) :
    polySlope α k φ * polyDepth r α hp k φ ≤ chordMax (polyOf r α hp) (φ - π / 2) := by
  rw [← hP.cDepth_eq hφ ⟨(hP.polyDepth_pos hφ).le, le_rfl⟩]
  exact cDepth_le_chordMax hP.isCompact _ _

/-- (P5): `Q_φ ≤ 1`, the triangular cap lies in `K`. -/
theorem polyQ_le_one (hP : IsPolygon r α hp) (hK1 : volume (polyOf r α hp) = 1)
    (hφ : φ ∈ Ioo (α k) (α (k + 1))) : polyQ r α hp k φ ≤ 1 := by
  have hx := (hP.polyDepth_pos hφ).le
  have hI : ∫ x in (0 : ℝ)..polyDepth r α hp k φ, cDepth (polyOf r α hp) (φ - π / 2) x =
      polySlope α k φ * ((polyDepth r α hp k φ ^ 2 - 0 ^ 2) / 2) := by
    rw [intervalIntegral.integral_congr (g := fun x => polySlope α k φ * x) fun x hx' => ?_,
      intervalIntegral.integral_const_mul, integral_id]
    rw [uIcc_of_le hx] at hx'
    exact hP.cDepth_eq hφ hx'
  have h := (intervalIntegral_cDepth_mem hP.isCompact hK1 (φ - π / 2) hx).2
  rw [hI] at h
  rw [polyQ]
  linarith

/-- (P3) and (P4): `c_φ` is Lipschitz on `ℝ` with constant `max(m_φ, m_{φ+π}) ≤ C/δ(φ)`. -/
theorem exists_lipschitz (hP : IsPolygon r α hp) :
    ∃ C, 0 < C ∧ ∀ k < r, ∀ φ ∈ Ioo (α k) (α (k + 1)), 0 < polyDelta r α φ →
      ∃ L : NNReal, (L : ℝ) ≤ C / polyDelta r α φ ∧
        LipschitzWith L (cDepth (polyOf r α hp) (φ - π / 2)) := by
  obtain ⟨C, hC, hCb⟩ := hP.exists_polySlope_le
  refine ⟨C, hC, fun k hk φ hφ hδ => ?_⟩
  obtain ⟨k', hk', n, hψ, hδψ⟩ := hP.exists_antipode hδ
  set ψ := φ - π + n * (2 * π) with hψdef
  have hm := hP.polySlope_pos hφ
  have hm' := hP.polySlope_pos hψ
  have hlin' : ∀ y ∈ Icc 0 (polyDepth r α hp k' ψ),
      cDepth (polyOf r α hp) (φ - π / 2 - π) y = polySlope α k' ψ * y := by
    intro y hy
    rw [← hP.cDepth_eq hψ hy, show ψ - π / 2 = φ - π / 2 - π + n * (2 * π) by rw [hψdef]; ring,
      cDepth_add_int_mul]
  refine ⟨(max (polySlope α k φ) (polySlope α k' ψ)).toNNReal, ?_,
    lipschitzWith_cDepth (convex_polyOf r α hp) hP.isCompact hm hm' (hP.polyDepth_pos hφ)
      (hP.polyDepth_pos hψ) (fun x hx => hP.cDepth_eq hφ hx) hlin'⟩
  rw [Real.coe_toNNReal _ (hm.le.trans (le_max_left _ _))]
  exact max_le (hCb k hk φ hφ _ hδ (hP.polyDelta_le_min hφ)) (hCb k' hk' ψ hψ _ hδ hδψ)

end IsPolygon

end KHoles
