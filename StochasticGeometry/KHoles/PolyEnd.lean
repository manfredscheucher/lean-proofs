/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.PolyGeom

/-!
# The lemma on ends of chords for convex polygons

The lemma on ends of chords in Section "Polygons" of the follow-up paper on holes in random
point sets (in preparation) and its proof (conventions as in `PolyGeom.lean`: direction
`φ`, chord direction `θ = φ - π/2`, `ψ_φ = psiEnd K θ`).

* The ramp `c(x) = m x_+`: `nextOrderEnd_ramp_le` (`Λ = m h²` for `h ≤ a`),
  `nextOrderEnd_ramp_ge` (`Λ = m(h² + 2ah - a²)/2` for `h ≥ a`); if `c_θ(x) = m x` on `[0, x₁]`:
  `endA_eq_div` (`a(t) = t/m`) and `LamK_eq_ramp`.
* The three ranges of `h` (`h₀ = 8z/(m x₁)`, `h₁ = x₁/4`, `h_* = √(2z/m)`): `psiEnd_split`,
  `abs_integral_lower` (bound (ii), and `Λ = 0` for `h < 2z/μ`), `abs_integral_middle` (the
  exact integral over `[h₀, h₁]` is `(3/4) m ln(Q/(16z)) + O(m)`), `abs_integral_upper`
  (bound (i)).
* `abs_psiEnd_sub_le_of_lin`: the lemma for any convex body whose chord function is `m x` on
  `[0, x₁]` and globally `L`-Lipschitz, with the explicit error `3m/8 + L ln(4M/c_*) + 8M/x₁`
  (for every `z > 0`; the case `Q < 16z` is included).
* For polygons: `IsPolygon.psiEnd_le_sq` (`ψ_φ(z) ≤ μ_max²/z`) and
  `IsPolygon.abs_psiEnd_sub_main_le` (the lemma:
  `|ψ_φ(z) - (3/4) m_φ ln₊(Q_φ/(16z))| ≤ C (1 + 1/δ(φ))`).
-/

open MeasureTheory Set Real

namespace KHoles

variable {K : Set (ℝ × ℝ)}

/-! ### The ramp `c(x) = m x_+` -/

lemma nextOrderEnd_ramp_le {m a h : ℝ} (hh : 0 ≤ h) (hha : h ≤ a) :
    nextOrderEnd (fun x => m * max x 0) a h = m * h ^ 2 := by
  have e : ∀ u ∈ uIcc 0 h, m * max (a + u) 0 - m * max (a - u) 0 = 2 * m * u := by
    intro u hu
    rw [uIcc_of_le hh] at hu
    rw [max_eq_left (by linarith [hu.1, hu.2]), max_eq_left (by linarith [hu.1, hu.2])]
    ring
  rw [nextOrderEnd, intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
    integral_id]
  ring

lemma nextOrderEnd_ramp_ge {m a h : ℝ} (ha : 0 ≤ a) (hah : a ≤ h) :
    nextOrderEnd (fun x => m * max x 0) a h = m * (h ^ 2 + 2 * a * h - a ^ 2) / 2 := by
  have hc : Continuous fun u => m * max (a + u) 0 - m * max (a - u) 0 :=
    (continuous_const.mul ((continuous_const.add continuous_id).max continuous_const)).sub
      (continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const))
  have e1 : ∀ u ∈ uIcc 0 a, m * max (a + u) 0 - m * max (a - u) 0 = 2 * m * u := by
    intro u hu
    rw [uIcc_of_le ha] at hu
    rw [max_eq_left (by linarith [hu.1, hu.2]), max_eq_left (by linarith [hu.1, hu.2])]
    ring
  have e2 : ∀ u ∈ uIcc a h, m * max (a + u) 0 - m * max (a - u) 0 = m * a + m * u := by
    intro u hu
    rw [uIcc_of_le hah] at hu
    rw [max_eq_left (by linarith [hu.1, hu.2]), max_eq_right (by linarith [hu.1, hu.2])]
    ring
  rw [nextOrderEnd, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
    (hc.intervalIntegrable a h), intervalIntegral.integral_congr e1,
    intervalIntegral.integral_congr e2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (f := fun _ => m * a) (g := fun x => m * x)
      intervalIntegrable_const ((continuous_const.mul continuous_id').intervalIntegrable a h),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, integral_id,
    smul_eq_mul]
  ring

/-! ### A chord function that is linear near the end -/

section Linear

variable {θ m x₁ : ℝ}

lemma cDepth_eq_ramp (hKc : IsCompact K) (hlin : ∀ x ∈ Icc 0 x₁, cDepth K θ x = m * x) {x : ℝ}
    (hx : x ≤ x₁) : cDepth K θ x = m * max x 0 := by
  rcases lt_or_ge x 0 with h | h
  · rw [cDepth_eq_zero_of_neg hKc h, max_eq_right h.le, mul_zero]
  · rw [hlin x ⟨h, hx⟩, max_eq_left h]

lemma endA_eq_div (hKc : IsCompact K) (hm : 0 < m)
    (hlin : ∀ x ∈ Icc 0 x₁, cDepth K θ x = m * x) {t : ℝ} (ht : 0 < t) (htx : t / m ≤ x₁) :
    endA K θ t = t / m := by
  refine IsLeast.csInf_eq ⟨?_, fun x hx => ?_⟩
  · show t ≤ cDepth K θ (t / m)
    rw [hlin _ ⟨by positivity, htx⟩, mul_div_cancel₀ _ hm.ne']
  · by_contra hlt'
    have hlt : x < t / m := not_le.mp hlt'
    have hx' : t ≤ cDepth K θ x := hx
    rw [cDepth_eq_ramp hKc hlin (hlt.le.trans htx)] at hx'
    have hmx : m * x < t := by
      rw [lt_div_iff₀ hm] at hlt
      linarith
    rcases le_or_gt x 0 with h0 | h0
    · rw [max_eq_right h0, mul_zero] at hx'
      linarith
    · rw [max_eq_left h0.le] at hx'
      linarith

lemma le_chordMax_of_lin (hKc : IsCompact K) (hlin : ∀ x ∈ Icc 0 x₁, cDepth K θ x = m * x)
    {x : ℝ} (hx : x ∈ Icc 0 x₁) : m * x ≤ chordMax K θ := by
  rw [← hlin x hx]
  exact cDepth_le_chordMax hKc θ x

/-- Near a corner, `Λ(h,t)` is the end term of the ramp `m x_+`, with `a(t) = t/m`. -/
lemma LamK_eq_ramp (hKc : IsCompact K) (hm : 0 < m)
    (hlin : ∀ x ∈ Icc 0 x₁, cDepth K θ x = m * x) {t h : ℝ} (ht : 0 < t) (hh : 0 ≤ h)
    (hth : t / m + h ≤ x₁) :
    LamK K θ h t = nextOrderEnd (fun x => m * max x 0) (t / m) h := by
  have htx : t / m ≤ x₁ := by linarith
  have hta : t ≤ chordMax K θ := by
    have := le_chordMax_of_lin hKc hlin ⟨by positivity, htx⟩
    rwa [mul_div_cancel₀ _ hm.ne'] at this
  rw [LamK, if_pos ⟨ht, hta⟩, endA_eq_div hKc hm hlin ht htx, nextOrderEnd, nextOrderEnd]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hh] at hu
  show cDepth K θ (t / m + u) - cDepth K θ (t / m - u) =
    m * max (t / m + u) 0 - m * max (t / m - u) 0
  rw [cDepth_eq_ramp hKc hlin (by linarith [hu.2]), cDepth_eq_ramp hKc hlin (by linarith [hu.1])]

end Linear

/-! ### The three ranges of `h` -/

lemma psiEnd_split (hK : Convex ℝ K) (hKc : IsCompact K) (θ : ℝ) {z b h₁ : ℝ} (hz : 0 < z)
    (hb : 0 < b) (hbh : b ≤ h₁) :
    psiEnd K θ z = (∫ h in Ioc 0 b, LamK K θ h (2 * z / h) / h ^ 3) +
      (∫ h in Ioc b h₁, LamK K θ h (2 * z / h) / h ^ 3) +
      ∫ h in Ioi h₁, LamK K θ h (2 * z / h) / h ^ 3 := by
  have hfi := integrableOn_LamK_div hK hKc θ hz
  have e1 := setIntegral_union (f := fun h => LamK K θ h (2 * z / h) / h ^ 3)
    Ioc_disjoint_Ioi_same measurableSet_Ioi (hfi.mono_set Ioc_subset_Ioi_self)
    (hfi.mono_set (Ioi_subset_Ioi hb.le))
  have e2 := setIntegral_union (f := fun h => LamK K θ h (2 * z / h) / h ^ 3)
    Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hfi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hb.le)))
    (hfi.mono_set (Ioi_subset_Ioi (hb.le.trans hbh)))
  rw [Ioc_union_Ioi_eq_Ioi hb.le] at e1
  rw [Ioc_union_Ioi_eq_Ioi hbh] at e2
  rw [psiEnd, e1, e2, add_assoc]

/-- Small `h`: bound (ii) with a global Lipschitz constant, and `Λ = 0` for `h < 2z/μ`. -/
lemma abs_integral_lower {θ z b : ℝ} {L : NNReal} (hL : LipschitzWith L (cDepth K θ))
    (hz : 0 < z) (hμ : 0 < chordMax K θ) (hb : 0 < b)
    (hi : IntegrableOn (fun h => LamK K θ h (2 * z / h) / h ^ 3) (Ioc 0 b)) :
    |∫ h in Ioc 0 b, LamK K θ h (2 * z / h) / h ^ 3| ≤
      L * max (log (b * chordMax K θ / (2 * z))) 0 := by
  set c := 2 * z / chordMax K θ with hc
  have hcp : 0 < c := by positivity
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hzero : ∀ h ∈ Ioo 0 c, LamK K θ h (2 * z / h) / h ^ 3 = 0 := by
    intro h hh
    rw [LamK_eq_zero_of_lt, zero_div]
    have h2 := hh.2
    rw [hc, lt_div_iff₀ hμ] at h2
    rw [lt_div_iff₀ hh.1]
    linarith
  rcases le_or_gt b c with hbc | hbc
  · have : ∫ h in Ioc 0 b, LamK K θ h (2 * z / h) / h ^ 3 = 0 := by
      rw [integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun h hh => hzero h ⟨hh.1, hh.2.trans_le hbc⟩
    rw [this, abs_zero]
    exact mul_nonneg hL0 (le_max_right _ _)
  · have hI : IntervalIntegrable (fun h => LamK K θ h (2 * z / h) / h ^ 3) volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr hi
    have hI1 := hI.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hcp.le hbc.le))
    have hI2 := hI.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hcp.le hbc.le) right_mem_uIcc)
    have h0 : ∫ h in (0 : ℝ)..c, LamK K θ h (2 * z / h) / h ^ 3 = 0 := by
      rw [intervalIntegral.integral_of_le hcp.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero hzero
    have hg : IntervalIntegrable (fun h : ℝ => (L : ℝ) * h⁻¹) volume c b := by
      refine (intervalIntegrable_inv_iff.mpr (Or.inr fun h0 => ?_)).const_mul _
      rw [uIcc_of_le hbc.le] at h0
      exact (not_le.mpr hcp) h0.1
    have hbound := intervalIntegral.norm_integral_le_of_norm_le hbc.le
      (f := fun h => LamK K θ h (2 * z / h) / h ^ 3) (ae_of_all _ fun h hh => by
        have hpos : 0 < h := hcp.trans hh.1
        have h1 := abs_LamK_le_lipschitz (t := 2 * z / h) hpos.le hL.lipschitzOnWith
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hpos 3), div_le_iff₀ (pow_pos hpos 3)]
        calc _ ≤ h ^ 2 * L := h1
          _ = L * h⁻¹ * h ^ 3 := by field_simp) hg
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hcp hb] at hbound
    rw [← intervalIntegral.integral_of_le hb.le,
      ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, h0, zero_add,
      ← Real.norm_eq_abs]
    refine hbound.trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_max_left _ _)) hL0)
    rw [hc, div_div_eq_mul_div]

/-- Large `h`: bound (i), `|Λ| ≤ 2hμ`. -/
lemma abs_integral_upper (hKc : IsCompact K) (θ : ℝ) {z h₁ : ℝ} (hh₁ : 0 < h₁) :
    |∫ h in Ioi h₁, LamK K θ h (2 * z / h) / h ^ 3| ≤ 2 * chordMax K θ / h₁ := by
  have hg : IntegrableOn (fun h : ℝ => 2 * chordMax K θ * h ^ (-2 : ℝ)) (Ioi h₁) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hh₁).const_mul _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg ((ae_restrict_iff' measurableSet_Ioi).mpr
    (ae_of_all _ fun h hh => ?_))).trans_eq ?_
  · have hh' : 0 < h := hh₁.trans hh
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hh' 3), div_le_iff₀ (pow_pos hh' 3),
      rpow_neg hh'.le, rpow_two]
    calc _ ≤ 2 * h * chordMax K θ := abs_LamK_le_mu hKc θ hh'.le
      _ = _ := by field_simp
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hh₁,
      show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]
    ring


/-! ### The middle range: the exact cap of the corner -/

lemma hasDerivAt_middle {m s h : ℝ} (hh : 0 < h) :
    HasDerivAt (fun h => m / 2 * (log h - s * (h ^ 2)⁻¹ + s ^ 2 / 4 * (h ^ 4)⁻¹))
      (m / 2 * (h⁻¹ + 2 * s * (h ^ 3)⁻¹ - s ^ 2 * (h ^ 5)⁻¹)) h := by
  have hne : h ≠ 0 := hh.ne'
  have h1 := hasDerivAt_log hne
  have h2 := ((hasDerivAt_pow 2 h).inv (pow_ne_zero 2 hne)).const_mul s
  have h3 := ((hasDerivAt_pow 4 h).inv (pow_ne_zero 4 hne)).const_mul (s ^ 2 / 4)
  refine (((h1.sub h2).add h3).const_mul (m / 2)).congr_deriv ?_
  rw [show (2 : ℕ) - 1 = 1 from rfl, show (4 : ℕ) - 1 = 3 from rfl]
  push_cast
  field_simp
  ring

/-- For `h₀ = 8z/(m x₁) ≤ h ≤ h₁ = x₁/4` the cap is the triangle of the corner, and the
integral over `[h₀, h₁]` is `(3/4) m ln(Q/(16z)) + O(m)`, `Q = m x₁²/2`. -/
lemma abs_integral_middle (hK : Convex ℝ K) (hKc : IsCompact K) {θ m x₁ z : ℝ} (hm : 0 < m)
    (hx₁ : 0 < x₁) (hlin : ∀ x ∈ Icc 0 x₁, cDepth K θ x = m * x) (hz : 0 < z)
    (hQ : 16 * z ≤ m * x₁ ^ 2 / 2) :
    |(∫ h in Ioc (8 * z / (m * x₁)) (x₁ / 4), LamK K θ h (2 * z / h) / h ^ 3) -
      3 / 4 * m * log (m * x₁ ^ 2 / 2 / (16 * z))| ≤ 3 / 8 * m := by
  set h₀ := 8 * z / (m * x₁) with hh₀
  set h₁ := x₁ / 4 with hh₁
  set s := 2 * z / m with hs
  have hh₀p : 0 < h₀ := by positivity
  have hh₁p : 0 < h₁ := by positivity
  have hsp : 0 < s := by positivity
  have hprod : h₀ * h₁ = s := by
    rw [hh₀, hh₁, hs]
    field_simp
    ring
  have h01 : h₀ ≤ h₁ := by
    rw [hh₀, hh₁, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set r := √s with hr
  have hrp : 0 < r := sqrt_pos.mpr hsp
  have hr2 : r ^ 2 = s := sq_sqrt hsp.le
  have h0r : h₀ ≤ r := by
    rw [hr, Real.le_sqrt' hh₀p, ← hprod, sq]
    exact mul_le_mul_of_nonneg_left h01 hh₀p.le
  have hr1 : r ≤ h₁ := by
    calc r ≤ √(h₁ ^ 2) := Real.sqrt_le_sqrt (by
            rw [← hprod, sq]
            exact mul_le_mul_of_nonneg_right h01 hh₁p.le)
      _ = h₁ := Real.sqrt_sq hh₁p.le
  clear_value h₀ h₁ s r
  have hval : ∀ h ∈ Icc h₀ h₁,
      LamK K θ h (2 * z / h) = nextOrderEnd (fun x => m * max x 0) (s / h) h := by
    intro h hh
    have hpos : 0 < h := hh₀p.trans_le hh.1
    have e : 2 * z / h / m = s / h := by
      rw [hs]
      ring
    have hsh : s / h ≤ h₁ := by
      rw [div_le_iff₀ hpos, ← hprod, mul_comm h₁]
      exact mul_le_mul_of_nonneg_right hh.1 hh₁p.le
    rw [LamK_eq_ramp hKc hm hlin (by positivity) hpos.le (by rw [e]; linarith [hh.2]), e]
  have hfi : IntegrableOn (fun h => LamK K θ h (2 * z / h) / h ^ 3) (Ioc h₀ h₁) :=
    (integrableOn_LamK_div hK hKc θ hz).mono_set
      (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hh₀p.le))
  have hI : IntervalIntegrable (fun h => LamK K θ h (2 * z / h) / h ^ 3) volume h₀ h₁ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mpr hfi
  have hrmem : r ∈ uIcc h₀ h₁ := mem_uIcc_of_le h0r hr1
  have hA : ∫ h in h₀..r, LamK K θ h (2 * z / h) / h ^ 3 = m * log (r / h₀) := by
    rw [intervalIntegral.integral_congr (g := fun h => m * h⁻¹) ?_,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hh₀p hrp]
    intro h hh
    rw [uIcc_of_le h0r] at hh
    have hpos : 0 < h := hh₀p.trans_le hh.1
    show LamK K θ h (2 * z / h) / h ^ 3 = m * h⁻¹
    have hle : h ≤ s / h := by
      rw [le_div_iff₀ hpos, ← hr2, sq]
      exact mul_self_le_mul_self hpos.le hh.2
    rw [hval h ⟨hh.1, hh.2.trans hr1⟩, nextOrderEnd_ramp_le hpos.le hle]
    field_simp
  have hB : ∫ h in r..h₁, LamK K θ h (2 * z / h) / h ^ 3 =
      m / 2 * (log h₁ - s * (h₁ ^ 2)⁻¹ + s ^ 2 / 4 * (h₁ ^ 4)⁻¹) -
        m / 2 * (log r - s * (r ^ 2)⁻¹ + s ^ 2 / 4 * (r ^ 4)⁻¹) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun h => m / 2 * (log h - s * (h ^ 2)⁻¹ + s ^ 2 / 4 * (h ^ 4)⁻¹)) (fun h hh => ?_)
      (hI.mono_set (uIcc_subset_uIcc hrmem right_mem_uIcc))
    rw [uIcc_of_le hr1] at hh
    have hpos : 0 < h := hrp.trans_le hh.1
    refine (hasDerivAt_middle hpos).congr_deriv ?_
    have hle : s / h ≤ h := by
      rw [div_le_iff₀ hpos, ← hr2, sq]
      exact mul_self_le_mul_self hrp.le hh.1
    rw [hval h ⟨h0r.trans hh.1, hh.2⟩, nextOrderEnd_ramp_ge (by positivity) hle]
    field_simp
  rw [← intervalIntegral.integral_of_le h01, ← intervalIntegral.integral_add_adjacent_intervals
    (hI.mono_set (uIcc_subset_uIcc left_mem_uIcc hrmem))
    (hI.mono_set (uIcc_subset_uIcc hrmem right_mem_uIcc)), hA, hB]
  have hl1 : log (r / h₀) = log (h₁ / r) := by
    congr 1
    rw [div_eq_div_iff hh₀p.ne' hrp.ne', ← sq, hr2, ← hprod, mul_comm]
  have hl2 : log (m * x₁ ^ 2 / 2 / (16 * z)) = 2 * log (h₁ / r) := by
    rw [show (2 : ℝ) * log (h₁ / r) = log ((h₁ / r) ^ 2) by rw [log_pow]; norm_num,
      div_pow, hr2, hh₁, hs]
    congr 1
    field_simp
    ring
  have key : m * log (r / h₀) + (m / 2 * (log h₁ - s * (h₁ ^ 2)⁻¹ + s ^ 2 / 4 * (h₁ ^ 4)⁻¹) -
      m / 2 * (log r - s * (r ^ 2)⁻¹ + s ^ 2 / 4 * (r ^ 4)⁻¹)) -
      3 / 4 * m * log (m * x₁ ^ 2 / 2 / (16 * z)) =
      m / 2 * (3 / 4 - s / h₁ ^ 2 + (s / h₁ ^ 2) ^ 2 / 4) := by
    rw [hl1, hl2, log_div hh₁p.ne' hrp.ne', show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]
    field_simp
    ring
  have hρ0 : 0 < s / h₁ ^ 2 := by positivity
  have hρ1 : s / h₁ ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity), ← hprod, sq]
    exact mul_le_mul_of_nonneg_right h01 hh₁p.le
  rw [key]
  generalize s / h₁ ^ 2 = ρ at hρ0 hρ1
  have h1 := mul_le_mul_of_nonneg_left hρ1 hρ0.le
  have h2 := mul_nonneg (sub_nonneg.mpr hρ1) (by linarith : (0 : ℝ) ≤ 3 - ρ)
  have hX0 : 0 ≤ 3 / 4 - ρ + ρ ^ 2 / 4 := by linarith
  have hX : 3 / 4 - ρ + ρ ^ 2 / 4 ≤ 3 / 4 := by linarith
  rw [abs_of_nonneg (mul_nonneg (by positivity) hX0)]
  linarith [mul_le_mul_of_nonneg_left hX hm.le]

/-- The lemma on ends of chords, abstract form: if the chord function is `c(x) = m x` on `[0, x₁]`
and `L`-Lipschitz, `μ ≤ M` and `m x₁ ≥ c_*`, then
`|ψ(z) - (3/4) m ln₊(Q/(16z))| ≤ 3m/8 + L ln(4M/c_*) + 8M/x₁` with `Q = m x₁²/2`. -/
theorem abs_psiEnd_sub_le_of_lin (hK : Convex ℝ K) (hKc : IsCompact K) {θ m x₁ M cs z : ℝ}
    {L : NNReal} (hm : 0 < m) (hx₁ : 0 < x₁) (hlin : ∀ x ∈ Icc 0 x₁, cDepth K θ x = m * x)
    (hL : LipschitzWith L (cDepth K θ)) (hM : chordMax K θ ≤ M) (hcs : 0 < cs)
    (hcsm : cs ≤ m * x₁) (hz : 0 < z) :
    |psiEnd K θ z - 3 / 4 * m * max (log (m * x₁ ^ 2 / 2 / (16 * z))) 0| ≤
      3 / 8 * m + L * log (4 * M / cs) + 8 * M / x₁ := by
  have hfi := integrableOn_LamK_div hK hKc θ hz
  have hmx : m * x₁ ≤ chordMax K θ := le_chordMax_of_lin hKc hlin ⟨hx₁.le, le_rfl⟩
  have hμ : 0 < chordMax K θ := lt_of_lt_of_le (by positivity) hmx
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hM0 : 0 < M := hμ.trans_le hM
  have hh₀p : 0 < 8 * z / (m * x₁) := by positivity
  have hh₁p : 0 < x₁ / 4 := by positivity
  -- the bound for the small `h`, for every cut `b ≤ h₀`
  have hlow : ∀ b, 0 < b → b ≤ 8 * z / (m * x₁) →
      |∫ h in Ioc 0 b, LamK K θ h (2 * z / h) / h ^ 3| ≤ L * log (4 * M / cs) := by
    intro b hb hbh
    refine (abs_integral_lower hL hz hμ hb (hfi.mono_set Ioc_subset_Ioi_self)).trans
      (mul_le_mul_of_nonneg_left (max_le ?_ (log_nonneg ?_)) hL0)
    · refine log_le_log (by positivity) ?_
      calc b * chordMax K θ / (2 * z) ≤ 8 * z / (m * x₁) * chordMax K θ / (2 * z) := by
            gcongr
        _ = 4 * chordMax K θ / (m * x₁) := by
            field_simp
            ring
        _ ≤ 4 * M / cs := by
            rw [div_le_div_iff₀ (by positivity) hcs]
            nlinarith [mul_le_mul_of_nonneg_right hM hcs.le,
              mul_le_mul_of_nonneg_left hcsm hM0.le]
    · rw [le_div_iff₀ hcs]
      linarith
  have hup : |∫ h in Ioi (x₁ / 4), LamK K θ h (2 * z / h) / h ^ 3| ≤ 8 * M / x₁ := by
    refine (abs_integral_upper hKc θ hh₁p).trans ?_
    rw [show 2 * chordMax K θ / (x₁ / 4) = 8 * chordMax K θ / x₁ by field_simp; ring]
    gcongr
  rcases le_or_gt (16 * z) (m * x₁ ^ 2 / 2) with hQ | hQ
  · have h01 : 8 * z / (m * x₁) ≤ x₁ / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hlogQ : 0 ≤ log (m * x₁ ^ 2 / 2 / (16 * z)) :=
      log_nonneg ((one_le_div (by positivity)).mpr hQ)
    rw [max_eq_left hlogQ, psiEnd_split hK hKc θ hz hh₀p h01]
    have hmid := abs_integral_middle hK hKc hm hx₁ hlin hz hQ
    have hlow' := hlow _ hh₀p le_rfl
    calc _ = |(∫ h in Ioc 0 (8 * z / (m * x₁)), LamK K θ h (2 * z / h) / h ^ 3) +
          ((∫ h in Ioc (8 * z / (m * x₁)) (x₁ / 4), LamK K θ h (2 * z / h) / h ^ 3) -
            3 / 4 * m * log (m * x₁ ^ 2 / 2 / (16 * z))) +
          ∫ h in Ioi (x₁ / 4), LamK K θ h (2 * z / h) / h ^ 3| := by ring_nf
      _ ≤ _ := (abs_add_three _ _ _).trans (by linarith)
  · have h10 : x₁ / 4 ≤ 8 * z / (m * x₁) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hlogQ : log (m * x₁ ^ 2 / 2 / (16 * z)) ≤ 0 :=
      (log_neg (by positivity) ((div_lt_one (by positivity)).mpr hQ)).le
    rw [max_eq_right hlogQ, mul_zero, sub_zero, psiEnd_split hK hKc θ hz hh₁p le_rfl, Ioc_self,
      setIntegral_empty, add_zero]
    have hlow' := hlow _ hh₁p h10
    have : (0 : ℝ) ≤ m := hm.le
    exact (abs_add_le _ _).trans (by linarith)


/-! ### The lemma on ends of chords for convex polygons -/

namespace IsPolygon

variable {r : ℕ} {α hp : ℕ → ℝ}

/-- The lemma on ends of chords, first bound: `ψ_φ(z) ≤ μ_max²/z`. -/
theorem psiEnd_le_sq (hP : IsPolygon r α hp) :
    ∃ M, 0 < M ∧ ∀ θ z, 0 < z → psiEnd (polyOf r α hp) θ z ≤ M ^ 2 / z := by
  obtain ⟨M, hM, hMb⟩ := exists_chordMax_le hP.isCompact
  refine ⟨M, hM, fun θ z hz => (psiEnd_le hP.isCompact θ hz).trans ?_⟩
  gcongr
  · exact chordMax_nonneg hP.isCompact θ
  · exact hMb θ

/-- The lemma on ends of chords: for `φ` in the normal arc `(α k, α (k+1))` of the vertex `v_k`,
`φ ∉ E` (`δ(φ) > 0`) and `z > 0`,
`|ψ_φ(z) - (3/4) m_φ ln₊(Q_φ/(16z))| ≤ C (1 + 1/δ(φ))`, with `C` depending only on the polygon. -/
theorem abs_psiEnd_sub_main_le (hP : IsPolygon r α hp) :
    ∃ C, 0 < C ∧ ∀ k < r, ∀ φ ∈ Ioo (α k) (α (k + 1)), 0 < polyDelta r α φ → ∀ z, 0 < z →
      |psiEnd (polyOf r α hp) (φ - π / 2) z -
          3 / 4 * polySlope α k φ * max (log (polyQ r α hp k φ / (16 * z))) 0| ≤
        C * (1 + 1 / polyDelta r α φ) := by
  obtain ⟨Cm, hCm, hm⟩ := hP.exists_polySlope_le
  obtain ⟨cx, hcx, hx⟩ := hP.exists_le_polyDepth
  obtain ⟨cs, hcs, hcsb⟩ := hP.exists_le_slope_mul_depth
  obtain ⟨CL, hCL, hL⟩ := hP.exists_lipschitz
  obtain ⟨M, hM, hMb⟩ := exists_chordMax_le hP.isCompact
  have hA := abs_nonneg (log (4 * M / cs))
  have hC0 : 0 < 3 / 8 * Cm + CL * |log (4 * M / cs)| + 8 * M / cx := by positivity
  refine ⟨3 / 8 * Cm + CL * |log (4 * M / cs)| + 8 * M / cx, hC0,
    fun k hk φ hφ hδ z hz => ?_⟩
  have hmin := hP.polyDelta_le_min hφ
  have hmδ := hm k hk φ hφ _ hδ hmin
  have hxδ := hx k hk φ hφ _ hδ.le hmin
  obtain ⟨L, hLδ, hLip⟩ := hL k hk φ hφ hδ
  have hx₁ := hP.polyDepth_pos hφ
  have key := abs_psiEnd_sub_le_of_lin (convex_polyOf r α hp) hP.isCompact (hP.polySlope_pos hφ)
    hx₁ (fun x hx => hP.cDepth_eq hφ hx) hLip (hMb _) hcs (hcsb k hk φ hφ) hz
  rw [polyQ]
  refine key.trans ?_
  set δ := polyDelta r α φ
  have h2 : (L : ℝ) * log (4 * M / cs) ≤ CL / δ * |log (4 * M / cs)| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) L.2).trans
      (mul_le_mul_of_nonneg_right hLδ hA)
  have h3 : 8 * M / polyDepth r α hp k φ ≤ 8 * M / (cx * δ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hxδ
  calc 3 / 8 * polySlope α k φ + L * log (4 * M / cs) + 8 * M / polyDepth r α hp k φ
      ≤ 3 / 8 * (Cm / δ) + CL / δ * |log (4 * M / cs)| + 8 * M / (cx * δ) := by
        gcongr
    _ = (3 / 8 * Cm + CL * |log (4 * M / cs)| + 8 * M / cx) * (1 / δ) := by
        have := hδ.ne'
        have := hcx.ne'
        field_simp
    _ ≤ (3 / 8 * Cm + CL * |log (4 * M / cs)| + 8 * M / cx) * (1 + 1 / δ) :=
        mul_le_mul_of_nonneg_left (by linarith) hC0.le

end IsPolygon

end KHoles
