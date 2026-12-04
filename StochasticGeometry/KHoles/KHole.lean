/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ExchangeIn
import KHoles.KHoleGeom
import Mathlib.Data.Nat.Choose.Bounds

/-!
# k-holes near a hole: `EH_k(n) ≥ c n^{k/2}` for `C \ U`

The proposition on k-holes near a hole in the follow-up paper on holes in random point sets (in
preparation): if `K = C \ U` with `C` compact, `U` the open disk of radius `r` around `z`,
`area K = 1`, and the circle `∂U` meets the interior of `C`, then for every `k ≥ 3` there is `c > 0`
with `EH_k(n) ≥ c n^{k/2}` for all `n ≥ k`.

Proof (as in the paper, with explicit regions instead of polar coordinates):

* `exists_circle_point_interior`: a point `w` of the circle in `int C` with `w.2 ≠ z.2`, so that
  the circle is, near `w`, the graph `y = z.2 + σ √(r² - (x - z.1)²)` (`σ = ±1`).
* `arcRegion`: the region of width `δ` just outside the circle (on the side `σ`) over an interval
  `[α, β]`; it lies in the annulus `r ≤ |p - z| ≤ r + δ` (`arcRegion_mem`) and has area
  `δ (β - α)` (`volume_arcRegion`).
* `exists_arcRegions`: `k` such regions over pairwise separated intervals (gaps `h`) near `w`;
  they lie in `K`, have area `δ h`, and points `q j` taken from them are in convex position
  with `area (conv q ∩ K) ≤ c₂ δ²` (by `KHoleGeom`).
* `emptyProbIn_ge_box`: `emptyProbIn K k N ≥ ∏ area (Q_j) · b` if every `q ∈ ∏ Q_j` is in convex
  position with `(1 - area (conv q ∩ K))^N ≥ b`.
* `real_bound_khole`: with `δ = δ* / √n` (so `N c₂ δ² ≤ 1/2`, Bernoulli) and
  `binom(n, k) ≥ (n / k)^k / k!`, the bound `binom(n,k) (δ h)^k (1 - c₂ δ²)^(n-k) ≥ c n^{k/2}`.

Formalisation choice: `δₙ = δ* / √n` instead of `min (δ*, n^{-1/2})` (equivalent up to the
constant, and Bernoulli's inequality replaces the exponential bound). Convexity of `C` is not
needed for the lower bound (`hC` is unused).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace KHoles

/-! ### Translations -/

/-- Convex position is invariant under translations. -/
lemma convexIndependent_of_add_const {ι : Type*} {q : ι → ℝ × ℝ} (v : ℝ × ℝ)
    (h : ConvexIndependent ℝ fun i => q i + v) : ConvexIndependent ℝ q := by
  intro s x hx
  refine h s x ?_
  have himg : (fun i => q i + v) '' s = v +ᵥ q '' s := by
    rw [← image_vadd, image_image]
    simp only [vadd_eq_add, add_comm]
  rw [himg, convexHull_vadd]
  exact ⟨q x, hx, by simp [add_comm]⟩

/-- The area of `conv q \ U` does not change when everything is translated by `-z`. -/
lemma volume_convexHull_diff_eucBall_sub {k : ℕ} (q : Fin k → ℝ × ℝ) (z : ℝ × ℝ) (r : ℝ) :
    volume (convexHull ℝ (range q) \ eucBall z r) =
      volume (convexHull ℝ (range fun i => q i - z) \ eucBall 0 r) := by
  have hset : convexHull ℝ (range fun i => q i - z) \ eucBall 0 r =
      (fun p => p + z) ⁻¹' (convexHull ℝ (range q) \ eucBall z r) := by
    have hr : (range fun i => q i - z) = -z +ᵥ range q := by
      rw [Set.vadd_set_range]
      simp only [vadd_eq_add, sub_eq_add_neg, add_comm]
    ext p
    rw [Set.mem_sdiff, mem_preimage, Set.mem_sdiff, hr, convexHull_vadd,
      mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_comm z p]
    refine and_congr Iff.rfl (not_congr ?_)
    simp [mem_eucBall, sqDist]
  rw [hset, measure_preimage_add_right]

/-! ### A point of the circle in the interior of `C` -/

/-- If the circle `|p - z| = r` meets `int C`, it meets it in a point `w` with `w.2 ≠ z.2`. -/
lemma exists_circle_point_interior {C : Set (ℝ × ℝ)} {z : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hmeet : ∃ p ∈ interior C, sqDist 1 p z = r ^ 2) :
    ∃ w ∈ interior C, sqDist 1 w z = r ^ 2 ∧ w.2 ≠ z.2 := by
  obtain ⟨p, hpC, hpz⟩ := hmeet
  by_cases hp : p.2 = z.2
  swap
  · exact ⟨p, hpC, hpz, hp⟩
  have hp1 : (p.1 - z.1) ^ 2 = r ^ 2 := by simpa [sqDist, hp] using hpz
  set σ := (p.1 - z.1) / r with hσ
  have hσ2 : σ ^ 2 = 1 := by rw [hσ, div_pow, hp1, div_self (by positivity)]
  let f : ℝ → ℝ × ℝ := fun s => (z.1 + σ * √(r ^ 2 - s ^ 2), z.2 + s)
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = p := by
    refine Prod.ext ?_ ?_
    · simp only [f, hσ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        Real.sqrt_sq hr.le]
      field_simp
      ring
    · simp [f, hp]
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ∈ interior C :=
    nhdsWithin_le_nhds
      (hf.continuousAt.preimage_mem_nhds (by rw [hf0]; exact isOpen_interior.mem_nhds hpC))
  have h1r : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < r := nhdsWithin_le_nhds (Iio_mem_nhds hr)
  have h10 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ∈ interior C ∧ s < r ∧ 0 < s := h1.and (h1r.and h10)
  obtain ⟨s, hsC, hsr, hs0⟩ := h2.exists
  refine ⟨f s, hsC, ?_, ?_⟩
  · have hsq : √(r ^ 2 - s ^ 2) ^ 2 = r ^ 2 - s ^ 2 := Real.sq_sqrt (by nlinarith)
    calc sqDist 1 (f s) z = σ ^ 2 * √(r ^ 2 - s ^ 2) ^ 2 + s ^ 2 := by
          simp only [sqDist, f]; ring
      _ = r ^ 2 := by rw [hσ2, hsq]; ring
  · simp [f, hs0.ne']

/-! ### Regions just outside the circle -/

/-- The lower boundary of `arcRegion`: the circle `y = z.2 + σ √(r² - (x - z.1)²)` for
`σ = 1`, shifted down by `δ` for `σ = -1`. -/
noncomputable def arcLow (z : ℝ × ℝ) (r σ δ x : ℝ) : ℝ :=
  z.2 + σ * √(r ^ 2 - (x - z.1) ^ 2) + (σ - 1) / 2 * δ

/-- The points over `[α, β]` at vertical distance less than `δ` outside the circle
`|p - z| = r` on the side `σ = ±1` (upper half for `σ = 1`, lower half for `σ = -1`). -/
noncomputable def arcRegion (z : ℝ × ℝ) (r σ δ α β : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (arcLow z r σ δ) (fun x => arcLow z r σ δ x + δ) (Icc α β)

lemma measurable_arcLow (z : ℝ × ℝ) (r σ δ : ℝ) : Measurable (arcLow z r σ δ) := by
  unfold arcLow
  fun_prop

lemma measurableSet_arcRegion (z : ℝ × ℝ) (r σ δ α β : ℝ) :
    MeasurableSet (arcRegion z r σ δ α β) :=
  measurableSet_regionBetween (measurable_arcLow z r σ δ)
    ((measurable_arcLow z r σ δ).add_const δ) measurableSet_Icc

/-- `area (arcRegion) = δ (β - α)`. -/
lemma volume_arcRegion (z : ℝ × ℝ) (r σ α β : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (arcRegion z r σ δ α β) = ENNReal.ofReal (δ * (β - α)) := by
  rw [arcRegion, Measure.volume_eq_prod, volume_regionBetween_eq_lintegral'
    (measurable_arcLow z r σ δ) ((measurable_arcLow z r σ δ).add_const δ) measurableSet_Icc]
  simp only [Pi.sub_apply, add_sub_cancel_left]
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hδ]

/-- Points of `arcRegion` lie in the annulus `r ≤ |p - z| ≤ r + δ` and within vertical distance
`δ` of the circle. -/
lemma arcRegion_mem {z : ℝ × ℝ} {r σ δ α β : ℝ} (hr : 0 ≤ r) (hσ : σ = 1 ∨ σ = -1)
    (hδ : 0 ≤ δ) (hαβ : ∀ x ∈ Icc α β, (x - z.1) ^ 2 ≤ r ^ 2) {p : ℝ × ℝ}
    (hp : p ∈ arcRegion z r σ δ α β) :
    p.1 ∈ Icc α β ∧ r ^ 2 ≤ sqDist 1 p z ∧ sqDist 1 p z ≤ (r + δ) ^ 2 ∧
      |p.2 - (z.2 + σ * √(r ^ 2 - (p.1 - z.1) ^ 2))| ≤ δ := by
  obtain ⟨hx, hlo, hhi⟩ := hp
  have hS0 : 0 ≤ √(r ^ 2 - (p.1 - z.1) ^ 2) := Real.sqrt_nonneg _
  have hS2 : √(r ^ 2 - (p.1 - z.1) ^ 2) ^ 2 = r ^ 2 - (p.1 - z.1) ^ 2 :=
    Real.sq_sqrt (by linarith [hαβ _ hx])
  set S := √(r ^ 2 - (p.1 - z.1) ^ 2)
  have hSr : S ≤ r := by nlinarith
  simp only [arcLow] at hlo hhi
  -- `t = σ (p.2 - z.2) ∈ (S, S + δ)`
  obtain ⟨t, ht, hlt, hgt, habs⟩ : ∃ t, (p.2 - z.2) ^ 2 = t ^ 2 ∧ S < t ∧ t < S + δ ∧
      |p.2 - (z.2 + σ * S)| ≤ δ := by
    rcases hσ with rfl | rfl
    · refine ⟨p.2 - z.2, rfl, by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · refine ⟨z.2 - p.2, by ring, by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨hx, ?_, ?_, habs⟩
  · simp only [sqDist, one_mul, ht]
    nlinarith
  · simp only [sqDist, one_mul, ht]
    nlinarith

/-! ### The `k` regions -/

/-- The `k` regions `Q_j`: there are `h > 0`, `c₂ ≥ 0`, `δ₀ > 0` such that for `0 < δ ≤ δ₀`
there are measurable sets `Q_j ⊆ K` of area `δ h` such that points `q j ∈ Q_j` are in convex
position and `area (conv q ∩ K) ≤ c₂ δ²`. -/
theorem exists_arcRegions {C : Set (ℝ × ℝ)} {z : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hmeet : ∃ p ∈ interior C, sqDist 1 p z = r ^ 2) {k : ℕ} (hk : 1 ≤ k) :
    ∃ h > 0, ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ Q : Fin k → Set (ℝ × ℝ), (∀ j, MeasurableSet (Q j)) ∧
        (∀ j, Q j ⊆ C \ eucBall z r) ∧ (∀ j, volume (Q j) = ENNReal.ofReal (δ * h)) ∧
        ∀ q : Fin k → ℝ × ℝ, (∀ j, q j ∈ Q j) →
          ConvexIndependent ℝ q ∧ hullAreaIn (C \ eucBall z r) q ≤ ENNReal.ofReal (c₂ * δ ^ 2) := by
  obtain ⟨w, hwC, hwz, hw2⟩ := exists_circle_point_interior hr hmeet
  obtain ⟨ε, hε, hεC⟩ := Metric.isOpen_iff.1 isOpen_interior w hwC
  -- the side `σ` of the circle and the circle as a graph `g`
  set σ : ℝ := if z.2 < w.2 then 1 else -1 with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by by_cases h : z.2 < w.2 <;> simp [hσdef, h]
  set g : ℝ → ℝ := fun x => z.2 + σ * √(r ^ 2 - (x - z.1) ^ 2) with hgdef
  have hwz' : (w.1 - z.1) ^ 2 + (w.2 - z.2) ^ 2 = r ^ 2 := by simpa [sqDist] using hwz
  have hgw : g w.1 = w.2 := by
    have hsq : √(r ^ 2 - (w.1 - z.1) ^ 2) = |w.2 - z.2| := by
      rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
    by_cases h : z.2 < w.2
    · simp [g, hσdef, h, hsq, abs_of_pos (sub_pos.2 h)]
    · have h' : w.2 < z.2 := lt_of_le_of_ne (not_lt.1 h) hw2
      simp [g, hσdef, h, hsq, abs_of_neg (sub_neg.2 h')]
  have hx0 : |w.1 - z.1| < r := by
    have : 0 < (w.2 - z.2) ^ 2 := by
      have : w.2 - z.2 ≠ 0 := sub_ne_zero.2 hw2
      positivity
    exact abs_lt_of_sq_lt_sq (by linarith) hr.le
  have hgc : Continuous g := by rw [hgdef]; fun_prop
  obtain ⟨η₁, hη₁, hgη⟩ := Metric.continuous_iff.1 hgc w.1 (ε / 2) (by positivity)
  -- the intervals `[α j, α j + h]` with gaps `h` inside `[w.1 - η, w.1 + η]`
  set η := min (min η₁ ε) (r - |w.1 - z.1|) / 2 with hηdef
  have hη : 0 < η := by
    rw [hηdef]; have := sub_pos.2 hx0; positivity
  have hηη₁ : η < η₁ := by
    rw [hηdef]; linarith [min_le_left (min η₁ ε) (r - |w.1 - z.1|), min_le_left η₁ ε]
  have hηε : η < ε := by
    rw [hηdef]; linarith [min_le_left (min η₁ ε) (r - |w.1 - z.1|), min_le_right η₁ ε]
  have hηr : η < r - |w.1 - z.1| := by
    rw [hηdef]; linarith [min_le_right (min η₁ ε) (r - |w.1 - z.1|), sub_pos.2 hx0]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set h := η / k with hhdef
  have hh : 0 < h := by positivity
  have hkh : (k : ℝ) * h = η := by rw [hhdef]; field_simp
  set c₂ := k * Real.pi * (3 * r * (6 * r / h ^ 2)) ^ 2 with hc₂
  refine ⟨h, hh, c₂, by positivity, min (min (r / 2) (ε / 2)) (h ^ 3 / (36 * r ^ 2)),
    by positivity, ?_⟩
  intro δ hδ hδ₀
  have hδr : δ ≤ r / 2 := hδ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδε : δ ≤ ε / 2 := hδ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδh : δ ≤ h ^ 3 / (36 * r ^ 2) := hδ₀.trans (min_le_right _ _)
  set α : Fin k → ℝ := fun j => w.1 - η + 2 * ((j : ℕ) : ℝ) * h with hαdef
  have hJ : ∀ j : Fin k, ∀ x ∈ Icc (α j) (α j + h), |x - w.1| ≤ η := by
    intro j x hx
    have hj : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> nlinarith [hx.1, hx.2]
  have hJr : ∀ j : Fin k, ∀ x ∈ Icc (α j) (α j + h), (x - z.1) ^ 2 ≤ r ^ 2 := by
    intro j x hx
    have hxz : |x - z.1| ≤ r :=
      calc |x - z.1| ≤ |x - w.1| + |w.1 - z.1| := abs_sub_le _ _ _
        _ ≤ r := by linarith [hJ j x hx]
    exact sq_le_sq' (by linarith [(abs_le.1 hxz).1]) (abs_le.1 hxz).2
  have hmem := fun j (p : ℝ × ℝ) (hp : p ∈ arcRegion z r σ δ (α j) (α j + h)) =>
    arcRegion_mem hr.le hσ hδ.le (hJr j) hp
  refine ⟨fun j => arcRegion z r σ δ (α j) (α j + h), fun j => measurableSet_arcRegion _ _ _ _ _ _,
    ?_, ?_, ?_⟩
  · -- `Q j ⊆ K`
    intro j p hp
    obtain ⟨hx, hlo, -, habs⟩ := hmem j p hp
    refine ⟨interior_subset (hεC ?_), ?_⟩
    · have hpx := hJ j _ hx
      have h1 := hgη p.1 (by rw [Real.dist_eq]; linarith)
      rw [Real.dist_eq, hgw] at h1
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      refine ⟨by linarith, ?_⟩
      calc |p.2 - w.2| ≤ |p.2 - g p.1| + |g p.1 - w.2| := abs_sub_le _ _ _
        _ < ε := by simp only [hgdef] at h1 ⊢; linarith
    · rw [mem_eucBall, not_lt]; exact hlo
  · -- the areas
    intro j
    rw [volume_arcRegion _ _ _ _ _ hδ.le]
    congr 1; ring
  · -- convex position and the area of the hull
    intro q hq
    have hq' : ∀ j, r ^ 2 ≤ sqDist 1 (q j - z) 0 ∧ sqDist 1 (q j - z) 0 ≤ (r + δ) ^ 2 := by
      intro j
      obtain ⟨-, h1, h2, -⟩ := hmem j _ (hq j)
      have he : sqDist 1 (q j - z) 0 = sqDist 1 (q j) z := by simp [sqDist]
      rw [he]; exact ⟨h1, h2⟩
    have hsep : ∀ i j, i ≠ j → h ^ 2 ≤ sqDist 1 (q i - z) (q j - z) := by
      intro i j hij
      have he : sqDist 1 (q i - z) (q j - z) = sqDist 1 (q i) (q j) := by
        simp only [sqDist, Prod.fst_sub, Prod.snd_sub]; ring
      rw [he]
      have hi := (hmem i _ (hq i)).1
      have hj := (hmem j _ (hq j)).1
      simp only [hαdef, mem_Icc] at hi hj
      have hgap : h ≤ (q i).1 - (q j).1 ∨ h ≤ (q j).1 - (q i).1 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
        · have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
          right; linarith [mul_le_mul_of_nonneg_right this hh.le]
        · have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hlt
          left; linarith [mul_le_mul_of_nonneg_right this hh.le]
      have hx : h ^ 2 ≤ ((q i).1 - (q j).1) ^ 2 := by
        rcases hgap with hg | hg
        · exact pow_le_pow_left₀ hh.le hg 2
        · rw [← neg_sub, neg_sq]; exact pow_le_pow_left₀ hh.le hg 2
      simp only [sqDist, one_mul]
      linarith [sq_nonneg ((q i).2 - (q j).2)]
    have hsmall : 3 * r * (6 * r * δ / h ^ 2) < h := by
      rw [show 3 * r * (6 * r * δ / h ^ 2) = 18 * r ^ 2 * δ / h ^ 2 by ring,
        div_lt_iff₀ (by positivity)]
      calc 18 * r ^ 2 * δ ≤ 18 * r ^ 2 * (h ^ 3 / (36 * r ^ 2)) := by gcongr
        _ = h ^ 3 / 2 := by field_simp; ring
        _ < h * h ^ 2 := by nlinarith [pow_pos hh 3]
    refine ⟨convexIndependent_of_add_const (-z) ?_, ?_⟩
    · simpa [sub_eq_add_neg] using convexIndependent_of_sep hr hδ hδr hh hq' hsep hsmall
    · calc hullAreaIn (C \ eucBall z r) q ≤ volume (convexHull ℝ (range q) \ eucBall z r) :=
            measure_mono fun p hp => ⟨hp.1, hp.2.2⟩
        _ = volume (convexHull ℝ (range fun i => q i - z) \ eucBall 0 r) :=
            volume_convexHull_diff_eucBall_sub q z r
        _ ≤ ENNReal.ofReal (k * Real.pi * (3 * r * (6 * r * δ / h ^ 2)) ^ 2) :=
            volume_convexHull_diff_ball_le hr hδ hδr hh hq' hsep
        _ = ENNReal.ofReal (c₂ * δ ^ 2) := by congr 1; rw [hc₂]; ring

/-! ### The hole probability over a box -/

/-- `emptyProbIn K k N ≥ (∏ area (Q j)) · b` if all `q ∈ ∏ Q j` (with `Q j ⊆ K`) are in convex
position and satisfy `b ≤ (1 - area (conv q ∩ K))^N`. -/
theorem emptyProbIn_ge_box {K : Set (ℝ × ℝ)} {k N : ℕ} {Q : Fin k → Set (ℝ × ℝ)}
    (hQm : ∀ j, MeasurableSet (Q j)) (hQK : ∀ j, Q j ⊆ K) {b : ℝ≥0∞}
    (hb : ∀ q : Fin k → ℝ × ℝ, (∀ j, q j ∈ Q j) →
      ConvexIndependent ℝ q ∧ b ≤ (1 - hullAreaIn K q) ^ N) :
    (∏ j, volume (Q j)) * b ≤ emptyProbIn K k N := by
  have hm : MeasurableSet (Set.pi univ Q) := MeasurableSet.univ_pi hQm
  have hpi : ptLaw K k (Set.pi univ Q) = ∏ j, volume (Q j) := by
    rw [ptLaw_def, Measure.pi_pi]
    exact Finset.prod_congr rfl fun j _ => by
      rw [Measure.restrict_apply (hQm j), inter_eq_left.2 (hQK j)]
  calc (∏ j, volume (Q j)) * b = ∫⁻ q, (Set.pi univ Q).indicator (fun _ => b) q ∂ptLaw K k := by
        rw [lintegral_indicator_const hm, hpi, mul_comm]
    _ ≤ emptyProbIn K k N := by
        rw [emptyProbIn]
        refine lintegral_mono fun q => ?_
        by_cases hq : q ∈ Set.pi univ Q
        · have hq' := hb q fun j => hq j (mem_univ j)
          rw [indicator_of_mem hq, indicator_of_mem (show q ∈ ciSet (Fin k) from hq'.1)]
          exact hq'.2
        · rw [indicator_of_notMem hq]
          exact bot_le

/-! ### The real inequality -/

/-- With `δ = δ* / √n` and `c₂ δ*² ≤ 1/2`:
`(δ* h / k)^k / (2 k!) · n^{k/2} ≤ binom(n, k) (δ h)^k (1 - c₂ δ²)^(n-k)` for `n ≥ k ≥ 1`. -/
lemma real_bound_khole {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) {h c₂ δs : ℝ} (hh : 0 < h)
    (hc₂ : 0 ≤ c₂) (hδs : 0 < δs) (hsmall : c₂ * δs ^ 2 ≤ 1 / 2) :
    (δs * h / k) ^ k / (2 * k.factorial) * (n : ℝ) ^ ((k : ℝ) / 2) ≤
      n.choose k * (δs / √n * h) ^ k * (1 - c₂ * (δs / √n) ^ 2) ^ (n - k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hs2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hrpow : (n : ℝ) ^ ((k : ℝ) / 2) = √(n : ℝ) ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1; ring
  -- `binom(n, k) ≥ (n / k)^k / k!`
  have hchoose : ((n : ℝ) / k) ^ k / k.factorial ≤ n.choose k := by
    refine le_trans ?_ (Nat.pow_le_choose k n)
    have hcast : ((n + 1 - k : ℕ) : ℝ) = n + 1 - k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    gcongr
    rw [hcast, div_le_iff₀ hk0]
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hn
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  -- `(1 - c₂ δ²)^(n-k) ≥ 1/2` (Bernoulli)
  have hpow : 1 / 2 ≤ (1 - c₂ * (δs / √n) ^ 2) ^ (n - k) := by
    have hx : c₂ * (δs / √(n : ℝ)) ^ 2 = c₂ * δs ^ 2 / n := by rw [div_pow, hs2]; ring
    have hx0 : 0 ≤ c₂ * δs ^ 2 / n := by positivity
    have hnk : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
    have hxle : c₂ * δs ^ 2 / n ≤ 1 / 2 :=
      (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ n by omega))).trans hsmall
    have hB := one_add_mul_le_pow (a := -(c₂ * δs ^ 2 / n)) (by linarith) (n - k)
    have hNx : ((n - k : ℕ) : ℝ) * (c₂ * δs ^ 2 / n) ≤ c₂ * δs ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hn0]
      nlinarith [mul_nonneg hc₂ (sq_nonneg δs)]
    rw [hx, ← sub_eq_add_neg] at *
    nlinarith
  calc (δs * h / k) ^ k / (2 * k.factorial) * (n : ℝ) ^ ((k : ℝ) / 2)
        = ((n : ℝ) / k) ^ k / k.factorial * (δs / √n * h) ^ k * (1 / 2) := by
          rw [hrpow]
          generalize √(n : ℝ) = s at hs hs2 ⊢
          rw [← hs2]
          have hs0 : s ≠ 0 := hs.ne'
          have key : s ^ 2 / k * (δs / s * h) = s * (δs * h / k) := by field_simp
          calc _ = (s ^ 2 / k * (δs / s * h)) ^ k / k.factorial * (1 / 2) := by rw [key]; ring
            _ = _ := by ring
    _ ≤ n.choose k * (δs / √n * h) ^ k * (1 - c₂ * (δs / √n) ^ 2) ^ (n - k) := by
          gcongr

/-! ### The proposition on k-holes near a hole -/

/-- The proposition on k-holes near a hole: if the circle `∂U` meets the interior of `C`, then
`EH_k(n) ≥ c n^{k/2}` for `K = C \ U`, all `k ≥ 3` and `n ≥ k`. -/
theorem exists_EH_ge_khole {C : Set (ℝ × ℝ)} (_hC : Convex ℝ C) (hCc : IsCompact C)
    {z : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hK1 : volume (C \ eucBall z r) = 1)
    (hmeet : ∃ p ∈ interior C, sqDist 1 p z = r ^ 2) {k : ℕ} (hk : 3 ≤ k) :
    ∃ c > 0, ∀ n ≥ k, ENNReal.ofReal (c * (n : ℝ) ^ ((k : ℝ) / 2)) ≤ EH (C \ eucBall z r) n k := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨h, hh, c₂, hc₂, δ₀, hδ₀, hQ⟩ := exists_arcRegions hr hmeet hk1
  set δs := min δ₀ (min 1 (1 / (2 * c₂ + 2))) with hδsdef
  have hδs : 0 < δs := by positivity
  have hδs1 : δs ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδsc : δs ≤ 1 / (2 * c₂ + 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : c₂ * δs ^ 2 ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδsc
    nlinarith [mul_nonneg hc₂ hδs.le]
  refine ⟨(δs * h / k) ^ k / (2 * k.factorial), by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (show 1 ≤ n by omega))
  set δ := δs / √(n : ℝ) with hδdef
  have hδ : 0 < δ := by positivity
  have hδle : δ ≤ δs := div_le_self hδs.le hs1
  obtain ⟨Q, hQm, hQK, hQvol, hQq⟩ := hQ δ hδ (hδle.trans (min_le_left _ _))
  have hx1 : c₂ * δ ^ 2 ≤ 1 := by
    have : c₂ * δ ^ 2 ≤ c₂ * δs ^ 2 := by gcongr
    linarith
  have hKm : MeasurableSet (C \ eucBall z r) :=
    hCc.isClosed.measurableSet.diff
      (isOpen_lt (by unfold sqDist; fun_prop) continuous_const).measurableSet
  -- the box bound
  have hbox := emptyProbIn_ge_box (N := n - k) hQm hQK
    (b := ENNReal.ofReal ((1 - c₂ * δ ^ 2) ^ (n - k))) fun q hq => by
      obtain ⟨hci, harea⟩ := hQq q hq
      refine ⟨hci, ?_⟩
      rw [ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_sub _ (by positivity),
        ENNReal.ofReal_one]
      gcongr
  rw [EH_eq_choose_mul_in hKm hK1]
  calc ENNReal.ofReal ((δs * h / k) ^ k / (2 * k.factorial) * (n : ℝ) ^ ((k : ℝ) / 2))
        ≤ ENNReal.ofReal (n.choose k * (δ * h) ^ k * (1 - c₂ * δ ^ 2) ^ (n - k)) :=
          ENNReal.ofReal_le_ofReal (real_bound_khole hk1 hn hh hc₂ hδs hsmall)
    _ = n.choose k * ((∏ j, volume (Q j)) * ENNReal.ofReal ((1 - c₂ * δ ^ 2) ^ (n - k))) := by
          simp only [hQvol, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity), mul_assoc]
    _ ≤ n.choose k * emptyProbIn (C \ eucBall z r) k (n - k) := by gcongr

end KHoles
