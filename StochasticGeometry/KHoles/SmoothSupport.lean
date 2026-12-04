/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ChordBasic

/-!
# Smooth bodies via the support function

For Section "Smooth bodies" of the follow-up paper on holes in random point sets (in preparation).
Formalisation choice: a smooth convex body is `K = bodyOf f = {p | ∀ φ, ⟨p, u_φ⟩ ≤ f φ}` with `f` of
class `C²`, `2π`-periodic and radius of curvature `ρ = f + f'' > 0` (`SmoothSupport f`, `rhoS f`).

* Calculus: `SmoothSupport.differentiable`, `differentiable_deriv`, `continuous_rhoS`,
  `periodic_rhoS`.
* ODE comparison (`sturm_nonneg`): if `h(φ) = h'(φ) = 0` and `h'' + h ≥ 0` between `φ` and `ψ`,
  `|ψ - φ| ≤ π`, then `h(ψ) ≥ 0` (via `V(τ) = h'(τ) sin(ψ-τ) + h(τ) cos(ψ-τ)`,
  `V' = (h''+h)(τ) sin(ψ-τ)`; this is the variation-of-constants formula
  `h(ψ) = ∫_φ^ψ sin(ψ-τ)(h''+h)(τ) dτ` in differentiated form).
* The gap `supGap f φ α = f(φ+α) - f(φ) cos α - f'(φ) sin α = f(φ+α) - ⟨x(φ), u_{φ+α}⟩` satisfies
  `supGap'' + supGap = ρ`, hence `c(1 - cos α) ≤ supGap ≤ C(1 - cos α)` if `c ≤ ρ ≤ C` (locally:
  `le_gap`, `gap_le`; globally by periodicity: `le_gap_global`, `gap_le_global`). This is the
  support-function form of Blaschke's rolling theorem.
* The body: `convex_bodyOf`, `isCompact_bodyOf`, the boundary point
  `x(φ) = f(φ) u_φ + f'(φ) u_φ^⊥` lies in `K` (`bdryPt_mem`), `suppN_bodyOf`
  (`suppN K θ = f(θ + π/2)`), membership in the chord coordinates of direction `θ`
  (`mem_bodyOf_rot`, `mem_bodyOf_depth`).
* `exists_rhoS_bounds` (`0 < ρ₋ ≤ ρ ≤ ρ₊`), `continuous_rhoS_shift`, and
  `integral_rhoS_shift`: `∫_{(-π,π)} ρ(θ+π/2)^{2/3} dθ = ap(K)`.
-/

open MeasureTheory Set Real Filter Topology

namespace KHoles

variable {f : ℝ → ℝ}

namespace SmoothSupport

lemma differentiable (hs : SmoothSupport f) : Differentiable ℝ f :=
  hs.contDiff.differentiable (by norm_num)

lemma contDiff_deriv (hs : SmoothSupport f) : ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv (n := 1)).mp hs.contDiff |>.2.2

lemma differentiable_deriv (hs : SmoothSupport f) : Differentiable ℝ (deriv f) :=
  hs.contDiff_deriv.differentiable (by norm_num)

lemma continuous_deriv2 (hs : SmoothSupport f) : Continuous (deriv (deriv f)) :=
  hs.contDiff_deriv.continuous_deriv le_rfl

lemma continuous_rhoS (hs : SmoothSupport f) : Continuous (rhoS f) :=
  hs.contDiff.continuous.add hs.continuous_deriv2

end SmoothSupport

private lemma periodic_deriv_of {g : ℝ → ℝ} {c : ℝ} (h : Function.Periodic g c) :
    Function.Periodic (deriv g) c := fun x => by
  rw [← deriv_comp_add_const, show (fun y => g (y + c)) = g from funext h]

/-- The radius of curvature is `2π`-periodic. -/
lemma periodic_rhoS (hs : SmoothSupport f) : Function.Periodic (rhoS f) (2 * π) := fun x => by
  simp only [rhoS, hs.periodic x, periodic_deriv_of (periodic_deriv_of hs.periodic) x]

/-- Sturm-type comparison for `h + h ≥ 0` with `h(φ) = h'(φ) = 0`, on `|ψ - φ| ≤ π`. -/
theorem sturm_nonneg {h h₁ h₂ : ℝ → ℝ} {φ ψ : ℝ} (hd : ∀ τ, HasDerivAt h (h₁ τ) τ)
    (hd₁ : ∀ τ, HasDerivAt h₁ (h₂ τ) τ) (h0 : h φ = 0) (h₁0 : h₁ φ = 0) (hψ : |ψ - φ| ≤ π)
    (hpos : ∀ τ ∈ uIcc φ ψ, 0 ≤ h₂ τ + h τ) : 0 ≤ h ψ := by
  set V : ℝ → ℝ := fun τ => h₁ τ * sin (ψ - τ) + h τ * cos (ψ - τ) with hVdef
  have hV : ∀ τ, HasDerivAt V ((h₂ τ + h τ) * sin (ψ - τ)) τ := fun τ => by
    have hsin : HasDerivAt (fun τ => sin (ψ - τ)) (-cos (ψ - τ)) τ := by
      simpa using ((hasDerivAt_id τ).const_sub ψ).sin
    have hcos : HasDerivAt (fun τ => cos (ψ - τ)) (sin (ψ - τ)) τ := by
      simpa using ((hasDerivAt_id τ).const_sub ψ).cos
    exact (((hd₁ τ).mul hsin).add ((hd τ).mul hcos)).congr_deriv (by ring)
  have hVψ : V ψ = h ψ := by simp [V]
  have hVφ : V φ = 0 := by simp [V, h0, h₁0]
  have hcont : Continuous V := continuous_iff_continuousAt.2 fun τ => (hV τ).continuousAt
  obtain ⟨hψ₁, hψ₂⟩ := abs_le.mp hψ
  rcases le_total φ ψ with hle | hle
  · have hmono : MonotoneOn V (Icc φ ψ) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc φ ψ) hcont.continuousOn
        (fun τ _ => (hV τ).hasDerivWithinAt) fun τ hτ => by
          rw [interior_Icc] at hτ
          exact mul_nonneg (hpos τ (uIcc_of_le hle ▸ Ioo_subset_Icc_self hτ))
            (sin_nonneg_of_nonneg_of_le_pi (by linarith [hτ.2]) (by linarith [hτ.1]))
    have := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    linarith
  · have hanti : AntitoneOn V (Icc ψ φ) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ψ φ) hcont.continuousOn
        (fun τ _ => (hV τ).hasDerivWithinAt) fun τ hτ => by
          rw [interior_Icc] at hτ
          exact mul_nonpos_of_nonneg_of_nonpos
            (hpos τ (uIcc_of_ge hle ▸ Ioo_subset_Icc_self hτ))
            (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hτ.1]) (by linarith [hτ.2]))
    have := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    linarith

/-- The gap `g_φ(α) = f(φ+α) - f(φ) cos α - f'(φ) sin α`. -/
noncomputable def supGap (f : ℝ → ℝ) (φ α : ℝ) : ℝ :=
  f (φ + α) - f φ * cos α - deriv f φ * sin α

private lemma hasDerivAt_cmp (hs : SmoothSupport f) (φ c ψ : ℝ) :
    HasDerivAt (fun ψ => f ψ - f φ * cos (ψ - φ) - deriv f φ * sin (ψ - φ) - c * (1 - cos (ψ - φ)))
      (deriv f ψ + f φ * sin (ψ - φ) - deriv f φ * cos (ψ - φ) - c * sin (ψ - φ)) ψ ∧
    HasDerivAt (fun ψ => deriv f ψ + f φ * sin (ψ - φ) - deriv f φ * cos (ψ - φ) - c * sin (ψ - φ))
      (deriv (deriv f) ψ + f φ * cos (ψ - φ) + deriv f φ * sin (ψ - φ) - c * cos (ψ - φ)) ψ := by
  have hc : HasDerivAt (fun ψ => cos (ψ - φ)) (-sin (ψ - φ)) ψ := by
    simpa using ((hasDerivAt_id ψ).sub_const φ).cos
  have hsn : HasDerivAt (fun ψ => sin (ψ - φ)) (cos (ψ - φ)) ψ := by
    simpa using ((hasDerivAt_id ψ).sub_const φ).sin
  constructor
  · exact ((((hs.differentiable ψ).hasDerivAt.sub (hc.const_mul (f φ))).sub
      (hsn.const_mul (deriv f φ))).sub ((hc.const_sub 1).const_mul c)).congr_deriv (by ring)
  · exact ((((hs.differentiable_deriv ψ).hasDerivAt.add (hsn.const_mul (f φ))).sub
      (hc.const_mul (deriv f φ))).sub (hsn.const_mul c)).congr_deriv (by ring)

/-- Lower comparison: `c ≤ ρ` between `φ` and `φ + α`, `|α| ≤ π` ⇒ `c (1 - cos α) ≤ g_φ(α)`. -/
theorem le_gap (hs : SmoothSupport f) {φ α c : ℝ} (hα : |α| ≤ π)
    (hc : ∀ τ ∈ uIcc φ (φ + α), c ≤ rhoS f τ) : c * (1 - cos α) ≤ supGap f φ α := by
  have := sturm_nonneg (fun ψ => (hasDerivAt_cmp hs φ c ψ).1)
    (fun ψ => (hasDerivAt_cmp hs φ c ψ).2) (φ := φ) (ψ := φ + α) (by simp) (by simp)
    (by rwa [add_sub_cancel_left]) fun τ hτ => by
      have := hc τ hτ
      rw [rhoS] at this
      linarith
  simp only [add_sub_cancel_left] at this
  rw [supGap]
  linarith

/-- Upper comparison: `ρ ≤ c` between `φ` and `φ + α`, `|α| ≤ π` ⇒ `g_φ(α) ≤ c (1 - cos α)`. -/
theorem gap_le (hs : SmoothSupport f) {φ α c : ℝ} (hα : |α| ≤ π)
    (hc : ∀ τ ∈ uIcc φ (φ + α), rhoS f τ ≤ c) : supGap f φ α ≤ c * (1 - cos α) := by
  have := sturm_nonneg (fun ψ => (hasDerivAt_cmp hs φ c ψ).1.neg)
    (fun ψ => (hasDerivAt_cmp hs φ c ψ).2.neg) (φ := φ) (ψ := φ + α) (by simp) (by simp)
    (by rwa [add_sub_cancel_left]) fun τ hτ => by
      have := hc τ hτ
      rw [rhoS] at this
      simp only [Pi.neg_apply]
      linarith
  simp only [Pi.neg_apply, add_sub_cancel_left] at this
  rw [supGap]
  linarith

/-- `α ↦ g_φ(α) - F(α)` is `2π`-periodic for `2π`-periodic `F`. -/
lemma periodic_gap_sub (hs : SmoothSupport f) (φ : ℝ) (F : ℝ → ℝ)
    (hF : Function.Periodic F (2 * π)) : Function.Periodic (fun α => supGap f φ α - F α) (2 * π) :=
  fun α => by simp only [supGap, ← add_assoc, hs.periodic _, cos_add_two_pi, sin_add_two_pi, hF α]

/-- Reduce a periodic statement to `[-π, π)`. -/
lemma exists_Ico_of_periodic {F : ℝ → ℝ} (hF : Function.Periodic F (2 * π)) (α : ℝ) :
    ∃ β ∈ Ico (-π) π, F α = F β := by
  obtain ⟨β, hβ, h⟩ := hF.exists_mem_Ico (by positivity) α (-π)
  exact ⟨β, ⟨hβ.1, by linarith [hβ.2]⟩, h⟩

/-- `c ≤ ρ` everywhere ⇒ `c (1 - cos α) ≤ g_φ(α)` for all `α` (inner rolling disk). -/
theorem le_gap_global (hs : SmoothSupport f) {c : ℝ} (hc : ∀ τ, c ≤ rhoS f τ) (φ α : ℝ) :
    c * (1 - cos α) ≤ supGap f φ α := by
  obtain ⟨β, hβ, h⟩ := exists_Ico_of_periodic (periodic_gap_sub hs φ (fun α => c * (1 - cos α))
    fun α => by simp [cos_add_two_pi]) α
  have := le_gap hs (φ := φ) (abs_le.mpr ⟨hβ.1, hβ.2.le⟩) fun τ _ => hc τ
  linarith

/-- `ρ ≤ c` everywhere ⇒ `g_φ(α) ≤ c (1 - cos α)` for all `α` (outer rolling disk). -/
theorem gap_le_global (hs : SmoothSupport f) {c : ℝ} (hc : ∀ τ, rhoS f τ ≤ c) (φ α : ℝ) :
    supGap f φ α ≤ c * (1 - cos α) := by
  obtain ⟨β, hβ, h⟩ := exists_Ico_of_periodic (periodic_gap_sub hs φ (fun α => c * (1 - cos α))
    fun α => by simp [cos_add_two_pi]) α
  have := gap_le hs (φ := φ) (abs_le.mpr ⟨hβ.1, hβ.2.le⟩) fun τ _ => hc τ
  linarith

/-- `⟨x(φ), u_ψ⟩ ≤ f(ψ)` in gap form. -/
theorem gap_nonneg (hs : SmoothSupport f) (φ α : ℝ) : 0 ≤ supGap f φ α := by
  have := le_gap_global hs (c := 0) (fun τ => (hs.pos τ).le) φ α
  simpa using this

/-- Membership in the chord coordinates of direction `θ`: `⟨rot θ (t,s), u_{θ+π/2+α}⟩ = s cos α - t
sin α`. -/
theorem mem_bodyOf_rot (θ t s : ℝ) :
    rot θ (t, s) ∈ bodyOf f ↔ ∀ α, s * cos α - t * sin α ≤ f (θ + π / 2 + α) := by
  have key : ∀ α, (rot θ (t, s)).1 * cos (θ + π / 2 + α) + (rot θ (t, s)).2 * sin (θ + π / 2 + α)
      = s * cos α - t * sin α := fun α => by
    rw [rot_apply, show θ + π / 2 + α = (θ + α) + π / 2 by ring, cos_add_pi_div_two,
      sin_add_pi_div_two, sin_add, cos_add]
    linear_combination (s * cos α - t * sin α) * sin_sq_add_cos_sq θ
  constructor
  · intro h α
    rw [← key]
    exact h _
  · intro h ψ
    have := h (ψ - (θ + π / 2))
    rwa [← key, show θ + π / 2 + (ψ - (θ + π / 2)) = ψ by ring] at this

/-- Membership in `bodyOf f`. -/
lemma mem_bodyOf {p : ℝ × ℝ} : p ∈ bodyOf f ↔ ∀ φ, p.1 * cos φ + p.2 * sin φ ≤ f φ := Iff.rfl

/-- Membership at depth `x` below the support line `⟨p, ν_θ⟩ = f(θ+π/2)`. -/
theorem mem_bodyOf_depth (θ t x : ℝ) :
    rot θ (t, f (θ + π / 2) - x) ∈ bodyOf f ↔
      ∀ α, -x * cos α - (t + deriv f (θ + π / 2)) * sin α ≤ supGap f (θ + π / 2) α := by
  rw [mem_bodyOf_rot]
  refine forall_congr' fun α => ?_
  have e : (f (θ + π / 2) - x) * cos α - t * sin α - f (θ + π / 2 + α) =
      -x * cos α - (t + deriv f (θ + π / 2)) * sin α - supGap f (θ + π / 2) α := by
    unfold supGap; ring
  constructor <;> intro h <;> linarith

/-- It suffices to check `mem_bodyOf_depth` for `α ∈ [-π, π)`. -/
theorem mem_bodyOf_depth_of_Ico (hs : SmoothSupport f) {θ t x : ℝ}
    (h : ∀ α ∈ Ico (-π) π,
      -x * cos α - (t + deriv f (θ + π / 2)) * sin α ≤ supGap f (θ + π / 2) α) :
    rot θ (t, f (θ + π / 2) - x) ∈ bodyOf f := by
  refine (mem_bodyOf_depth θ t x).2 fun α => ?_
  obtain ⟨β, hβ, hαβ⟩ := exists_Ico_of_periodic (periodic_gap_sub hs (θ + π / 2)
    (fun α => -x * cos α - (t + deriv f (θ + π / 2)) * sin α)
    fun α => by simp only [cos_add_two_pi, sin_add_two_pi]) α
  have := h β hβ
  linarith

/-- `bodyOf f` is convex (an intersection of half-planes). -/
theorem convex_bodyOf (f : ℝ → ℝ) : Convex ℝ (bodyOf f) := by
  intro p hp q hq a b ha hb hab
  rw [mem_bodyOf] at hp hq ⊢
  intro φ
  have h1 := mul_le_mul_of_nonneg_left (hp φ) ha
  have h2 := mul_le_mul_of_nonneg_left (hq φ) hb
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have e : f φ = a * f φ + b * f φ := by rw [← add_mul, hab, one_mul]
  rw [e]
  nlinarith

/-- `bodyOf f` is closed. -/
theorem isClosed_bodyOf (f : ℝ → ℝ) : IsClosed (bodyOf f) := by
  have : bodyOf f = ⋂ φ, {p : ℝ × ℝ | p.1 * cos φ + p.2 * sin φ ≤ f φ} := by
    ext p
    simp [mem_bodyOf]
  rw [this]
  exact isClosed_iInter fun φ => isClosed_le (by fun_prop) continuous_const

/-- `bodyOf f` is bounded: it lies in the box given by the support values at `0, π/2, π, -π/2`. -/
theorem bodyOf_subset_Icc (f : ℝ → ℝ) :
    bodyOf f ⊆ Icc (-f π, -f (-(π / 2))) (f 0, f (π / 2)) := by
  intro p hp
  rw [mem_bodyOf] at hp
  have h0 := hp 0
  have h1 := hp π
  have h2 := hp (π / 2)
  have h3 := hp (-(π / 2))
  simp only [cos_zero, sin_zero, cos_pi, sin_pi, cos_pi_div_two, sin_pi_div_two, cos_neg,
    sin_neg] at h0 h1 h2 h3
  exact ⟨Prod.le_def.2 ⟨by linarith, by linarith⟩, Prod.le_def.2 ⟨by linarith, by linarith⟩⟩

/-- `bodyOf f` is compact. -/
theorem isCompact_bodyOf (f : ℝ → ℝ) : IsCompact (bodyOf f) :=
  isCompact_Icc.of_isClosed_subset (isClosed_bodyOf f) (bodyOf_subset_Icc f)

/-- The boundary point `x(φ) = f(φ) u_φ + f'(φ) u_φ^⊥` with outer normal `u_φ`. -/
noncomputable def bdryPt (f : ℝ → ℝ) (φ : ℝ) : ℝ × ℝ :=
  (f φ * cos φ - deriv f φ * sin φ, f φ * sin φ + deriv f φ * cos φ)

/-- The boundary points `x(φ)` lie in `K`. -/
theorem bdryPt_mem (hs : SmoothSupport f) (φ : ℝ) : bdryPt f φ ∈ bodyOf f := by
  rw [mem_bodyOf]
  intro ψ
  have h := gap_nonneg hs φ (ψ - φ)
  rw [supGap, show φ + (ψ - φ) = ψ by ring, cos_sub, sin_sub] at h
  simp only [bdryPt]
  linarith

/-- The support value in direction `ν_θ = u_{θ+π/2}` is `f(θ + π/2)` (attained at `x(θ+π/2)`). -/
theorem suppN_bodyOf (hs : SmoothSupport f) (θ : ℝ) : suppN (bodyOf f) θ = f (θ + π / 2) := by
  refine IsGreatest.csSup_eq ⟨⟨rot θ (-deriv f (θ + π / 2), f (θ + π / 2)), ?_, ?_⟩, ?_⟩
  · have := (mem_bodyOf_depth (f := f) θ (-deriv f (θ + π / 2)) 0).2 fun α => by
      simpa using gap_nonneg hs (θ + π / 2) α
    simpa using this
  · show nCoord θ (rot θ (-deriv f (θ + π / 2), f (θ + π / 2))) = f (θ + π / 2)
    rw [nCoord_rot]
  · rintro _ ⟨p, hp, rfl⟩
    have := mem_bodyOf.1 hp (θ + π / 2)
    rw [cos_add_pi_div_two, sin_add_pi_div_two] at this
    show p.1 * -sin θ + p.2 * cos θ ≤ f (θ + π / 2)
    linarith

/-- `ρ₋ = min ρ > 0` and `ρ₊ = max ρ` exist. -/
theorem exists_rhoS_bounds (hs : SmoothSupport f) :
    ∃ m M, 0 < m ∧ ∀ φ, m ≤ rhoS f φ ∧ rhoS f φ ≤ M := by
  have hc := isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)
  have hne : (Icc (0 : ℝ) (2 * π)).Nonempty := nonempty_Icc.2 (by positivity)
  obtain ⟨a, -, ha⟩ := hc.exists_isMinOn hne hs.continuous_rhoS.continuousOn
  obtain ⟨b, -, hb⟩ := hc.exists_isMaxOn hne hs.continuous_rhoS.continuousOn
  refine ⟨rhoS f a, rhoS f b, hs.pos a, fun φ => ?_⟩
  obtain ⟨y, hy, h⟩ := (periodic_rhoS hs).exists_mem_Ico₀ (by positivity) φ
  rw [h]
  exact ⟨isMinOn_iff.1 ha y (Ico_subset_Icc_self hy), isMaxOn_iff.1 hb y (Ico_subset_Icc_self hy)⟩

/-- `θ ↦ ρ(θ + π/2)` is continuous (hence measurable). -/
theorem continuous_rhoS_shift (hs : SmoothSupport f) : Continuous fun θ => rhoS f (θ + π / 2) :=
  hs.continuous_rhoS.comp (continuous_add_const _)

/-- `∫_{(-π,π)} ρ(θ+π/2)^{2/3} dθ = ap(K)` (periodicity). -/
theorem integral_rhoS_shift (hs : SmoothSupport f) :
    ∫ θ in Ioo (-π) π, rhoS f (θ + π / 2) ^ (2 / 3 : ℝ) = affPerim f := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_comp_add_right (fun φ => rhoS f φ ^ (2 / 3 : ℝ)), affPerim]
  have hp : Function.Periodic (fun φ => rhoS f φ ^ (2 / 3 : ℝ)) (2 * π) := fun φ => by
    simp only [periodic_rhoS hs φ]
  have := hp.intervalIntegral_add_eq (-π + π / 2) 0
  rw [zero_add, show -π + π / 2 + 2 * π = π + π / 2 by ring] at this
  exact this

end KHoles
