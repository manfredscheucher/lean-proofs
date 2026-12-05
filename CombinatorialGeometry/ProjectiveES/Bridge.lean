/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ProjectiveES.Correct

/-!
# Projective gons are convex polygons in some affine chart

The paper defines: a finite set `P ⊂ ℝP²` is in *projective convex position* if it is in convex
position in some Euclidean plane `ρ ⊂ ℝP²` (`ρ` = `ℝP²` minus a line), and a projective `k`-gon
is an affine `k`-gon in such a plane (Definition 1 and the remark after it). Here (`GenPos v`,
`3 ≤ |G|`):

* `isPGon_iff_chart`: `IsPGon (vchi v) G N` iff there is a chart (`Chart`, `det ≠ 0`) in which
  the vertices are in convex position and `f` has the sign `sg N i` at `v i` (the signs select
  the cone spanned by the vectors `sg N i • v i`).
* `projConvexPosition_iff`: the paper's projective convex position.
* `isPGon_empty_iff` (points of `ℝ²`): without reorientation, a projective gon is an affine convex
  polygon, `ConvexIndependent`.
* `isPGon_chains`: the two chains `G \ N` and `N` of a projective gon of points of `ℝ²` are in
  (affine) convex position (for `∅ ≠ N ≠ G` these are the two chains of the paper's double
  chain).
-/

namespace ProjectiveES

open OrderTypes Finset ConvexCount ErdosSzekeres

variable {n : ℕ}

/-- In general position, a set of at least three points with no point in a triangle of three
others is in convex position (via the fan of its lowest point). -/
theorem convexIndependent_of_noInTri {Q : Fin n → ℝ × ℝ} (hQ : Nondegenerate Q)
    {G : Finset (Fin n)} (hG : 3 ≤ G.card) (hno : NoInTri Q G) :
    ConvexIndependent ℝ (fun i : G => Q i) := by
  have hinj : ∀ a ∈ G, ∀ b ∈ G, Q a = Q b → a = b := by
    intro a ha b hb hab
    by_contra hne
    obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ G, c ≠ a ∧ c ≠ b := by
      by_contra h
      push Not at h
      have : G ⊆ {a, b} := fun x hx => by
        by_cases hxa : x = a
        · simp [hxa]
        · simp [h x hx hxa]
      have := card_le_card this
      have := card_le_two (a := a) (b := b)
      omega
    exact hQ a b c hne (Ne.symm hca) (Ne.symm hcb) (by simp [orient, hab, det3_eq])
  obtain ⟨s, hs, -⟩ := existsUnique_lowest (P := Q) (card_pos.1 (by omega)) hinj
  obtain ⟨m, hm⟩ : ∃ m, G.card = m + 3 := ⟨G.card - 3, by omega⟩
  obtain ⟨L, hL, hLG⟩ := exists_fan_of_not_inTriangle hQ hm hno hs
  subst hLG
  exact (fan_spec hL).2.1

/-- **Affine case**: for points of the plane in general position, the projective gons without
reorientation are the sets in convex position. -/
theorem isPGon_empty_iff {P : Fin n → ℝ × ℝ} (hP : Nondegenerate P) {G : Finset (Fin n)}
    (hG : 3 ≤ G.card) : IsPGon (chirotope P) G ∅ ↔ ConvexIndependent ℝ (fun i : G => P i) := by
  have e : chirotope P = reorient (chirotope P) ∅ := by
    funext a b c; simp [reorient, sg]
  rw [isPGon_iff_noInTri hP e]
  exact ⟨convexIndependent_of_noInTri hP hG, noInTri_of_convexIndependent⟩

theorem IsPGon.mono {χ : Chirotope n} {G G' N : Finset (Fin n)} (h : IsPGon χ G N)
    (hG' : G' ⊆ G) : IsPGon χ G' N :=
  fun a ha b hb c hc d hd => h a (hG' ha) b (hG' hb) c (hG' hc) d (hG' hd)

/-- The two chains of a projective gon carry no reorientation: they are projective gons with
`N = ∅` (for points of `ℝ²`: affine convex polygons). -/
theorem isPGon_chains {χ : Chirotope n} {G N : Finset (Fin n)} (h : IsPGon χ G N) :
    IsPGon χ (G \ N) ∅ ∧ IsPGon χ (G ∩ N) ∅ := by
  refine ⟨(isPGon_congr (e := 1) rfl fun x hx => ?_).2 (h.mono sdiff_subset),
    (isPGon_congr (e := -1) rfl fun x hx => ?_).2 (h.mono inter_subset_left)⟩
  · simp [sg, (mem_sdiff.1 hx).2]
  · simp [sg, (mem_inter.1 hx).2]

variable {v : Fin n → Fin 3 → ℝ}

/-- The chart with `f, X, Y` negated has the same points and the opposite signs. -/
def Chart.neg (C : Chart) : Chart := ⟨-C.f, -C.X, -C.Y⟩

theorem Chart.neg_pt (C : Chart) (x : Fin 3 → ℝ) : C.neg.pt x = C.pt x := by
  simp only [Chart.pt, Chart.neg, dot, Pi.neg_apply]
  congr 1 <;> rw [← neg_div_neg_eq] <;> ring_nf

theorem Chart.neg_det (C : Chart) : C.neg.det = -C.det := by
  simp only [Chart.det, Chart.neg, vdet, Pi.neg_apply]; ring

theorem Chart.dot_neg (C : Chart) (x : Fin 3 → ℝ) : dot C.neg.f x = -dot C.f x := by
  simp only [Chart.neg, dot, Pi.neg_apply]; ring

theorem signType_mul_self_ne {e : SignType} (he : e * e = 1) : e ≠ 0 := by
  rintro rfl; exact absurd he (by decide)

/-- `InPTri` is invariant under a global sign. -/
theorem inPTri_mul {ψ ψ' : Chirotope n} {e : SignType} (he : e * e = 1) {a b c d : Fin n}
    (h1 : ψ' a b d = e * ψ a b d) (h2 : ψ' b c d = e * ψ b c d) (h3 : ψ' c a d = e * ψ c a d) :
    InPTri ψ' a b c d ↔ InPTri ψ a b c d := by
  have canc : ∀ x y : SignType, e * x = e * y ↔ x = y := fun x y =>
    ⟨fun h => calc x = e * e * x := by rw [he, one_mul]
      _ = e * (e * y) := by rw [mul_assoc, h]
      _ = y := by rw [← mul_assoc, he, one_mul], fun h => h ▸ rfl⟩
  simp only [InPTri, h1, h2, h3, canc]

theorem sign_dot_neg_sdiff {C : Chart} {G N : Finset (Fin n)}
    (hf : ∀ i ∈ G, SignType.sign (dot C.f (v i)) = sg (G \ N) i) :
    ∀ i ∈ G, SignType.sign (dot C.neg.f (v i)) = sg N i := fun i hi => by
  rw [Chart.dot_neg, Left.sign_neg, hf i hi, sg_sdiff hi]
  generalize sg N i = x; cases x <;> rfl

/-- The edge chart of a vertex `s ∉ N` of a projective gon and its successor: `s` is the lowest
point, `f` has the signs `N` on `G`, and the chart points realize a reorientation that agrees
with `N` on `G`. -/
theorem exists_chart_of_isPGon (hv : GenPos v) {G N : Finset (Fin n)} (hG : 3 ≤ G.card)
    (h : IsPGon (vchi v) G N) {s : Fin n} (hs : s ∈ G) (hsN : s ∉ N) :
    ∃ C : Chart, 0 < C.det ∧ (∀ i ∈ G, SignType.sign (dot C.f (v i)) = sg N i) ∧
      Nondegenerate (fun i => C.pt (v i)) ∧ ∃ N', chirotope (fun i => C.pt (v i)) =
        reorient (vchi v) N' ∧ (∀ i ∈ G, sg N' i = 1 * sg N i) ∧
        ∀ p, p ≠ s → key (C.pt (v s)) < key (C.pt (v p)) := by
  have hχ := uniform_vchi hv
  obtain ⟨t0, ht0, ht0s⟩ := exists_mem_ne (by omega : 1 < G.card) s
  obtain ⟨t, ht⟩ := exists_isSucc hχ h hs ⟨t0, ht0, ht0s⟩
  obtain ⟨r, hr, hrs, hrt⟩ : ∃ r ∈ G, r ≠ s ∧ r ≠ t := by
    by_contra hno
    push Not at hno
    have : G ⊆ {s, t} := fun x hx => by
      by_cases hxs : x = s
      · simp [hxs]
      · simp [hno x hx hxs]
    have := card_le_card this
    have := card_le_two (a := s) (b := t)
    omega
  obtain ⟨C, hC, hf, hlow⟩ := exists_edgeChart hv (Ne.symm ht.2.1) hrs hrt (decide (t ∈ N))
  have hsg := sg_chartN_of_isSucc hχ hsN ht
  have hQχ := chirotope_pt hC hf
  refine ⟨C, hC, fun i hi => by rw [hf, hsg i hi, one_mul], fun a b c hab hac hbc => ?_,
    _, hQχ, hsg, hlow⟩
  have := congrFun (congrFun (congrFun hQχ a) b) c
  simp only [chirotope] at this
  rw [this]
  exact (hχ.reorient _).ne_zero a b c hab hac hbc

/-- **Definition 1 (projective gon) via charts.** For points of `ℝP²` in general position and at
least three vertices: `(G, N)` is a projective gon iff in some affine chart the points of `G` are
in convex position, with `f` of sign `sg N i` at `v i`. -/
theorem isPGon_iff_chart (hv : GenPos v) {G N : Finset (Fin n)} (hG : 3 ≤ G.card) :
    IsPGon (vchi v) G N ↔ ∃ C : Chart, C.det ≠ 0 ∧
      (∀ i ∈ G, SignType.sign (dot C.f (v i)) = sg N i) ∧
      ConvexIndependent ℝ (fun i : G => C.pt (v i)) := by
  have hχ := uniform_vchi hv
  constructor
  · intro h
    -- it suffices to treat `s ∉ N` for one vertex `s`
    suffices key : ∀ N, IsPGon (vchi v) G N → ∀ s ∈ G, s ∉ N → ∃ C : Chart, 0 < C.det ∧
        (∀ i ∈ G, SignType.sign (dot C.f (v i)) = sg N i) ∧
        ConvexIndependent ℝ (fun i : G => C.pt (v i)) by
      obtain ⟨s, hs⟩ := card_pos.1 (by omega : 0 < G.card)
      by_cases hsN : s ∈ N
      · obtain ⟨C, hC, hf, hci⟩ := key (G \ N) (isPGon_sdiff_iff.2 h) s hs
          (fun h' => (mem_sdiff.1 h').2 hsN)
        refine ⟨C.neg, by rw [Chart.neg_det]; linarith, sign_dot_neg_sdiff hf, ?_⟩
        simpa only [Chart.neg_pt] using hci
      · obtain ⟨C, hC, hf, hci⟩ := key N h s hs hsN
        exact ⟨C, hC.ne', hf, hci⟩
    intro N h s hs hsN
    obtain ⟨C, hC, hf, hQ, N', hQχ, hsg, -⟩ := exists_chart_of_isPGon hv hG h hs hsN
    refine ⟨C, hC, hf, convexIndependent_of_noInTri hQ hG ?_⟩
    exact (isPGon_iff_noInTri hQ hQχ G).1 ((isPGon_congr (e := 1) rfl hsg).2 h)
  · rintro ⟨C, hC, hf, hci⟩
    set Q : Fin n → ℝ × ℝ := fun i => C.pt (v i)
    have hne : ∀ i ∈ G, dot C.f (v i) ≠ 0 := fun i hi h0 => by
      have := hf i hi; rw [h0, sign_zero] at this; exact sg_ne_zero N i this.symm
    set e := SignType.sign C.det
    have he : e * e = 1 := signType_mul_self (by simpa [e] using hC)
    -- orientations of the chart points of `G`
    have hor : ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
        chirotope Q a b c = e * reorient (vchi v) N a b c := fun a ha b hb c hc => by
      simp only [chirotope, orient, Q, reorient, vchi]
      rw [C.sign_det3_pt (hne a ha) (hne b hb) (hne c hc), hf a ha, hf b hb, hf c hc]
    have hno : NoInTri Q G := noInTri_of_convexIndependent (Q := Q) hci
    intro a ha b hb c hc d hd hab hac hbc hda hdb hdc hp
    have hp' : InPTri (chirotope Q) a b c d :=
      (inPTri_mul he (hor a ha b hb d hd) (hor b hb c hc d hd) (hor c hc a ha d hd)).2 hp
    have h0 : det3 (Q a) (Q b) (Q d) ≠ 0 := by
      intro h0
      have := hor a ha b hb d hd
      simp only [chirotope, orient, h0, sign_zero] at this
      exact (mul_ne_zero (by simpa [e] using hC)
        ((hχ.reorient N).ne_zero a b d hab (Ne.symm hda) (Ne.symm hdb))) this.symm
    exact hno a ha b hb c hc d hd hda hdb hdc ((inPTri_iff_inTriangle h0).1 hp')

theorem cramer_dot (f u w z x : Fin 3 → ℝ) :
    vdet u w z * dot f x = vdet x w z * dot f u + vdet u x z * dot f w + vdet u w x * dot f z := by
  simp only [vdet, dot]; ring

/-- A point in a projective triangle `a b c` is not on the line at infinity of a chart in which
`a, b, c` (with their signs) lie (Cramer's rule). -/
theorem dot_ne_zero_of_inPTri (hv : GenPos v) {N : Finset (Fin n)} {f : Fin 3 → ℝ}
    {a b c q : Fin n} (hab : a ≠ b) (hqa : q ≠ a) (hqb : q ≠ b)
    (ha : SignType.sign (dot f (v a)) = sg N a)
    (hb : SignType.sign (dot f (v b)) = sg N b) (hc : SignType.sign (dot f (v c)) = sg N c)
    (hp : InPTri (reorient (vchi v) N) a b c q) : dot f (v q) ≠ 0 := by
  set w : Fin n → Fin 3 → ℝ := fun i => ((sg N i : SignType) : ℝ) • v i
  have hw : ∀ i, SignType.sign (dot f (v i)) = sg N i → 0 < dot f (w i) := fun i hi => by
    simp only [w, dot_smul]
    refine sign_eq_one_iff.1 ?_
    rw [sign_mul, sign_sg_cast, hi, sg_mul_self]
  have hsw : ∀ i j, reorient (vchi v) N i j q =
      sg N q * SignType.sign (vdet (w i) (w j) (v q)) := fun i j => by
    have e : vdet (w i) (w j) (v q) = ((sg N i : SignType) : ℝ) * ((sg N j : SignType) : ℝ) *
        vdet (v i) (v j) (v q) := by
      simpa [w] using vdet_smul ((sg N i : SignType) : ℝ) ((sg N j : SignType) : ℝ) 1
        (v i) (v j) (v q)
    rw [e, sign_mul, sign_mul, sign_sg_cast, sign_sg_cast]
    simp only [reorient, vchi]; ac_rfl
  have canc : ∀ x y : SignType, sg N q * x = sg N q * y → x = y := fun x y h => by
    calc x = sg N q * sg N q * x := by rw [sg_mul_self, one_mul]
      _ = sg N q * (sg N q * y) := by rw [mul_assoc, h]
      _ = y := by rw [← mul_assoc, sg_mul_self, one_mul]
  obtain ⟨h12, h23⟩ := hp
  rw [hsw, hsw] at h12
  rw [hsw, hsw] at h23
  have e12 := canc _ _ h12
  have e23 := canc _ _ h23
  have h3 : vdet (w a) (w b) (v q) ≠ 0 := by
    simp only [w]
    rw [show v q = (1 : ℝ) • v q by simp, vdet_smul]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) one_ne_zero) (hv a b q hab (Ne.symm hqa)
      (Ne.symm hqb)) <;> unfold sg <;> split_ifs <;> norm_num
  have key := cramer_dot f (w a) (w b) (w c) (v q)
  rw [← vdet_rot (v q) (w b) (w c), show vdet (w a) (v q) (w c) = vdet (w c) (w a) (v q) by
    rw [vdet_rot, vdet_rot]] at key
  have fa := hw a ha
  have fb := hw b hb
  have fc := hw c hc
  intro h0
  rw [h0, mul_zero] at key
  rcases lt_or_gt_of_ne h3 with hn | hp
  · have s3 := sign_neg hn
    have y1 : vdet (w b) (w c) (v q) < 0 := sign_eq_neg_one_iff.1 (e12 ▸ s3)
    have y2 : vdet (w c) (w a) (v q) < 0 := sign_eq_neg_one_iff.1 (e23 ▸ e12 ▸ s3)
    nlinarith [mul_pos_of_neg_of_neg y1 (neg_neg_of_pos fa), mul_pos fa fb]
  · have s3 := sign_pos hp
    have y1 : 0 < vdet (w b) (w c) (v q) := sign_eq_one_iff.1 (e12 ▸ s3)
    have y2 : 0 < vdet (w c) (w a) (v q) := sign_eq_one_iff.1 (e23 ▸ e12 ▸ s3)
    nlinarith [mul_pos y1 fa, mul_pos y2 fb, mul_pos hp fc]

/-- **Definition 2 (projective hole) via charts.** For points of `ℝP²` in general position and at
least three vertices: `(G, N)` is a projective hole iff in some affine chart (with signs `N` on
`G`) the points of `G` are in convex position and no other point of the chart lies in their
convex hull. -/
theorem isPHole_iff_chart (hv : GenPos v) {G N : Finset (Fin n)} (hG : 3 ≤ G.card) :
    IsPHole (vchi v) G N ↔ ∃ C : Chart, C.det ≠ 0 ∧
      (∀ i ∈ G, SignType.sign (dot C.f (v i)) = sg N i) ∧
      ConvexIndependent ℝ (fun i : G => C.pt (v i)) ∧
      ∀ q, q ∉ G → dot C.f (v q) ≠ 0 →
        C.pt (v q) ∉ convexHull ℝ ((fun i => C.pt (v i)) '' (G : Set (Fin n))) := by
  have hχ := uniform_vchi hv
  constructor
  · intro h
    suffices key : ∀ N, IsPHole (vchi v) G N → ∀ s ∈ G, s ∉ N → ∃ C : Chart, 0 < C.det ∧
        (∀ i ∈ G, SignType.sign (dot C.f (v i)) = sg N i) ∧
        ConvexIndependent ℝ (fun i : G => C.pt (v i)) ∧
        ∀ q, q ∉ G → C.pt (v q) ∉ convexHull ℝ ((fun i => C.pt (v i)) '' (G : Set (Fin n))) by
      obtain ⟨s, hs⟩ := card_pos.1 (by omega : 0 < G.card)
      by_cases hsN : s ∈ N
      · obtain ⟨C, hC, hf, hci, hemp⟩ := key (G \ N) (isPHole_sdiff_iff.2 h) s hs
          (fun h' => (mem_sdiff.1 h').2 hsN)
        refine ⟨C.neg, by rw [Chart.neg_det]; linarith, sign_dot_neg_sdiff hf, ?_,
          fun q hq _ => ?_⟩
        · simpa only [Chart.neg_pt] using hci
        · simpa only [Chart.neg_pt] using hemp q hq
      · obtain ⟨C, hC, hf, hci, hemp⟩ := key N h s hs hsN
        exact ⟨C, hC.ne', hf, hci, fun q hq _ => hemp q hq⟩
    intro N h s hs hsN
    obtain ⟨C, hC, hf, hQ, N', hQχ, hsg, hlow⟩ := exists_chart_of_isPGon hv hG h.1 hs hsN
    obtain ⟨hno, hemp⟩ := (isPHole_iff hQ hQχ G).1 ((isPHole_congr (e := 1) rfl hsg).2 h)
    obtain ⟨m, hm⟩ : ∃ m, G.card = m + 3 := ⟨G.card - 3, by omega⟩
    obtain ⟨L, hL, rfl⟩ := exists_fan_of_not_inTriangle hQ hm hno ⟨hs, fun p _ hps => hlow p hps⟩
    refine ⟨C, hC, hf, (fan_spec hL).2.1, fun q hq => ?_⟩
    exact (emptyChain_iff_hole hQ hL).1 (emptyChain_of_emptyTri hQ hL hemp) q hq
  · rintro ⟨C, hC, hf, hci, hemp⟩
    refine ⟨(isPGon_iff_chart hv hG).2 ⟨C, hC, hf, hci⟩, ?_⟩
    intro q hq a ha b hb c hc hab _ _ hp
    have hqa : q ≠ a := fun e => hq (e ▸ ha)
    have hqb : q ≠ b := fun e => hq (e ▸ hb)
    have hfq := dot_ne_zero_of_inPTri hv hab hqa hqb (hf a ha) (hf b hb) (hf c hc) hp
    set Q : Fin n → ℝ × ℝ := fun i => C.pt (v i)
    have hne : ∀ i ∈ G, dot C.f (v i) ≠ 0 := fun i hi h0 => by
      have := hf i hi; rw [h0, sign_zero] at this; exact sg_ne_zero N i this.symm
    set e := SignType.sign C.det * SignType.sign (dot C.f (v q)) * sg N q
    have he : e * e = 1 := signType_mul_self (mul_ne_zero (mul_ne_zero (by simpa using hC)
      (by simpa using hfq)) (sg_ne_zero N q))
    have hor : ∀ x ∈ G, ∀ y ∈ G, chirotope Q x y q = e * reorient (vchi v) N x y q :=
      fun x hx y hy => by
        simp only [chirotope, orient, Q, reorient, vchi, e]
        rw [C.sign_det3_pt (hne x hx) (hne y hy) hfq, hf x hx, hf y hy]
        calc SignType.sign C.det * (sg N x * sg N y * SignType.sign (dot C.f (v q)) *
              SignType.sign (vdet (v x) (v y) (v q)))
            = SignType.sign C.det * SignType.sign (dot C.f (v q)) * (sg N q * sg N q) *
              (sg N x * sg N y * SignType.sign (vdet (v x) (v y) (v q))) := by
              rw [sg_mul_self, mul_one]; ac_rfl
          _ = _ := by ac_rfl
    have hp' : InPTri (chirotope Q) a b c q :=
      (inPTri_mul he (hor a ha b hb) (hor b hb c hc) (hor c hc a ha)).2 hp
    have h0 : det3 (Q a) (Q b) (Q q) ≠ 0 := by
      intro h0
      have := hor a ha b hb
      simp only [chirotope, orient, h0, sign_zero] at this
      exact (mul_ne_zero (signType_mul_self_ne he)
        ((hχ.reorient N).ne_zero a b q hab (Ne.symm hqa) (Ne.symm hqb))) this.symm
    refine hemp q hq hfq (convexHull_mono ?_ (mem_convexHull_of_inTriangle
      ((inPTri_iff_inTriangle h0).1 hp')))
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨a, ha, rfl⟩
    · exact ⟨b, hb, rfl⟩
    · exact ⟨c, hc, rfl⟩

/-- **Projective convex position** (Section 1.2): a set of at least three points of `ℝP²` in
general position is in convex position in some Euclidean plane `ρ ⊂ ℝP²` iff it is the vertex set
of a projective gon. -/
theorem projConvexPosition_iff (hv : GenPos v) {G : Finset (Fin n)} (hG : 3 ≤ G.card) :
    (∃ N, IsPGon (vchi v) G N) ↔ ∃ C : Chart, C.det ≠ 0 ∧ (∀ i ∈ G, dot C.f (v i) ≠ 0) ∧
      ConvexIndependent ℝ (fun i : G => C.pt (v i)) := by
  constructor
  · rintro ⟨N, h⟩
    obtain ⟨C, hC, hf, hci⟩ := (isPGon_iff_chart hv hG).1 h
    exact ⟨C, hC, fun i hi h0 => by
      have := hf i hi; rw [h0, sign_zero] at this; exact sg_ne_zero N i this.symm, hci⟩
  · rintro ⟨C, hC, hf, hci⟩
    classical
    refine ⟨G.filter fun i => dot C.f (v i) < 0, (isPGon_iff_chart hv hG).2 ⟨C, hC, fun i hi => ?_,
      hci⟩⟩
    rcases lt_or_gt_of_ne (hf i hi) with h | h
    · simp [sg, hi, h, sign_neg h]
    · simp [sg, hi, not_lt.2 h.le, sign_pos h]

end ProjectiveES
