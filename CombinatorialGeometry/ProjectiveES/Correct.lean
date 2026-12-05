/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ProjectiveES.Algorithm
import ProjectiveES.Succ

/-!
# Correctness of the projective counting algorithm

For a point configuration `v` in `ℝP²` in general position (`GenPos v`) and `3 ≤ k`:

* `projCount_eq`: `projCount (vchi v) k` is the number of projective `k`-gons;
* `projCountEmpty_eq`: `projCountEmpty (vchi v) k` is the number of projective `k`-holes;
* the incremental evaluations agree (`projCountInc_eq`, `projCountEmptyInc_eq`).

Proof. In one edge chart (`edgeCount_spec`), the chart is realized by real points `Q`
(`exists_edgeChart`) on which the oracle `chartOracle` agrees with `ConvexCount.realOracle Q`
(orientations and "above the lowest point `s`"). By `ConvexCount`, the recursion with first edge
`s t` counts the fans with lowest point `s` starting with `t` (`sum_first_edge`), i.e. the
`k`-sets containing `s, t` with no point in a triangle of three others (`card_fans_edge`); and in
the chart a point lies in a triangle iff it lies in the projective triangle
(`inPTri_iff_inTriangle`). Summing over all charts counts each polygon `k` times
(`sum_edgeSets`).
-/

namespace ProjectiveES

open OrderTypes Finset ConvexCount ErdosSzekeres

variable {n : ℕ}

/-! ### Oracle-level facts -/

section Oracle

variable {O O' : Oracle n} {s : Fin n}

theorem g_congr (hpos : O.pos = O'.pos) (hab : ∀ p, O.above s p = O'.above s p) (m : ℕ)
    (p q : Fin n) : O.g s m p q = O'.g s m p q := by
  induction m generalizing p q with
  | zero => rfl
  | succ m ih =>
    simp only [Oracle.g]
    refine sum_congr rfl fun r _ => ?_
    have hn : O.next s p q r = O'.next s p q r := by simp only [Oracle.next, hpos, hab]
    rw [hn, ih]

theorem emptyTri_congr (hpos : O.pos = O'.pos) : O.emptyTri = O'.emptyTri := by
  funext s p q; simp only [Oracle.emptyTri, hpos]

theorem gEmpty_congr (hpos : O.pos = O'.pos) (hab : ∀ p, O.above s p = O'.above s p) (m : ℕ)
    (p q : Fin n) : O.gEmpty s m p q = O'.gEmpty s m p q := by
  induction m generalizing p q with
  | zero => simp only [Oracle.gEmpty]; rw [emptyTri_congr hpos]
  | succ m ih =>
    simp only [Oracle.gEmpty]
    have hn : ∀ r, O.next s p q r = O'.next s p q r := fun r => by
      simp only [Oracle.next, hpos, hab]
    rw [emptyTri_congr hpos, sum_congr rfl fun r _ => by rw [hn r, ih]]

theorem first_congr (hpos : O.pos = O'.pos) (hab : ∀ p, O.above s p = O'.above s p)
    (p q : Fin n) : O.first s p q = O'.first s p q := by
  simp only [Oracle.first, hpos, hab]

theorem before_congr (hpos : O.pos = O'.pos) : O.before = O'.before := by
  funext q x y; cases x <;> cases y <;> simp only [Oracle.before, hpos]

theorem around_congr (hpos : O.pos = O'.pos) (hab : ∀ p, O.above s p = O'.above s p) :
    O.around s = O'.around s := by
  funext q
  have hP : O.validP s q = O'.validP s q := by funext p; simp only [Oracle.validP, hpos, hab]
  have hR : O.validR s q = O'.validR s q := by funext r; simp only [Oracle.validR, hpos, hab]
  simp only [Oracle.around, hP, hR, before_congr hpos]

theorem emptyTab_congr (hpos : O.pos = O'.pos) : O.emptyTab s = O'.emptyTab s := by
  simp only [Oracle.emptyTab, emptyTri_congr hpos]

/-- The recursion with the first edge fixed to `s t` counts the fans starting with `t`. -/
theorem sum_first_edge (O : Oracle n) (s t : Fin n) (m : ℕ) :
    ∑ q, (if O.first s t q then O.g s m t q else 0) =
      ((O.fans s m).filter fun L => L.head? = some t).card := by
  have e : (O.fans s m).filter (fun L => L.head? = some t) =
      (univ.filter fun q => O.first s t q = true).biUnion (O.chains s m t) := by
    ext L
    simp only [mem_filter, Oracle.mem_fans, mem_biUnion, mem_univ, true_and, Oracle.mem_chains]
    constructor
    · rintro ⟨⟨p, q, r, rfl, hr, hf, hc⟩, hh⟩
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      exact ⟨q, hf, r, rfl, hr, hc⟩
    · rintro ⟨q, hf, r, rfl, hr, hc⟩
      exact ⟨⟨t, q, r, rfl, hr, hf, hc⟩, rfl⟩
  rw [e, card_biUnion, sum_filter]
  · refine sum_congr rfl fun q _ => ?_
    split_ifs <;> simp [Oracle.card_chains]
  · intro q _ q' _ hqq'
    refine disjoint_left.2 fun L h h' => hqq' ?_
    obtain ⟨r, rfl, -⟩ := O.mem_chains.1 h
    obtain ⟨r', e', -⟩ := O.mem_chains.1 h'
    simp only [List.cons.injEq] at e'
    exact e'.2.1

/-- The same for empty polygons. -/
theorem sum_first_edge_empty (O : Oracle n) (s t : Fin n) (m : ℕ) :
    ∑ q, (if O.first s t q then O.gEmpty s m t q else 0) =
      ((O.fans s m).filter fun L => L.head? = some t ∧ O.emptyChain s L = true).card := by
  have e : (O.fans s m).filter (fun L => L.head? = some t ∧ O.emptyChain s L = true) =
      (univ.filter fun q => O.first s t q = true).biUnion
        fun q => (O.chains s m t q).filter fun L => O.emptyChain s L = true := by
    ext L
    simp only [mem_filter, Oracle.mem_fans, mem_biUnion, mem_univ, true_and, Oracle.mem_chains]
    constructor
    · rintro ⟨⟨p, q, r, rfl, hr, hf, hc⟩, hh, he⟩
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      exact ⟨q, hf, ⟨r, rfl, hr, hc⟩, he⟩
    · rintro ⟨q, hf, ⟨r, rfl, hr, hc⟩, he⟩
      exact ⟨⟨t, q, r, rfl, hr, hf, hc⟩, rfl, he⟩
  rw [e, card_biUnion, sum_filter]
  · refine sum_congr rfl fun q _ => ?_
    split_ifs <;> simp [Oracle.card_chains_filter]
  · intro q _ q' _ hqq'
    refine disjoint_left.2 fun L h h' => hqq' ?_
    obtain ⟨r, rfl, -⟩ := O.mem_chains.1 (mem_filter.1 h).1
    obtain ⟨r', e', -⟩ := O.mem_chains.1 (mem_filter.1 h').1
    simp only [List.cons.injEq] at e'
    exact e'.2.1

end Oracle

/-! ### Fans with a fixed first edge -/

section Fans

variable {Q : Fin n → ℝ × ℝ}

/-- No point of `G` lies in a triangle of three other points of `G`. -/
def NoInTri (Q : Fin n → ℝ × ℝ) (G : Finset (Fin n)) : Prop :=
  ∀ i ∈ G, ∀ j ∈ G, ∀ k ∈ G, ∀ l ∈ G, l ≠ i → l ≠ j → l ≠ k →
    ¬ InTriangle (Q i) (Q j) (Q k) (Q l)

/-- No other point lies in a triangle of three points of `G`. -/
def EmptyTri (Q : Fin n → ℝ × ℝ) (G : Finset (Fin n)) : Prop :=
  ∀ q, q ∉ G → ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, a ≠ b → a ≠ c → b ≠ c →
    ¬ InTriangle (Q a) (Q b) (Q c) (Q q)

theorem ne_of_det3_pos {a b c : Fin n} (h : 0 < det3 (Q a) (Q b) (Q c)) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp only [det3_eq] at h <;> nlinarith

theorem noInTri_of_convexIndependent {G : Finset (Fin n)}
    (h : ConvexIndependent ℝ (fun x : G => Q x)) : NoInTri Q G :=
  fun i hi j hj k hk l hl hli hlj hlk =>
    not_inTriangle_of_convexIndependent h (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (k := ⟨k, hk⟩)
      (m := ⟨l, hl⟩) (fun e => hli (congrArg Subtype.val e))
      (fun e => hlj (congrArg Subtype.val e)) (fun e => hlk (congrArg Subtype.val e))

/-- A fan polygon is empty if no other point lies in a triangle of three of its vertices. -/
theorem emptyChain_of_emptyTri (hQ : Nondegenerate Q) {s : Fin n} {m : ℕ} {L : List (Fin n)}
    (hL : L ∈ (realOracle Q).fans s m) (hemp : EmptyTri Q (insert s L.toFinset)) :
    (realOracle Q).emptyChain s L = true := by
  refine (emptyChain_iff_hole hQ hL).2 fun j hj hx => ?_
  obtain ⟨i, hi, h1, h2, h3⟩ := exists_fan_triangle hQ hL hj hx
  obtain ⟨-, -, hpw, -⟩ := fan_props hL
  have hD := List.pairwise_iff_getElem.1 hpw i (i + 1) (by omega) hi (by omega)
  obtain ⟨d1, d2, d3⟩ := ne_of_det3_pos hD
  exact hemp j hj s (mem_insert_self _ _) _
    (mem_insert_of_mem (List.mem_toFinset.2 (List.getElem_mem _))) _
    (mem_insert_of_mem (List.mem_toFinset.2 (List.getElem_mem _))) d1 d2 d3
    ⟨mul_pos hD h1, mul_pos hD h2, mul_pos hD h3⟩

variable {s t : Fin n}

theorem head_eq_of_mem (hleft : ∀ p, p ≠ s → p ≠ t → 0 < det3 (Q s) (Q t) (Q p)) {m : ℕ}
    {L : List (Fin n)} (hL : L ∈ (realOracle Q).fans s m) (ht : t ∈ L) : L.head? = some t := by
  obtain ⟨p, q, r, rfl, -, hf, -⟩ := (realOracle Q).mem_fans.1 hL
  obtain ⟨-, -, hpw, -⟩ := fan_props hL
  simp only [List.head?_cons, Option.some.injEq]
  by_contra hpt
  have htail : t ∈ q :: r := by
    rcases List.mem_cons.1 ht with h | h
    · exact absurd h.symm hpt
    · exact h
  have h1 : 0 < det3 (Q s) (Q p) (Q t) := (List.pairwise_cons.1 hpw).1 t htail
  have hps : p ≠ s := fun e => by
    have := (realOracle_first.1 hf).1; rw [e] at this; exact lt_irrefl _ this
  have h2 := hleft p hps hpt
  rw [det3_swap23] at h2
  linarith

variable (hQ : Nondegenerate Q) (hlow : ∀ p, p ≠ s → key (Q s) < key (Q p))
  (hleft : ∀ p, p ≠ s → p ≠ t → 0 < det3 (Q s) (Q t) (Q p)) (hts : t ≠ s)
include hQ hlow hleft hts

open Classical in
/-- In a point set in which `s` is the lowest point and all other points lie to the left of
`s → t`, the fans with lowest point `s` starting with `t` correspond to the `(m + 3)`-sets
containing `s, t` with no point in a triangle of three others. -/
theorem card_fans_edge (m : ℕ) :
    (((realOracle Q).fans s m).filter fun L => L.head? = some t).card =
      (univ.filter fun G : Finset (Fin n) =>
        G.card = m + 3 ∧ s ∈ G ∧ t ∈ G ∧ NoInTri Q G).card := by
  refine card_nbij (fun L => insert s L.toFinset) ?_ ?_ ?_
  · intro L hL
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hL ⊢
    obtain ⟨hL, hh⟩ := hL
    obtain ⟨hc, hci, -⟩ := fan_spec hL
    refine ⟨hc, mem_insert_self _ _, ?_, noInTri_of_convexIndependent hci⟩
    exact mem_insert_of_mem (List.mem_toFinset.2 (List.mem_of_mem_head? hh))
  · intro L₁ h₁ L₂ h₂ h
    exact fan_inj (mem_filter.1 h₁).1 (mem_filter.1 h₂).1 h
  · intro G hG
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hG
    obtain ⟨hc, hs, ht, hno⟩ := hG
    obtain ⟨L, hL, rfl⟩ := exists_fan_of_not_inTriangle hQ hc hno
      ⟨hs, fun p _ hps => hlow p hps⟩
    have htL : t ∈ L := by
      rcases mem_insert.1 ht with h | h
      · exact absurd h hts
      · exact List.mem_toFinset.1 h
    exact ⟨L, by simpa using ⟨hL, head_eq_of_mem hleft hL htL⟩, rfl⟩

open Classical in
/-- The same for empty polygons. -/
theorem card_fans_edge_empty (m : ℕ) :
    (((realOracle Q).fans s m).filter fun L =>
        L.head? = some t ∧ (realOracle Q).emptyChain s L = true).card =
      (univ.filter fun G : Finset (Fin n) => G.card = m + 3 ∧ s ∈ G ∧ t ∈ G ∧ NoInTri Q G ∧
        EmptyTri Q G).card := by
  refine card_nbij (fun L => insert s L.toFinset) ?_ ?_ ?_
  · intro L hL
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hL ⊢
    obtain ⟨hL, hh, he⟩ := hL
    obtain ⟨hc, hci, -⟩ := fan_spec hL
    refine ⟨hc, mem_insert_self _ _, ?_, noInTri_of_convexIndependent hci, ?_⟩
    · exact mem_insert_of_mem (List.mem_toFinset.2 (List.mem_of_mem_head? hh))
    · intro q hq a ha b hb c hc' _ _ _ htri
      refine (emptyChain_iff_hole hQ hL).1 he q hq
        (convexHull_mono ?_ (mem_convexHull_of_inTriangle htri))
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨a, ha, rfl⟩
      · exact ⟨b, hb, rfl⟩
      · exact ⟨c, hc', rfl⟩
  · intro L₁ h₁ L₂ h₂ h
    exact fan_inj (mem_filter.1 h₁).1 (mem_filter.1 h₂).1 h
  · intro G hG
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hG
    obtain ⟨hc, hs, ht, hno, hemp⟩ := hG
    obtain ⟨L, hL, rfl⟩ := exists_fan_of_not_inTriangle hQ hc hno
      ⟨hs, fun p _ hps => hlow p hps⟩
    have htL : t ∈ L := by
      rcases mem_insert.1 ht with h | h
      · exact absurd h hts
      · exact List.mem_toFinset.1 h
    have he := emptyChain_of_emptyTri hQ hL hemp
    exact ⟨L, by simpa using ⟨hL, head_eq_of_mem hleft hL htL, he⟩, rfl⟩

end Fans

/-! ### Triangles in a chart -/

/-- For points of the plane, a point lies in the projective triangle (w.r.t. the orientation of
the points) iff it lies in the triangle. -/
theorem inPTri_iff_inTriangle {Q : Fin n → ℝ × ℝ} {a b c d : Fin n}
    (h0 : det3 (Q a) (Q b) (Q d) ≠ 0) :
    InPTri (chirotope Q) a b c d ↔ InTriangle (Q a) (Q b) (Q c) (Q d) := by
  have hsum : det3 (Q a) (Q b) (Q d) + det3 (Q b) (Q c) (Q d) + det3 (Q c) (Q a) (Q d) =
      det3 (Q a) (Q b) (Q c) := by simp only [det3_eq]; ring
  simp only [InPTri, chirotope, orient, InTriangle]
  constructor
  · rintro ⟨h12, h23⟩
    rcases lt_or_gt_of_ne h0 with hn | hp
    · have hx2 : det3 (Q b) (Q c) (Q d) < 0 := sign_eq_neg_one_iff.1 (h12 ▸ sign_neg hn)
      have hx3 : det3 (Q c) (Q a) (Q d) < 0 :=
        sign_eq_neg_one_iff.1 (h23 ▸ h12 ▸ sign_neg hn)
      have hD : det3 (Q a) (Q b) (Q c) < 0 := by linarith
      exact ⟨mul_pos_of_neg_of_neg hD hn, mul_pos_of_neg_of_neg hD hx2,
        mul_pos_of_neg_of_neg hD hx3⟩
    · have hx2 : 0 < det3 (Q b) (Q c) (Q d) := sign_eq_one_iff.1 (h12 ▸ sign_pos hp)
      have hx3 : 0 < det3 (Q c) (Q a) (Q d) := sign_eq_one_iff.1 (h23 ▸ h12 ▸ sign_pos hp)
      have hD : 0 < det3 (Q a) (Q b) (Q c) := by linarith
      exact ⟨mul_pos hD hp, mul_pos hD hx2, mul_pos hD hx3⟩
  · rintro ⟨h1, h2, h3⟩
    rcases lt_trichotomy (det3 (Q a) (Q b) (Q c)) 0 with hD | hD | hD
    · rw [sign_neg (neg_of_mul_pos_right h1 hD.le), sign_neg (neg_of_mul_pos_right h2 hD.le),
        sign_neg (neg_of_mul_pos_right h3 hD.le)]
      exact ⟨rfl, rfl⟩
    · rw [hD, zero_mul] at h1; exact absurd h1 (lt_irrefl _)
    · rw [sign_pos (pos_of_mul_pos_right h1 hD.le), sign_pos (pos_of_mul_pos_right h2 hD.le),
        sign_pos (pos_of_mul_pos_right h3 hD.le)]
      exact ⟨rfl, rfl⟩

theorem distinct_of_inTriangle {Q : Fin n → ℝ × ℝ} {i j k l : Fin n}
    (h : InTriangle (Q i) (Q j) (Q k) (Q l)) : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨h1, -, -⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp only [det3_eq] at h1 <;> nlinarith

/-- In a chart realizing the reorientation `N`, the projective gons are the sets with no point in
a triangle of three others. -/
theorem isPGon_iff_noInTri {χ : Chirotope n} {Q : Fin n → ℝ × ℝ} (hQ : Nondegenerate Q)
    {N : Finset (Fin n)} (hQχ : chirotope Q = reorient χ N) (G : Finset (Fin n)) :
    IsPGon χ G N ↔ NoInTri Q G := by
  have hnd : ∀ a b d, a ≠ b → a ≠ d → b ≠ d → det3 (Q a) (Q b) (Q d) ≠ 0 :=
    fun a b d hab had hbd h => hQ a b d hab had hbd (by simp [orient, h])
  unfold IsPGon NoInTri
  rw [← hQχ]
  constructor
  · intro h i hi j hj k hk l hl hli hlj hlk htri
    obtain ⟨hij, hik, hjk⟩ := distinct_of_inTriangle htri
    exact h i hi j hj k hk l hl hij hik hjk hli hlj hlk
      ((inPTri_iff_inTriangle (hnd i j l hij (Ne.symm hli) (Ne.symm hlj))).2 htri)
  · intro h a ha b hb c hc d hd hab hac hbc hda hdb hdc hp
    exact h a ha b hb c hc d hd hda hdb hdc
      ((inPTri_iff_inTriangle (hnd a b d hab (Ne.symm hda) (Ne.symm hdb))).1 hp)

theorem isPHole_iff {χ : Chirotope n} {Q : Fin n → ℝ × ℝ} (hQ : Nondegenerate Q)
    {N : Finset (Fin n)} (hQχ : chirotope Q = reorient χ N) (G : Finset (Fin n)) :
    IsPHole χ G N ↔ NoInTri Q G ∧ EmptyTri Q G := by
  have hnd : ∀ a b d, a ≠ b → a ≠ d → b ≠ d → det3 (Q a) (Q b) (Q d) ≠ 0 :=
    fun a b d hab had hbd h => hQ a b d hab had hbd (by simp [orient, h])
  unfold IsPHole
  rw [isPGon_iff_noInTri hQ hQχ]
  refine and_congr Iff.rfl ?_
  unfold EmptyTri
  rw [← hQχ]
  refine forall_congr' fun q => forall_congr' fun hq => forall₂_congr fun a ha =>
    forall₂_congr fun b hb => forall₂_congr fun c hc => forall_congr' fun hab =>
      forall_congr' fun _ => forall_congr' fun _ => ?_
  have hqa : a ≠ q := fun e => hq (e ▸ ha)
  have hqb : b ≠ q := fun e => hq (e ▸ hb)
  rw [inPTri_iff_inTriangle (hnd a b q hab hqa hqb)]

/-! ### One edge chart -/

variable {v : Fin n → Fin 3 → ℝ}

theorem csg_eq {χ : Chirotope n} (hχ : Uniform χ) {s t : Fin n} (hst : s ≠ t) (τ : Bool)
    (i : Fin n) : csg χ s t τ i = sg (chartN χ s t τ) i := by
  unfold csg
  split_ifs with h1 h2
  · rw [h1, sg_chartN_s]
  · rw [h2, sg_chartN_t χ hst]
  · exact (sg_chartN τ h1 h2 (hχ.ne_zero s t i hst (Ne.symm h1) (Ne.symm h2))).symm

theorem chartOracle_pos {χ : Chirotope n} (hχ : Uniform χ) {s t : Fin n} (hst : s ≠ t)
    (τ : Bool) (a b c : Fin n) : (chartOracle χ s t τ).pos a b c =
      decide (reorient χ (chartN χ s t τ) a b c = 1) := by
  show decide (csg χ s t τ a * csg χ s t τ b * csg χ s t τ c * χ a b c = 1) = _
  rw [csg_eq hχ hst τ a, csg_eq hχ hst τ b, csg_eq hχ hst τ c]
  rfl

/-- Without a third point there is nothing to count. -/
theorem chartOracle_first_of_no_third {χ : Chirotope n} (hχ : Uniform χ) {s t : Fin n}
    (hst : s ≠ t) (τ : Bool) (h3 : ¬ ∃ r, r ≠ s ∧ r ≠ t) (q : Fin n) :
    (chartOracle χ s t τ).first s t q = false := by
  simp only [Oracle.first, chartOracle_pos hχ hst, Bool.and_eq_false_iff]
  right
  simp only [decide_eq_false_iff_not]
  intro h
  by_cases hqs : q = s
  · rw [hqs, (hχ.reorient _).eq_zero_13] at h; exact absurd h (by decide)
  by_cases hqt : q = t
  · rw [hqt, (hχ.reorient _).eq_zero_23] at h; exact absurd h (by decide)
  exact h3 ⟨q, hqs, hqt⟩

theorem edgeSets_eq_empty_of_no_third {χ : Chirotope n}
    {Φ : Finset (Fin n) → Finset (Fin n) → Prop} [∀ G N, Decidable (Φ G N)] {s t : Fin n}
    (τ : Bool) (h3 : ¬ ∃ r, r ≠ s ∧ r ≠ t) {k : ℕ} (hk : 3 ≤ k) : edgeSets χ Φ k s t τ = ∅ := by
  refine eq_empty_of_forall_notMem fun G hG => h3 ?_
  obtain ⟨hc, hs, ht, -⟩ := (mem_filter.1 hG).2
  by_contra h
  push Not at h
  have : G ⊆ {s, t} := fun x hx => by
    by_cases hxs : x = s
    · simp [hxs]
    · simp [h x hxs]
  have := card_le_card this
  have := card_le_two (a := s) (b := t)
  omega

theorem sum_first_eq_zero {χ : Chirotope n} (hχ : Uniform χ) {s t : Fin n} (hst : s ≠ t)
    (τ : Bool) (h3 : ¬ ∃ r, r ≠ s ∧ r ≠ t) (f : Fin n → ℕ) :
    ∑ q, (if (chartOracle χ s t τ).first s t q then f q else 0) = 0 :=
  sum_eq_zero fun q _ => by simp [chartOracle_first_of_no_third hχ hst τ h3 q]

/-- **One edge chart**: the counts in the chart `(s, t, τ)` are the numbers of projective
`k`-gons and `k`-holes containing `s, t` that are convex in the chart, and the incremental
evaluation agrees with the tabulated one. -/
theorem edgeCount_spec (hv : GenPos v) {s t : Fin n} (hst : s ≠ t) (τ : Bool) {k : ℕ}
    (hk : 3 ≤ k) :
    edgeCount (vchi v) k s t τ = (edgeSets (vchi v) (IsPGon (vchi v)) k s t τ).card ∧
    edgeCountEmpty (vchi v) k s t τ = (edgeSets (vchi v) (IsPHole (vchi v)) k s t τ).card ∧
    edgeCountInc (vchi v) k s t τ = edgeCount (vchi v) k s t τ ∧
    edgeCountEmptyInc (vchi v) k s t τ = edgeCountEmpty (vchi v) k s t τ := by
  classical
  have hχ := uniform_vchi hv
  set χ := vchi v
  set O := chartOracle χ s t τ
  by_cases h3 : ∃ r, r ≠ s ∧ r ≠ t
  swap
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [edgeCount, edgeCountEmpty, edgeCountInc, edgeCountEmptyInc,
        sum_first_eq_zero hχ hst τ h3, edgeSets_eq_empty_of_no_third τ h3 hk, card_empty]
  obtain ⟨r, hrs, hrt⟩ := h3
  obtain ⟨C, hC, hf, hlow⟩ := exists_edgeChart hv hst hrs hrt τ
  set N := chartN χ s t τ
  set Q : Fin n → ℝ × ℝ := fun i => C.pt (v i)
  set R := realOracle Q
  have hQχ : chirotope Q = reorient χ N := chirotope_pt hC hf
  have hQ : Nondegenerate Q := fun a b c hab hac hbc => by
    have := congrFun (congrFun (congrFun hQχ a) b) c
    simp only [chirotope] at this
    rw [this]
    exact (hχ.reorient N).ne_zero a b c hab hac hbc
  have hleft : ∀ p, p ≠ s → p ≠ t → 0 < det3 (Q s) (Q t) (Q p) := fun p hps hpt => by
    have := congrFun (congrFun (congrFun hQχ s) t) p
    simp only [chirotope, orient] at this
    rw [reorient_chartN hχ hst τ hps hpt] at this
    exact sign_eq_one_iff.1 this
  have hpos : O.pos = R.pos := by
    funext a b c
    rw [chartOracle_pos hχ hst]
    have := congrFun (congrFun (congrFun hQχ a) b) c
    simp only [chirotope, orient] at this
    exact decide_eq_decide.2 ⟨fun h => sign_eq_one_iff.1 (this.trans h),
      fun h => this.symm.trans (sign_pos h)⟩
  have hab : ∀ p, O.above s p = R.above s p := fun p => by
    show decide (p ≠ s) = decide (key (Q s) < key (Q p))
    by_cases hps : p = s
    · rw [hps]; exact decide_eq_decide.2 ⟨fun h => absurd rfl h, fun h => absurd h (lt_irrefl _)⟩
    · exact decide_eq_decide.2 ⟨fun _ => hlow p hps, fun _ => hps⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hm : m + 3 - 3 = m := by omega
  -- the tabulated counts
  have e1 : edgeCount χ (m + 3) s t τ = ∑ q, (if R.first s t q then R.g s m t q else 0) := by
    simp only [edgeCount, hm, Oracle.get_table]
    exact sum_congr rfl fun q _ => by rw [first_congr hpos hab, g_congr hpos hab]
  have e2 : edgeCountEmpty χ (m + 3) s t τ =
      ∑ q, (if R.first s t q then R.gEmpty s m t q else 0) := by
    simp only [edgeCountEmpty, hm, Oracle.get_tableEmpty]
    exact sum_congr rfl fun q _ => by rw [first_congr hpos hab, gEmpty_congr hpos hab]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, sum_first_edge, card_fans_edge hQ hlow hleft (Ne.symm hst)]
    congr 1
    refine filter_congr fun G _ => ?_
    rw [isPGon_iff_noInTri hQ hQχ]
  · rw [e2, sum_first_edge_empty, card_fans_edge_empty hQ hlow hleft (Ne.symm hst)]
    congr 1
    refine filter_congr fun G _ => ?_
    rw [isPHole_iff hQ hQχ]
  · rw [e1]
    simp only [edgeCountInc, hm]
    rw [show (chartOracle χ s t τ).around s = R.around s from around_congr hpos hab]
    refine sum_congr rfl fun q _ => ?_
    rw [first_congr hpos hab]
    split_ifs with hfq
    · exact get_incTable hQ s m t q hfq
    · rfl
  · rw [e2]
    simp only [edgeCountEmptyInc, hm]
    rw [show (chartOracle χ s t τ).around s = R.around s from around_congr hpos hab,
      show (chartOracle χ s t τ).emptyTab s = R.emptyTab s from emptyTab_congr hpos]
    refine sum_congr rfl fun q _ => ?_
    rw [first_congr hpos hab]
    split_ifs with hfq
    · exact get_incTableEmpty hQ s m t q hfq
    · rfl

/-! ### Main theorems -/

theorem sumCharts_congr {e e' : Fin n → Fin n → Bool → ℕ}
    (h : ∀ s t τ, s ≠ t → e s t τ = e' s t τ) : sumCharts e = sumCharts e' := by
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  split_ifs with hst
  · rfl
  · rw [h s t false hst, h s t true hst]

/-- **Theorem 9 (projective k-gons).** For points of `ℝP²` in general position and `3 ≤ k`, the
algorithm counts the projective `k`-gons. -/
theorem projCount_eq (hv : GenPos v) {k : ℕ} (hk : 3 ≤ k) :
    projCount (vchi v) k = (pgons (vchi v) k).card := by
  unfold projCount
  rw [sumCharts_congr fun s t τ hst => (edgeCount_spec hv hst τ hk).1]
  unfold sumCharts
  rw [sum_edgeSets (uniform_vchi hv) (admissible_isPGon (vchi v)) (by omega)]
  exact Nat.mul_div_cancel_left _ (by omega)

/-- **Theorem 9 (projective k-holes).** For points of `ℝP²` in general position and `3 ≤ k`, the
algorithm counts the projective `k`-holes. -/
theorem projCountEmpty_eq (hv : GenPos v) {k : ℕ} (hk : 3 ≤ k) :
    projCountEmpty (vchi v) k = (pholes (vchi v) k).card := by
  unfold projCountEmpty
  rw [sumCharts_congr fun s t τ hst => (edgeCount_spec hv hst τ hk).2.1]
  unfold sumCharts
  rw [sum_edgeSets (uniform_vchi hv) (admissible_isPHole (vchi v)) (by omega)]
  exact Nat.mul_div_cancel_left _ (by omega)

theorem projCountInc_eq (hv : GenPos v) {k : ℕ} (hk : 3 ≤ k) :
    projCountInc (vchi v) k = (pgons (vchi v) k).card := by
  rw [← projCount_eq hv hk]
  unfold projCountInc projCount
  rw [sumCharts_congr fun s t τ hst => (edgeCount_spec hv hst τ hk).2.2.1]

theorem projCountEmptyInc_eq (hv : GenPos v) {k : ℕ} (hk : 3 ≤ k) :
    projCountEmptyInc (vchi v) k = (pholes (vchi v) k).card := by
  rw [← projCountEmpty_eq hv hk]
  unfold projCountEmptyInc projCountEmpty
  rw [sumCharts_congr fun s t τ hst => (edgeCount_spec hv hst τ hk).2.2.2]

end ProjectiveES
