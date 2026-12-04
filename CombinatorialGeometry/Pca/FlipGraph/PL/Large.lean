/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# FROS Theorem 1: `F_n` is `(n-2)`-connected for `n ≤ 7` and `n ≥ 24`

FROS = Y. Alves Radtke, S. Felsner, J. Obenaus, S. Roch, M. Scheucher, B. Vogtenhuber, *Flip Graph
Connectivity for Arrangements of Pseudolines and Pseudocircles*, https://arxiv.org/abs/2310.19711.

FROS Theorem 1: "For `n ≤ 7` and `n ≥ 24`, the triangle flip graph `F_n` on marked arrangements of
`n` pseudolines is `(n−2)`-connected." The case `n ≤ 7` is `thm1_le_seven`
(`Pca/FlipGraph/PL/Small.lean`); this file proves `n ≥ 24` (`thm1_ge_24`) and states the theorem
(`thm1`).

FROS section 3.2: for every arrangement `A` there are `n - 2` internally disjoint paths in `F_n`
from `A` to `n - 2` distinct shellable arrangements; shellable arrangements are vertices of the
`(n-2)`-connected graph `F_Λ` (Lemma 9 and Corollary 11, axiom `fz_balinski`), and FROS Lemma 18
gives the connectivity of `F_n`. The path `P_i` for the triangle `t_i` (from the at least `n - 2`
triangles of `A`, `felsner_kriegel`, proved in `Pca/FlipGraph/PL/FK/Main.lean`) flips `t_i` and the triangles of a compatible pair
`T_i ⊆ T` of a good set `T` (with `t_i ∈ T_i` if `t_i ∈ T`), and continues by Lemma 12 to a
shellable arrangement with the signs of `A[{t_i} ∪ T_i]` on `T`.

Deviations from FROS (see `doc/pca/flipgraph.md`): the good set `T` has `5|T| ≥ 2n`
(`exists_good`), the pairs `T_i` are chosen by Hall's theorem (`exists_pairs`), and instead of
internally disjoint paths and Lemma 18, the vertices of the paths are sorted by the triples on which
they differ from `A` (`agentSet`): the sets of different paths are disjoint, so fewer than `n - 2`
removed vertices miss one path completely (`escape`).
-/
import Pca.FlipGraph.PL.Small
import Pca.FlipGraph.PL.Mono
import Pca.FlipGraph.PL.Good
import Pca.FlipGraph.PL.Conflict
import Pca.FlipGraph.PL.Count
import Pca.FlipGraph.PL.FK.Main

open Finset Function Relation Pca.Great.Sig

namespace Pca.FlipGraph.PL

variable {n : ℕ}

lemma rtg_mono {α : Type*} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : ReflTransGen r a b) : ReflTransGen p a b := by
  induction hab with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

section Diff

/-- The triples on which `τ` differs from `σ`. -/
def diff (σ τ : Finset (Fin n) → Bool) : Finset (Finset (Fin n)) :=
  univ.filter (fun X => τ X ≠ σ X)

lemma diff_self (σ : Finset (Fin n) → Bool) : diff σ σ = ∅ := by simp [diff]

lemma diff_flipAt {σ τ : Finset (Fin n) → Bool} {X : Finset (Fin n)} (h : τ X = σ X) :
    diff σ (flipAt τ X) = insert X (diff σ τ) := by
  ext Y
  by_cases hY : Y = X
  · subst hY; simp [diff, flipAt_self, h]
  · simp [diff, flipAt_ne _ hY, hY]

lemma diff_inter_eq {σ τ τ' : Finset (Fin n) → Bool} {T : Finset (Finset (Fin n))}
    (h : ∀ X ∈ T, τ' X = τ X) : diff σ τ' ∩ T = diff σ τ ∩ T := by
  ext X
  simp only [diff, mem_inter, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rwa [← h X h2], h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rwa [h X h2], h2⟩

end Diff

section Agent

/-- The vertices of the path for the triangle `a` with the pair `Q ⊆ T`: they differ from `σ`
exactly on `{a}`, or on `{a, u}` with `a ∉ T`, `u ∈ T`, or they differ from `σ` on `T` exactly
on `Q`. -/
def agentSet (σ : Finset (Fin n) → Bool) (T : Finset (Finset (Fin n))) (a : Finset (Fin n))
    (Q : Finset (Finset (Fin n))) : Set (Sigs n) :=
  {τ | diff σ τ.1 = {a} ∨ (a ∉ T ∧ ∃ u ∈ T, diff σ τ.1 = insert u {a}) ∨ diff σ τ.1 ∩ T = Q}

lemma card_inter_le_one {D T : Finset (Finset (Fin n))} {a : Finset (Fin n)}
    (h : D = {a} ∨ (a ∉ T ∧ ∃ u ∈ T, D = insert u {a})) : (D ∩ T).card ≤ 1 := by
  rcases h with rfl | ⟨haT, u, -, rfl⟩
  · exact (card_le_card inter_subset_left).trans (card_singleton a).le
  · refine (card_le_card (t := {u}) fun x hx => ?_).trans (card_singleton u).le
    obtain ⟨hx, hxT⟩ := mem_inter.1 hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_singleton_self _
    · rw [mem_singleton] at hx; subst hx; exact absurd hxT haT

lemma early_eq {T : Finset (Finset (Fin n))} {a a' : Finset (Fin n)} {D : Finset (Finset (Fin n))}
    (h : D = {a} ∨ (a ∉ T ∧ ∃ u ∈ T, D = insert u {a}))
    (h' : D = {a'} ∨ (a' ∉ T ∧ ∃ u ∈ T, D = insert u {a'})) : a = a' := by
  rcases h with rfl | ⟨haT, u, huT, rfl⟩ <;> rcases h' with h' | ⟨haT', u', huT', h'⟩
  · exact singleton_inj.1 h'
  · have h1 : a' ∈ ({a} : Finset (Finset (Fin n))) := by rw [h']; simp
    have h2 : u' ∈ ({a} : Finset (Finset (Fin n))) := by rw [h']; simp
    rw [mem_singleton] at h1 h2
    exact absurd (h2.trans h1.symm ▸ huT') haT'
  · have h1 : a ∈ ({a'} : Finset (Finset (Fin n))) := by rw [← h']; simp
    exact mem_singleton.1 h1
  · have h1 : a ∈ insert u' ({a'} : Finset (Finset (Fin n))) := by rw [← h']; simp
    rcases mem_insert.1 h1 with h1 | h1
    · exact absurd (h1 ▸ huT') haT
    · exact mem_singleton.1 h1

/-- The vertex sets of the paths for different triangles are disjoint. -/
lemma agentSet_disjoint {σ : Finset (Fin n) → Bool} {T : Finset (Finset (Fin n))}
    {a a' : Finset (Fin n)} {Q Q' : Finset (Finset (Fin n))} (hQ : Q.card = 2)
    (hQ' : Q'.card = 2) (haa' : a ≠ a') (hQQ' : Q ≠ Q') {τ : Sigs n}
    (h : τ ∈ agentSet σ T a Q) (h' : τ ∈ agentSet σ T a' Q') : False := by
  rcases h with h | h | h <;> rcases h' with h' | h' | h'
  · exact haa' (early_eq (T := T) (Or.inl h) (Or.inl h'))
  · exact haa' (early_eq (T := T) (Or.inl h) (Or.inr h'))
  · have := card_inter_le_one (T := T) (Or.inl h); rw [h'] at this; omega
  · exact haa' (early_eq (T := T) (Or.inr h) (Or.inl h'))
  · exact haa' (early_eq (T := T) (Or.inr h) (Or.inr h'))
  · have := card_inter_le_one (Or.inr h); rw [h'] at this; omega
  · have := card_inter_le_one (T := T) (Or.inl h'); rw [h] at this; omega
  · have := card_inter_le_one (Or.inr h'); rw [h] at this; omega
  · exact hQQ' (h.symm.trans h')

lemma not_mem_agentSet {σ : Sigs n} {T : Finset (Finset (Fin n))} {a : Finset (Fin n)}
    {Q : Finset (Finset (Fin n))} (hQ : Q.card = 2) : σ ∉ agentSet σ.1 T a Q := by
  rintro (h | ⟨-, u, -, h⟩ | h) <;> rw [diff_self] at h
  · exact singleton_ne_empty a h.symm
  · exact insert_ne_empty u {a} h.symm
  · rw [← h] at hQ; simp at hQ

variable {σ : Sigs n} {T : Finset (Finset (Fin n))}

/-- From a vertex `v` that differs from `σ` on `T` exactly on `Q`, a path inside the vertex set to
a shellable signotope realized with the slopes `s` (FROS Lemma 12 and the definition of good). -/
lemma tail_to_shell (hgood : IsGood T) {a : Finset (Fin n)} {Q : Finset (Finset (Fin n))}
    {v : Sigs n} (hv : diff σ.1 v.1 ∩ T = Q) {s : Fin n → ℝ} (hs : StrictMono s) :
    ∃ w : Sigs n, w ∈ lineSigs s ∧ w ∈ agentSet σ.1 T a Q ∧
      ReflTransGen (fun x y => (flipGraph n).Adj x y ∧ y ∈ agentSet σ.1 T a Q) v w := by
  obtain ⟨p, ε, hp, hpε⟩ := hgood v.1
  let S : Sigs n := ⟨shellSig p ε, isSig_shellSig ε hp, fun X hX => by simp [shellSig, hX]⟩
  have hSh : IsShellable S.1 := isShellable_shellSig ε hp
  have hin : ∀ y : Sigs n, Between v.1 S.1 y.1 → y ∈ agentSet σ.1 T a Q := fun y hy =>
    Or.inr (Or.inr ((diff_inter_eq fun X hX => (hy X (hpε X hX).symm).trans (hpε X hX)).trans hv))
  refine ⟨S, shellable_realizes hSh hs, hin S fun _ h => rfl, ?_⟩
  exact rtg_mono (fun x y h => ⟨h.1, hin y h.2⟩) (mono_path v S hSh)

/-- **The path for one triangle** `a` with its pair `Q` (FROS section 3.2): `A → A[a] → A[a, b]`
if `a ∈ T` and `Q = {a, b}`, `A → A[a] → A[a, u] → A[a, u, v]` if `a ∉ T` and `Q = {u, v}`, then
Lemma 12 to a shellable signotope. -/
lemma agent_path (hT : ∀ t ∈ T, IsFliple σ.1 t) (hgood : IsGood T) {a : Finset (Fin n)}
    (ha : IsFliple σ.1 a) {Q : Finset (Finset (Fin n))}
    (hQ : Q ∈ compPairs (fun u v : Finset (Fin n) => (u ∩ v).card ≤ 1) T) (hin : a ∈ T → a ∈ Q)
    (hout : a ∉ T → ∀ u ∈ Q, (a ∩ u).card ≤ 1) {s : Fin n → ℝ} (hs : StrictMono s) :
    ∃ w : Sigs n, w ∈ lineSigs s ∧ w ∈ agentSet σ.1 T a Q ∧
      ReflTransGen (fun x y => (flipGraph n).Adj x y ∧ y ∈ agentSet σ.1 T a Q) σ w := by
  obtain ⟨hQ2, hQc⟩ := mem_compPairs.1 hQ
  obtain ⟨hQT, hQcard⟩ := mem_powersetCard.1 hQ2
  let v₁ := flipV σ a ha
  have d₁ : diff σ.1 v₁.1 = {a} := by
    show diff σ.1 (flipAt σ.1 a) = {a}
    rw [diff_flipAt rfl, diff_self]; rfl
  have m₁ : ∀ Q', v₁ ∈ agentSet σ.1 T a Q' := fun _ => Or.inl d₁
  by_cases haT : a ∈ T
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hQcard
    obtain ⟨b, hba, hQab, hbT, hab⟩ : ∃ b, b ≠ a ∧ ({x, y} : Finset (Finset (Fin n))) = {a, b} ∧
        b ∈ T ∧ (a ∩ b).card ≤ 1 := by
      rcases mem_insert.1 (hin haT) with rfl | h
      · exact ⟨y, Ne.symm hxy, rfl, hQT (by simp), hQc a (by simp) y (by simp) hxy⟩
      · rw [mem_singleton] at h; subst h
        exact ⟨x, hxy, pair_comm _ _, hQT (by simp), hQc a (by simp) x (by simp) (Ne.symm hxy)⟩
    rw [hQab] at hQc ⊢
    have fb := isFliple_flipAt ha (hT b hbT) hab
    let v₂ := flipV v₁ b fb
    have d₂ : diff σ.1 v₂.1 = insert b {a} := by
      show diff σ.1 (flipAt (flipAt σ.1 a) b) = insert b {a}
      rw [diff_flipAt (flipAt_ne _ hba)]; rw [← d₁]; rfl
    have hv₂ : diff σ.1 v₂.1 ∩ T = {a, b} := by
      rw [d₂]; ext X; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, -⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨Or.inr rfl, haT⟩
        · exact ⟨Or.inl rfl, hbT⟩
    obtain ⟨w, hwL, hwA, hpath⟩ := tail_to_shell (a := a) hgood hv₂ hs
    refine ⟨w, hwL, hwA, ReflTransGen.head ⟨flipV_adj σ a ha, m₁ _⟩
      (ReflTransGen.head ⟨flipV_adj v₁ b fb, Or.inr (Or.inr hv₂)⟩ hpath)⟩
  · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hQcard
    have huT : u ∈ T := hQT (by simp)
    have hvT : v ∈ T := hQT (by simp)
    have hua : u ≠ a := fun h => haT (h ▸ huT)
    have hva : v ≠ a := fun h => haT (h ▸ hvT)
    have fu := isFliple_flipAt ha (hT u huT) (hout haT u (by simp))
    have fv := isFliple_flipAt ha (hT v hvT) (hout haT v (by simp))
    have fuv := isFliple_flipAt fu fv (hQc u (by simp) v (by simp) huv)
    let v₂ := flipV v₁ u fu
    let v₃ := flipV v₂ v fuv
    have d₂ : diff σ.1 v₂.1 = insert u {a} := by
      show diff σ.1 (flipAt (flipAt σ.1 a) u) = insert u {a}
      rw [diff_flipAt (flipAt_ne _ hua)]; rw [← d₁]; rfl
    have d₃ : diff σ.1 v₃.1 = insert v (insert u {a}) := by
      show diff σ.1 (flipAt (flipAt (flipAt σ.1 a) u) v) = insert v (insert u {a})
      rw [diff_flipAt (by rw [flipAt_ne _ (Ne.symm huv), flipAt_ne _ hva])]
      rw [← d₂]; rfl
    have hv₃ : diff σ.1 v₃.1 ∩ T = {u, v} := by
      rw [d₃]; ext X; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hX⟩
        · simp
        · simp
        · exact absurd hX haT
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), huT⟩
        · exact ⟨Or.inl rfl, hvT⟩
    obtain ⟨w, hwL, hwA, hpath⟩ := tail_to_shell (a := a) hgood hv₃ hs
    refine ⟨w, hwL, hwA, ReflTransGen.head ⟨flipV_adj σ a ha, m₁ _⟩
      (ReflTransGen.head ⟨flipV_adj v₁ u fu, Or.inr (Or.inl ⟨haT, u, huT, d₂⟩)⟩
        (ReflTransGen.head ⟨flipV_adj v₂ v fuv, Or.inr (Or.inr hv₃)⟩ hpath))⟩

end Agent

/-- **Escaping a small set** (FROS section 3.2 with Lemma 18): for `n ≥ 24`, from every vertex
outside a set `U` of fewer than `n - 2` vertices there is a path avoiding `U` to a signotope
realized with the slopes `s`. -/
theorem escape (hn : 24 ≤ n) (σ : Sigs n) (U : Finset (Sigs n)) (hU : U.card < n - 2)
    {s : Fin n → ℝ} (hs : StrictMono s) :
    ∃ w : Sigs n, w ∈ lineSigs s ∧ w ∉ U ∧
      ReflTransGen (fun x y => (flipGraph n).Adj x y ∧ y ∉ U) σ w := by
  classical
  obtain ⟨T, hT, hgood, hk⟩ := exists_good σ.2.1 (by omega)
  let F : Finset (Finset (Fin n)) := univ.filter (fun t => IsFliple σ.1 t)
  obtain ⟨F', hF'card, hF'⟩ := felsner_kriegel σ.1 σ.2.1
  obtain ⟨A, hAF', hAcard⟩ := exists_subset_card_eq hF'card
  let comp : Finset (Fin n) → Finset (Fin n) → Prop := fun u v => (u ∩ v).card ≤ 1
  have hsymm : ∀ u v, comp u v → comp v u := fun u v h => by
    simpa only [comp, inter_comm] using h
  have hconf : ∀ u ∈ F, (F.filter (fun v => v ≠ u ∧ ¬ comp u v)).card ≤ 3 := by
    intro u hu
    have := card_conflicts_le σ.2.1 (mem_filter.1 hu).2 F fun v hv => (mem_filter.1 hv).2
    refine le_trans (le_of_eq ?_) this
    congr 1
    exact filter_congr fun v _ => by
      simp only [comp, not_le]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hTF : T ⊆ F := fun t ht => mem_filter.2 ⟨mem_univ _, hT t ht⟩
  have hAF : A ⊆ F := fun t ht => mem_filter.2 ⟨mem_univ _, hF' t (hAF' ht)⟩
  have hk10 : 10 ≤ T.card := by omega
  have hN : 2 * A.card ≤ T.card * (T.card - 4) := by
    have : T.card * 6 ≤ T.card * (T.card - 4) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨f, hfinj, hf⟩ := exists_pairs (comp := comp) hsymm hconf hTF hAF hk10 hN
  have hcard2 : ∀ a ∈ A, (f a).card = 2 := fun a ha =>
    (mem_powersetCard.1 (mem_compPairs.1 (hf a ha).1).1).2
  have hpath : ∀ a ∈ A, ∃ w : Sigs n, w ∈ lineSigs s ∧ w ∈ agentSet σ.1 T a (f a) ∧
      ReflTransGen (fun x y => (flipGraph n).Adj x y ∧ y ∈ agentSet σ.1 T a (f a)) σ w :=
    fun a ha => agent_path hT hgood (hF' a (hAF' ha)) (hf a ha).1 (hf a ha).2.1 (hf a ha).2.2 hs
  -- some path avoids `U`
  obtain ⟨a, ha, hfree⟩ : ∃ a ∈ A, ∀ τ ∈ agentSet σ.1 T a (f a), τ ∉ U := by
    by_contra h
    push Not at h
    choose g hg using h
    have hle : A.card ≤ U.card := by
      refine card_le_card_of_injOn (fun a => if h : a ∈ A then g a h else σ)
        (fun a ha => ?_) fun a ha a' ha' heq => ?_
      · rw [mem_coe] at ha; simp only [dif_pos ha]; exact (hg a ha).2
      · rw [mem_coe] at ha ha'
        simp only [dif_pos ha, dif_pos ha'] at heq
        by_contra hne
        exact agentSet_disjoint (hcard2 a ha) (hcard2 a' ha') hne
          (fun h => hne (hfinj ha ha' h)) (hg a ha).1 (heq ▸ (hg a' ha').1)
    omega
  obtain ⟨w, hwL, hwA, hw⟩ := hpath a ha
  exact ⟨w, hwL, hfree w hwA, rtg_mono (fun x y h => ⟨h.1, hfree y h.2⟩) hw⟩

/-- A path avoiding `U` is a path in `F_n - U`. -/
lemma reachable_of_rtg {U : Finset (Sigs n)} {x y : Sigs n} (hx : x ∉ U)
    (h : ReflTransGen (fun x y => (flipGraph n).Adj x y ∧ y ∉ U) x y) :
    ∃ hy : y ∉ U, ((flipGraph n).induce ((↑U : Set (Sigs n))ᶜ)).Reachable
      ⟨x, by rw [Set.mem_compl_iff, mem_coe]; exact hx⟩
      ⟨y, by rw [Set.mem_compl_iff, mem_coe]; exact hy⟩ := by
  induction h with
  | refl => exact ⟨hx, SimpleGraph.Reachable.refl _⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hb, hr⟩ := ih
    exact ⟨hbc.2, hr.trans (SimpleGraph.Adj.reachable (G := (flipGraph n).induce _) hbc.1)⟩

/-- **FROS Theorem 1, case `n ≥ 24`**: the triangle flip graph `F_n` is `(n - 2)`-connected. Uses
the axiom `fz_balinski` and the theorem `felsner_kriegel`. -/
theorem thm1_ge_24 (hn : 24 ≤ n) : IsKConnected (flipGraph n) (n - 2) := by
  classical
  refine ⟨sub_two_lt_card, fun U hU => ?_⟩
  let s : Fin n → ℝ := fun i => (i.val : ℝ)
  have hs : StrictMono s := fun i j h => by simpa [s] using Fin.lt_def.1 h
  obtain ⟨-, hc⟩ := fz_balinski s hs
  let U' : Finset (lineSigs s) := U.subtype (· ∈ lineSigs s)
  have hconn := hc U' (by rw [card_subtype]; exact lt_of_le_of_lt (card_filter_le _ _) hU)
  let f : ((flipGraph n).induce (lineSigs s)).induce ((↑U' : Set (lineSigs s))ᶜ) →g
      (flipGraph n).induce ((↑U : Set (Sigs n))ᶜ) :=
    ⟨fun v => ⟨v.1.1, by
      rw [Set.mem_compl_iff, mem_coe]; exact fun h => notMem_of_compl v (mem_subtype.2 h)⟩,
      fun h => h⟩
  -- every vertex outside `U` reaches a vertex of `F_Λ` outside `U`
  have reach : ∀ x : ↥((↑U : Set (Sigs n))ᶜ), ∃ w : ↥((↑U' : Set (lineSigs s))ᶜ),
      ((flipGraph n).induce ((↑U : Set (Sigs n))ᶜ)).Reachable x (f w) := by
    intro x
    obtain ⟨w, hwL, hwU, hpath⟩ := escape hn x.1 U hU hs
    obtain ⟨_, hr⟩ := reachable_of_rtg (notMem_of_compl x) hpath
    exact ⟨⟨⟨w, hwL⟩, by rw [Set.mem_compl_iff, mem_coe]; exact notMem_subtype hwU⟩, hr⟩
  obtain ⟨m, -, hmU⟩ := exists_stair_notMem U (by omega)
  have : Nonempty ↥((↑U : Set (Sigs n))ᶜ) :=
    ⟨⟨stairV m, by rw [Set.mem_compl_iff, mem_coe]; exact hmU⟩⟩
  refine (SimpleGraph.connected_iff _).2 ⟨fun x y => ?_, inferInstance⟩
  obtain ⟨wx, hx⟩ := reach x
  obtain ⟨wy, hy⟩ := reach y
  exact hx.trans (((hconn.preconnected wx wy).map f).trans hy.symm)

/-- **FROS Theorem 1**: for `n ≤ 7` and `n ≥ 24`, the triangle flip graph `F_n` on marked
arrangements of `n` pseudolines (3-signotopes) is `(n - 2)`-connected. Uses the axioms
`fz_balinski` and (through `stretchable_le_seven`, `n ≤ 7`)
`OrientedMatroids.finschi_rank3_complete`; `felsner_kriegel` (`n ≥ 24`) is proved. -/
theorem thm1 (n : ℕ) (hn : n ≤ 7 ∨ 24 ≤ n) : IsKConnected (flipGraph n) (n - 2) := by
  rcases hn with hn | hn
  · exact thm1_le_seven hn
  · exact thm1_ge_24 hn

end Pca.FlipGraph.PL
