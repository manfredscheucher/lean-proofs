/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# Monotone flip paths to a shellable signotope (FROS Lemma 12)

FROS = Y. Alves Radtke, S. Felsner, J. Obenaus, S. Roch, M. Scheucher, B. Vogtenhuber, *Flip Graph
Connectivity for Arrangements of Pseudolines and Pseudocircles*, https://arxiv.org/abs/2310.19711.

FROS Lemma 12: "Let `A` be an arrangement of pseudolines and let `S` be a shellable arrangement.
Then there is a path `P` from `A` to `S` in the flip graph `F_n` such that on `P` every triple of
pseudolines is flipped at most once." FROS proof: sweep the first line of the shelling sequence of
`S` to its extreme position in `A`, then recurse on `A - ℓ`.

Here (`mono_path`) every vertex `τ` of the path agrees with `S` on all triples where `σ` agrees
with `S` (`Between`): only triples on which `σ` and `S` differ are flipped, each once, towards
`S`. Instead of the recursion on `A - ℓ`, each step flips a wrong fliple found by the relative
sweeping lemma (`sweep`) for the first element `e` (in the shelling order) that lies in a wrong
triple, with `W` the elements from `e` on.
-/
import Pca.FlipGraph.PL.Sweep

open Finset Function Relation Pca.Great.Sig

namespace Pca.FlipGraph.PL

variable {n : ℕ}

/-- `τ` agrees with `S` wherever `σ` does (the vertices of a monotone path from `σ` to `S`). -/
def Between (σ S τ : Finset (Fin n) → Bool) : Prop := ∀ X, σ X = S X → τ X = S X

/-- A signotope differing from a shellable signotope `S` on some triple has a fliple on which it
differs from `S`. -/
theorem exists_wrong_fliple {τ S : Finset (Fin n) → Bool} (hτ : IsSig τ) (hS : IsShellable S)
    (hw : ∃ X : Finset (Fin n), X.card = 3 ∧ τ X ≠ S X) :
    ∃ X, IsFliple τ X ∧ τ X ≠ S X := by
  classical
  obtain ⟨p, ε, hp, hSe⟩ := hS.eq
  set wrong := (univ : Finset (Finset (Fin n))).filter (fun X => X.card = 3 ∧ τ X ≠ S X)
  set U := wrong.biUnion id
  obtain ⟨X₀, hX₀3, hX₀w⟩ := hw
  have hX₀ : X₀ ∈ wrong := by simp [wrong, hX₀3, hX₀w]
  have hUne : U.Nonempty := by
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < X₀.card)
    exact ⟨x, mem_biUnion.2 ⟨X₀, hX₀, hx⟩⟩
  obtain ⟨e, heU, hemin⟩ := exists_min_image U p hUne
  obtain ⟨X₁, hX₁, heX₁⟩ := mem_biUnion.1 heU
  obtain ⟨hX₁3, hX₁w⟩ := (mem_filter.1 hX₁).2
  set W := (univ : Finset (Fin n)).filter (fun y => p e ≤ p y)
  have first : ∀ X : Finset (Fin n), X ⊆ W → e ∈ X → ∀ y ∈ X, y ≠ e → p e < p y := by
    intro X hXW _ y hy hne
    exact lt_of_le_of_ne (mem_filter.1 (hXW hy)).2 (fun h => hne (hp h).symm)
  have ok : ∀ T : Finset (Fin n), T.card = 3 → ¬ T ⊆ W → τ T = S T := by
    intro T hT hTW
    by_contra hne
    obtain ⟨y, hyT, hyW⟩ := not_subset.1 hTW
    have hyU : y ∈ U := mem_biUnion.2 ⟨T, by simp [wrong, hT, hne], hyT⟩
    exact hyW (by simpa [W] using hemin y hyU)
  have hX₁W : X₁ ⊆ W := fun y hy => by
    simpa [W] using hemin y (mem_biUnion.2 ⟨X₁, hX₁, hy⟩)
  obtain ⟨X, hX, heX, hXW, hXw⟩ := sweep hτ (W := W) (e := e) (ε e)
    (fun x hx => ⟨ε x, fun T hT hxT hTW => by
      have hpx : p x < p e := by simpa [W] using hx
      rw [ok T hT (fun h => hx (h hxT))]
      refine hSe T hT x hxT fun y hy hne => ?_
      have := mem_filter.1 (hTW (mem_erase.2 ⟨hne, hy⟩))
      omega⟩)
    ⟨X₁, hX₁3, heX₁, hX₁W, by rwa [← hSe X₁ hX₁3 e heX₁ (first X₁ hX₁W heX₁)]⟩
  exact ⟨X, hX, by rwa [hSe X hX.1 e heX (first X hXW heX)]⟩

/-- The signotope `τ` with the sign of the 3-subset `X` changed, as a vertex of `F_n`. -/
def flipV (τ : Sigs n) (X : Finset (Fin n)) (hX : IsFliple τ.1 X) : Sigs n :=
  ⟨flipAt τ.1 X, hX.2.2, fun Y hY => by
    rw [flipAt_ne _ (fun h : Y = X => hY (h ▸ hX.1))]; exact τ.2.2 Y hY⟩

lemma flipV_adj (τ : Sigs n) (X : Finset (Fin n)) (hX : IsFliple τ.1 X) :
    (flipGraph n).Adj τ (flipV τ X hX) := ⟨X, hX.1, rfl⟩

lemma Sigs.ext_of_three {τ τ' : Sigs n} (h : ∀ X : Finset (Fin n), X.card = 3 → τ.1 X = τ'.1 X) :
    τ = τ' := by
  apply Subtype.ext
  funext X
  by_cases hX : X.card = 3
  · exact h X hX
  · rw [τ.2.2 X hX, τ'.2.2 X hX]

/-- **FROS Lemma 12** (monotone form): from every vertex `σ` of `F_n` there is a path to a shellable
vertex `S` all of whose vertices lie between `σ` and `S` (only triples on which `σ` and `S` differ
are flipped, each at most once). -/
theorem mono_path (σ S : Sigs n) (hS : IsShellable S.1) :
    ReflTransGen (fun τ τ' : Sigs n => (flipGraph n).Adj τ τ' ∧ Between σ.1 S.1 τ'.1) σ S := by
  classical
  have key : ∀ m : ℕ, ∀ τ : Sigs n, Between σ.1 S.1 τ.1 →
      ((univ : Finset (Finset (Fin n))).filter (fun X => τ.1 X ≠ S.1 X)).card ≤ m →
      ReflTransGen (fun τ τ' : Sigs n => (flipGraph n).Adj τ τ' ∧ Between σ.1 S.1 τ'.1) τ S := by
    intro m
    induction m with
    | zero =>
      intro τ _ hm
      have : τ = S := Sigs.ext_of_three fun X _ => by
        by_contra h
        have : X ∈ (univ : Finset (Finset (Fin n))).filter (fun X => τ.1 X ≠ S.1 X) := by simp [h]
        rw [card_eq_zero.1 (Nat.le_zero.1 hm)] at this
        simp at this
      rw [this]
    | succ m ih =>
      intro τ hτ hm
      by_cases hw : ∃ X : Finset (Fin n), X.card = 3 ∧ τ.1 X ≠ S.1 X
      · obtain ⟨X, hX, hXw⟩ := exists_wrong_fliple τ.2.1 hS hw
        have hB : Between σ.1 S.1 (flipV τ X hX).1 := by
          intro Y hY
          by_cases h : Y = X
          · subst h
            show flipAt τ.1 Y Y = S.1 Y
            rw [flipAt_self]
            cases h1 : τ.1 Y <;> cases h2 : S.1 Y <;> simp_all
          · show flipAt τ.1 X Y = S.1 Y
            rw [flipAt_ne _ h]; exact hτ Y hY
        refine ReflTransGen.head ⟨flipV_adj τ X hX, hB⟩ (ih _ hB ?_)
        have hsub : (univ : Finset (Finset (Fin n))).filter (fun Y => (flipV τ X hX).1 Y ≠ S.1 Y) ⊆
            ((univ : Finset (Finset (Fin n))).filter (fun Y => τ.1 Y ≠ S.1 Y)).erase X := by
          intro Y hY
          simp only [mem_filter, mem_univ, true_and, mem_erase] at hY ⊢
          by_cases h : Y = X
          · subst h
            exfalso; apply hY
            show flipAt τ.1 Y Y = S.1 Y
            rw [flipAt_self]
            cases h1 : τ.1 Y <;> cases h2 : S.1 Y <;> simp_all
          · refine ⟨h, ?_⟩
            have : (flipV τ X hX).1 Y = τ.1 Y := flipAt_ne _ h
            rwa [this] at hY
        have := card_le_card hsub
        rw [card_erase_of_mem (by simp [hXw])] at this
        omega
      · push Not at hw
        rw [Sigs.ext_of_three hw]
  exact key _ σ (fun _ h => h) le_rfl

end Pca.FlipGraph.PL
