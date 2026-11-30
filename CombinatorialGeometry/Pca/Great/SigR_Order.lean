/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# The relation on `(r-1)`-subsets of an `r`-signotope, rotations, acyclicity (any rank `r`)

BFS = H. Bergold, S. Felsner, M. Scheucher, *An extension theorem for signotopes*,
https://arxiv.org/abs/2303.04079, sections 2, 3 and Appendix B, for general rank `r`.

This is the rank-`r` version of `Pca/Great/Sig_Order.lean` (rank 3). As there, the ground type `α`
is ordered by an injective key `p : α → ℕ`, and a clockwise rotation (`IsRot`, rank independent)
changes the key instead of relabeling the elements.

* `IsSigOrdR r p τ`: the signotope axiom (BFS 1.1) for the order `p`, in the form "between two
  equal signs of a packet the sign is the same": for an `(r+1)`-set `X` and `x < y < z` in `X`,
  `τ(X \ x) = τ(X \ z)` implies `τ(X \ y) = τ(X \ x)`. For the sequence
  `τ(X \ x₁), …, τ(X \ x_{r+1})` this is "at most one sign change" (`Pca/Great/SigRank.lean`).
* `StepR r p τ P Q`: the generating relation of BFS section 2: for an `r`-set `X` and `x < y` in
  `X`, `X \ y ≺ X \ x` if `τ(X) = +` and `X \ x ≺ X \ y` if `τ(X) = -`. `PrecR` is its transitive
  closure.
* BFS Lemma B.2: `stepR_uFirst`, `stepR_dFirst`, `stepR_uLast`, `stepR_dLast`, `precR_*`.
* BFS Lemma 2.1: `isSigOrdR_rot`. BFS Lemma B.1: `stepR_rot`, `precR_rot_of_uFirst`,
  `precR_rot_of_dFirst`. BFS Proposition 3.3: `prop33R`.
* Acyclicity of `≺` (`precR_irrefl`): BFS cite Felsner-Weil [9, Lemma 10]; here an own proof by
  induction on `r` from Lemmas B.1, B.2: a cycle through a set containing the first element `f`
  is a cycle of the contraction `contr τ f` (rank `r - 1`); a cycle avoiding `f` survives the
  rotation of `f`.
* BFS Proposition 3.1 (extension by a last element for a down-set), sign part:
  `validExtR_downSet`, `validExtR_toggle`.
-/
import Pca.Great.Sig_Order
import Mathlib.Data.Finset.Max

open Finset Relation Function

namespace Pca.Great.Sig

variable {α : Type*} [DecidableEq α]

/-- The `r`-signotope axiom (BFS 1.1) for the order given by the key `p`: for every `(r+1)`-set
`X` and `x < y < z` in `X`, if `τ(X \ x) = τ(X \ z)` then `τ(X \ y) = τ(X \ x)` (at most one sign
change along `X`). Values of `τ` on sets that are not `r`-sets are not used. -/
def IsSigOrdR (r : ℕ) (p : α → ℕ) (τ : Finset α → Bool) : Prop :=
  ∀ X : Finset α, X.card = r + 1 → ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, p x < p y → p y < p z →
    τ (X.erase x) = τ (X.erase z) → τ (X.erase y) = τ (X.erase x)

/-- The generating relation on `(r-1)`-sets (BFS section 2): an `r`-set `X` and `x < y` in `X`
give `X \ y ≺ X \ x` if `τ(X) = +` and `X \ x ≺ X \ y` if `τ(X) = -`. -/
def StepR (r : ℕ) (p : α → ℕ) (τ : Finset α → Bool) (P Q : Finset α) : Prop :=
  ∃ X : Finset α, X.card = r ∧ ∃ x ∈ X, ∃ y ∈ X, p x < p y ∧
    ((τ X = true ∧ P = X.erase y ∧ Q = X.erase x) ∨
      (τ X = false ∧ P = X.erase x ∧ Q = X.erase y))

/-- The relation `≺` of BFS section 2: the transitive closure of `StepR`. -/
abbrev PrecR (r : ℕ) (p : α → ℕ) (τ : Finset α → Bool) : Finset α → Finset α → Prop :=
  TransGen (StepR r p τ)

variable {r : ℕ} {p p' : α → ℕ} {τ τ' : Finset α → Bool} {f : α} {P Q : Finset α}

section Basic

lemma stepR_nonempty (h : StepR r p τ P Q) : ∃ x, x ∈ P := by
  obtain ⟨X, -, x, hx, y, hy, hxy, hs⟩ := h
  have hne : x ≠ y := ne_of_key_lt hxy
  rcases hs with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact ⟨x, mem_erase.2 ⟨hne, hx⟩⟩
  · exact ⟨y, mem_erase.2 ⟨hne.symm, hy⟩⟩

/-- Reversing all signs of `r`-sets (with the same order) reverses the relation (BFS proof of
Proposition 3.4). -/
theorem stepR_swap_of_neg (hp : ∀ x y, p x < p y → p' x < p' y)
    (hτ : ∀ X : Finset α, X.card = r → τ' X = !τ X) (h : StepR r p τ P Q) : StepR r p' τ' Q P := by
  obtain ⟨X, hX, x, hx, y, hy, hxy, hs⟩ := h
  refine ⟨X, hX, x, hx, y, hy, hp _ _ hxy, ?_⟩
  rw [hτ X hX]
  rcases hs with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
  · exact Or.inr ⟨by simp [hs], rfl, rfl⟩
  · exact Or.inl ⟨by simp [hs], rfl, rfl⟩

/-- The packet `X ∪ {f}` for a first element `f ∉ X` (`x < y` in `X`). -/
lemma packet_first (hτ : IsSigOrdR r p τ) (hf : IsFirst p f) {X : Finset α} (hX : X.card = r)
    (hfX : f ∉ X) {x y : α} (hx : x ∈ X) (hy : y ∈ X) (hxy : p x < p y) :
    τ X = τ (insert f (X.erase y)) → τ (insert f (X.erase x)) = τ X := by
  have hfx : f ≠ x := fun h => hfX (h ▸ hx)
  have hfy : f ≠ y := fun h => hfX (h ▸ hy)
  have := hτ (insert f X) (by rw [card_insert_of_notMem hfX, hX]) f (mem_insert_self _ _)
    x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) (hf x hfx.symm) hxy
  rwa [erase_insert hfX, erase_insert_of_ne hfx, erase_insert_of_ne hfy] at this

/-- The packet `X ∪ {g}` for a last element `g ∉ X` (`x < y` in `X`). -/
lemma packet_last (hτ : IsSigOrdR r p τ) (hg : IsLast p f) {X : Finset α} (hX : X.card = r)
    (hfX : f ∉ X) {x y : α} (hx : x ∈ X) (hy : y ∈ X) (hxy : p x < p y) :
    τ (insert f (X.erase x)) = τ X → τ (insert f (X.erase y)) = τ (insert f (X.erase x)) := by
  have hfx : f ≠ x := fun h => hfX (h ▸ hx)
  have hfy : f ≠ y := fun h => hfX (h ▸ hy)
  have := hτ (insert f X) (by rw [card_insert_of_notMem hfX, hX]) x (mem_insert_of_mem hx)
    y (mem_insert_of_mem hy) f (mem_insert_self _ _) hxy (hg y hfy.symm)
  rwa [erase_insert hfX, erase_insert_of_ne hfx, erase_insert_of_ne hfy] at this

lemma eq_of_mem_not_mem_erase {X : Finset α} {x : α} (hf : f ∈ X) (h : f ∉ X.erase x) : f = x := by
  by_contra hne
  exact h (mem_erase.2 ⟨hne, hf⟩)

end Basic

section LemmaB2

variable (hτ : IsSigOrdR r p τ)
include hτ

/-- BFS Lemma B.2, `𝒰₁` is an up-set (one generating step). -/
theorem stepR_uFirst (hf : IsFirst p f) (h : StepR r p τ P Q) (hP : UFirst τ f P) :
    UFirst τ f Q := by
  obtain ⟨X, hX, x, hx, y, hy, hxy, hs⟩ := h
  obtain ⟨hfP, hτP⟩ := hP
  by_cases hfX : f ∈ X
  · rcases hs with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
    · obtain rfl := eq_of_mem_not_mem_erase hfX hfP
      exact absurd (hf x (ne_of_key_lt hxy)) (by omega)
    · obtain rfl := eq_of_mem_not_mem_erase hfX hfP
      rw [insert_erase hfX] at hτP
      simp_all
  · have hp := packet_first hτ hf hX hfX hx hy hxy
    rcases hs with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
    · refine ⟨fun h => hfX (mem_of_mem_erase h), ?_⟩
      rw [hp (by rw [hs, hτP])]; exact hs
    · refine ⟨fun h => hfX (mem_of_mem_erase h), ?_⟩
      revert hp hs hτP
      bool_cases [τ X, τ (insert f (X.erase x)), τ (insert f (X.erase y))]

/-- BFS Lemma B.2, `𝒟₁` is a down-set (one generating step). -/
theorem stepR_dFirst (hf : IsFirst p f) (h : StepR r p τ P Q) (hQ : DFirst τ f Q) :
    DFirst τ f P := by
  obtain ⟨X, hX, x, hx, y, hy, hxy, hs⟩ := h
  obtain ⟨hfQ, hτQ⟩ := hQ
  by_cases hfX : f ∈ X
  · rcases hs with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
    · obtain rfl := eq_of_mem_not_mem_erase hfX hfQ
      rw [insert_erase hfX] at hτQ
      simp_all
    · obtain rfl := eq_of_mem_not_mem_erase hfX hfQ
      exact absurd (hf x (ne_of_key_lt hxy)) (by omega)
  · have hp := packet_first hτ hf hX hfX hx hy hxy
    rcases hs with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
    · refine ⟨fun h => hfX (mem_of_mem_erase h), ?_⟩
      revert hp hs hτQ
      bool_cases [τ X, τ (insert f (X.erase x)), τ (insert f (X.erase y))]
    · refine ⟨fun h => hfX (mem_of_mem_erase h), ?_⟩
      revert hp hs hτQ
      bool_cases [τ X, τ (insert f (X.erase x)), τ (insert f (X.erase y))]

/-- BFS Lemma B.2, `𝒰ₙ` is an up-set (one generating step). -/
theorem stepR_uLast (hg : IsLast p f) (h : StepR r p τ P Q) (hP : ULast τ f P) :
    ULast τ f Q := by
  obtain ⟨X, hX, x, hx, y, hy, hxy, hs⟩ := h
  obtain ⟨hfP, hτP⟩ := hP
  by_cases hfX : f ∈ X
  · rcases hs with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
    · obtain rfl := eq_of_mem_not_mem_erase hfX hfP
      rw [insert_erase hfX] at hτP
      simp_all
    · obtain rfl := eq_of_mem_not_mem_erase hfX hfP
      exact absurd (hg y (ne_of_key_lt hxy).symm) (by omega)
  · have hp := packet_last hτ hg hX hfX hx hy hxy
    rcases hs with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
    · refine ⟨fun h => hfX (mem_of_mem_erase h), ?_⟩
      revert hp hs hτP
      bool_cases [τ X, τ (insert f (X.erase x)), τ (insert f (X.erase y))]
    · refine ⟨fun h => hfX (mem_of_mem_erase h), ?_⟩
      revert hp hs hτP
      bool_cases [τ X, τ (insert f (X.erase x)), τ (insert f (X.erase y))]

/-- BFS Lemma B.2, `𝒟ₙ` is a down-set (one generating step). -/
theorem stepR_dLast (hg : IsLast p f) (h : StepR r p τ P Q) (hQ : DLast τ f Q) :
    DLast τ f P := by
  obtain ⟨X, hX, x, hx, y, hy, hxy, hs⟩ := h
  obtain ⟨hfQ, hτQ⟩ := hQ
  by_cases hfX : f ∈ X
  · rcases hs with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
    · obtain rfl := eq_of_mem_not_mem_erase hfX hfQ
      exact absurd (hg y (ne_of_key_lt hxy).symm) (by omega)
    · obtain rfl := eq_of_mem_not_mem_erase hfX hfQ
      rw [insert_erase hfX] at hτQ
      simp_all
  · have hp := packet_last hτ hg hX hfX hx hy hxy
    rcases hs with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
    · refine ⟨fun h => hfX (mem_of_mem_erase h), ?_⟩
      revert hp hs hτQ
      bool_cases [τ X, τ (insert f (X.erase x)), τ (insert f (X.erase y))]
    · refine ⟨fun h => hfX (mem_of_mem_erase h), ?_⟩
      revert hp hs hτQ
      bool_cases [τ X, τ (insert f (X.erase x)), τ (insert f (X.erase y))]

/-- BFS Lemma B.2 for `≺`: `𝒰₁` is an up-set. -/
theorem precR_uFirst (hf : IsFirst p f) (h : PrecR r p τ P Q) (hP : UFirst τ f P) :
    UFirst τ f Q := by
  induction h with
  | single h => exact stepR_uFirst hτ hf h hP
  | tail _ h ih => exact stepR_uFirst hτ hf h ih

/-- BFS Lemma B.2 for `≺`: `𝒟₁` is a down-set. -/
theorem precR_dFirst (hf : IsFirst p f) (h : PrecR r p τ P Q) (hQ : DFirst τ f Q) :
    DFirst τ f P := by
  induction h with
  | single h => exact stepR_dFirst hτ hf h hQ
  | tail _ h ih => exact ih (stepR_dFirst hτ hf h hQ)

/-- BFS Lemma B.2 for `≺`: `𝒰ₙ` is an up-set. -/
theorem precR_uLast (hg : IsLast p f) (h : PrecR r p τ P Q) (hP : ULast τ f P) :
    ULast τ f Q := by
  induction h with
  | single h => exact stepR_uLast hτ hg h hP
  | tail _ h ih => exact stepR_uLast hτ hg h ih

/-- BFS Lemma B.2 for `≺`: `𝒟ₙ` is a down-set. -/
theorem precR_dLast (hg : IsLast p f) (h : PrecR r p τ P Q) (hQ : DLast τ f Q) :
    DLast τ f P := by
  induction h with
  | single h => exact stepR_dLast hτ hg h hQ
  | tail _ h ih => exact ih (stepR_dLast hτ hg h hQ)

end LemmaB2

section Rotation

/-- BFS Lemma 2.1: the clockwise rotation of an `r`-signotope is an `r`-signotope. -/
theorem isSigOrdR_rot (hτ : IsSigOrdR r p τ) (hr : IsRot p τ p' τ' f) : IsSigOrdR r p' τ' := by
  intro X hX x hx y hy z hz hxy hyz
  have nf : ∀ w, p' w < p' z → w ≠ f := by
    rintro w hw rfl
    exact absurd (hr.last z (ne_of_key_lt hw).symm) (by omega)
  have nx := nf x (hxy.trans hyz)
  have ny := nf y hyz
  rw [hr.key_eq x nx, hr.key_eq y ny] at hxy
  simp only [hr.sign_eq]
  by_cases hzf : z = f
  · subst hzf
    have hfX := hz
    have h := hτ X hX z hz x hx y hy (hr.first x nx) hxy
    simp only [mem_erase, nx.symm, ny.symm, ne_eq, not_false_eq_true, true_and, hfX,
      not_true_eq_false, false_and, decide_true, decide_false, Bool.xor_true, Bool.xor_false]
    revert h
    bool_cases [τ (X.erase x), τ (X.erase y), τ (X.erase z)]
  · rw [hr.key_eq y ny, hr.key_eq z hzf] at hyz
    have h := hτ X hX x hx y hy z hz hxy hyz
    have e : ∀ w, w ≠ f → decide (f ∈ X.erase w) = decide (f ∈ X) := fun w hw => by
      simp [mem_erase, Ne.symm hw]
    rw [e x nx, e y ny, e z hzf]
    revert h
    bool_cases [τ (X.erase x), τ (X.erase y), τ (X.erase z), decide (f ∈ X)]

/-- BFS Lemma B.1 (one generating step): a clockwise rotation keeps the step `P ≺ Q` unless both
`P` and `Q` contain the rotated element. -/
theorem stepR_rot (hr : IsRot p τ p' τ' f) (h : StepR r p τ P Q) (hPQ : ¬ (f ∈ P ∧ f ∈ Q)) :
    StepR r p' τ' P Q := by
  obtain ⟨X, hX, x, hx, y, hy, hxy, hs⟩ := h
  have hyx : y ≠ x := (ne_of_key_lt hxy).symm
  by_cases hfX : f ∈ X
  · have hfx : f = x := by
      by_contra hfx
      have hfy : f ≠ y := by
        rintro rfl
        exact absurd (hr.first x (Ne.symm hfx)) (by omega)
      rcases hs with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
        exact hPQ ⟨mem_erase.2 ⟨by assumption, hfX⟩, mem_erase.2 ⟨by assumption, hfX⟩⟩
    subst hfx
    have hτ' : τ' X = !τ X := by rw [hr.sign_eq]; simp [hfX]
    refine ⟨X, hX, y, hy, f, hfX, hr.last y hyx, ?_⟩
    rcases hs with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
    · exact Or.inr ⟨by simp [hτ', hs], rfl, rfl⟩
    · exact Or.inl ⟨by simp [hτ', hs], rfl, rfl⟩
  · have hxf : x ≠ f := fun h => hfX (h ▸ hx)
    have hyf : y ≠ f := fun h => hfX (h ▸ hy)
    refine ⟨X, hX, x, hx, y, hy, by rw [hr.key_eq x hxf, hr.key_eq y hyf]; exact hxy, ?_⟩
    have : τ' X = τ X := by rw [hr.sign_eq]; simp [hfX]
    rw [this]
    exact hs

/-- BFS proof of Proposition 3.3, case `I ∈ 𝒰₁`: a chain starting in `𝒰₁` stays in `𝒰₁` (Lemma
B.2) and is kept by the rotation (Lemma B.1). -/
theorem precR_rot_of_uFirst (hτ : IsSigOrdR r p τ) (hr : IsRot p τ p' τ' f) (h : PrecR r p τ P Q)
    (hP : UFirst τ f P) : PrecR r p' τ' P Q := by
  induction h with
  | single h => exact .single (stepR_rot hr h fun h' => hP.1 h'.1)
  | tail hPB h ih =>
    exact .tail ih (stepR_rot hr h fun h' => (precR_uFirst hτ hr.first hPB hP).1 h'.1)

/-- BFS proof of Proposition 3.3, case `J ∈ 𝒟₁`: a chain ending in `𝒟₁` lies in `𝒟₁` (Lemma B.2)
and is kept by the rotation (Lemma B.1). -/
theorem precR_rot_of_dFirst (hτ : IsSigOrdR r p τ) (hr : IsRot p τ p' τ' f) (h : PrecR r p τ P Q)
    (hQ : DFirst τ f Q) : PrecR r p' τ' P Q := by
  induction h with
  | single h => exact .single (stepR_rot hr h fun h' => (stepR_dFirst hτ hr.first h hQ).1 h'.1)
  | tail _ h ih =>
    have hB := stepR_dFirst hτ hr.first h hQ
    exact .tail (ih hB) (stepR_rot hr h fun h' => hB.1 h'.1)

/-- A cycle of `≺` avoiding the first element survives the rotation (BFS Lemmas B.1, B.2). -/
theorem precR_self_rot (hτ : IsSigOrdR r p τ) (hr : IsRot p τ p' τ' f) (hP : f ∉ P)
    (h : PrecR r p τ P P) : PrecR r p' τ' P P := by
  cases hs : τ (insert f P)
  · exact precR_rot_of_dFirst hτ hr h ⟨hP, hs⟩
  · exact precR_rot_of_uFirst hτ hr h ⟨hP, hs⟩

end Rotation

section Acyclic

/-- The contraction at `f` (rank `r + 1` to rank `r`): `Y ↦ τ(Y ∪ {f})`, and `+` on sets
containing `f` (these sets play no role). For a first element `f` the steps between sets
containing `f` are the steps of the contraction (`stepR_contr`). -/
def contr (τ : Finset α → Bool) (f : α) (Y : Finset α) : Bool :=
  if f ∈ Y then true else τ (insert f Y)

/-- The contraction at the first element is a signotope of rank one less. -/
theorem isSigOrdR_contr (hτ : IsSigOrdR (r + 1) p τ) (hf : IsFirst p f) :
    IsSigOrdR r p (contr τ f) := by
  intro Z hZ x hx y hy z hz hxy hyz
  by_cases hfZ : f ∈ Z
  · have hyf : y ≠ f := fun h => by
      subst h
      exact absurd (hf x (ne_of_key_lt hxy)) (by omega)
    have hzf : z ≠ f := fun h => by
      subst h
      exact absurd (hf x (ne_of_key_lt (hxy.trans hyz))) (by omega)
    have ey : contr τ f (Z.erase y) = true := by simp [contr, mem_erase, Ne.symm hyf, hfZ]
    have ez : contr τ f (Z.erase z) = true := by simp [contr, mem_erase, Ne.symm hzf, hfZ]
    intro h
    rw [ey, h, ez]
  · have e : ∀ w ∈ Z, contr τ f (Z.erase w) = τ ((insert f Z).erase w) := fun w hw => by
      have hfw : f ≠ w := fun h => hfZ (h ▸ hw)
      simp [contr, mem_erase, hfZ, erase_insert_of_ne hfw]
    rw [e x hx, e y hy, e z hz]
    exact hτ (insert f Z) (by rw [card_insert_of_notMem hfZ, hZ]) x (mem_insert_of_mem hx)
      y (mem_insert_of_mem hy) z (mem_insert_of_mem hz) hxy hyz

/-- A step between two sets containing the first element `f` is a step of the contraction. -/
theorem stepR_contr (h : StepR (r + 1) p τ P Q) (hP : f ∈ P) (hQ : f ∈ Q) :
    StepR r p (contr τ f) (P.erase f) (Q.erase f) := by
  obtain ⟨X, hX, x, hx, y, hy, hxy, hs⟩ := h
  have key : ∀ {u v : α}, u ∈ X → v ∈ X → f ∈ X.erase u → f ∈ X.erase v →
      f ∈ X ∧ u ∈ X.erase f ∧ v ∈ X.erase f := fun hu hv h1 h2 =>
    ⟨mem_of_mem_erase h1, mem_erase.2 ⟨fun e => (mem_erase.1 h1).1 e.symm, hu⟩,
      mem_erase.2 ⟨fun e => (mem_erase.1 h2).1 e.symm, hv⟩⟩
  have hc : ∀ hfX : f ∈ X, contr τ f (X.erase f) = τ X := fun hfX => by
    simp [contr, insert_erase hfX]
  have hcard : ∀ hfX : f ∈ X, (X.erase f).card = r := fun hfX => by
    rw [card_erase_of_mem hfX, hX]; rfl
  rcases hs with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
  · obtain ⟨hfX, hx', hy'⟩ := key hx hy hQ hP
    refine ⟨X.erase f, hcard hfX, x, hx', y, hy', hxy, Or.inl ⟨by rw [hc hfX, hs], ?_, ?_⟩⟩ <;>
      exact erase_right_comm
  · obtain ⟨hfX, hx', hy'⟩ := key hx hy hP hQ
    refine ⟨X.erase f, hcard hfX, x, hx', y, hy', hxy, Or.inr ⟨by rw [hc hfX, hs], ?_, ?_⟩⟩ <;>
      exact erase_right_comm

/-- A chain between two sets containing the first element `f` stays in `𝓗₁` (Lemma B.2) and is a
chain of the contraction. -/
theorem precR_contr (hτ : IsSigOrdR (r + 1) p τ) (hf : IsFirst p f) (h : PrecR (r + 1) p τ P Q)
    (hP : f ∈ P) (hQ : f ∈ Q) : PrecR r p (contr τ f) (P.erase f) (Q.erase f) := by
  induction h with
  | single h => exact .single (stepR_contr h hP hQ)
  | @tail B C hPB h ih =>
    have hB : f ∈ B := by
      by_contra hB
      cases hs : τ (insert f B)
      · exact (precR_dFirst hτ hf hPB ⟨hB, hs⟩).1 hP
      · exact (stepR_uFirst hτ hf h ⟨hB, hs⟩).1 hQ
    exact .tail (ih hB) (stepR_contr h hB hQ)

variable [Fintype α]

/-- Induction step of `precR_irrefl`: rotate the first element to the end until it lies in the
cycle; `m` counts the elements before all elements of `P`. -/
theorem precR_irrefl_aux
    (ih : ∀ (p : α → ℕ) (τ : Finset α → Bool), Injective p → IsSigOrdR r p τ →
      ∀ P, ¬ PrecR r p τ P P) (P : Finset α) :
    ∀ (m : ℕ) (p : α → ℕ) (τ : Finset α → Bool), Injective p → IsSigOrdR (r + 1) p τ →
      (univ.filter (fun x => ∀ y ∈ P, p x < p y)).card = m → ¬ PrecR (r + 1) p τ P P := by
  intro m
  induction m with
  | zero =>
    intro p τ hp hτ hm h
    obtain ⟨y₀, hy₀⟩ := (TransGen.head'_iff.1 h).elim fun _ h' => stepR_nonempty h'.1
    obtain ⟨f, -, hfmin⟩ := univ.exists_min_image p ⟨y₀, mem_univ _⟩
    have hf : IsFirst p f := fun x hx =>
      lt_of_le_of_ne (hfmin x (mem_univ _)) fun e => hx (hp e).symm
    by_cases hfP : f ∈ P
    · exact ih p (contr τ f) hp (isSigOrdR_contr hτ hf) _ (precR_contr hτ hf h hfP hfP)
    · have : f ∈ univ.filter (fun x => ∀ y ∈ P, p x < p y) :=
        mem_filter.2 ⟨mem_univ _, fun y hy => hf y fun e => hfP (e ▸ hy)⟩
      rw [card_eq_zero.1 hm] at this
      simp at this
  | succ m ihm =>
    intro p τ hp hτ hm h
    obtain ⟨y₀, hy₀⟩ := (TransGen.head'_iff.1 h).elim fun _ h' => stepR_nonempty h'.1
    obtain ⟨f, -, hfmin⟩ := univ.exists_min_image p ⟨y₀, mem_univ _⟩
    have hf : IsFirst p f := fun x hx =>
      lt_of_le_of_ne (hfmin x (mem_univ _)) fun e => hx (hp e).symm
    by_cases hfP : f ∈ P
    · exact ih p (contr τ f) hp (isSigOrdR_contr hτ hf) _ (precR_contr hτ hf h hfP hfP)
    -- rotate `f` to the end
    let M := univ.sup p + 1
    let p' : α → ℕ := fun x => if x = f then M else p x
    let τ' : Finset α → Bool := fun T => τ T ^^ decide (f ∈ T)
    have hle : ∀ x, p x < M := fun x => Nat.lt_succ_of_le (le_sup (mem_univ x))
    have hr : IsRot p τ p' τ' f :=
      { first := hf
        last := fun x hx => by simp only [p', if_neg hx, if_pos rfl]; exact hle x
        key_eq := fun x hx => by simp only [p', if_neg hx]
        sign_eq := fun _ => rfl }
    have hp' : Injective p' := by
      intro x y hxy
      simp only [p'] at hxy
      split_ifs at hxy with h1 h2 h2
      · rw [h1, h2]
      · exact absurd hxy (ne_of_gt (hle y))
      · exact absurd hxy (ne_of_lt (hle x))
      · exact hp hxy
    have hfil : univ.filter (fun x => ∀ y ∈ P, p' x < p' y) =
        (univ.filter (fun x => ∀ y ∈ P, p x < p y)).erase f := by
      have hyP : ∀ y ∈ P, p' y = p y := fun y hy => hr.key_eq y fun e => hfP (e ▸ hy)
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      by_cases hxf : x = f
      · subst hxf
        simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_forall]
        refine ⟨y₀, hy₀, ?_⟩
        rw [hyP y₀ hy₀]
        simp only [p', if_pos rfl, not_lt]
        exact (hle y₀).le
      · simp only [ne_eq, hxf, not_false_eq_true, true_and, hr.key_eq x hxf]
        exact forall₂_congr fun y hy => by rw [hyP y hy]
    have hfm : f ∈ univ.filter (fun x => ∀ y ∈ P, p x < p y) :=
      mem_filter.2 ⟨mem_univ _, fun y hy => hf y fun e => hfP (e ▸ hy)⟩
    refine ihm p' τ' hp' (isSigOrdR_rot hτ hr) ?_ (precR_self_rot hτ hr hfP h)
    rw [hfil, card_erase_of_mem hfm, hm, Nat.add_sub_cancel]

/-- The relation `≺` of an `r`-signotope (for any order key) is acyclic, hence its transitive
closure is a strict partial order (BFS section 2, cited there from Felsner-Weil [9, Lemma 10]).
Own proof by induction on `r`: rank `0` has no steps; a cycle through a set containing the first
element is a cycle of the contraction, and a cycle avoiding it survives its rotation (BFS Lemmas
B.1, B.2). -/
theorem precR_irrefl : ∀ (r : ℕ) (p : α → ℕ) (τ : Finset α → Bool), Injective p →
    IsSigOrdR r p τ → ∀ P, ¬ PrecR r p τ P P
  | 0, p, τ, _, _, P, h => by
    obtain ⟨Q, ⟨X, hX, x, hx, -⟩, -⟩ := TransGen.head'_iff.1 h
    rw [card_eq_zero.1 hX] at hx
    simp at hx
  | r + 1, p, τ, hp, hτ, P, h =>
    precR_irrefl_aux (fun p τ hp hτ => precR_irrefl r p τ hp hτ) P _ p τ hp hτ rfl h

end Acyclic

section Prop33

/-- BFS Proposition 3.3: if `I ≺ J` and the rotated element `f` is not in both, then after the
rotation `J ≺ I` does not hold (`I`, `J` are incomparable or `I ≺ J`). As in BFS, this uses that
the rotated relation is acyclic (`hacyc`). -/
theorem prop33R (hτ : IsSigOrdR r p τ) (hr : IsRot p τ p' τ' f)
    (hacyc : ∀ P, ¬ PrecR r p' τ' P P) {I J : Finset α} (hIJ : PrecR r p τ I J)
    (hf : ¬ (f ∈ I ∧ f ∈ J)) : ¬ PrecR r p' τ' J I := by
  intro hJI
  have hτ' := isSigOrdR_rot hτ hr
  have hsign : ∀ X, τ' (insert f X) = !τ (insert f X) := fun X => by simp [hr.sign_eq]
  by_cases hI : f ∈ I
  · have hJ : f ∉ J := fun hJ => hf ⟨hI, hJ⟩
    cases hs : τ (insert f J)
    · exact (precR_dFirst hτ hr.first hIJ ⟨hJ, hs⟩).1 hI
    · exact (precR_uLast hτ' hr.last hJI ⟨hJ, by simp [hsign, hs]⟩).1 hI
  · cases hs : τ (insert f I)
    · obtain ⟨hJ, hsJ⟩ := precR_dLast hτ' hr.last hJI ⟨hI, by simp [hsign, hs]⟩
      have hDJ : DFirst τ f J := ⟨hJ, by simpa [hsign] using hsJ⟩
      exact hacyc I (.trans (precR_rot_of_dFirst hτ hr hIJ hDJ) hJI)
    · exact hacyc I (.trans (precR_rot_of_uFirst hτ hr hIJ ⟨hI, hs⟩) hJI)

end Prop33

section Prop31

/-- The sign condition of BFS Proposition 3.1 for an extension by a new last element `new` with
signs `g P` on `P ∪ {new}`: for every `r`-set `X` the packet `X ∪ {new}` satisfies the signotope
axiom, i.e. for `x < y` in `X` (triple `x < y < new`) and for `x < y < z` in `X`. -/
def ValidExtR (r : ℕ) (p : α → ℕ) (τ : Finset α → Bool) (g : Finset α → Bool) : Prop :=
  ∀ X : Finset α, X.card = r → ∀ x ∈ X, ∀ y ∈ X, p x < p y →
    (g (X.erase x) = τ X → g (X.erase y) = g (X.erase x)) ∧
    ∀ z ∈ X, p y < p z → g (X.erase x) = g (X.erase z) → g (X.erase y) = g (X.erase x)

/-- BFS Proposition 3.1, signotope part: a down-set gives a valid extension (sign `+` on the
down-set). -/
theorem validExtR_downSet (D : Finset α → Prop) [DecidablePred D]
    (hD : ∀ P Q, StepR r p τ P Q → D Q → D P) : ValidExtR r p τ (fun P => decide (D P)) := by
  intro X hX x hx y hy hxy
  have st : ∀ u ∈ X, ∀ v ∈ X, p u < p v →
      (τ X = true → D (X.erase u) → D (X.erase v)) ∧
      (τ X = false → D (X.erase v) → D (X.erase u)) := fun u hu v hv huv =>
    ⟨fun hs => hD _ _ ⟨X, hX, u, hu, v, hv, huv, Or.inl ⟨hs, rfl, rfl⟩⟩,
      fun hs => hD _ _ ⟨X, hX, u, hu, v, hv, huv, Or.inr ⟨hs, rfl, rfl⟩⟩⟩
  have h1 := st x hx y hy hxy
  refine ⟨fun h => ?_, fun z hz hyz h => ?_⟩
  · cases hs : τ X <;> by_cases d1 : D (X.erase x) <;> by_cases d2 : D (X.erase y) <;>
      simp_all
  · have h2 := st y hy z hz hyz
    cases hs : τ X <;> by_cases d1 : D (X.erase x) <;> by_cases d2 : D (X.erase y) <;>
      by_cases d3 : D (X.erase z) <;> simp_all

/-- BFS Proposition 3.1, fliple part: changing the sign of a maximal element `M` of the down-set
to `-` gives a valid extension again (the down-set without `M`). -/
theorem validExtR_toggle (D : Finset α → Prop) [DecidablePred D]
    (hD : ∀ P Q, StepR r p τ P Q → D Q → D P) {M : Finset α}
    (hmax : ∀ Q, StepR r p τ M Q → ¬ D Q) :
    ValidExtR r p τ (update (fun P => decide (D P)) M false) := by
  have e : update (fun P => decide (D P)) M false = fun P => decide (D P ∧ P ≠ M) := by
    funext P
    by_cases hP : P = M
    · subst hP; simp
    · simp [hP]
  rw [e]
  refine validExtR_downSet (fun P => D P ∧ P ≠ M) fun P Q hPQ ⟨hQ, _⟩ => ⟨hD P Q hPQ hQ, ?_⟩
  rintro rfl
  exact hmax Q hPQ hQ

end Prop31

end Pca.Great.Sig
