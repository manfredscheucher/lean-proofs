/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrientedMatroids.Basic

/-!
# Kernel check: signotopes on 5 elements satisfy the Grassmann–Plücker relations

Used by `Translate.SigChirotope`. A sign map on the ten 3-subsets of `{0, …, 4}` is a list of ten
signs, ordered by the codes `2^x + 2^y + 2^z` of the subsets; everything is computed on natural
numbers (fast in the kernel). The check is split into 8 parts to keep the memory of the Lean
process small. In a separate file for the same reason.
-/

namespace Translate

open OrientedMatroids

/-- A `Bool` as a sign: `true ↦ +`, `false ↦ -`. -/
def bsign (b : Bool) : SignType := if b then 1 else -1

/-- The codes `2^x + 2^y + 2^z` of the 3-subsets of `{0, …, 4}`, increasing. -/
def codes : List ℕ := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28]

/-- The code of `{x, y, z}`. -/
def keyN (x y z : ℕ) : ℕ := 2 ^ x + 2 ^ y + 2 ^ z

/-- `ori` on natural numbers. -/
def oriN (x y : ℕ) : SignType := if x < y then 1 else if y < x then -1 else 0

/-- The sign of the 3-subset with code `k`. -/
def tabL (ℓ : List Bool) (k : ℕ) : Bool := ℓ.getD (codes.idxOf k) false

/-- `sgn3` for the signs `ℓ`. -/
def sgnN (ℓ : List Bool) (x y z : ℕ) : SignType :=
  oriN x y * oriN x z * oriN y z * bsign (tabL ℓ (keyN x y z))

/-- At most one sign change in `a, b, c, d`. -/
def amoc4 (a b c d : Bool) : Bool :=
  !(a != b && b != c) && !(a != b && c != d) && !(b != c && c != d)

/-- The signotope condition for the signs `ℓ` (the five 4-subsets of `{0, …, 4}`). -/
def sigB (ℓ : List Bool) : Bool :=
  [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 3, 4], [0, 2, 3, 4], [1, 2, 3, 4]].all fun
    | [x₁, x₂, x₃, x₄] => amoc4 (tabL ℓ (keyN x₂ x₃ x₄)) (tabL ℓ (keyN x₁ x₃ x₄))
        (tabL ℓ (keyN x₁ x₂ x₄)) (tabL ℓ (keyN x₁ x₂ x₃))
    | _ => true

/-- The Grassmann–Plücker relation for `[s, a, b, c, d]`. -/
def gpB (ℓ : List Bool) : List ℕ → Bool
  | [s, a, b, c, d] => decide (GPSigns (sgnN ℓ s a b * sgnN ℓ s c d)
      (-(sgnN ℓ s a c * sgnN ℓ s b d)) (sgnN ℓ s a d * sgnN ℓ s b c))
  | _ => true

/-- The permutations of `[0, 1, 2, 3, 4]`. -/
def perms5 : List (List ℕ) :=
  [[0, 1, 2, 3, 4], [0, 1, 2, 4, 3], [0, 1, 3, 2, 4], [0, 1, 3, 4, 2], [0, 1, 4, 2, 3],
   [0, 1, 4, 3, 2], [0, 2, 1, 3, 4], [0, 2, 1, 4, 3], [0, 2, 3, 1, 4], [0, 2, 3, 4, 1],
   [0, 2, 4, 1, 3], [0, 2, 4, 3, 1], [0, 3, 1, 2, 4], [0, 3, 1, 4, 2], [0, 3, 2, 1, 4],
   [0, 3, 2, 4, 1], [0, 3, 4, 1, 2], [0, 3, 4, 2, 1], [0, 4, 1, 2, 3], [0, 4, 1, 3, 2],
   [0, 4, 2, 1, 3], [0, 4, 2, 3, 1], [0, 4, 3, 1, 2], [0, 4, 3, 2, 1], [1, 0, 2, 3, 4],
   [1, 0, 2, 4, 3], [1, 0, 3, 2, 4], [1, 0, 3, 4, 2], [1, 0, 4, 2, 3], [1, 0, 4, 3, 2],
   [1, 2, 0, 3, 4], [1, 2, 0, 4, 3], [1, 2, 3, 0, 4], [1, 2, 3, 4, 0], [1, 2, 4, 0, 3],
   [1, 2, 4, 3, 0], [1, 3, 0, 2, 4], [1, 3, 0, 4, 2], [1, 3, 2, 0, 4], [1, 3, 2, 4, 0],
   [1, 3, 4, 0, 2], [1, 3, 4, 2, 0], [1, 4, 0, 2, 3], [1, 4, 0, 3, 2], [1, 4, 2, 0, 3],
   [1, 4, 2, 3, 0], [1, 4, 3, 0, 2], [1, 4, 3, 2, 0], [2, 0, 1, 3, 4], [2, 0, 1, 4, 3],
   [2, 0, 3, 1, 4], [2, 0, 3, 4, 1], [2, 0, 4, 1, 3], [2, 0, 4, 3, 1], [2, 1, 0, 3, 4],
   [2, 1, 0, 4, 3], [2, 1, 3, 0, 4], [2, 1, 3, 4, 0], [2, 1, 4, 0, 3], [2, 1, 4, 3, 0],
   [2, 3, 0, 1, 4], [2, 3, 0, 4, 1], [2, 3, 1, 0, 4], [2, 3, 1, 4, 0], [2, 3, 4, 0, 1],
   [2, 3, 4, 1, 0], [2, 4, 0, 1, 3], [2, 4, 0, 3, 1], [2, 4, 1, 0, 3], [2, 4, 1, 3, 0],
   [2, 4, 3, 0, 1], [2, 4, 3, 1, 0], [3, 0, 1, 2, 4], [3, 0, 1, 4, 2], [3, 0, 2, 1, 4],
   [3, 0, 2, 4, 1], [3, 0, 4, 1, 2], [3, 0, 4, 2, 1], [3, 1, 0, 2, 4], [3, 1, 0, 4, 2],
   [3, 1, 2, 0, 4], [3, 1, 2, 4, 0], [3, 1, 4, 0, 2], [3, 1, 4, 2, 0], [3, 2, 0, 1, 4],
   [3, 2, 0, 4, 1], [3, 2, 1, 0, 4], [3, 2, 1, 4, 0], [3, 2, 4, 0, 1], [3, 2, 4, 1, 0],
   [3, 4, 0, 1, 2], [3, 4, 0, 2, 1], [3, 4, 1, 0, 2], [3, 4, 1, 2, 0], [3, 4, 2, 0, 1],
   [3, 4, 2, 1, 0], [4, 0, 1, 2, 3], [4, 0, 1, 3, 2], [4, 0, 2, 1, 3], [4, 0, 2, 3, 1],
   [4, 0, 3, 1, 2], [4, 0, 3, 2, 1], [4, 1, 0, 2, 3], [4, 1, 0, 3, 2], [4, 1, 2, 0, 3],
   [4, 1, 2, 3, 0], [4, 1, 3, 0, 2], [4, 1, 3, 2, 0], [4, 2, 0, 1, 3], [4, 2, 0, 3, 1],
   [4, 2, 1, 0, 3], [4, 2, 1, 3, 0], [4, 2, 3, 0, 1], [4, 2, 3, 1, 0], [4, 3, 0, 1, 2],
   [4, 3, 0, 2, 1], [4, 3, 1, 0, 2], [4, 3, 1, 2, 0], [4, 3, 2, 0, 1], [4, 3, 2, 1, 0]]

/-- All lists of `n` signs. -/
def vecs : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (vecs n).flatMap fun ℓ => [false :: ℓ, true :: ℓ]

/-- For all sign vectors in `L` that are signotopes, all Grassmann–Plücker relations on 5
distinct elements hold. -/
def checkL (L : List (List Bool)) : Bool := L.all fun ℓ => !sigB ℓ || perms5.all (gpB ℓ)

/-! The kernel check, in 8 parts (by the last three signs) to keep the memory small: 1024 sign
vectors, 62 of them signotopes, 120 tuples each. -/

theorem check_0 : checkL ((vecs 7).map (· ++ [false, false, false])) = true := by
  decide +kernel

theorem check_1 : checkL ((vecs 7).map (· ++ [false, false, true])) = true := by
  decide +kernel

theorem check_2 : checkL ((vecs 7).map (· ++ [false, true, false])) = true := by
  decide +kernel

theorem check_3 : checkL ((vecs 7).map (· ++ [false, true, true])) = true := by
  decide +kernel

theorem check_4 : checkL ((vecs 7).map (· ++ [true, false, false])) = true := by
  decide +kernel

theorem check_5 : checkL ((vecs 7).map (· ++ [true, false, true])) = true := by
  decide +kernel

theorem check_6 : checkL ((vecs 7).map (· ++ [true, true, false])) = true := by
  decide +kernel

theorem check_7 : checkL ((vecs 7).map (· ++ [true, true, true])) = true := by
  decide +kernel

end Translate
