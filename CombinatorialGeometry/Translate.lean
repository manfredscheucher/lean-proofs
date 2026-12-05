/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Translate.SigChirotope
import Translate.SigLines
import Translate.Allowable
import Translate.AllowableSig
import Translate.AllowableEquiv
import Translate.LocalSeq
import Translate.Levels
import Translate.LevelsLower
import Translate.LevelsConfined
import Translate.LevelsQuad
import Translate.Counting
import Translate.BitCode
import Translate.ReplaceMatrix
import Translate.CountingBound
import Translate.PointSig
import Translate.PointGeneral

/-!
# Translations between the encodings

The libraries encode the same objects in different ways (the dart model `Pca`, 3-signotopes
`Pca.Great.Sig`, lines `Pca.FlipGraph.PL.Realizes`, point chirotopes `OrderTypes`, chirotopes
`OrientedMatroids`). This library translates between them.

* `SigChirotope`: a 3-signotope on `m ≥ 3` elements is a simple uniform rank-3 chirotope
  (`sigChi`); adding the line at infinity (`extendTop`). The Grassmann–Plücker relations on 5
  elements are checked by the kernel in `Fin5Check`.
* `SigLines`: vectors realizing the chirotope of a signotope with the line at infinity give lines
  realizing the signotope (`Pca.FlipGraph.PL.Realizes`).
* `Allowable`, `AllowableSig`, `AllowableEquiv`: simple allowable sequences (reduced words of the
  longest permutation) ↔ 3-signotopes, up to commutation of far letters (Felsner, *Geometric
  Graphs and Arrangements*, Thm 6.3 simple case, 6.16, Props 6.19/6.20 for `r = 3`).
* `LocalSeq`: characterization of local sequences (Felsner Thm 6.17).
* `Levels`: levels of crossings and `j`-edges (Felsner Lemma 4.13), the `≤ k`-level bound
  `k n - C(k+1, 2)` and its tightness (Felsner Prop 6.15), the packing bound for one level
  (Felsner Thm 6.14).
* `LevelsLower`, `LevelsConfined`: liberation sequences and confined transpositions (Felsner
  Lemmas 4.14, 4.15), the lower bound `3 C(k+1, 2)` for critical transpositions of an allowable
  sequence and for `(< k)`-edges of a signotope (Felsner Thm 4.16).
* `LevelsQuad`: convex 4-sets and `k`-edges (Felsner Lemma 4.11, Cor 4.12) and the lower bound
  `4 □ ≥ ⌊n/2⌋⌊(n-1)/2⌋⌊(n-2)/2⌋⌊(n-3)/2⌋` (Felsner Thm 4.10, exact form).
* `Counting`, `BitCode`, `ReplaceMatrix`, `CountingBound`: counting simple arrangements. A sweep
  is determined by the directions of the next crossings (`sweep_unique`); hence the local up/down
  code (Felsner Thm 6.6) and the replace matrix (Felsner Lemma 6.8) determine the arrangement, and
  the number `B_n` of 3-signotopes on `[n]` is at most `∏_k C(n-1, k) ≤ e^{C(n,2)} ≤ 2^{0.7214 n²}`
  (Felsner Thm 6.7) and at most `2^n 3^{C(n,2)}` (no immediate back-crosses).
* `PointSig`: a point set in general position sorted by `x` is a 3-signotope (`ptSig`), its
  levels count the points on one side of a line and `ConvexPos` is convex position; hence
  Felsner Lemma 4.11, Thm 4.10 (exact form) and Thm 4.16 for point sets in the plane.
* `PointGeneral`: the same without the assumption that the points are labeled by increasing `x`
  (relabel along a generic direction), and Felsner Prop 4.9 (five points in general position
  contain a convex quadrilateral).
-/
