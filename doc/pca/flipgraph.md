# PcaFlipGraph: triangle flip connectivity of intersecting arrangements

Library `PcaFlipGraph`, root `CombinatorialGeometry/PcaFlipGraph.lean`, files `Pca/FlipGraph/`.

## What is proved

The main results of Alves Radtke, Felsner, Obenaus, Roch, Scheucher, Vogtenhuber (FROS below) on
arrangements of pseudocircles (`model.md`), all in namespace `Pca.FlipGraph`:

* `Marked.zipping` (`Zip.lean`, FROS Lemma 2): a lens of two curves whose arcs are all
  transversal can be swept by triangle flips until it contains no crossing.
* `thm_main_cipa` (`Final.lean`, FROS Theorem 4): the triangle flip graph of intersecting
  cylindrical arrangements of `n` pseudocircles is connected. Any two are joined by flips through
  cylindrical arrangements, up to isomorphism.
* `thm_main_ipa` (FROS Theorem 3): the triangle flip graph of intersecting arrangements of `n`
  pseudocircles is connected.
* `sphere_connected`: the same on the sphere, where every triangle may be flipped.

## Pseudolines: FROS Theorem 1 (`PL/`)

FROS Theorem 1: for `n ≤ 7` and `n ≥ 24` the triangle flip graph `F_n` of marked arrangements of `n`
pseudolines is `(n-2)`-connected. Proved: `Pca.FlipGraph.PL.thm1 (n) (hn : n ≤ 7 ∨ 24 ≤ n)`
(`PL/Large.lean`), from `thm1_le_seven` (`PL/Small.lean`) and `thm1_ge_24` (`PL/Large.lean`).

* Model (`PL/Defs.lean`): `F_n` is the flip graph of 3-signotopes (`flipGraph n` on `Sigs n`,
  adjacent = differ on one 3-subset), as in FROS section 1. `IsKConnected G k`: more than `k`
  vertices, connected after removing fewer than `k`. Lines `y = s i * x + t i` with increasing
  slopes realize a signotope (`Realizes`); `lineSigs s` is `F_Λ`. `IsShellable`: a shelling order
  in which every element is extreme among the later ones.
* FROS Lemma 9: `shellable_realizes` (`PL/Shell.lean`).
* `n ≤ 7`: as in FROS 3.2.1 and the combinatorial part of Proposition 2: every arrangement lies in
  some `F_Λ`, each `F_Λ` is `(n-2)`-connected and contains all shellable signotopes, and `n - 1`
  shellable signotopes are fixed, so one of them survives any deletion of `n - 3` vertices.
* `n ≥ 24` (FROS 3.2):
  * sweeping lemma for signotopes, relative to a set `W` (`sweep`, `PL/Sweep.lean`); every line
    lies in a fliple, a line in only one fliple is extreme;
  * FROS Lemma 12 (`mono_path`, `PL/Mono.lean`): a flip path to any shellable signotope that only
    flips triples on which the two differ, each once;
  * FROS Lemmas 15, 16 (`exists_good`, `PL/Good.lean`): a good set of `k` fliples with `5k ≥ 2n`;
  * FROS Lemma 17 (`card_conflicts_le`, `PL/Conflict.lean`): a fliple shares two lines with at most
    three other fliples;
  * the pairs `T_i` (`exists_pairs`, `PL/Count.lean`) and the paths (`escape`, `PL/Large.lean`).

Literature results cited by FROS without proof (`PL/Axioms.lean`):

* `fz_balinski` (axiom, TODO: prove): `F_Λ` is `(n-2)`-connected (FROS Corollary 11:
  Felsner–Ziegler 2001, `F_Λ` is the graph of an `(n-2)`-dimensional zonotope, and Balinski 1961).
* `stretchable_le_seven` (theorem): every signotope on `n ≤ 7` elements is realized by lines
  (Goodman–Pollack 1980, FROS [28]). Used for `n ≤ 7` only. Proved from
  `OrientedMatroids.realizable_rank3_of_simple` (simple rank-3 chirotopes on `≤ 8` elements are
  realizable; uses the catalog axiom `OrientedMatroids.finschi_rank3_complete`) via the library
  `Translate`: the signotope plus the line at infinity is a simple rank-3 chirotope on `n + 1`
  elements (`Translate/SigChirotope.lean`, Grassmann–Plücker on 5 elements checked by the kernel
  in `Translate/Fin5Check.lean`), and vectors realizing it give lines
  (`Translate/SigLines.lean`: an explicit linear map of positive determinant, dehomogenize,
  dualize).

Proved: `felsner_kriegel` (`PL/FK/`): every signotope on `n` elements has at least `n - 2`
fliples, i.e. every simple Euclidean arrangement of `n` pseudolines has at least `n - 2` triangles
(Felsner–Kriegel 1999, Proposition 2.1). Used for `n ≥ 24`. FK's proof (edge labels, Lemmas 5
and 6, Euler) runs in a sweep: a timing of the crossings (a linear extension of the order `≺` of
Bergold–Felsner–Scheucher) is the wiring diagram, a bounded face is a pair of consecutive crossings
of the same level, and FK's `⊕` labels become charges on crossings that depend only on the index
order of three lines. A triangle face is a fliple because its crossings are consecutive on its
lines.

`#print axioms Pca.FlipGraph.PL.thm1`: `propext`, `Classical.choice`, `Quot.sound`,
`fz_balinski`, `OrientedMatroids.finschi_rank3_complete`.

Deviations from FROS 3.2 (the route for `n ≥ 24`):

* The sweeping lemma is proved for signotopes (not taken from Snoeyink–Hershberger): rotate the
  swept line to the first position; a wrong pair that is minimal for the order `≺` of
  Bergold–Felsner–Scheucher gives a fliple. Lemma 12 flips such fliples one at a time instead of
  recursing on `A - ℓ`.
* FROS reach `n ≥ 24` with `k ≥ 3n/7` (no components of 3 or 5 lines in `H_A`; the 5-line case
  with the star arrangement is only sketched) and a set `B` of triangles with three conflicts
  whose argument has gaps (a flip can create triangles; `B` need not be compatible). Here only
  components with 3 lines are excluded, giving `5k ≥ 2n`, and the pairs `T_i` are chosen with
  Hall's theorem instead of greedily. Hall's condition holds if `k ≥ 10` and `k(k-4) ≥ 2(n-2)`,
  both true for `n ≥ 24`.
* Instead of `n - 2` internally disjoint paths and Lemma 18, the vertices of each path are
  described by the triples on which they differ from `A`; these sets are disjoint for different
  paths, so fewer than `n - 2` removed vertices miss one path.

## Main definitions (`Basic.lean`)

* `Marked n D`: an arrangement with a marked cell, the unbounded cell of a drawing in the plane.
  `Marked.Inside C f`: `f` is on the side of `C` that does not contain the marked cell.
  `Marked.Cylindrical`: some cell is inside every curve.
* `FlipStep`: flip of a triangle other than the marked cell (`Arrangement.flip`), with the marked
  cell carried along. `Reach` is its reflexive-transitive closure, `CylStep`, `CylReach` the
  versions through cylindrical arrangements. The flip graph is undirected (`flipStep_symm`).
* `Iso`, `IsIso`: a dart bijection commuting with `σ` and `α`, with a permutation of the curves,
  mapping the marked cell to the marked cell.
* `SphereStep`, `SphereIso`: the same without a marked cell.

## Axioms

Theorems 3, 4: none beyond `propext`, `Classical.choice`, `Quot.sound`. Theorem 1: in addition
`fz_balinski` and `OrientedMatroids.finschi_rank3_complete` (see above). The sweeping lemma is used as a theorem
(`Pca.Arrangement.sweepFirstMove`, proved in `PcaSweep`).

## Source

Y. Alves Radtke, S. Felsner, J. Obenaus, S. Roch, M. Scheucher, B. Vogtenhuber, *Flip Graph
Connectivity for Arrangements of Pseudolines and Pseudocircles*, https://arxiv.org/abs/2310.19711.

## Deviations from the paper

* Plane vs. sphere. FROS draw arrangements in the plane and flip only bounded triangles. Here the
  unbounded cell is a marked cell; the sphere version follows.
* Isomorphism keeps the orientation (no mirrors), as in FROS section 2.
* Zipping (Lemma 2) is proved as in FROS through Claims A and B (a source vertex gives a triangle
  with a side on the swept arc). Claim B uses simple directed cycles of chords and their regions,
  given as cuts over `ZMod 2`, with infinite descent on the size of the region, instead of FROS'
  induction. The lemma carries the crossing form of transversality, which a flip preserves
  literally. A lens with a closed chord is excluded by an extra hypothesis (`Lens.Sep`).
* Theorem 4 does not use the representation by pseudoparabolas. The canonical arrangement is
  characterized by sides (`Marked.Canon`, unique up to isomorphism by `canon_iso`). Sweeping a
  curve downwards becomes zipping the lens between it and the curves already processed. The
  order of the curves is read off from the nesting of their crossings on the first curve
  (`Order.lean`), by parity along walks.
* Theorem 3. Deleting a curve (`Arrangement.deleteOn`, `Delete.lean`) reuses the removal of the
  sweep proof and lives on a subtype of the darts, so flips of `A` and of `A − C'` act on the same
  darts. A flip with a side on `C'` does not change the deletion, and a flip without a corner on
  `C'` commutes with it. The mimicking step (`MimicRel`, `mimic_step`) follows FROS' three cases.
  The induction is on `n` (`reach_cylindrical`).
* FROS' remark that Lemma 2 also follows from Snoeyink–Hershberger is not used: the sweep may
  return a triangle at a corner of the lens, whose flip leaves the lens.
