/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
/-
Great-pseudocircle arrangements: antipodal flips, Ringel's flip connectivity, Levi's extension
lemma (great version and signotope version), the extension theorem for signotopes of odd rank
(BFS Theorem 1.2), Levi's triangle theorem (`Pca/Great/Tri/`).
See `doc/pca/great.md`.
-/
import Pca.Great.Main
import Pca.Great.SigLevi
import Pca.Great.SigRank3
import Pca.Great.Tri.Levi

/-!
# Sources

* F. Levi, *Die Teilung der projektiven Ebene durch Gerade oder Pseudogerade* (1926): extension
  lemma, triangle theorem.
* G. Ringel, *Teilungen der Ebene durch Geraden oder topologische Geraden*, Math. Z. 64 (1956):
  flip connectivity.
* H. Bergold, S. Felsner, M. Scheucher, *An extension theorem for signotopes*,
  https://arxiv.org/abs/2303.04079: Levi via signotopes.
-/
