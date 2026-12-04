/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Translate.SigChirotope
import Translate.SigLines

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
-/
