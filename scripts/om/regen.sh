#!/bin/bash
# Regenerate the oriented matroid catalog (rank 3, n = 3..8):
#   1. enumerate the classes and realize them (data/om/rank3_n*.json, about 2 minutes),
#   2. write the Lean catalog files CombinatorialGeometry/OrientedMatroids/Catalog/.
# Optional cross-check against Finschi's catalog (parsed pages kept outside the repository):
#   python3 -I scripts/om/enum_rank3.py 8 --compare ~/github/research/_private/literature/finschi
set -eu
cd "$(dirname "$0")/../.."
python3 -I -B scripts/om/enum_rank3.py 8
python3 -I scripts/om/gen_lean.py 3 4 5 6 7 8
