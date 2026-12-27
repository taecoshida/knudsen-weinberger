# Source and license record

## Fixed point proof

The local files `KWScarf.lean` and `KWBrouwer.lean` adapt the mathematical formalization in [math-xmum/Brouwer](https://github.com/math-xmum/Brouwer/tree/0733484a2d5abc562d22dadd403e8a9006730448), credited there to Yuwei Lyu and Kai Li. The files were read at revision `0733484a2d5abc562d22dadd403e8a9006730448`. The original MIT terms, including **Copyright (c) 2025 Math_XMUM**, accompany these files in [COPYING-Math_XMUM.txt](COPYING-Math_XMUM.txt).

| Upstream path | Git blob ID | Use |
|---|---|---|
| Gametheory/Scarf.lean | e202d7a8c1d0f3f31e5d8565d3c59a8442dfac3d | Combinatorial proof in KWScarf |
| Gametheory/Simplex.lean | 38600913e38ed6d204406c55eaf2b7a0eaf0dff6 | Simplex predicate only |
| Gametheory/Brouwer.lean | b294d4a85de8a9f5b1e108b412d6e0800da3ed90 | Fixed point proof in KWBrouwer |
| LICENSE | 8c1df41ba7b50443630dd4e1f9026a3da5393549 | Verbatim MIT notice |

Imports were reduced to relevant Mathlib modules and the local Scarf proof. The fixed point argument uses the direct Scarf theorem. The real simplex is proved compact as a closed slice of the unit cube. Coordinate estimates use the supremum distance on finite products directly. Adaptations include explicit real-distance simplification, local aliases and inspection commands. `KW.R.simplexFixed` in KWC05 connects this proof to the predicate used by the comparison project. The adaptation claims no credit for the upstream fixed point theorem.

## Scope

This package uses separately installed Lean and Mathlib. The MIT notice above concerns the adapted upstream material. It does not specify licensing terms for the other files.
