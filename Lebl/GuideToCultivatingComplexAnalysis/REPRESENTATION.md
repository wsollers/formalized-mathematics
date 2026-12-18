# Guide to Cultivating Complex Analysis: representation

The import list is `Lebl/GuideToCultivatingComplexAnalysis.lean`. Manifest
names are relative to `Lebl.GuideToCultivatingComplexAnalysis.ChapterNN`.
Numbered items keep the book's numbers; `pNNN_lNN` identifies an unnumbered
item by page and line, with a suffix for distinct claims sharing a line.
Each item has a direct PascalCase `abbrev`. Dependencies are source items
in this book; the `mathlib` field lists selected references rather than
every lemma in a proof. See [SOURCE.md](SOURCE.md) for the locator rules.

## Introduction and Chapter 1

- The scalar field for differentiability is explicit. A real differential
  is complex linear exactly when it acts by a complex scalar. `basisOneI`
  orders the two real coordinates; matrix blocks use `Fin n × Fin 2`
  with vector components in the second index. Positive counting numbers
  use `ℕ+`; limit laws also allow an arbitrary initial term at index zero.
  `PlaneDomain` requires openness, connectedness and nonemptiness.
- Complex Riemann integrals use `RI`, `Has`, `Part` and `area` from
  `Lebl.BasicAnalysis1.Chapter05`, component by component on `[a,b]` with
  `a ≤ b`. The norm estimate uses small Darboux gaps and projection onto
  the integral itself. The right-endpoint sum estimate records the exercise
  hint independently. No Lebesgue-integrability substitution is used.
- `polar` writes the unit phase on the right. `Arguments` is set-valued
  and empty at zero. `PrincipalArgument` requires a nonzero input, takes
  values in `(-π,π]`, and jumps across the negative axis. A sector requires
  some representative in the indicated interval, not the principal one.
- `RiemannSphere` is `OnePoint ℂ`. `SphereLimit` uses a punctured source
  filter within the given set. At infinity the finite source filter is
  `cobounded ℂ`; an infinite output exceeds every finite radius. `EReal`
  occurs only for comparison. Reciprocal swaps zero and infinity. Partial
  operations use an outer `Option`, distinguishing undefined from a
  defined result equal to infinity. Neither sum nor difference of two
  infinities, the zero-times-infinity product, nor either indeterminate
  quotient is assigned a spherical value.
- The round sphere uses a complex horizontal coordinate and a real
  height. Projection sends the north pole to infinity, including at
  zenith angle zero where the finite cotangent expression is not used.
  `sphereChart` transports the topology. Chord and great-circle distances
  are compared by convergence for arbitrary filters, not identified
  numerically with the ambient product's maximum metric.
- `LFT` is a matrix representative in `GL (Fin 2) ℂ`. Its action on
  `OnePoint ℂ` gives the pole and infinity rules, including affine maps.
  `Psi` uses `[z:1]` and `[1:0]`. The Möbius group is the image in
  permutations, so nonzero scalar multiples act identically. Lines in
  `GeneralizedCircle` include infinity; circles have strictly positive
  radius. `realAxis` denotes the extended real line on this sphere.
- `CrossRatio a b c d` requires `NoThree`. With `[x,y]` the determinant
  of the two lifted columns, the projective pair is
  `([c,a][d,b] : [c,b][d,a])`. `ratio` and `pairRatio` are auxiliary
  evaluators, not partial arithmetic; only a nonzero homogeneous pair
  represents a point. The validity equivalence excludes `(0,0)` and the
  diagonal limit for two infinite entries uses only an eventually valid
  tail. The normalizing map sends the **second, third, fourth** entries
  to **one, zero, infinity**, respectively.
