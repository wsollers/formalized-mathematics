# Representation

Declarations live under `Lang.IntroductionToDifferentiableManifolds`. Names starting with a PDF row
refer to unnumbered material. PascalCase abbreviations are direct aliases;
there is no second proof or duplicate coverage credit. Dependencies name
other source records; `mathlib` lists principal reused declarations.
Standalone proofs using only library facts have no local prerequisites.

## Chapter01

Composition is diagrammatic in `CategoryTheory`; Lang's g after f is `f ≫ g`.
Use real normed spaces and continuous linear derivatives, not formal partials.
Pointwise differentiability is local; on a domain the maps are total extensions
and `Set.MapsTo` tracks the range. The chain rule and operator calculus do not
require finite dimension. The fixed-point statement needs a nonempty space;
`ContractingWith` allows zero as well as a positive contraction constant.

## Chapter02

`ChartedSpace` has one model per space. The chart laws and differentiability
statements below use that convention, not the book's variable-dimensional
atlas. `ContMDiff` uses explicit real models with corners; paracompactness
alone in Mathlib does not include Hausdorff separation, so retain `T2Space`.

## Chapter03

Tangent spaces are dependent fibers and their disjoint union is `TangentBundle`.
The identities below are about the underlying tangent map, not a proof of
the regularity upgrade on total spaces. The linear splitting statements
are fiberwise consequences, not the global bundle splitting theorem.

## Chapter04

An integral curve is a function on ℝ whose derivative condition is restricted
to the indicated interval. Compare two intervals by passing to the open interval
with maximum lower endpoint and minimum upper endpoint. The uniqueness
statement below is for finite endpoints; the global variant permits all ℝ.
The vector field is a differentiable section of the tangent bundle.

## Chapter05

In a real chart the bracket is `DW · V − DV · W`. Forms are alternating
continuous multilinear maps on `Fin n`; `extDeriv` uses the alternating sum
without an extra factorial. These results are chart calculations; the global
compatibility and uniqueness statements remain separate. `minSmoothness ℝ 2`
is the twice differentiable threshold used by Mathlib.

## Chapter06

In a graph chart the image fiber at `x` is `Set.range (fun u => (u, A x u))`.
The criterion is pointwise on the chart, not an assertion that all distributions
have a global graph. The Lie algebra is the tangent space at the identity;
`mulInvariantVectorField` transports a vector by left multiplication.

## Chapter07

Represent metric automorphisms by real linear isometric equivalences.
Symmetry is the inner-product condition on a linear endomorphism. The
exponential statements apply to complete normed real operator algebras;
`HasSum` includes convergence, not just a formal series identity.

## Chapter08

The ambient measure is any additive Haar measure on a finite-dimensional
real normed space; the same normalization occurs on each side. Null sets need
not be measurable. The Jacobian is an absolute real determinant, and the
integral theorem includes preservation of integrability. Singular-value
nullity here treats equal dimensions only, not the general Sard theorem.

## Chapter09

For a box of dimension `n + 1`, the coefficient with coordinate `i` omitted
is signed by `(-1)^i` for zero-based `i`. This absorbs the permutation in
the differential. Outward flux is upper minus lower; both faces use the same
remaining `Fin n` coordinates. The integral theorem is in components, not
a construction of global integration on manifolds with boundary.

## Chapter10

Orthonormal bases use `Fin n`. The determinant of a change of basis
distinguishes the two orientations; volume normalization assumes the supplied
rank witness. The circle integral specialization uses Mathlib's positive
orientation. It is not the several-variable sphere-integral identity.
