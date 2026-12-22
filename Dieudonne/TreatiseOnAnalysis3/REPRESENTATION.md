# Representation

Namespaces follow `Dieudonne.TreatiseOnAnalysis3.Unit`. Each source ID has a direct readable
abbreviation. A more general lemma is used only where the printed instance
specializes directly. A restricted statement is labeled as such; the broader
obligation is tracked separately. See [shared notation](../../NOTATION.md).

## Chapter16 · Differential manifolds

Charts are `OpenPartialHomeomorph` with the model dimension as a parameter.
`ContMDiff`, `mfderiv`, `TangentSpace`, `LieGroup` and `ContMDiffSMul` are
used on a fixed-dimensional model. Theorems stated for arbitrary models also
apply to the Euclidean and connected pure cases. This is not a construction
of a saturated atlas with different dimensions on different components.
Rank means the real finite dimension of the image. Immersion, submersion and
embedding use the differential conditions, not a stronger global chart axiom.

A fiber is a subtype, and a section on the base is a right inverse. Bundle
operations and one-form pullbacks are expressed fiberwise; regularity is
separate. Haar measure is an explicit argument; the integral in a chosen
positive reference form uses its given measure and an integrable coefficient.
The fixed-dimensional Sard statement is not arbitrary-dimensional Sard.
Homotopies use the unit interval. Coverings use `IsCoveringMap`; lifting uses
continuous maps and does not assert smooth structure on the universal cover.

## Chapter17 · Distributions and differential operators

The initial differentiability class is complex-valued with real derivatives.
`TestFunction` and `Distribution` specialize the real scalar Euclidean case;
`dsupport` lives in the ambient model and may meet the boundary. We use the
full model for statements about support, and do not identify a global complex
current with a real functional. Weak convergence is stated pointwise on tests,
not as convergence in the compact-convergence topology of the bundled dual.
Convolution on point masses and separated products records the actual test
values without assuming general convolution exists. Exterior differentiation
uses Mathlib's alternating sum on vector spaces. Connections use covariant
derivatives (section, point, direction); the geometric equivalence is open.

## Appendix · Multilinear algebra

The appendix continues the earlier volume at A.8. `Module`, `Module.Dual`,
`TensorProduct` and `TensorPower` keep the commutative base ring explicit;
annihilator dimension and double-perpendicular claims use fields. Dual maps
reverse composition. Exterior multiplication uses the quotient construction,
not an unproved identification with alternating tensors. Interior multiplication
is the transpose of **right** multiplication on the full algebra dual. The
symmetric algebra is also a quotient. Identities valid without rational scalars
are proved over general commutative rings. For A.18 the Leibniz equation is
kept separate from linearity, and its commutator proof needs no associativity.
