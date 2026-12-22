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
