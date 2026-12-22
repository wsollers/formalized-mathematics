# Representation

Namespaces follow `Spivak.DifferentialGeometry1.Unit`. Each source ID has a direct readable
abbreviation. A more general lemma is used only where the printed instance
specializes directly. A restricted statement is labeled as such; the broader
obligation is tracked separately. See [shared notation](../../NOTATION.md).

## Chapter01 · Manifolds

The neighborhood definition uses a metric, permits varying dimensions and
retains dimension zero. Local properties for fixed model spaces are separate
from the open-chart equivalence. The half-space coordinate `Fin.last n` is
numbered from zero. The boundary follows PDF 507:4–8 rather than the erroneous
existential half-space test. Other corrections on 507:2–3,9 concern the metric
and the pictures on printed 14 and 22. Spheres are metric spheres, projective
points are antipodal pairs, and no quotient topology is inferred from the pairs.

## Chapter02 · Differentiable structures

Use `∞` for smoothness. Ranks refer to finite-dimensional tangent spaces;
the image criterion for regular values works without differentiability.
Partitions use the σ-compact case. PDF 507:10–18 corrects Theorem 9 and
Problems 30 and 32; see the corresponding open records.

## Chapter03 · Tangent bundle and addendum

The position tag is retained in the model tangent map. Manifold tangent
vectors use `TangentSpace`, with the global smooth derivation model kept
separate. Sections in projection form include continuity. The dependent
field calculations are algebraic before imposing regularity. Orientation
comparison uses the sign of an invertible change of basis. See PDF 507:19–25.

## Chapter04 · Tensors, pullback and contraction

Algebraic duals are real linear maps. Differential evaluation is in the
point derivation model. Covariant slots accept vectors, contravariant slots
accept covectors. The trace agreement uses an arbitrary finite basis.
PDF 507:26–28 and 508:1–10 amend Theorem 2 and Problems 9–10.

## Chapter05 · Vector fields, differential equations and addenda

Use real time and `HasDerivAt` on the specified interval. For Theorem 3 the
coincidence time is arbitrary (PDF 508:11–15); the proof here still assumes
one Lipschitz bound on the region. The flow laws below do not assert existence
or smoothness. Commutators of operators and manifold brackets are distinguished.
The corrected Problem 17(d) is included in the problem gap.

## Chapter06 · Integral manifolds and related fields

The distribution data are submodules of individual tangent fibers. Constant
rank and the tangency criterion are separated from local smooth frames and
immersion data. The unique lift below is pointwise, not a proof of smoothness.
`RelatedOperators` is an intertwining law on test functions. Leaf slices are
modeled as fibers of a transverse coordinate map before imposing a topology.

## Chapter07 · Alternating tensors and differential forms

Alternation divides the signed permutation sum by the factorial. The exterior
algebra calculation is a separate quotient-algebra version. Model forms use
continuous alternating maps and the signed deletion convention for `extDeriv`.
Exactness includes a sufficiently regular primitive and is formulated in
positive degree. PDF 508:19–26 supplies a corrected diagram, volume reference
and cross-product problem.

## Chapter08 · Integration, chains and cohomology

The interval formula uses `IntervalIntegrable`, not an unproved identity with
all tagged sums. The chain group is the finitely supported integer module on
a given type of cubes. Signs follow the source, including the augmentation in
dimension zero. The cohomology layer is algebraic: take the input vector space
to be the closed forms, and the submodule to be boundaries from the correct
support class. PDF 508:27 requires adjacent overlaps in Problem 20.

## Chapter09 · Riemannian metrics and tubular neighborhoods

Inner products are real and positive definite. Norm preservation alone is not
used to infer preservation of the pairing for a nonlinear function. Path
lengths and distances are extended nonnegative reals; the distance uses C¹
competitors, and the comparison to the printed piecewise-smooth infimum is
open. Velocity and normal subspace calculations are fiberwise. The energy
has factor one half and variations retain both fixed endpoints.

## Chapter10 · Lie groups, invariant derivations and exponentials

Real Lie groups use `LieGroup I ∞`. Left-invariant derivations form a Lie
algebra without a chosen basis. The one-parameter subgroup laws are algebraic
before continuity or smoothness. The exponential identity uses the complete
normed algebra series for commuting arguments, not BCH. Point symmetries
use `a * b⁻¹ * a`. The corrected problem assumptions are on PDF 508:28–32.

## Chapter11 · Exact sequences, Euler characteristic and duality

The cochain complex laws are expressed in adjacent degrees by linear maps.
`Function.Exact` uses equality of kernel and image; the endpoints use zero
maps. The alternating sum of ranks has integer values and starts with a
positive sign. Euler cancellation takes symmetry as input, separately from
the geometric duality theorem. A normalized vector is used only off a zero.

## AppendixA · Non-paracompact manifolds and ordinals

Here the Hausdorff condition is separated from local Euclidean structure;
no metric is assumed in the definition. The metrization lemmas handle one
fixed chart model, not an implicit countability condition on all components.
An initial segment is represented by `InitialSeg`; for a proper segment use
`PrincipalSeg`. The countable ordinals are represented by the carrier of the
initial ordinal for `ℵ₁`. A cofinal sequence uses `ℕ` starting at 0. Its
nonempty, no-maximum domain models a nonzero limit, not the empty ordinal.
The long ray uses the lexicographic product with the half-open real interval;
only its ordered carrier is defined. Prüfer gluing uses positive height,
whereas the two sides of the Kneser chart shift height coordinates in
opposite directions. The two coordinate computations do not assert that
the quotient spaces have the claimed topology.
