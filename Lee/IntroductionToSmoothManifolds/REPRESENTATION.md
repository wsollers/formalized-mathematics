# Representation notes

Use the shared [notation](../../NOTATION.md). `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`;
coordinate indices are shifted down by one. Manifold lemmas using independent
models `I`, `J`, `K` apply in particular to real finite-dimensional charts.
`M`, `N`, `P` can have different universes. Hypotheses used only to obtain
ambient structures are not needed by lemmas valid for all such structures.
A map already bundled with its laws supplies data, not a proof of existence.
The comparison with local extension through a boundary is not implicit:
`ContMDiff` uses derivatives within the model. Remaining bridges are open.
See `coverage/manifest.json` for individual source coordinates and Mathlib
names. Dependencies identify local declarations, earlier source links and
component obligations. `cross_references` preserves pointers to later
examples and problems or a parallel open statement, without making those
references proof prerequisites.

## 1 Smooth Manifolds

`p020_l34` keeps Hausdorff separation and a countable base in addition to
charts. Unlike Kinsey’s surface convention, no countability argument is
implicit. A chosen `ChartedSpace` carries the pointwise chart choices.
Proposition 1.11(b) remains open: Mathlib uses nonempty connectedness classes;
for an empty carrier the equivalence of the two vacuous conditions is separate.
Local finiteness is indexed. Use the index type of the collection itself
for the book’s family without repetitions.

## 2 Smooth Maps

`ContMDiff I J ∞ F` models smoothness, and `Diffeomorph I J M N ∞`
bundles both directions. `TopologicalSpace.Opens` supplies an inherited
atlas. The composition proof keeps all three models independent. The
pointwise ring and algebra structures are those on bundled smooth functions.

## 3 Tangent Vectors

`PointDerivation I x` uses the evaluation action at `x` rather than
identifying the tangent space with a model vector space. `fdifferential`
is the induced linear map on derivations. The bridge to the geometric
`TangentSpace` model is not assumed.

## 4 Submersions, Immersions, and Embeddings

`IsLocalDiffeomorph` is a pointwise existence assertion for partial smooth
inverses. Proposition 4.6(f) returns a bundled inverse with the *same*
forward map. It does not assume the connected patches of Theorem 4.5.

## 5 Submanifolds

For a subspace `S : Set M`, `Subtype.val` is its inclusion. Properness of
the inclusion is topological. The domain restriction lemma is proved more
generally for any smooth parametrization `i : P → M` and hence also for
a smooth immersion carrying a finer topology on its domain.

## 6 Sard's Theorem

`p146_l15` takes an indexed chart family, their domains and an ambient
measure. Use the family of **all** smooth charts, extended into Euclidean
space for boundary charts, with Lebesgue volume. The argument for 6.7
works with any family, without reducing to a countable atlas. The bridge to
rectangle coverings (Appendix C) remains open.

## 7 Lie Groups

Multiplicative notation `1`, `x⁻¹` and `x * y` is used throughout. The
division criterion assumes only the ambient smooth atlas and group data.
The two required structure fields are proved separately by composition.

## 8 Vector Fields

The real bracket is `⁅x, y⁆`. A Lie subalgebra is a linear subspace closed
under the bracket. Exercise 8.34 uses the actual kernel and range submodules
of the underlying linear map; no finite-dimensional hypothesis is needed.

## 9 Integral Curves and Flows

A global continuous flow is `Flow ℝ M`, in time-first convention. Unlike
maximal local flows it is defined on all of `ℝ × M`. The homeomorphism
statement is separate from smooth dependence on time and the initial point.

## 10 Vector Bundles

For a trivial bundle the projection is `Prod.fst` and a section has first
component the identity. The existence and uniqueness proof uses continuous
functions and sections as maps with predicates, so it retains the pointwise
inverse, not just a cardinality equality. Smoothness uses the product model.

## 11 The Cotangent Bundle

`Module.Dual ℝ V` is the algebraic dual, not the continuous dual. The
transpose reverses composition; only the bijectivity of canonical evaluation
uses the finite-dimensional hypothesis. Linear maps encode both additivity
and scalar compatibility.

## 12 Tensors

A covariant tensor is a real-valued multilinear map. Use `Fin k` for a
fixed arity. Two-slot products use a curried bilinear map; ordered real
pairs replace a two-coordinate column in the elementary example. The
abstract universal construction and its comparison remain separate.

## 13 Riemannian Metrics

The linear argument behind 13.9 is recorded separately, for a general
positive quadratic diagonal. For the full metric theorem one must still
assemble those fibers and establish smoothness of the tensor field.
The Euclidean formula uses the standard inner product on `EuclideanSpace`.

## 14 Differential Forms

`AlternatingMap` uses vanishing on repeated arguments. The swap law is
proved, not taken as a new axiom. For a top form a `Fin n`-indexed basis
records the dimension hypothesis. Proposition 14.9 handles singular as
well as nonsingular endomorphisms and keeps the determinant sign.

## 15 Orientations

For an old basis `e` and a comparison basis `f`, coefficients of `e` in
`f` give determinant `f.det e`. Orientation equality uses rays of top forms.
Two classes are exhibited constructively given a starting ordered basis:
exhaustion by two representatives and proof they are inequivalent.
The positive-dimensional case requires `[NeZero n]`.

## 16 Integration on Manifolds

Linear densities are a submodule of all real functions on ordered tuples,
not of multilinear maps. `e` supplies the dimension witness in 16.35(b,c).
The absolute value distinguishes density transport from the signed law
in 14.9. No manifold integral is identified with a coordinate integral yet.

## 17 De Rham Cohomology

Model three successive real form spaces by `U`, `V`, `W` with adjacent
linear arrows. The zero-composite law is an explicit input to the inclusion,
not a proof of the geometric `d² = 0` claim. `comap` along the kernel
inclusion realizes exact forms as a subspace of closed ones. The zero object
is tested with `Subsingleton`, not by selecting representatives canonically.

## 18 The de Rham Theorem

Inputs are the three abelian chain groups or the induced homology maps,
not a postulated homology computation. `A →+ ℝ` follows the special
real-coefficient convention of PDF 490. Composition is **reversed**.
The universal coefficient theorem and integration comparison are not used.

## 19 Distributions and Foliations

For an open region `U`, `L U` stands for its Lie algebra of smooth vector
fields and `D U` for the submodule of sections taking values in the
distribution. This is a section-level calculation, not a construction of
the distribution from tangent planes. The cutoff-and-locality step in the
converse of 19.2 remains open. In 19.4 the coefficients are evaluated at a
single point after expanding the brackets.

## 20 The Exponential Map

`LieAlgebra.ad ℝ L` is the infinitesimal adjoint representation on `L`,
not the group-level `Ad`. The endomorphism bracket is the commutator.
The verification via the Jacobi identity works in arbitrary dimension.

## 21 Quotient Manifolds

For a left action `p ∼ q` means that an element moves `p` to `q`.
Mathlib uses the reverse membership order, so the equality-of-orbits
proof explicitly reverses equality. The openness argument only needs
each action map continuous. The quotient type carries its quotient topology.

## 22 Symplectic Manifolds

Work on finite-dimensional real vector spaces. `ω.IsAlt` and
`ω.Nondegenerate` model a symplectic tensor. The `toDual` equivalence
accounts for the book's contraction convention; `ω.orthogonal` reverses
the two slots, so the first membership lemma proves the conversion.
`Disjoint` means intersection is bottom. The numerical condition uses twice
the dimension, not truncated natural-number division. The orthogonality
arguments only require the hypotheses shown, even when the book supplies
both alternation and nondegeneracy. Problem 22-1 is the proof of 22.5.

## Appendix A: Review of Topology

A.2(b) uses equality of every pair of values and hence includes maps with
empty source and target. Sequence convergence uses the filter at infinity on
`ℕ`; a finite change or a shift to positive indexing makes no difference.
`IsHomeomorph` is the predicate on the given unbundled function. Compactness
here is a finite-subcover property, separate from Hausdorff separation.

## Appendix B: Review of Linear Algebra

Vector spaces use real scalars; no finite-dimensionality is required for
the extension or factorization statements. Matrix rows and columns are
indexed by `Fin` starting at zero. Nonsingularity means `IsUnit` of the
matrix, not the existence of a total inverse operation. The inverse formula
therefore assumes nonsingularity, even though Lean can form `A⁻¹` always.

## Appendix C: Review of Calculus

Use `HasFDerivAt` at interior points of open domains. Maps are total with
arbitrary extensions away from the neighborhood of interest. Continuous
linear maps and bounded bilinear maps carry the continuity automatic in
finite dimensions. The quotient rule uses the inverse square as a scalar
on a functional, not division in a ring of operators. Use `ContDiffOn`
for the assertions on a specified open set; C.30 does not require that set
to be convex. A contraction factor is a nonnegative real strictly below one.

## Appendix D: Review of Differential Equations

`J` is the common time interval containing the initial time. Trajectories
can be extended arbitrarily away from `J`; `HasDerivAt` is used at its
interior points. D.4 needs no global Lipschitz constant: apply the compact
restriction theorem on the union of the two trajectories over the closed
segment between the comparison times. D.1(b) and D.6(b) only need one
continuous derivative. The latter uses time as an additional state variable.
For D.7(a,b) the inequalities specify the connected regular domain containing
zero. The seven calculations verify the displayed candidates and the given
initial data; no claim about maximality is implicit in a derivative formula.
