# Reading the formalization

## I. Incidence before coordinates

`Geometry Point` (PDF 7, §1) selects two families of sets of points.
Membership is incidence, inclusion is containment and intersection is the
common locus. This is the extensional presentation: distinct lines cannot
have the same extension by I.2 and I.7, and distinct planes cannot either by
I.4 and I.7. `Connection` takes the seven laws as local hypotheses, never as
global Lean axioms. “Two points” determining a join means distinct points;
the lines and planes compared in Theorems 1 and 8 must likewise be distinct.
`Set.Subsingleton` includes the empty intersection. The plane conclusion
identifies the entire common locus, not just a line contained in it.

`between A X B` denotes strict collinear betweenness, not closed segment
membership. The supplied proof of Theorem 3 makes distinctness explicit.
II.3 rules out the wrong middle points in the arrangement from II.4.
Interpolating inside a minimal initial segment would then shrink it, so
the original segment cannot be finite. No coordinates or density of the
real numbers are used. `HalfRay` uses a direction point on the line other than the
origin. A polygon lists its vertices once in cyclic order; only the open
sides must be disjoint, so adjacent sides may share a vertex. An angle
retains the vertex but not the order of the rays. `isAngle` restricts
the raw data to angles represented by noncollinear triples. IV.6 gives
two angle comparisons and does not assume Theorem 10. The argument on
printed p. 14 for an equilateral triangle uses only two equal legs.
`SameSide` is relative to the ambient line, plane or space in use.
`ParallelThrough` records all incidence conditions; Theorem 8 isolates the
uniqueness clause by fixing a plane and a line in it. The abstract comparison
law `CommonOriginal` applies separately to segments and angles. In
`ArchimedeanStepping` the sequence starts at the original point, index zero.
The maximality condition in the French-edition note is not assumed.

## II. Coordinate models

The domain in §9 is the intersection of real subfields closed under the
extra square root. Radius factorization requires an absolute value for a
negative first coordinate and a separate zero case. In §10 the chord
calculation proves failure of parallel uniqueness, not the validity of all
remaining laws. In §11 the arguments of `ShearedLength` are coordinate
differences. The two dot products are ordinary Euclidean ones, not those
of the sheared metric. In §12 eventual comparison is on representatives;
no field structure on all real functions is claimed.

## III. Proportion

The seventeen laws in §13 concern the real numbers, not Lean's `Complex`.
In §§14–17 we use commuting field coordinates for the algebraic consequences
only. The cross product of two intercept directions tests parallel directions
and does not exclude coincident lines. These calculations do not establish
the synthetic construction of segment arithmetic from Pascal. The original
geometric results remain separate open records.

## IV. Area versus content

`Equidecomposable` pairs lists of triangles in a chosen order; a decomposition
may list its pieces in any order. The content calculation starts **after**
passing to dissection classes. An `AddCommMonoid` models juxtaposition and
does not assume cancellation. Equal content uses a shared supplement.
Cancellation is valid in the target of an additive real measure. Neither
well-definedness under arbitrary refinements nor injectivity on content
classes is inferred from the common-altitude fan calculation.

## V. Desargues and left coordinates

`DivisionRing` deliberately does not grant commutative multiplication.
The affine calculation starts with a common scale and translation; it is
not the deduction of this representation from incidence alone. In §27 the
vertical case is separate. The graph of right multiplication by a noncentral
scalar cannot satisfy any nondegenerate left equation. This argument applies
in any division ring. The supplied rational quaternion example witnesses the
algebraic obstruction, not the existence of an ordered countermodel (§33).
In §29 simultaneous left scaling preserves both
the nonzero normal and the zero locus; right multiplication was not used.

## VI. Commutativity

Theorem 38 takes a `Ring` with a strict linear order and `Archimedean`,
not a `Field` or `CommRing`. Instead of bounding both factors by multiples
of a small increment as on pp. 69–70, scale a hypothetical positive
commutator by a natural number until it exceeds the positive first factor.
Bracket the scaled second factor by consecutive integers. Centrality of the
integer endpoints bounds the scaled commutator by that same first factor,
a contradiction. This version needs no division. The relation in §33
alone proves the obstruction, not existence of Hilbert's ordered series ring.

## VII. Constructions

Use a real subfield for the numerical closure test in §37; the variable
parameter problem and its geometric realization are separate. Total
positivity in §38 quantifies strictly over real embeddings, including
the empty family. `NonnegativeRationalFourSquares` applies the integral
four-square theorem to the numerator times the denominator, then divides
each witness by the denominator. This proves the constant case only.

## Appendix. Displacements

The group `G` is the given displacement group, not all permutations.
Its rotation subgroup at a center is the stabilizer. The orbit is defined
even for the center itself, but only a distinct starting point gives a
true circle in Hilbert's sense. Approximation of
source and target triangles simultaneously is closure in a product of two
triple spaces, not just closedness of each separate orbit. Allow repeated
entries, as in the special cases on p. 90. Fixing the center or repeating
one coordinate gives continuous maps whose preimages prove those cases.
These results hold without constructing the orientation-preserving action.
