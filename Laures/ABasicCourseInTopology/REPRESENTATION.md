# Representation

The book belongs to both Gerd Laures and Markus Szymik. Its Lean namespace
is `Laures.ABasicCourseInTopology.ChapterNN`. Source-based declarations
have readable `abbrev` aliases. The ledger records a source item once,
not its auxiliary lemmas. `implemented` means a draft with a proof or a
new construction; `referenced` means direct reuse of an existing notion.
Neither status indicates successful elaboration.

## Chapter01

- `definition_1_1_1` keeps the real distance explicit when comparing
  metrics on the same type. `metricOf` builds a `MetricSpace` from its laws.
  `EuclideanSpace ℝ (Fin n)` uses Euclidean length. The ordinary real
  product uses the maximum distance, with `WithLp` for the other two.
- Use `𝓝`, `Filter.Tendsto` and `SeqContinuous` (preservation of the
  specified limit). Positive reciprocal radii and terms start at `n + 1`.
  Adjacent generators for a nonempty set of size `n + 1` use `Fin n`;
  `Fin` shifts the labels down by one. Permutation multiplication composes
  right to left. Prime orders use `padicValInt` away from zero. A complete
  ring with a dense isometric integer embedding models the completion.
- Paths are continuous maps on the closed unit interval with its volume
  measure. The integral metric is pulled back from real `L²`, not the
  quotient of paths by an extra identification. `continuousFor` writes
  the metric criterion without installing two competing instances.
- Mathlib orders topologies by reverse inclusion of open families:
  `⊥` is discrete, `⊤` indiscrete. Use `closure`, `interior` and `frontier`;
  the boundary formula is relative to the closure. The supplement's
  accumulation points are adherent points, not punctured limit points.
  `IsClosedMap` and `IsOpenMap` are paired with continuity where required.
- For finite spaces encode `x ⤳ y` by a Boolean table: any open containing
  `y` contains `x`. Reflexive transitive tables recover exactly the finite
  topologies. `Classifies` requires existence and uniqueness up to an actual
  homeomorphism. The nine-point example uses three directed chains, not a
  permutation action on the three-point carrier of the first question.
- Objects and arrows may have separate universes. Write `f ≫ g` for
  applying `f` before `g`. Use `CategoryTheory.Aut`, `TopCat`, `ModuleCat`
  and the one-object category `SingleObj`. Order comparability means an
  arrow in at least one direction, unique in its hom-set. The vertices of
  the ordinal category `[n]` are `Fin (n + 1)`.

## Chapter02

- For Figures 2.2–2.3 (PDF 32, printed 22), `circleSphere` uses the
  orthonormal basis of the complex plane. `KnotDiagram.shadow` records
  the planar projection in polar coordinates, with strictly positive
  radius. The lifts use the imaginary part of the third and fourth
  powers respectively. At a crossing the paired heights are opposite
  and nonzero. `crossingVisits` puts both strands on the twelve marked
  parameters `exp(iπk/6)`. `trefoilDiagram` and `eightDiagram` list
  precisely the pairs (over, under). Trace the printed curves as follows:
  - Figure 2.2, lines 21–26: start at the upper left toward the bottom.
    The upper left, bottom and upper right pairs are (1,7), (9,3) and
    (5,11). The successive visits are 1, 3, 5, 7, 9, 11.
  - Figure 2.3, lines 21–28: start at the upper right toward the middle.
    The upper right, middle, bottom and upper left pairs are (1,5),
    (10,2), (4,8) and (7,11). The successive visits are 1, 2, 4, 5,
    7, 8, 10, 11. In both traces the first visit is over and the
    remaining visits alternate. The comparison with the drawings is
    by inspection, not a theorem about ambient isotopy.
- Use `TopologicalSpace.induced` and `coinduced`. The initial family
  topology is an infimum; the final one is a supremum. In uniqueness
  statements it suffices to quantify over tests in the carrier universe
  (including the carrier with either topology). The composition criteria
  `initial_test` and `final_test` also allow unrelated test universes.
  Continuous arrows are bundled as `C(X,Y)` in the diagram statements.
- Products and sums are dependent functions and tagged dependent pairs.
  A pullback is an equality subtype of a product. Pushouts use `Quot`
  on the generating pairs of a disjoint sum, not a relation assumed
  transitive beforehand. `Collapse` is a pushout even for the empty set:
  the added point survives. Descent by constancy assumes nonemptiness.
- `Rn n` uses Euclidean length. `UnitSphere n` lies in `Rn (n+1)`;
  `Rim n` is the sphere bounding `Disk n` and is empty for `n = 0`.
  The interval and complex circle are Mathlib's `unitInterval` and
  `Circle`. The cone uses the product model `Rn n × ℝ` for the ambient
  topology. Real and complex projectivizations use the final topology
  from nonzero vectors; no global topology on arbitrary lines is imposed.
- The center cut in Exercise 43 retains two copies of the cut edge. A
  Boolean labels the half, with a radial coordinate measured from that
  edge. The sign of the twist does not affect its parity. The resulting
  cylinders are classified intrinsically, not as links in ambient space.
- A directed graph uses two endpoint functions and a discrete vertex
  space. In surgery remove the embedded open-disk portion, preserving
  the common rim via an embedding. This is not an assertion that the
  ambient frontier always equals that rim. The two low-dimensional
  families keep the embedding as a parameter; no unique homeomorphism
  type is implied by the index alone. Smooth and global manifold
  assertions are distinguished from the underlying quotient spaces.

## Chapter03

- Use `ConnectedSpace` and `IsConnected` with nonemptiness as in 3.1.1.
  `PreconnectedSpace` expresses just the clopen test. Constancy is pairwise
  equality of values; `Bool` codes the discrete signs. The discrete test
  needs only small targets since they include `Bool`; `p051_l09` also
  handles arbitrary target universes. Real intervals are `Set.OrdConnected`,
  including the empty interval. The original assertions sensitive to these
  distinctions have separate counterexample and correction records.
- Index the component sum by `ConnectedComponents` with each fiber given
  its subspace topology. Two-valued colorings represent clopen partitions
  of the mixed vertical rays. The sine space includes the **entire**
  vertical axis, not just the limit segment. Graphs of functions on real
  subsets live in the ambient plane, with both coordinates retained.
- The four individual axioms translate to `T1Space`, `T2Space`,
  `RegularSpace` and `NormalSpace` respectively. The book's *regular*
  and *normal* correspond to `T3Space` and `T4Space`. Closed-pair
  separation alone suffices for the extension theorem. Its separators
  are real maps with explicit unit bounds and endpoint equations;
  closedness and disjointness are hypotheses of the existence results.
  Support in the splitting results means the nonzero set, not its closure.
- In a dyadic chain, `N` counts the cells before the terminal whole space;
  extending the latter by a constant tail makes indexing total. At level
  `n`, `N = 2^n`. A band excludes the closures of all earlier cells,
  equivalently the immediately preceding closure by nesting, and excludes
  none at the first layer. The extension series indexes its first correction
  by zero, so the partial sum over `Finset.range n` uses exactly `n` terms.
- `Plane` uses real product coordinates with the usual product topology.
  Moving an isolated point across a line changes which complementary
  components have a puncture. A large connected exterior distinguishes
  the plane from the twice-ended punctured plane. This example is independent
  of the specific knot claims. The stable theorem uses `Rn a × Rn b` and
  restricts the composite of two ambient shears.
- The literal complete regularity predicate `UnrestrictedPointSeparation`
  tests even sets containing the point. For the repaired supplement use
  `T35Space`: separate only exterior points and require closed singletons.
  The nonnormal example is a separable subspace of a real product with
  continuum many isolated labels in a closed slice. For Exercises 58–60
  use continuous maps (including sections), the Chapter02 fiber product
  and the pushout collapse, including its extra point in the empty case.

## Chapter04

- `CompactSpace` and `IsCompact` mean the open-cover condition alone.
  Use `LocallyCompactSpace` for a basis of compact neighborhoods, not just
  one compact neighborhood at each point. The latter suffices under
  `T2Space`. Normality is still `T4Space`. At infinity in `OnePoint X` the
  complement must be **both** compact and closed in `X`.
- Compactness and the closed-projection criterion can be tested within
  the carrier universe. `IsProperMap` is related explicitly to continuity,
  closedness and compact fibers. For the strip projection the target circle
  represents the endpoint quotient by Chapter02's `example_2_4_7`.
- Capped clearance is one when the complement is empty, not Mathlib's
  real-valued distance to the empty set. The separate radius repair uses
  half the uniform lower bound. `SeqCompactSpace` uses strictly increasing
  subsequence indices. Decimal position zero is the first fractional digit;
  the ternary avoidance condition includes exponent zero, testing the
  original middle third. Reciprocal points are indexed by `1/(n+1)`.
- A proper filter is a `Filter` with `NeBot`; refinement reverses inclusion
  of member families. A `FilterBasis` must also exclude the empty set.
  The evaluation closure is a subspace of the full interval cube. Its map
  is an embedding under the Chapter03 `T35Space` convention. Extension to
  compact Hausdorff targets is distinguished from unrestricted compactness.
- `C(X,Y)` has the compact-open topology. Exercise 80 uses `Prop` with
  its Sierpinski topology to distinguish coordinate continuity from
  continuity of the inverse pairing. Exercise 81 uses the Chapter02
  collapse of the integers and a closed saturated union of graphs indexed
  by naturals; the rational variable approaches irrational centers.
- `LocalProbe` ranges over locally compact spaces in the carrier universe
  without imposing Hausdorffness. `KSpace` uses `WithGeneratedByTopology`;
  `KProd` generates the ordinary product. `ProbeMap` first induces a
  topology by restriction into compact-open map spaces. `KHom` then
  generates that topology, not the original compact-open topology.
  `WeakDiagonal` includes generation and tests the diagonal in `KProd`.
  Reflection uses the quotient by the intersection of all relations closed
  in that generated square. The arrow laws, natural projection and hom-set
  equivalence are stated on bundled continuous maps.

## Chapter05

- At `p094_l35` (printed p. 86, PDF 94:35–36), the hypothesis is
  `remark_5_1_3`, not `LieGroup`. In the identity chart the slice with
  first argument fixed at the identity is locally the identity map.
  The implicit solution gives a smooth candidate for the inverse. Its
  product with the input stays in the chart by continuity, so chart
  injectivity and the group law identify it with the actual inverse.
  Translating to and from the identity uses only smooth multiplication.
- Actions are jointly continuous. The law predicates use curried functions;
  `MulAction` with `ContinuousSMul` supplies the corresponding left action
  interface. A right action becomes a left action of the opposite group.
  On self-homeomorphisms the topology here is induced by the forward map
  into `C(X,X)`, without imposing inverse continuity by definition.
  `GMaps` uses the subspace topology from the compact-open map space.
- Use `G ⧸ H` for the classes `gH` from right multiplication, not the
  Chapter02 collapse. `Transitive` includes nonemptiness. Weyl translations
  act on the right; composition of functions reverses their order. The
  normalizer criterion uses injectivity, not just equivariance.
- One-dimensional general linear and unitary actions use scalar units and
  norm-one scalars. The three-dimensional block example splits off the last
  axis. For real and complex Euclidean spaces, `Rigid` uses linear isometric
  automorphisms with the topology of their columns in a fixed orthonormal
  basis. `Frame` uses ordered tuples and `Planes` uses orthogonal projection
  operators; the span map proves this is the quotient topology. Frame
  changes precompose a frame, distinct from applying a fixed ambient matrix.
  Stabilizer factors act on the plane and its orthogonal complement with
  explicit coordinate dimensions. Full flags include the forced zero and
  whole-space endpoints. Projective lines reuse `Chapter02.lineTopology`.
- `Transport` puts the original point first; Mathlib's `ProperSMul` puts
  it second, so `properAction_iff` swaps the factors. The half-plane rotation
  stabilizer uses real matrix entries satisfying the unit-circle equation.
  Exercise 93 uses positive degree. Exercise 96 uses the punctured product
  subspace and separates its two axis orbits by distinct sections, not by
  disjoint neighborhoods.

- For `p103_l25_higher` (p. 95, PDF 103:25–26), use the later
  `Chapter07.projectivePhase` and multiply the phases of the unordered
  lines. Fixing all but one phase at one splits this map. Exercise 117
  and Example 8.5.4 then distinguish the two spaces. This supplied proof
  does not identify the fibers with simplices or include degree one.
- In `p103_l17` (p. 95, PDF 103:17) the unordered lines are sent to the
  coefficients of the product of their `n` linear forms. In `p103_l26`
  (PDF 103:26) the map to the circle is the product of the doubled phases of
  the `m+1` unordered lines, so its fibers are simplices of dimension `m`.

## Chapter06

- `Paths X` and `FreeLoops X` carry the compact-open topology. `Path x y`
  is the subspace with prescribed ends. The two partitions by endpoints
  are equivalences of types, not homeomorphisms. Moore paths have constant
  extensions on both sides of their real time intervals. Restriction
  recovers the finite-interval model, including length zero.
- `PairwiseJoined` does not require an inhabitant. Mathlib's
  `PathConnectedSpace` does, as does Chapter03's connectedness convention.
  `Components` is `ZerothHomotopy`; categorical maps use `TopCat`. In
  Figure 6.2 the extra real line in the sine example is the horizontal axis.
- `Classes` uses cylinder homotopies, with the mapping-space comparison
  made for locally compact domains. `HoTop` wraps spaces to keep the
  quotient category distinct from `TopCat`. Exercise 105 writes the
  ambient dimension as `m+k`, using a Euclidean two-block norm; `Rim 0`
  is empty. Exercise 106 uses Chapter05's rotation stabilizer, and 107
  indexes signs or circles by the selected coordinates themselves.
- The trefoil in the note to Exercise 105 is the set of pairs `(a,b)` on the
  unit sphere for which `x³+ax+b` has a repeated root, parametrized by that
  root. It is not identified with the diagram in Figure 2.2. `Suspended X` is
  the unreduced suspension, a quotient of `X × [-1,1]`; it is used only for
  nonempty spaces. "Stably" is proved in the strong form that one suspension
  suffices.
- `Wrap` uses one full turn per real unit and restricts to Chapter02's
  `turn`. `travel` continuously lifts the quotient of a loop by its value
  at one, starting at zero. Its final integer agrees with the increment of
  every lift of the original parametrization. Homotopy lifting holds also
  for disconnected parameter spaces, as needed in Exercise 110.
  `Multiplicative ℤ` denotes the additive integer group in product notation.
  Continuous descent of `travel` gives an inverse on based degree-zero
  maps without requiring the proposed compact-set image equality.
- The disk is the closed complex unit ball. Planar loops avoid a specified
  point by subtype. The contour integral uses a single positive turn;
  `RegularTrace` requires a differentiable parametrization with continuous
  derivative. For immersions the velocity is continuous and nonvanishing,
  so its rotation number uses degree even without a second derivative.

## Chapter07

- `PathGroupoid X` is Mathlib's `FundamentalGroupoid X`. Arrows have
  fixed endpoints, not just a fixed component. Composition `p ≫ q`
  traverses `p` first. In the endomorphism group this composite is
  `q * p`. Transport between two vertex groups uses an actual path or
  the track of a specified homotopy. Free loops instead give conjugacy
  classes. The cubical model collapses the boundary to a marked point;
  in dimension zero the empty collapse adds a separate point.
- `TwoOpen U V` requires openness of both subsets and union equal to the
  whole space. Groupoid descent does not require connectedness. For the
  full subgroupoids on a mark set `A`, `Hits A` is required separately
  on `U`, `V` and `U ∩ V`, using paths inside the subset in question.
  The based pushout fixes `x : ↥(U ∩ V)` and asks that any two points of
  that overlap be joined there. The proof retains marks on unrelated
  components instead of assuming all of `U` and `V` path connected.
- `GroupPushout` is the commuting square with unique descent to groups.
  Free products use `Monoid.Coprod` on groups. A circle wedge identifies
  two points directly, whereas `Bridge.Link` glues a whole interval by
  its two ends. Cell attachments use Chapter02's rim inclusion. The
  punctured chart and a radial homotopy transport the based group
  computation to the original attaching map, with normal closure in
  the old vertex group. A signed degree gives modulus its absolute
  value; modulus zero denotes the infinite cyclic case.
- At `p155_l20_attachment` (p. 148, PDF 155:20–26) the point one of the rim
  goes to the corner `(1,1)` of the square. The product in the fundamental
  group is Mathlib's, where the later path is the left factor. With that
  convention the attaching loop is exactly $aba^{-1}b^{-1}$; starting at the
  corner `(0,0)` and reading paths left to right gives the same word.
- At `p155_l16` (p. 148, PDF 155:15–17) both circle marks are 1.
  The supplied proof keeps the first circle fixed. At time t the second
  loop starts at position t on the interval, travels to its far end,
  runs once around the circle and returns to t. The interval itself
  scales by t. The endpoint equations give descent to the link, and
  after collapse the moving endpoints agree at the wedge point.
- The Möbius strip is the closed unit disk bundle of the real tautological
  line; the punctured projective plane uses the full bundle. `splitFrame`
  chooses linear coordinates. A nonnegative final coordinate cuts out
  the closed hemisphere in these coordinates, and radial normalization
  does not change a projective point. The torus is `Circle × Circle`;
  `Lattice.GL` denotes automorphisms of the rank-two integer lattice
  with the discrete topology. The homeomorphism-space splitting is a
  product of spaces, not an assertion about multiplication of factors.
- Exercise 123 (`exercise_7_3_123_infinite`, p. 153, PDF 160:25–26)
  uses the direct limit of the cell inclusions starting at the projective
  plane. A set is closed exactly when its trace in every stage is closed.
  If a compact set escaped every stage, choose a point outside each
  successive stage. Each tail is closed by the finite-trace test, but
  these nested nonempty tails have empty intersection. The resulting
  compactness bound applies to a loop and separately to a homotopy;
  stage embeddings preserve the topology and reflect fixed endpoints.
- At `p159_l14` (printed p. 152, PDF 159:13–14) the orientation is
  the ordered pair of positive circle angles. The centered parametrizations
  are local homeomorphisms with translations as changes of sheet. The
  supplied proof tests positive frames on the derivative of a local lift
  fixing zero. Local injectivity makes that lift unique near zero. For the
  displayed matrix homeomorphisms the linear lift acts on signed area by
  the determinant. The alternating integer pairing of the two winding
  coordinates specifies the orientation on the lattice. `topologicalSign`
  tests its preservation for any homeomorphism at any base point.
  `agree` compares the two tests on the matrix representatives at the
  identity; it does not assume every homeomorphism is differentiable.
- A surface model, a word presentation and an identification of the
  fundamental group of the model are distinct assertions. In particular,
  comparisons of abstract presentations and algebraic pushouts do not
  close the corresponding geometric records.
- `Shape X w` (pp. 149–150) records what the surface calculation carries
  through a connected sum: plane charts, a free group for the complement of
  any point, and the word `w` or a turned copy of it for the rim of any
  embedded disk. Disks are arbitrary topological embeddings of the closed
  unit disk. `HandleModels` and `CrosscapModels` allow a new choice of disks
  at every step, so the results do not use independence of the choice.
  Words are read in some free basis, which is not claimed to be the one drawn
  in Figures 7.13 and 7.15.
- `GraphRealization` allows any sets of vertices and edges, loops and
  repeated edges included, and need not be connected. In `p154_l34` the
  path groupoid is restricted to the vertices of one component; it is free
  on the edges there. A point inside an edge is joined to the source.
- In `p153_l29` (p. 146, PDF 153:29–31) the based space of `G` consists of all
  functions from the open unit interval to `G`, modulo left translation.
  Functions may be nonmeasurable: their distance is the outer measure of the set
  where they differ. This is only a pseudometric, so the space need not be
  Hausdorff. The source asks for no separation here.

## Chapter08

- Supplement (printed 161, PDF 168, lines 12–16): `planePolynomial`
  represents a finite sum of monomials with exponent pairs. In `p168_l15`
  analyticity is derived, not assumed. `CurveChart` uses the subspace
  topology of the original equation. The inverse of `(x,y) ↦ (x,r(x,y))`
  restricted to `(t,0)` is analytic into the ambient plane. This is a
  pointwise construction: it does not furnish a common neighborhood for
  different sheets. The repeated equation in `p168_l14_counterexample`
  distinguishes smoothness of a set from regularity of its equation.
- `Covering` is `IsCoveringMap`, without a surjectivity assumption.
  `Sheets` packages continuous open sections with unique labels over an
  open set. The label type acquires the discrete topology when assembling
  a chart. `Cover B` bundles the total space and projection; morphisms
  are continuous maps commuting with the projections.
- Angles for `Wrap` are turns, not radians. The number of sheets for a
  nonzero integer power is its absolute value. `Nat.card` and subgroup
  index use zero for infinite cardinality; an equivalence with the coset
  set, not a numerical zero, describes the infinite case.
- Examples 8.5.4 (PDF 182, printed 175, lines 17–29): `circleModel 0`
  is `Wrap`, marked at zero. Positive powers are marked at one. The
  supplied proof `example_8_5_4_circle` uses the winding isomorphism to
  identify the marked images with the subgroups of multiples, then
  lifts the coset isomorphism through the fiber functor. The printed
  count includes zero; `p182_l24_corrected` restricts only the finite
  count, and `p182_l24_counterexample` proves infinitude at zero.
  In `example_8_5_4_symmetric`, membership of the three transpositions
  and one three-cycle determines a subgroup. The three stabilizer
  quotients are identified with the same action on `Fin 3`; this gives
  rigidity directly, without using the subsequent Weyl group formula.
- The Klein bottle here is the torus modulo a half-period translation
  and reflection of the second circle. The strip uses the corresponding
  involution of a cylinder. For Exercise 124 (p. 153, PDF 160:27–31),
  `KleinSquare.model` parametrizes half the first circle and all of
  the second. The two vertical edges agree exactly after reflection.
  The supplied group proof uses the later universal cover (Fig. 8.9,
  PDF 185) rather than assuming an attaching word. In `KleinMotions`,
  $a(x,y)=(x+1/2,-y)$ and $b(x,y)=(x,y+1)$. In the presented group
  the relation gives normal forms $b^n a^m$; in the deck group the
  image $(m/2,n)$ of the origin proves uniqueness and exhausts the
  fiber. No comparison of the strip with the tautological bundle is
  inferred.
  For Fig. 8.7 (p. 167, PDF 174:4–19) the self-maps lift to
  $(3x,y)$ and $(x,3y)$. In `KleinTriples` transport uses the inverse
  deck endpoint (PDF 187:21–23). Label $i$ in `Fin 3` starts over
  $(-i/6,0)$ on the left and $(0,i/3)$ on the right. Labels begin at
  zero instead of one. The reverse cycle in Example 8.5.9 (p. 177,
  PDF 184:25–30) lifts because it commutes with all transports.
  Exercise 145 (p. 182, PDF 189:5–8) uses the geometric generators
  to extend the finite table comparison to an isomorphism of covers.
- Path lifting defines a left action. A local system is a functor on the
  fundamental groupoid. Its total space consists of pairs of a basepoint
  and a fiber element, with opens defined by local continuation, not the
  disjoint-union topology. For classification the fibers and base are in
  the same universe. Transitive objects have a nonempty underlying set.
- The deck group acts on maps from the universal cover by inverse
  precomposition. Pointing is the category of elements of evaluation;
  the chosen point need not be fixed by the loop group. Exercise 148
  translates the subgroup/intermediate-field correspondence in Artin's
  *Galois Theory*: a field embedding becomes a marked map from the
  universal cover, and inclusion of intermediate fields reverses the
  direction of covering arrows. The fixing subgroup, index and
  normality criterion are expressed for that action.
- In Example 8.5.15 (p. 180, PDF 187) `spin` is conjugation on the
  imaginary quaternions, written out as a real matrix in the quaternion
  coordinates of a special unitary matrix. The solids are the convex hulls of their
  vertices, with coordinates in ℤ[φ] stored as pairs of integers so that
  the finite checks run in the kernel. `symmetries` is the group of
  rotations carrying a solid onto itself. The five letters are the five
  triples of perpendicular axes through edge midpoints. `binary` acts on
  `UnitSphere 3` by left multiplication of unit quaternions.
- Connected two-sheeted orbits for a genus presentation are counted
  by nontrivial parity characters. The geometric application is kept
  separate. The circle–sphere wedge is the union of the two coordinate
  axes in the product, with universal cover given by based path classes.
- The book gives Figure 8.8 as a picture. `wordGraph` has the free group on
  two letters as its vertices and an edge from `w` to `w * g` for each
  letter. `unroll` winds the edges of each letter once around its circle.
  `Directions w` lists pairs of an edge and one of its ends at `w`.
- For `p188_l18` (p. 181, PDF 188:18–20) the book asks for suitable
  conditions without stating them. Here `E` is a separably closed Galois
  extension of `k`, the algebras are finite étale over `k`, and the sets are
  finite with a continuous action of the automorphisms of `E` over `k`.
  Fields correspond to nonempty transitive actions.

## Chapter09

- `TrivialProjection` uses a homeomorphism over the base. A local chart
  is a `Bundle.Trivialization`. An overlap map is ordered target first;
  the Mathlib method `source.coordChange target` takes the opposite order.
  We use Chapter05's forward compact-open topology on automorphisms. The
  converse construction requiring continuous inverses is recorded separately.
  A `G`-trivialization is a **compatible** global chart, not an arbitrary
  homeomorphism over the base. Exercise 153 is a pullback question with a
  complete statement below its short caption; it is included.
- At `p192_l32` (p. 185, PDF 192:32–34) a product chart would already
  identify the total space with a torus. The associated-space comparison
  transports this to the glide quotient, whose loop group is nonabelian.
- In a principal chart `g` acts by right multiplication by `g⁻¹`. `Principal`
  records compatibility with an existing action; `bundleAction` constructs
  it from a maximal atlas. Associated spaces divide by the simultaneous
  action. The interval and circle examples use the Chapter08 involution
  quotients. `Reflection.Root` separates the antipodal circle from the
  conjugation circle. Pulling the reflected interval back to the root
  circle gives a product. Its height changes to one minus itself at the
  opposite root, which forces two sections to intersect. Marked fiber
  coordinates invert the action label to match the path-product convention.
- At `p200_l09` (p. 193, PDF 200:9–12), `DeckAssociation.assemble`
  uses the simultaneous left action on the total space and the discrete
  labels. The equality `[u,gm] = [g⁻¹u,m]` matches inverse precomposition.
  The natural label comparison transports the equivalence of Chapter08
  to one whose inverse is this specific associated-cover functor.
- In Example 9.3.4 (`example_9_3_4_modulus`, p. 195, PDF 202:16–24),
  the cyclic group has order `d.natAbs` for nonzero `d`. Reducing
  Bézout identities gives unit weights; for negative `d` the two
  numerators change sign so the generator still has the printed phases.
  At zero the group is the integers and division is undefined in the
  source. Lean's totalized division gives phases one, so the generator
  fixes `(1,0)` even for coprime weights. This is not a lens bundle.
- The remark after Exercise 126 (`p161_l08_lens`, p. 154, PDF 161:8–9) gives no
  parameters. `p161_l08_lens_corrected` uses weights `b` and 1 and order
  `a.natAbs`. Determinant minus one is reduced to one by conjugating a disk.
- For vector bundles the topology on the dependent sum is a parameter,
  not necessarily the coproduct topology. Linear charts use bases, with all
  choices off the open region immaterial. In `p204_l16` each input chart
  is just a family of bijections. Transport from any covering chart gives
  a single module structure per fiber for which all the original charts
  are basis coordinates on their domains. A field of bases is a frame of
  sections precisely when every column is continuous. The variable-rank
  example uses the coproduct over a discrete index set. The tautological
  total space uses the ambient `n` coordinates. Projective tangent charts
  choose the positive representative of a line and lift its tangent vector
  with the same sign; the model is the specified simultaneous-sign quotient,
  not an identification with a separately defined smooth tangent functor.
- The frame bundle of Example 9.2.3 and the classification on printed p. 198
  (PDF 205) use real scalars. A rotation moves a frame by its inverse, so
  that the action is a left action. The displayed local chart corresponds
  to the inverse of the group coordinate used in `frameChart`.
- In the classification a bundle isomorphism is a family of linear
  isomorphisms whose total map and inverse total map are continuous. The
  source asks for a sufficiently large ambient dimension. For existence
  the bound depends on the bundle. For uniqueness we add zero coordinates
  (`stabilize`) until the two maps are homotopic; the bound depends on the
  two dimensions. Hence `p205_l31` uses maps into Grassmannians of all
  ambient dimensions, identified when they become homotopic in a common
  larger one. Its isomorphism classes use fibers in the lowest universe.
  This loses nothing, since `p205_l26` has no universe restriction and
  gives an isomorphic bundle with such fibers.
- The operations on printed p. 198 use the fixed ranks of Definition 9.4.1.
  The supplied construction gives the actual fiberwise vector spaces the
  final total-space topology for all induced local frame maps (Chapter02).
  On overlaps the coordinate maps are continuous by the block, tensor,
  inverse-transpose, and rank-one matrix formulas. We read “external
  powers” in the Cartan calculus remark as exterior powers: the entries
  are minors, including the empty determinant in degree zero. Above the
  original rank the indexing set is empty and the rank is zero.
- For `p205_l10`, `p205_l12` and `p205_l40` (printed p. 198, PDF 205)
  use the two open sections of the orbit space in Exercise 96. The
  fibers are copies of the real line, with the **total** topology glued
  from the two frames. Off the origins the second basis vector is the
  signed coordinate times the first. Orientation means choosing a ray
  continuously, i.e. with locally constant sign in each frame. Duality
  uses the induced dual charts, not an arbitrary topology on the duals.
  Flatness is tested against every possible flat atlas, not just the
  two charts used in construction. This non-Hausdorff example makes
  no claim against metric self-duality over paracompact Hausdorff bases.
- A Serre lifting problem has time first and parameter `Fin d → I`,
  including `d = 0`. Bundle lifting uses finitely many moving time fronts
  subordinate to chart neighborhoods. For `p207_l12` the supplied proof
  uses the same Lebesgue subdivision but replaces the induction over faces
  by overlapping closed boxes. Clamping each coordinate retracts the
  parameter cube onto one such box. The elapsed time vanishes on its
  boundary and at the previous front, so both pastings preserve the
  given lift even when a lift of a constant path moves in the fiber.
- Figure 9.4 uses the same rays as the retraction in Figure 9.5. With
  time `t` and exit radius `r`, the involution replaces `2 - t` by `1/r`
  and `r` by `1/(2 - t)`. It takes the bottom and sides onto the top;
  a time reflection then takes the top onto the bottom. The printed
  inclusion in Remark 9.5.2 is still false.
- The boundary restriction proof uses radial exit onto the bottom and
  sides and keeps the parameter fixed.
  For relative lifting the supplied proof starts at that radial exit,
  increases its denominator from the exit radius to one and reads the
  lift at time one minus the radius. This time is zero on every prescribed
  face. This argument requires neither uniqueness of lifts nor the
  ambient homeomorphism in Figure 9.4.
- Higher groups use Chapter07's relative cubical classes, with the
  constant class distinguished even in degree zero. The connecting map
  lifts in the first coordinate; multiplication uses a transverse one.
  The top of a prefix-path lift lies in the actual endpoint fiber,
  identified with based loops by Corollary 9.5.8. Evaluation recovers
  the original cube, so injectivity in degree zero does not rely on
  a kernel argument for pointed sets. `LatitudeSphere`
  separates the suspension height from the remaining Euclidean coordinates;
  the radial extension is continuous even at the poles.

- The supplied approximation in `p211_l31` (p. 204, PDF 211:30–33)
  clamps real coordinates to the cube before smoothing. Sweeping the
  approximant along the base vector still has dimension at most `m+1`,
  below the ambient `n+1`. A small translation avoids this whole line.
  The cutoff is the distance to the basepoint capped at one, so the
  radial homotopies fix all faces. This also works in degrees zero and one.
- For Exercise 160 (`exercise_9_5_160`, p. 205, PDF 212:35–37), the
  Hopf projection uses `realSphereModel` and homogeneous coordinates.
  Removing `[0:1]` gives the affine chart `[1:z]`. Dividing a lift by
  the phase of a nonzero component gives a local section independent
  of the lift. Exactness uses the actual marked fiber in degrees two
  and three; the answer inverts the induced map as printed.
- Cofibrations (p. 204, PDF 211) are tested against acyclic Serre
  fibrations in the same universe as the spaces. Attaching disks is
  Mathlib's relative cell complex for the disk boundary inclusions, in any
  number at each stage of a well-ordered filtration. `p211_l25_cell` states
  the case of one disk for Chapter02's adjunction space.
- The suspension in `p212_l14` (p. 205, PDF 212) is reduced. In the next
  sphere, the circle over a point `v` has the segment from the marked point
  to `v` as its diameter, so the circle over the marked point is constant. For
  a sphere map, the height has the same sign before and after the change from
  this model to the radial one in `p211_l35`. The two cubes are never
  opposite, and the normalized segment between them fixes the boundary.

## Chapter10

- Work over `TopCat` with opens ordered by inclusion and presheaves valued
  in types in the same universe. The sheaf predicate is compared to
  unique gluing, including the empty cover. A section of a space over
  the base is continuous. `liftCondition` also allows a nonidentity
  base map and imposes the corresponding equation pointwise.
- On the point we use the equivalence given by global sections, not
  literal equality of functors with their double composites. The empty
  component is uniquely isomorphic to a singleton. Local Hom uses the
  slice site, compared with sheaves on the open subspace. Descent uses
  test opens inside the patches: their preimages under inclusion are the
  same opens viewed in the subspace. The comparison with any other
  realization is unique among isomorphisms respecting all the charts.
- Stalks use the neighborhood colimit, with an explicit quotient by
  agreement on some smaller open. For a skyscraper the support point
  specializes to the test point, not conversely. The germ topology is
  final for all section maps, not the coproduct topology on the stalks.
  The unit is taking germs; the counit evaluates them. Both triangle
  equations are given before restricting the adjunction to sheaves.
- Sheafification takes sections of the étalé space. Inverse image uses
  lifts into that space, compared with sections of Chapter02's fiber
  product by restoring the base coordinate. The comparison with Mathlib's
  inverse image is built on stalks and transports the action on morphisms.
  Open inclusions give the restriction functor up to natural isomorphism.
- In 166 analytic functions on open subtypes are given locally by real
  extensions. The series are `FormalMultilinearSeries ℝ ℝ ℝ` of positive
  radius, centered using translation; uniqueness uses the one-variable
  coefficient theorem. The proof uses 168 to pass to any open domain.
- In 169 the square map is Chapter06's power map with exponent two.
  Direct-image sections on a root chart split into two functions.
  The space of pointed branch pairs uses a topological sum of chart
  domains, one copy per pair of functions. Its quotient compares the
  functions on the roots, so different choices of branch labels do not
  impose a global ordering. Pullback instead uses one local inverse at
  the chosen root and gives ordinary continuous real germs.

## Chapter11

- `SimplexCategory` uses `Fin (n + 1)` for the ordinal of degree `n`.
  The two lists in the normal form start at the outermost insertion and
  innermost fold, respectively. Both lists decrease in that traversal.
  Functor equality transports along the given equalities on objects.
  For existence, `GeneratorData` separates the two cancellation cases
  of the mixed relation. The supplied proof works in the path quotient:
  at a missing vertex commute its insertion to the end, then cancel it
  in the ordinal category. For a surjection, the admissible fold list
  consists exactly of the positions of equal adjacent values. Thus the
  lift respects identities and composition before the data are evaluated.
- `SSet` uses the contravariant diagram convention. The cartesian tensor
  is degreewise product. `MappingObject` uses maps from the product of a
  representable with the source. Evaluation uses the identity ordinal map,
  including for the inverse in Exercise 173.
- `Glued` is the quotient of a sum indexed by degree and simplex, using
  `stdSimplex ℝ` for the geometric charts. Restriction and gluing give a
  second adjunction with `TopCat.toSSet`; uniqueness of the left adjoint
  compares the quotient to `SSet.toTop`. In `SpaceRealization` only the
  degree index is discrete, not the space of labels.
- `Walls` describes the **relative** simplex boundary by a zero coordinate,
  not the frontier in the ambient vector space. Exercise 174 includes
  degree zero. In 175, `X.skeleton (n + 1)` includes degree `n`, and the
  preceding stage for `n = 0` is empty. For `p233_l09_topological`, drop
  the first coordinate so the simplex has interior in its ambient space.
  Extending a radius beyond a zero weight leaves the convex body, so the
  wall inclusion corresponds to Chapter02's rim inclusion under convex
  rescaling. `realizationCW` uses the categorical `TopCat.CWComplex`:
  the mapped filtration supplies the colimit and its stage pushouts
  attach disks. The universe lifts in `TopCat` do not change the pairs.
- For Hausdorffness (`p233_l10`) the supplied proof instead uses the
  next page's common cuts. A sample at a positive level selects the first
  vertex whose cumulative weight reaches that level. This commutes with
  reindexing. On any chart a change of reading can occur only in finitely
  many intervals swept out by moving cumulative weights. Their lengths
  bound the outer measure of the exceptional shifts; no measurability
  assumption on a set of labels or finiteness assumption on X is needed.
- Grid paths count steps from zero. A path's cumulative coordinate sums
  replace decreasing tail sums by increasing prefix sums. Sorting the
  union of distinct positive levels omits zero-length intervals; the
  resulting face works in either chart when there are ties. The general
  comparison targets Chapter04's `KProd`. Its inverse is tested against
  locally compact parameters rather than multiplying two quotient maps.
- `OppositeFace` models the literal omission rule; `HornOmitsAnotherVertex`
  records the different rule used for lifting and the fork diagram. Weak
  equivalence reuses Chapter09's `AcyclicMap`, with components separate
  from positive degrees. `ParameterizedMappingSet` uses product families
  even when the source is not locally compact.
- In `p236_l04` the inverse homotopies need not preserve the mark. One
  extra cube coordinate compares two motions with the same boundary
  track. In `p236_l07` the discrete zero-sphere is `Bool`; the two images
  are arbitrary points of the vertical line and the positive graph. The
  contraction uses a coordinate on one branch, not a continuous map
  selecting branches on the entire connected space.
- `p239_l20` takes a homotopy equivalence as input and gives a weak
  equivalence, so all components and homotopy groups agree at every mark.
  `linearHomotopic` is the stronger statement for two homotopic maps.
- The Outlook distinguishes normalized Dold–Kan from the unnormalized
  alternating complex. Linearization applies the free abelian functor
  **once**, to singular simplices. Classifying spaces use the categorical
  nerve followed by realization; groupoid component labels are isomorphism
  classes. For the sum on printed p. 236 (PDF 241, lines 12–18), `p241_l12`
  takes any section of the object-class quotient. Restricting a diagram
  can change vertex zero but not its class. This gives a homeomorphism
  before taking the sum of the component homotopy equivalences. `AsSmall`
  lifts the single object to the arrow universe; forgetting the lifts is
  an isomorphism on nerves. Fiber resolutions retain the topology of equal-image tuples.
  A contraction of the total relation requires a chosen vertex; the first
  positively weighted entry detects a stabilizer without a continuity
  assumption on that entry. `IntersectionPoset` uses regions, whereas
  `OrderedCoverNerve` remembers an ordered tuple of indices. They need
  not agree even in degree zero. On printed p. 237 (PDF 242, lines 26–33)
  the empty family is finite. Its intersection is terminal for a nonempty
  space (`p242_l31_poset`), even for the two-point open singleton cover
  (`p242_l31_counterexample`). This is not a statement about the ordered nerve.
- `p241_l08` (p. 236, PDF 241:8–11) uses arrows out of a fixed object as a
  category of its own. Its nerve has contractible realization, and the
  automorphisms of the object act on it by precomposition.
